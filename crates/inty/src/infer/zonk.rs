//! Resolve a [`Type`] against a [`VarTable`].
//!
//! "Zonking" is the GHC term (Peyton Jones et al. 2007, "Practical Type
//! Inference for Arbitrary-Rank Types", JFP 17(1)) for the operation
//! that walks a type and replaces every unification variable with its
//! current resolution. It is the destructive-unification replacement
//! for `Type::apply_subst` (`crates/inty/src/types/subst.rs`).
//!
//! This is Step 1 of `docs/destructive-unification-plan.md`: introduce
//! `zonk` as a pure function over [`VarTable`], proven equivalent to
//! `Subst::apply_subst` by property tests, with no production call
//! sites changed. Steps 2+ flip the call sites over.
//!
//! ## Invariants
//!
//! - Skolems (`TVarName::Skolem(_)`) are never looked up — they're
//!   rigid by construction. The walk returns them unchanged.
//! - Flex variables (`TVarName::Flex(id)`) are chased to their
//!   equivalence-class root via [`VarTable::find`]. If the root is
//!   `Unbound`, the result is `Type::Var(Flex(root))` — the renaming
//!   is *not* observable to callers that compare types via the rules
//!   in `unify`, but it does change the displayed variable in pretty
//!   output. (Step 4 introduces a separate display-only canonicaliser
//!   at the boundary so the LSP's letter-stable output isn't
//!   affected.)
//! - The walk recurses on structural shape. It is depth-bounded by
//!   the existing `ApplySubstGuard` machinery (we reuse it so the
//!   "type too deep" diagnostic stays consistent).

use crate::types::subst::ApplySubstGuard;
use crate::types::{
    FieldEntry, ModuleType, PropName, QualType, RowTail, RowType, Subst, TVarId, TVarName, Type,
    TypePred, TypeScheme,
};

use super::var_table::{Resolution, VarTable};

/// Resolve `ty` against `table`, returning a fully-zonked copy.
///
/// "Fully-zonked" means: no flex variable in the result is also bound
/// (or linked to a bound) in `table`. Free flex variables (whose root
/// is `Unbound`) remain as `Type::Var(Flex(root))`.
///
/// Bounded by the per-thread depth cap shared with `Type::apply_subst`
/// (see `crates/inty/src/types/subst.rs`). Past the cap, returns
/// `Type::Error` and sets the overflow flag for the driver to surface.
///
/// ## Cycle handling
///
/// Inty's normal inference path converts equi-recursive bindings to
/// nominal `Type::Named` references in `var_bind` / `create_recursive
/// _type`, so a well-formed substitution never holds a cycle on
/// directly-bound variables. The zonk walker additionally carries a
/// per-call `visited` set of variable roots: if a recursive resolution
/// would re-enter a root we're already mid-expanding, we return
/// `Type::Var(Flex(root))` (the variable unchanged) rather than
/// looping. This is the infernu-`Decycle` discipline (port of
/// `src/Infernu/Decycle.hs`), used here as defence-in-depth so a
/// drift between the HashMap mirror and the Union-Find table — which
/// the destructive-unification migration may produce mid-flight —
/// degrades to a harmless un-resolved variable rather than a SIGSEGV.
pub fn zonk(table: &mut VarTable, subst: &Subst, ty: &Type) -> Type {
    let mut visited: Visited = Visited::new();
    zonk_with_visited(table, subst, ty, &mut visited)
}

/// Resolve only a type's head: a variable to what it is bound to (to the
/// root of its class if free), and nothing inside. `unify` resolves each
/// level as it reaches it, so a large type isn't copied whole at every
/// step of a unification that walks it (which made unifying two large
/// rows quadratic in their size).
/// A type whose head is already resolved (not a variable) is borrowed,
/// not copied.
/// What a variable is bound to is shared with the table, not copied.
///
/// A promise of a promise is the promise (`Type::promise`): JavaScript
/// resolves a promise with a promise by waiting for that one, so the
/// value a promise holds is never a promise. A head `Promise<a>` whose
/// `a` is bound to `Promise<X>` is `Promise<X>`.
pub fn zonk_head_cow<'a>(table: &mut VarTable, ty: &'a Type) -> Head<'a> {
    let head = zonk_head_raw(table, ty);
    let Type::Promise(inner) = &*head else {
        return head;
    };
    let mut value = match &*zonk_head_raw(table, inner) {
        Type::Promise(v) => (**v).clone(),
        _ => return head,
    };
    for _ in 0..64 {
        let next = match &*zonk_head_raw(table, &value) {
            Type::Promise(v) => (**v).clone(),
            _ => break,
        };
        value = next;
    }
    Head::Owned(Type::Promise(Box::new(value)))
}

/// [`zonk_head_cow`] without flattening a promise of a promise.
fn zonk_head_raw<'a>(table: &mut VarTable, ty: &'a Type) -> Head<'a> {
    let Type::Var(TVarName::Flex(mut id)) = ty else {
        return Head::Borrowed(ty);
    };
    // A bound chain is short (`find` compresses it); the bound guards a
    // cycle that a drift in the table could leave.
    for _ in 0..64 {
        let Some(root) = table.find_if_present(id) else {
            return Head::Owned(Type::Var(TVarName::Flex(id)));
        };
        match table.root_resolution(root) {
            Resolution::Bound { ty: bound, .. } => match &*bound {
                Type::Var(TVarName::Flex(next)) => id = *next,
                _ => return Head::Shared(bound),
            },
            _ => return Head::Owned(Type::Var(TVarName::Flex(root))),
        }
    }
    Head::Owned(Type::Var(TVarName::Flex(id)))
}

/// A type's resolved head, as [`zonk_head_cow`] gives it: the type
/// itself, what a variable is bound to (shared with the table), or a
/// free variable's root.
pub enum Head<'a> {
    Borrowed(&'a Type),
    Shared(std::sync::Arc<Type>),
    Owned(Type),
}

impl std::ops::Deref for Head<'_> {
    type Target = Type;
    fn deref(&self) -> &Type {
        match self {
            Head::Borrowed(t) => t,
            Head::Shared(t) => t,
            Head::Owned(t) => t,
        }
    }
}

impl AsRef<Type> for Head<'_> {
    fn as_ref(&self) -> &Type {
        self
    }
}

impl Head<'_> {
    /// The head as an owned type (a copy of a shared one).
    pub fn into_owned(self) -> Type {
        match self {
            Head::Borrowed(t) => t.clone(),
            Head::Shared(t) => std::sync::Arc::unwrap_or_clone(t),
            Head::Owned(t) => t,
        }
    }
}

/// Look at a type's resolved head (as [`zonk_head_cow`] gives it)
/// without copying what a variable is bound to: for a caller that only
/// asks what kind of type it is.
pub fn with_head<R>(table: &mut VarTable, ty: &Type, f: impl FnOnce(&Type) -> R) -> R {
    let Type::Var(TVarName::Flex(mut id)) = ty else {
        return f(ty);
    };
    for _ in 0..64 {
        let Some(root) = table.find_if_present(id) else {
            return f(&Type::Var(TVarName::Flex(id)));
        };
        match table.bound(root) {
            Some(Type::Var(TVarName::Flex(next))) => id = *next,
            Some(bound) => return f(bound),
            None => return f(&Type::Var(TVarName::Flex(root))),
        }
    }
    f(&Type::Var(TVarName::Flex(id)))
}

/// Per-zonk-call visited-set. Stack-allocated for the common-case
/// shallow walk (most zonk calls touch < 8 variables) and falls back
/// to a heap-allocated Vec for deeper recursions. Linear scan instead
/// of a `HashSet` lookup wins on cardinalities < ~32, which is every
/// zonk call we've measured on the htmx workload.
struct Visited {
    items: Vec<TVarId>,
}

impl Visited {
    fn new() -> Self {
        Visited { items: Vec::new() }
    }
    /// Returns `true` if `id` was newly inserted (i.e. not already
    /// in the set), `false` if it was already there.
    fn insert(&mut self, id: TVarId) -> bool {
        if self.items.contains(&id) {
            false
        } else {
            self.items.push(id);
            true
        }
    }
    fn remove(&mut self, id: TVarId) {
        // O(n) but `n` is tiny — typically 1.
        if let Some(pos) = self.items.iter().position(|&x| x == id) {
            self.items.swap_remove(pos);
        }
    }
}

fn zonk_with_visited(
    table: &mut VarTable,
    subst: &Subst,
    ty: &Type,
    visited: &mut Visited,
) -> Type {
    let Some(_guard) = ApplySubstGuard::try_enter() else {
        return Type::Error;
    };
    match ty {
        Type::Number => Type::Number,
        Type::String => Type::String,
        Type::Boolean => Type::Boolean,
        Type::Undefined => Type::Undefined,
        Type::Null => Type::Null,
        Type::Regex => Type::Regex,
        Type::NewTarget => Type::NewTarget,
        Type::ArrowThis => Type::ArrowThis,
        Type::TypedArray(k) => Type::TypedArray(*k),
        Type::Error => Type::Error,
        Type::Literal(lit) => Type::Literal(lit.clone()),
        Type::Var(TVarName::Skolem(_)) => ty.clone(),
        Type::Var(TVarName::Flex(id)) => {
            // Tolerant lookup: synthetic ids baked into builtin
            // stubs and test fixtures may sit outside the table's
            // dense `fresh()`-allocated range. Treat those as
            // unbound (the variable stays as-is) rather than
            // indexing out of bounds.
            let Some(root) = table.find_if_present(*id) else {
                return ty.clone();
            };
            // A bound root is expanded in place: its type is taken out
            // of the table while it is walked (not copied first), and
            // put back after.
            if let Some(bound) = table.take_bound(root) {
                visited.insert(root);
                let result = zonk_with_visited(table, subst, &bound, visited);
                table.restore_bound(root, bound);
                visited.remove(root);
                return result;
            }
            // Decycle: a root being expanded reads as free while it is
            // out of the table, so it is left as the variable. Inty's
            // normal path converts equi-recursive bindings to nominal
            // `Type::Named` references in `var_bind` /
            // `create_recursive_type`, so a well-formed table never
            // holds a cycle on directly-bound variables: if this fires
            // a binding slipped through that conversion — a real bug,
            // not a benign defensive case.
            debug_assert!(
                !visited.items.contains(&root),
                "zonk cycle: re-entered Bound root {} during expansion. \
                 The mirror has a structural cycle that `apply_subst` \
                 would also overflow on — investigate `var_bind` / \
                 `create_recursive_type` for the missing equi-recursive \
                 conversion.",
                root
            );
            // Free root: use the equivalence-class root id. This
            // mirrors `Subst::apply_subst`'s "follow the chain to its
            // endpoint" behaviour — for an aliased pair like
            // `unify(α, β)`, both zonk to the surviving root so
            // downstream `==` checks treat them as equal.
            Type::Var(TVarName::Flex(root))
        }
        Type::Func {
            this_type,
            params,
            ret,
        } => Type::Func {
            this_type: this_type
                .as_ref()
                .map(|t| Box::new(zonk_with_visited(table, subst, t, visited))),
            params: params
                .iter()
                .map(|p| crate::types::FuncParam {
                    presence: subst.apply_presence(&p.presence),
                    ty: zonk_with_visited(table, subst, &p.ty, visited),
                    name: p.name.clone(),
                })
                .collect(),
            ret: Box::new(zonk_with_visited(table, subst, ret, visited)),
        },
        Type::Row(row) => Type::Row(zonk_row_with_visited(table, subst, row, visited)),
        Type::Array(elem) => Type::Array(Box::new(zonk_with_visited(table, subst, elem, visited))),
        // A sum whose value turned out to be its own nothing is that
        // nothing (`Type::maybe`).
        Type::Maybe(z, inner) => Type::maybe(*z, zonk_with_visited(table, subst, inner, visited)),
        Type::Promise(inner) => Type::promise(zonk_with_visited(table, subst, inner, visited)),
        Type::Map(value) => Type::Map(Box::new(zonk_with_visited(table, subst, value, visited))),
        Type::Tuple(elems) => Type::Tuple(
            elems
                .iter()
                .map(|e| zonk_with_visited(table, subst, e, visited))
                .collect(),
        ),
        Type::Named(id, args) => Type::Named(
            *id,
            args.iter()
                .map(|a| zonk_with_visited(table, subst, a, visited))
                .collect(),
        ),
        Type::Union(members) => Type::union(
            members
                .iter()
                .map(|m| zonk_with_visited(table, subst, m, visited)),
        ),
        Type::Module(m) => Type::Module(ModuleType {
            source: m.source.clone(),
            exports: std::sync::Arc::new(
                m.exports
                    .iter()
                    .map(|(k, scheme)| (k.clone(), zonk_scheme(table, subst, scheme)))
                    .collect(),
            ),
        }),
    }
}

/// Zonk a row type. Mirrors today's shallow row substitution: we
/// don't merge bound row-tail variables back into the prop map here
/// (that's `Subst::flatten`'s job at the boundary callers). This
/// keeps zonk-on-rows O(props), matching the cost target.
fn zonk_row_with_visited(
    table: &mut VarTable,
    subst: &Subst,
    row: &RowType,
    visited: &mut Visited,
) -> RowType {
    let props: std::collections::BTreeMap<PropName, FieldEntry> = row
        .props
        .iter()
        .map(|(k, e)| {
            (
                k.clone(),
                // Resolve the presence variables through the (still
                // HashMap-backed) presence subst. `Subst::apply_presence`
                // is a single hop, matching `FieldEntry::apply_subst`'s
                // behaviour exactly. Presence has its own subst domain
                // (Remy '94, two domains for one substitution); migrating
                // it to a Union-Find table mirroring `var_table` is a
                // separate step in the destructive-unification plan.
                e.map(
                    &mut |p| subst.apply_presence(p),
                    zonk_with_visited(table, subst, &e.ty, visited),
                ),
            )
        })
        .collect();
    let tail = match &row.tail {
        RowTail::Closed => RowTail::Closed,
        RowTail::Open(TVarName::Skolem(_)) => row.tail.clone(),
        RowTail::Open(TVarName::Flex(id)) => {
            // Chase the row tail variable through `find` to its
            // equivalence-class root. This is stronger than
            // `RowType::apply_subst`'s "single HashMap lookup"
            // behaviour, which returns whatever's stored at the
            // current step — possibly an intermediate id if
            // `Subst::resolve` hasn't compressed the chain yet,
            // possibly the endpoint if it has. Going to the root
            // makes zonk's output deterministic regardless of how
            // compressed `main_subst` is.
            //
            // Tails bound to structured types stay as the surface
            // variable: the deep-merge case is `Subst::flatten`,
            // called only at boundary readers (pretty-printer,
            // generalize) — same shallow-on-bound-tails policy as
            // `RowType::apply_subst`.
            match table.find_if_present(*id) {
                None => row.tail.clone(),
                Some(root) => RowTail::Open(TVarName::Flex(root)),
            }
        }
        RowTail::Recursive(id, args) => RowTail::Recursive(
            *id,
            args.iter()
                .map(|a| zonk_with_visited(table, subst, a, visited))
                .collect(),
        ),
    };
    RowType {
        props: props.into(),
        tail,
    }
}

/// Zonk a type scheme. Quantified vars are *not* looked up in the
/// table (they shadow the outer scope) — mirrors how
/// `TypeScheme::apply_subst` filters out the quantified set.
pub fn zonk_scheme(table: &mut VarTable, subst: &Subst, scheme: &TypeScheme) -> TypeScheme {
    // Quantified flex vars must not be substituted; temporarily
    // mark them. We achieve this by checking `scheme.vars` membership
    // on each `Type::Var` lookup. The simplest way to do that without
    // threading the set through every recursive call is to walk the
    // body and rewrite the body, treating any `Flex(v)` whose name
    // is in `scheme.vars` as opaque.
    let body = QualType {
        preds: scheme
            .body
            .preds
            .iter()
            .map(|p| TypePred {
                class: p.class,
                types: p
                    .types
                    .iter()
                    .map(|t| zonk_filtered(table, subst, t, &scheme.vars))
                    .collect(),
                origin: p.origin,
            })
            .collect(),
        ty: zonk_filtered(table, subst, &scheme.body.ty, &scheme.vars),
    };
    TypeScheme {
        vars: scheme.vars.clone(),
        pvars: scheme.pvars.clone(),
        body,
    }
}

// TODO(destructive-unification): unify `zonk_filtered` with
// `zonk_with_visited` by threading `quantified: &[TVarName]` (empty
// by default) through the main walker. Today the two paths have
// asymmetric safety margins for the same failure modes:
//
// - `zonk_with_visited` uses `find_if_present`, which tolerates
//   ids past the table's high-water mark by leaving the variable
//   alone. `zonk_filtered` calls `root_resolution` directly, which
//   would panic on an out-of-range id.
// - `zonk_with_visited` carries a `Visited` set so a mirror/UF
//   drift that produced a cycle would degrade to
//   `Type::Var(root)`. `zonk_filtered` lacks it; a cycle would
//   recurse until `ApplySubstGuard` caps depth and returns
//   `Type::Error`.
//
// Neither fires today: well-formed schemes (built by `generalize`)
// keep free synthetic ids inside `scheme.vars`, and the mirror
// invariant probe rules out cycles in debug builds. But the
// asymmetry is a maintainability hazard — a future builtin or
// invariant slip would surface as a panic in scheme zonking while
// type zonking absorbs it silently.
fn zonk_filtered(table: &mut VarTable, subst: &Subst, ty: &Type, quantified: &[TVarName]) -> Type {
    let Some(_guard) = ApplySubstGuard::try_enter() else {
        return Type::Error;
    };
    match ty {
        Type::Var(name) if quantified.contains(name) => Type::Var(name.clone()),
        Type::Var(TVarName::Flex(id)) => {
            // `root_resolution` chases links internally, so we never
            // see `Resolution::Link` here. If the canonical root is
            // in `quantified`, the variable stays opaque; if it's
            // free, we return the canonical root id either way (same
            // policy as the non-filtered walker).
            match table.root_resolution(*id) {
                Resolution::Unbound { .. } => {
                    let root = table.find(*id);
                    Type::Var(TVarName::Flex(root))
                }
                Resolution::Bound { ty: bound, .. } => {
                    zonk_filtered(table, subst, &bound, quantified)
                }
                Resolution::Link(_) => ty.clone(),
            }
        }
        Type::Var(_) => ty.clone(), // Skolem
        Type::Number
        | Type::String
        | Type::Boolean
        | Type::Undefined
        | Type::Null
        | Type::Regex
        | Type::NewTarget
        | Type::ArrowThis
        | Type::TypedArray(_)
        | Type::Error => ty.clone(),
        Type::Literal(lit) => Type::Literal(lit.clone()),
        Type::Func {
            this_type,
            params,
            ret,
        } => Type::Func {
            this_type: this_type
                .as_ref()
                .map(|t| Box::new(zonk_filtered(table, subst, t, quantified))),
            params: params
                .iter()
                .map(|p| crate::types::FuncParam {
                    presence: subst.apply_presence(&p.presence),
                    ty: zonk_filtered(table, subst, &p.ty, quantified),
                    name: p.name.clone(),
                })
                .collect(),
            ret: Box::new(zonk_filtered(table, subst, ret, quantified)),
        },
        Type::Row(row) => Type::Row(zonk_row_filtered(table, subst, row, quantified)),
        Type::Array(elem) => Type::Array(Box::new(zonk_filtered(table, subst, elem, quantified))),
        Type::Maybe(z, inner) => Type::maybe(*z, zonk_filtered(table, subst, inner, quantified)),
        Type::Promise(inner) => Type::promise(zonk_filtered(table, subst, inner, quantified)),
        Type::Map(value) => Type::Map(Box::new(zonk_filtered(table, subst, value, quantified))),
        Type::Tuple(elems) => Type::Tuple(
            elems
                .iter()
                .map(|e| zonk_filtered(table, subst, e, quantified))
                .collect(),
        ),
        Type::Named(id, args) => Type::Named(
            *id,
            args.iter()
                .map(|a| zonk_filtered(table, subst, a, quantified))
                .collect(),
        ),
        Type::Union(members) => Type::union(
            members
                .iter()
                .map(|m| zonk_filtered(table, subst, m, quantified)),
        ),
        Type::Module(m) => Type::Module(ModuleType {
            source: m.source.clone(),
            // Don't recurse into inner schemes here: they have their
            // own quantifier set. Zonk them fresh.
            exports: std::sync::Arc::new(
                m.exports
                    .iter()
                    .map(|(k, s)| (k.clone(), zonk_scheme(table, subst, s)))
                    .collect(),
            ),
        }),
    }
}

fn zonk_row_filtered(
    table: &mut VarTable,
    subst: &Subst,
    row: &RowType,
    quantified: &[TVarName],
) -> RowType {
    let props: std::collections::BTreeMap<PropName, FieldEntry> = row
        .props
        .iter()
        .map(|(k, e)| {
            (
                k.clone(),
                e.with_ty(zonk_filtered(table, subst, &e.ty, quantified)),
            )
        })
        .collect();
    let tail = match &row.tail {
        RowTail::Closed => RowTail::Closed,
        RowTail::Open(name) if quantified.contains(name) => RowTail::Open(name.clone()),
        RowTail::Open(TVarName::Flex(id)) => {
            if table.is_free(*id) {
                RowTail::Open(TVarName::Flex(table.find(*id)))
            } else {
                RowTail::Open(TVarName::Flex(*id))
            }
        }
        RowTail::Open(skolem) => RowTail::Open(skolem.clone()),
        RowTail::Recursive(id, args) => RowTail::Recursive(
            *id,
            args.iter()
                .map(|a| zonk_filtered(table, subst, a, quantified))
                .collect(),
        ),
    };
    RowType {
        props: props.into(),
        tail,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::types::{Subst, TVarId};

    /// Build a `Subst` mirroring a `VarTable`. Insertion discipline:
    ///
    /// - If `find(id) != id` (id is a non-root in some equivalence
    ///   class), insert `(id, Var(root))`. `apply_subst` then chases
    ///   `id → Var(root)` and lands at the same place `zonk` does.
    /// - If `find(id) == id` and the root is `Bound(t)`, insert
    ///   `(id, t)`. Aliased members reach `t` via their `(id,
    ///   Var(root))` chain entry; the root reaches `t` directly.
    /// - If `find(id) == id` and the root is `Unbound`, no entry.
    ///   Both `apply_subst` and `zonk` return the variable unchanged.
    ///
    /// The key property `zonk_matches_apply_subst_on_random_workloads`
    /// pins is `zonk(table, t) == subst_from_table(&table).apply(t)`.
    fn subst_from_table(table: &mut VarTable) -> Subst {
        let mut s = Subst::empty();
        for id in 0..table.len() as TVarId {
            let root = table.find(id);
            if root != id {
                s.insert(TVarName::Flex(id), Type::Var(TVarName::Flex(root)));
            }
            if let Resolution::Bound { ty, .. } = table.root_resolution(id) {
                s.insert(TVarName::Flex(root), (*ty).clone());
            }
        }
        s
    }

    /// Round-trip: a non-cyclic substitution lifted into a VarTable
    /// produces the same zonk as `apply_subst`.
    #[test]
    fn zonk_matches_apply_subst_for_primitive_binding() {
        let mut table = VarTable::new();
        let a = table.fresh();
        table.bind(a, Type::Number);
        let ty = Type::Var(TVarName::Flex(a));

        let zonked = zonk(&mut table, &Subst::empty(), &ty);
        assert_eq!(zonked, Type::Number);

        // Same via apply_subst.
        let subst = subst_from_table(&mut table);
        assert_eq!(subst.apply(&ty), Type::Number);
    }

    /// Chain: α → β → γ → Number. Zonking α reaches Number through
    /// path compression.
    #[test]
    fn zonk_chases_chain() {
        let mut table = VarTable::new();
        let a = table.fresh();
        let b = table.fresh();
        let c = table.fresh();
        table.union(a, b);
        table.union(b, c);
        table.bind(a, Type::String);

        for id in [a, b, c] {
            let zonked = zonk(&mut table, &Subst::empty(), &Type::Var(TVarName::Flex(id)));
            assert_eq!(zonked, Type::String);
        }
    }

    /// An unbound variable zonks to itself (via its root id).
    #[test]
    fn zonk_leaves_unbound_alone() {
        let mut table = VarTable::new();
        let a = table.fresh();
        let zonked = zonk(&mut table, &Subst::empty(), &Type::Var(TVarName::Flex(a)));
        assert_eq!(zonked, Type::Var(TVarName::Flex(a)));
    }

    /// Skolems are never looked up — they're rigid.
    #[test]
    fn zonk_leaves_skolems_alone() {
        let mut table = VarTable::new();
        let skolem = Type::Var(TVarName::Skolem(42));
        let zonked = zonk(&mut table, &Subst::empty(), &skolem);
        assert_eq!(zonked, skolem);
    }

    /// Structural recursion: a function type with a bound arg gets
    /// zonked at the leaves.
    #[test]
    fn zonk_recurses_into_func() {
        let mut table = VarTable::new();
        let a = table.fresh();
        table.bind(a, Type::Number);
        let ty = Type::simple_func(
            vec![Type::Var(TVarName::Flex(a))],
            Type::Var(TVarName::Flex(a)),
        );
        let zonked = zonk(&mut table, &Subst::empty(), &ty);
        assert_eq!(zonked, Type::simple_func(vec![Type::Number], Type::Number));
    }

    /// Arrays, Promises, Maps zonk their inner type.
    #[test]
    fn zonk_recurses_into_compound() {
        let mut table = VarTable::new();
        let a = table.fresh();
        table.bind(a, Type::Boolean);
        let arr = Type::Array(Box::new(Type::Var(TVarName::Flex(a))));
        assert_eq!(
            zonk(&mut table, &Subst::empty(), &arr),
            Type::Array(Box::new(Type::Boolean))
        );
        let prom = Type::Promise(Box::new(Type::Var(TVarName::Flex(a))));
        assert_eq!(
            zonk(&mut table, &Subst::empty(), &prom),
            Type::Promise(Box::new(Type::Boolean))
        );
        let m = Type::Map(Box::new(Type::Var(TVarName::Flex(a))));
        assert_eq!(
            zonk(&mut table, &Subst::empty(), &m),
            Type::Map(Box::new(Type::Boolean))
        );
    }

    /// Bound chains through other binds: α → Number, β bound to
    /// `Array(α)`. Zonking `β` resolves both.
    #[test]
    fn zonk_resolves_through_binding_indirection() {
        let mut table = VarTable::new();
        let a = table.fresh();
        let b = table.fresh();
        table.bind(a, Type::Number);
        table.bind(b, Type::Array(Box::new(Type::Var(TVarName::Flex(a)))));

        let zonked = zonk(&mut table, &Subst::empty(), &Type::Var(TVarName::Flex(b)));
        assert_eq!(zonked, Type::Array(Box::new(Type::Number)));
    }

    /// Property-style: build a sequence of fresh+bind ops and confirm
    /// `zonk(table, ty) == apply_subst(subst_from_table, ty)` for a
    /// set of probe types. Run for a handful of seeds; the existing
    /// proptest dev-dep is already in scope.
    #[test]
    fn zonk_matches_apply_subst_on_random_workloads() {
        use proptest::prelude::*;
        use proptest::strategy::ValueTree;
        let mut runner = proptest::test_runner::TestRunner::default();
        let strategy = proptest::collection::vec(any::<u8>(), 1..40);
        for _ in 0..32 {
            let bytes = strategy.new_tree(&mut runner).unwrap().current();
            let mut table = VarTable::new();
            // Generate `bytes.len()` fresh vars.
            let ids: Vec<TVarId> = (0..bytes.len()).map(|_| table.fresh()).collect();
            // For each byte, decide an action: 0..63 bind to primitive,
            // 64..127 union with previous, 128..255 leave free.
            for (i, &b) in bytes.iter().enumerate() {
                if b < 64 && i > 0 {
                    // Choose primitive deterministically.
                    let p = match b % 4 {
                        0 => Type::Number,
                        1 => Type::String,
                        2 => Type::Boolean,
                        _ => Type::Null,
                    };
                    // Skip if already bound (find returns root; if root
                    // is bound, second bind would panic).
                    let root = table.find(ids[i]);
                    if matches!(table.root_resolution(root), Resolution::Unbound { .. }) {
                        table.bind(ids[i], p);
                    }
                } else if b < 128 && i > 0 {
                    let j = (b as usize) % i;
                    let r1 = table.find(ids[i]);
                    let r2 = table.find(ids[j]);
                    if r1 != r2 {
                        // Only union if both roots still unbound.
                        if matches!(table.root_resolution(r1), Resolution::Unbound { .. })
                            && matches!(table.root_resolution(r2), Resolution::Unbound { .. })
                        {
                            table.union(ids[i], ids[j]);
                        }
                    }
                }
            }
            // Build the equivalent substitution.
            let subst = subst_from_table(&mut table);
            // Probe with a few synthesised types referencing the vars.
            for &id in &ids {
                let probe = Type::Var(TVarName::Flex(id));
                let z = zonk(&mut table, &Subst::empty(), &probe);
                let s = subst.apply(&probe);
                assert_eq!(
                    z, s,
                    "zonk vs apply_subst mismatch on id={} (zonk={:?}, apply_subst={:?})",
                    id, z, s
                );
            }
            // Compound probe: function from id[0] -> Array(id[1]).
            if ids.len() >= 2 {
                let probe = Type::simple_func(
                    vec![Type::Var(TVarName::Flex(ids[0]))],
                    Type::Array(Box::new(Type::Var(TVarName::Flex(ids[1])))),
                );
                assert_eq!(
                    zonk(&mut table, &Subst::empty(), &probe),
                    subst.apply(&probe)
                );
            }
        }
    }

    /// Empty union zonk: passes through (it would be a malformed input
    /// since `Type::union` normalises to a single member when given one).
    #[test]
    fn zonk_union_normalises() {
        let mut table = VarTable::new();
        let a = table.fresh();
        table.bind(a, Type::Number);
        let probe = Type::union(vec![Type::Var(TVarName::Flex(a)), Type::String]);
        let zonked = zonk(&mut table, &Subst::empty(), &probe);
        let expected = Type::union(vec![Type::Number, Type::String]);
        assert_eq!(zonked, expected);
    }
}
