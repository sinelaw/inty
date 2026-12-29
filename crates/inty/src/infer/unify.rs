//! Unification algorithm for type inference.
//!
//! Implements unification for types including:
//! - Basic types (primitives, functions, arrays)
//! - Row types with row polymorphism
//! - Recursive type detection and creation

use std::collections::BTreeMap;

use crate::error::{IntyError, ShownType, TypeError};
use crate::span::Span;
use crate::types::{
    FieldEntry, PropName, RowTail, RowType, Subst, TVarId, TVarName, Type, TypeDef,
};

use super::state::{InferState, PairFrame, PairStatus, PairWait, UnfoldAssumption};

/// Result type for unification.
pub type UnifyResult<T> = Result<T, IntyError>;

/// How much of a type (in nodes) a diagnostic writes out before leaving
/// the rest out (`…`).
const DIAGNOSTIC_TYPE_BUDGET: usize = 4_000;

/// How deep in a unification two rows with bound tails are compared as
/// the rows they are, written out (see `unify_rows`).
const FLATTEN_DEPTH: usize = 32;

/// How deep a unification may nest. Types are regular trees, so a
/// unification that goes deeper than this is one inty's rules don't bring
/// to an end: it is reported, rather than recursing until memory or the
/// stack runs out.
const MAX_UNIFY_DEPTH: usize = 2_000;

/// In `unify_path`: where the path stops being a property path (a
/// function's parameters, an array's elements, a type's arguments).
const PATH_STOP: &str = "\0";

impl InferState {
    /// Unify two types, updating the substitution.
    ///
    /// The two operands are resolved through the Union-Find variable
    /// table (`crate::infer::zonk`) before structural matching.
    /// This is the destructive-unification half of Step 2 in
    /// `docs/destructive-unification-plan.md`: `zonk` uses
    /// path-compressing `find` rather than HashMap chain-chasing,
    /// so a chain `α → β → γ → T` collapses to a single hop on the
    /// first lookup. The HashMap mirror (`main_subst`) is kept in
    /// sync at every binding by `mirror_extend`; this site is the
    /// first read to migrate. `zonk` carries a visited-set
    /// (`infernu/Decycle.hs` discipline) so any structural cycle in
    /// the mirror degrades to a free variable rather than a SIGSEGV.
    /// Unify two functions' `this` types. An arrow function's
    /// (`ArrowThis`) is no `this` at all: it fits any other, but
    /// `NewTarget`, since an arrow function isn't a constructor. A
    /// variable takes it, so that a later `new` through the variable is
    /// rejected too.
    pub(crate) fn unify_this(&mut self, span: Span, t1: &Type, t2: &Type) -> Result<(), IntyError> {
        let z1 = super::zonk::zonk_head_cow(&mut self.var_table, t1);
        let z2 = super::zonk::zonk_head_cow(&mut self.var_table, t2);
        match (&*z1, &*z2) {
            (Type::ArrowThis, Type::NewTarget) | (Type::NewTarget, Type::ArrowThis) => {
                Err(TypeError::TypeMismatch {
                    expected: "a constructor (`new` calls one)".to_string(),
                    found: "an arrow function, which isn't one".to_string(),
                    span,
                }
                .into())
            }
            (Type::ArrowThis, Type::Var(_)) | (Type::Var(_), Type::ArrowThis) => {
                self.unify(span, &z1, &z2)
            }
            (Type::ArrowThis, _) | (_, Type::ArrowThis) => Ok(()),
            _ => self.unify(span, t1, t2),
        }
    }

    /// Unify the `this` types of two function types. Unlike a call's
    /// receiver (`unify_this`), a function that uses no `this`
    /// (`ArrowThis`) is not one that reads it, as its object
    /// (a method) or as `undefined` (one called detached): a slot for the
    /// first may be called either way, so it can't hold the second, and
    /// unification has no direction. (Subsumption has: a function that
    /// uses no `this` flows into a slot for any, `subsume`.) A variable
    /// takes either.
    fn unify_fn_this(&mut self, span: Span, t1: &Type, t2: &Type) -> Result<(), IntyError> {
        let z1 = super::zonk::zonk_head_cow(&mut self.var_table, t1);
        let z2 = super::zonk::zonk_head_cow(&mut self.var_table, t2);
        match (&*z1, &*z2) {
            (Type::ArrowThis, Type::ArrowThis) => Ok(()),
            (Type::ArrowThis, Type::Error) | (Type::Error, Type::ArrowThis) => {
                self.note_inexact();
                Ok(())
            }
            (Type::ArrowThis, Type::NewTarget) | (Type::NewTarget, Type::ArrowThis) => {
                self.unify_this(span, &z1, &z2)
            }
            (Type::ArrowThis, Type::Var(_)) | (Type::Var(_), Type::ArrowThis) => {
                self.unify(span, &z1, &z2)
            }
            (Type::ArrowThis, other) | (other, Type::ArrowThis) => Err(TypeError::ThisMismatch {
                member: None,
                reads_this: ShownType::ty(other),
                without_this: None,
                with_this: None,
                without_origins: Vec::new(),
                with_origins: Vec::new(),
                span,
            }
            .into()),
            _ => self.unify(span, &z1, &z2),
        }
    }

    pub fn unify(&mut self, span: Span, t1: &Type, t2: &Type) -> UnifyResult<()> {
        // Types are regular trees: unification visits finitely many pairs
        // of their nodes, a variable's binding or a recursive type's body
        // being a node. A pair met again while (or after) it is compared is
        // taken to match (coinduction; Huet's unification of rational
        // trees), so unification always ends.
        //
        // Two variables both bound to types: compared once per outermost
        // unification (see `unify_bound_pairs`).
        let pair = self.bound_pair(t1, t2);
        if let Some(pair) = pair {
            if !self.unify_bound_pairs.insert(pair) {
                self.met_pair_again(pair);
                return Ok(());
            }
        }
        // A recursive type against a variable bound to a type: the same
        // two nodes, whatever the variable's type looks like by then.
        if let Some(goal) = self.var_named_goal(t1, t2) {
            if self.unfold_assumptions.contains(&goal) {
                self.assume(PairWait::Everything);
                return Ok(());
            }
            // (Not two variables: no `pair`.)
            self.unfold_assumptions.push(goal);
            let result = self.unify_resolved_pair(span, t1, t2, None);
            self.unfold_assumptions.pop();
            return result;
        }
        self.unify_resolved_pair(span, t1, t2, pair)
    }

    /// Unify `unrolled`, the unrolling of whichever of `t1` and `t2` is a
    /// named type, with `other`, the other one, keeping their sides: an
    /// error's expected and found (and the side a member's type is on)
    /// stay those of `t1` and `t2`.
    fn unify_in_order(
        &mut self,
        span: Span,
        t1: &Type,
        unrolled: &Type,
        other: &Type,
    ) -> UnifyResult<()> {
        if matches!(t1, Type::Named(..)) {
            self.unify(span, unrolled, other)
        } else {
            self.unify(span, other, unrolled)
        }
    }

    /// Whether the outermost unification under way has unified this
    /// unfolding already (see [`InferState::unify_unfolded`]): the
    /// substitution has only grown since, so the two still unify.
    fn unfolded(&self, assumption: &UnfoldAssumption) -> bool {
        self.unify_unfolded
            .get(&assumption.first_id())
            .is_some_and(|done| done.contains(assumption))
    }

    /// End the unfolding on top of [`InferState::unfold_assumptions`],
    /// remembering it if it unified (one that failed may be met again by
    /// a caller that recovers, as a pair of bound variables may).
    fn finish_unfold(&mut self, result: &UnifyResult<()>) {
        let assumption = self
            .unfold_assumptions
            .pop()
            .expect("an unfolding under way");
        if result.is_ok() {
            self.unify_unfolded
                .entry(assumption.first_id())
                .or_default()
                .push(assumption);
        }
    }

    /// The goal of a recursive type met by a variable bound to a type
    /// (see [`UnfoldAssumption::VarNamed`]).
    fn var_named_goal(&mut self, t1: &Type, t2: &Type) -> Option<UnfoldAssumption> {
        let (var, id, args) = match (t1, t2) {
            (Type::Var(TVarName::Flex(v)), Type::Named(id, args))
            | (Type::Named(id, args), Type::Var(TVarName::Flex(v))) => (*v, *id, args),
            _ => return None,
        };
        if self.is_nominal_type(id) {
            return None;
        }
        let root = self.var_table.find_if_present(var)?;
        self.var_table.bound(root)?;
        Some(UnfoldAssumption::VarNamed(root, id, args.clone()))
    }

    /// [`Self::unify`] once the pairs it has already met are ruled out;
    /// `pair`: the bound variables `t1` and `t2` are, if they are.
    fn unify_resolved_pair(
        &mut self,
        span: Span,
        t1: &Type,
        t2: &Type,
        pair: Option<(TVarId, TVarId)>,
    ) -> UnifyResult<()> {
        let t1 = super::zonk::zonk_head_cow(&mut self.var_table, t1);
        let t2 = super::zonk::zonk_head_cow(&mut self.var_table, t2);
        // Two variables bound to the very same type (one binding, or a
        // type shared since): nothing to do. Walking it would compare a
        // large row with itself field by field.
        if let (super::zonk::Head::Shared(a), super::zonk::Head::Shared(b)) = (&t1, &t2) {
            if std::sync::Arc::ptr_eq(a, b) {
                if let Some(pair) = pair {
                    self.pair_status.insert(pair, PairStatus::Exact);
                }
                return Ok(());
            }
        }
        if self.unify_depth >= MAX_UNIFY_DEPTH {
            return Err(TypeError::Module {
                message: format!(
                    "these types nest too deeply to compare (over {MAX_UNIFY_DEPTH} levels): \
                     inty stopped rather than exhaust memory; annotating the values \
                     involved may help"
                ),
                span,
            }
            .into());
        }
        self.unify_depth += 1;
        self.max_unify_depth = self.max_unify_depth.max(self.unify_depth);
        if let Some(pair) = pair {
            self.pair_frame_index.insert(pair, self.pair_frames.len());
            self.pair_frames.push(PairFrame {
                pair,
                mark: self.inexact_events,
                waits: PairWait::Nothing,
                deferred: Vec::new(),
            });
        }
        let result = self.unify_impl(span, &t1, &t2);
        self.unify_depth -= 1;
        if let Some(pair) = pair {
            self.finish_pair(pair, result.is_ok());
        }
        if self.unify_depth == 0 {
            self.unify_bound_pairs.clear();
            self.unify_unfolded.clear();
            self.pair_status.clear();
            let unified = std::mem::take(&mut self.unified_bound_pairs);
            let if_all_exact = std::mem::take(&mut self.links_if_all_exact);
            // Linking is sound only when unifying showed the two types
            // equal: an arm that accepts types that differ (an `Error`
            // absorbing anything, a function that says no `this` against
            // one that does, an array against `{length}`, a brand against
            // an open row) would make one variable lose what its type
            // says. Each pair is told apart (`finish_pair`): one whose own
            // comparison, and what it assumed, saw no such arm is linked;
            // one that assumed a named type's unfolding, only if no arm
            // fired anywhere.
            let exact = !std::mem::take(&mut self.unify_inexact);
            if result.is_ok() {
                for (a, b) in unified {
                    self.link_bound(a, b);
                }
                if exact {
                    for (a, b) in if_all_exact {
                        self.link_bound(a, b);
                    }
                }
            }
        }
        result
    }

    /// An arm accepting two types that aren't equal fired: no pair under
    /// way is exact.
    fn note_inexact(&mut self) {
        self.unify_inexact = true;
        self.inexact_events += 1;
    }

    /// The pair being compared (innermost) assumes `wait` too.
    fn assume(&mut self, wait: PairWait) {
        let top = self.pair_frames.len();
        if let Some(frame) = self.pair_frames.last_mut() {
            // (Met again while it is compared: its own cycle.)
            if wait != PairWait::Frame(top - 1) {
                frame.waits = frame.waits.and(wait);
            }
        }
    }

    /// A pair of bound variables met again in the outermost unification:
    /// taken as unified, it is exact as that pair turns out to be.
    fn met_pair_again(&mut self, pair: (TVarId, TVarId)) {
        if let Some(&at) = self.pair_frame_index.get(&pair) {
            self.assume(PairWait::Frame(at));
            return;
        }
        match self.pair_status.get(&pair).copied() {
            Some(PairStatus::Exact) => {}
            Some(PairStatus::Inexact) => self.note_inexact(),
            Some(PairStatus::Waiting(at)) if at < self.pair_frames.len() => {
                self.assume(PairWait::Frame(at))
            }
            // Not known (forgotten by an attempt undone): as everything.
            _ => self.assume(PairWait::Everything),
        }
    }

    /// End the comparison of `pair`, the innermost under way: decide
    /// whether it is exact, or what that waits on, and pass what it
    /// assumed to the pair enclosing it.
    fn finish_pair(&mut self, pair: (TVarId, TVarId), unified: bool) {
        let frame = self.pair_frames.pop().expect("a pair under way");
        debug_assert_eq!(frame.pair, pair, "pairs finish innermost first");
        self.pair_frame_index.remove(&pair);
        let here = self.pair_frames.len();
        if !unified {
            // Not unified: a caller that recovers may meet it again. What
            // assumed it equal isn't exact.
            self.unify_bound_pairs.remove(&pair);
            self.pair_status.remove(&pair);
            for p in frame.deferred {
                self.pair_status.insert(p, PairStatus::Inexact);
            }
            return;
        }
        let mut pairs = frame.deferred;
        pairs.push(pair);
        if self.inexact_events != frame.mark {
            for p in pairs {
                self.pair_status.insert(p, PairStatus::Inexact);
            }
            return;
        }
        // What it assumed, its encloser assumes too (its comparison
        // includes this one's), unless it was the encloser itself.
        let enclosing_waits = match frame.waits {
            PairWait::Frame(at) if at + 1 == here => PairWait::Nothing,
            wait => wait,
        };
        if let Some(encloser) = self.pair_frames.last_mut() {
            encloser.waits = encloser.waits.and(enclosing_waits);
        }
        match frame.waits {
            PairWait::Nothing => {
                for p in pairs {
                    self.pair_status.insert(p, PairStatus::Exact);
                    self.unified_bound_pairs.push(p);
                }
            }
            PairWait::Everything => {
                for p in pairs {
                    self.pair_status.insert(p, PairStatus::IfAllExact);
                    self.links_if_all_exact.push(p);
                }
            }
            PairWait::Frame(at) => {
                for p in &pairs {
                    self.pair_status.insert(*p, PairStatus::Waiting(at));
                }
                self.pair_frames[at].deferred.extend(pairs);
            }
        }
    }

    /// Make two variables bound to types the unification has just shown
    /// equal one variable: `a` becomes a link to `b`, its own (equal)
    /// type dropped. Union-find unification links what it unifies;
    /// left apart, the two types are compared again, field by field,
    /// at every later meeting, and a type that mentions them in many
    /// places (an element's row, each of whose handlers' events
    /// mentions the element, chained through `appendChild`) is compared
    /// exponentially often.
    fn link_bound(&mut self, a: TVarId, b: TVarId) {
        let (Some(ra), Some(rb)) = (
            self.var_table.find_if_present(a),
            self.var_table.find_if_present(b),
        ) else {
            return;
        };
        if ra == rb || self.var_table.bound(ra).is_none() || self.var_table.bound(rb).is_none() {
            return;
        }
        #[cfg(debug_assertions)]
        {
            let mut check = EqualCheck::default();
            let (ta, tb) = (Type::Var(TVarName::Flex(ra)), Type::Var(TVarName::Flex(rb)));
            if check.equal(self, &ta, &tb) == Some(false) {
                panic!(
                    "linking two types that aren't equal: {:?} and {:?}",
                    self.main_subst.flatten(&ta),
                    self.main_subst.flatten(&tb)
                );
            }
        }
        // A link closing a cycle the types don't already go through
        // a recursive type for would make `b`'s type mention itself
        // directly: those stay apart.
        if self.reaches_var(rb, ra) {
            return;
        }
        let lowered = self.var_table.link_to_root(ra, rb);
        self.main_subst
            .link_equal(TVarName::Flex(ra), Type::Var(TVarName::Flex(rb)));
        if let Some((ty, level)) = lowered {
            self.lower_levels(&ty, level);
        }
    }

    /// Whether the type `from` is bound to mentions the variable `to`,
    /// through the substitution (each bound variable's type walked once).
    /// A walk too long to finish answers yes, which keeps the two apart.
    fn reaches_var(&mut self, from: TVarId, to: TVarId) -> bool {
        const BUDGET: usize = 200_000;
        let mut seen: crate::fxhash::HashSet<TVarId> = crate::fxhash::HashSet::default();
        let mut stack: Vec<std::sync::Arc<Type>> = Vec::new();
        let mut steps = 0usize;
        let push_var = |state: &mut Self,
                        id: TVarId,
                        stack: &mut Vec<std::sync::Arc<Type>>,
                        seen: &mut crate::fxhash::HashSet<TVarId>|
         -> bool {
            let Some(root) = state.var_table.find_if_present(id) else {
                return false;
            };
            if root == to {
                return true;
            }
            if seen.insert(root) {
                if let Some(bound) = state.main_subst.get_shared(&TVarName::Flex(root)) {
                    stack.push(bound);
                }
            }
            false
        };
        if push_var(self, from, &mut stack, &mut seen) {
            return true;
        }
        while let Some(ty) = stack.pop() {
            let mut vars = Vec::new();
            ty.for_each_var(&mut |v| vars.push(v));
            for id in vars {
                steps += 1;
                if steps > BUDGET || push_var(self, id, &mut stack, &mut seen) {
                    return true;
                }
            }
        }
        false
    }

    /// The roots of `t1` and `t2`, ordered, when both are variables bound
    /// to types (and distinct).
    fn bound_pair(&mut self, t1: &Type, t2: &Type) -> Option<(TVarId, TVarId)> {
        let (Type::Var(TVarName::Flex(a)), Type::Var(TVarName::Flex(b))) = (t1, t2) else {
            return None;
        };
        let a = self.var_table.find_if_present(*a)?;
        let b = self.var_table.find_if_present(*b)?;
        if a == b || self.var_table.bound(a).is_none() || self.var_table.bound(b).is_none() {
            return None;
        }
        Some((a.min(b), a.max(b)))
    }

    fn unify_impl(&mut self, span: Span, t1: &Type, t2: &Type) -> UnifyResult<()> {
        // A function's parameters and result, an array's elements, a
        // type's arguments: no longer a property path (`unify_path`). A
        // mismatch in them is the enclosing member's (see `at_member`).
        let opaque = matches!(
            (t1, t2),
            (Type::Func { .. }, Type::Func { .. })
                | (Type::Array(_), Type::Array(_) | Type::Row(_))
                | (Type::Row(_), Type::Array(_))
                | (Type::Promise(_), Type::Promise(_))
                | (Type::Map(_), Type::Map(_))
                | (Type::Tuple(_), Type::Tuple(_))
        ) || matches!((t1, t2), (Type::Named(a, _), Type::Named(b, _)) if a == b);
        if opaque && self.unify_path.last().is_some_and(|p| p != PATH_STOP) {
            self.unify_path.push(PATH_STOP.to_string());
            let result = self.unify_shapes(span, t1, t2);
            self.unify_path.pop();
            return result;
        }
        self.unify_shapes(span, t1, t2)
    }

    /// A sum of a sum, written as `Type::union` writes it: each nothing
    /// once, `Null` outside (`Undefined | (Null | T)` is `Null | (Undefined |
    /// T)`, and `Undefined | (Undefined | T)` is `Undefined | T`). `None`
    /// for a type written so already, or any other.
    pub(super) fn canonical_sum(&mut self, t: &Type) -> Option<Type> {
        use crate::types::Nothing;
        let Type::Maybe(outer, inner) = t else {
            return None;
        };
        let (mut null, mut undefined) = (*outer == Nothing::Null, *outer == Nothing::Undefined);
        let mut written = true;
        let mut last = *outer;
        let mut value = self.zonk_head(inner);
        while let Type::Maybe(z, inner) = &value {
            written &= (last, *z) == (Nothing::Null, Nothing::Undefined);
            null |= *z == Nothing::Null;
            undefined |= *z == Nothing::Undefined;
            last = *z;
            value = self.zonk_head(inner);
        }
        if written {
            return None;
        }
        if undefined {
            value = Type::maybe(Nothing::Undefined, value);
        }
        Some(if null {
            Type::maybe(Nothing::Null, value)
        } else {
            value
        })
    }

    fn unify_shapes(&mut self, span: Span, t1: &Type, t2: &Type) -> UnifyResult<()> {
        match (t1, t2) {
            // Error sentinel absorbs anything. A binding whose
            // inference failed gets `Type::Error`; we don't want
            // *every* downstream use site to also fail. Unifying
            // `Error` with anything succeeds silently — no
            // substitution emitted, no constraint added.
            // The original error has already been reported by the
            // recovery point; cascading is the noise we're avoiding.
            // A type variable met by `Error` becomes `Error` too: left
            // free, the first later use would pin it, and every use
            // after that would be checked against a type nobody wrote
            // (`c ? errorValue : undefined` is `Undefined | α`, then
            // `x && x.f === 1` made `α` a `Boolean`).
            (Type::Error, t) | (t, Type::Error) => {
                self.note_inexact();
                self.absorb_error(span, t);
                Ok(())
            }

            // Same variable
            (Type::Var(v1), Type::Var(v2)) if v1 == v2 => Ok(()),

            // Flex variable binds to anything
            (Type::Var(TVarName::Flex(n)), t) | (t, Type::Var(TVarName::Flex(n))) => {
                self.var_bind(span, *n, t)
            }

            // Literal types unify with themselves only. The directed
            // `Lit ≤ Base` rule lives in `subsume` (S-LitBase) — see
            // `state.rs`. Putting it here would make `unify`
            // accept the unsound reverse direction `Base ≤ Lit`,
            // which lets `String` flow into a position expecting a
            // singleton like `"circle"` and breaks discriminated-
            // union narrowing.
            (Type::Literal(l1), Type::Literal(l2)) => {
                if l1 == l2 {
                    Ok(())
                } else {
                    Err(self.unification_error(span, t1, t2))
                }
            }

            // A sum of a sum is one type however it is written (`Undefined`
            // added to a type found later to be `T | Null`, or to have it).
            (Type::Maybe(..), _) | (_, Type::Maybe(..))
                if self.canonical_sum(t1).is_some() || self.canonical_sum(t2).is_some() =>
            {
                let a = self.canonical_sum(t1).unwrap_or_else(|| t1.clone());
                let b = self.canonical_sum(t2).unwrap_or_else(|| t2.clone());
                self.unify(span, &a, &b)
            }

            // A sum is tagged: it is a sum of the same nothing, value with
            // value. A `T` or a `null` is one only where it is checked
            // against one (`subsume`, the Lean model's `Inject`). A
            // recursive alias is unrolled below.
            (Type::Maybe(z1, a), Type::Maybe(z2, b)) if z1 == z2 => self.unify(span, a, b),
            // A sum met by its own nothing, where its value is still
            // unknown (`c ? a : null`, with `a` not yet known, is `Null | b`,
            // then checked against `Null`) or is that nothing already (a
            // generator's `value: T | Undefined` with `T` `Undefined`): the
            // value is the nothing, and the sum is it (`Type::maybe`).
            (Type::Maybe(z, inner), t) | (t, Type::Maybe(z, inner))
                if *t == z.ty() && {
                    let inner = self.zonk_head(inner);
                    inner == z.ty() || matches!(inner, Type::Var(TVarName::Flex(_)))
                } =>
            {
                let inner = self.zonk_head(inner);
                self.unify(span, &inner, &z.ty())
            }
            (Type::Maybe(..), t) | (t, Type::Maybe(..)) if !matches!(t, Type::Named(..)) => {
                Err(self.unification_error(span, t1, t2))
            }

            // Union ~ Union: if both sides are equal as sets (we already
            // normalise), accept. Otherwise reject — the calling site
            // should use join() if it wants subsumption-style behaviour.
            (Type::Union(m1), Type::Union(m2)) => {
                if m1.len() == m2.len() && m1.iter().all(|t| m2.contains(t)) {
                    return Ok(());
                }
                // Two unions of the same shape (each member's kind, a
                // record's field names, … matching one to one, as two
                // instances of one declared union do) are equal when their
                // members are: unify them member by member. Members that
                // could match more than one way (a variable, two of one
                // kind) leave it to set equality above.
                // A record's key includes its discriminants (fields of a
                // literal type), so `{t: "b"}` and `{t: "c"}` are told apart.
                let key = |t: &Type| {
                    let discriminants: Vec<(String, String)> = match t {
                        Type::Row(row) => row
                            .props
                            .iter()
                            .filter_map(|(k, e)| match &e.ty {
                                Type::Literal(lit) => Some((k.0.clone(), format!("{lit:?}"))),
                                _ => None,
                            })
                            .collect(),
                        _ => Vec::new(),
                    };
                    (Type::union_member_key(t), discriminants)
                };
                let unique = |m: &[Type]| {
                    let keys: std::collections::BTreeSet<_> = m.iter().map(key).collect();
                    keys.len() == m.len() && !m.iter().any(|t| matches!(t, Type::Var(_)))
                };
                if m1.len() == m2.len()
                    && unique(m1)
                    && unique(m2)
                    && m1.iter().map(key).eq(m2.iter().map(key))
                {
                    for (a, b) in m1.iter().zip(m2.iter()) {
                        self.unify(span, a, b)?;
                    }
                    return Ok(());
                }
                Err(self.unification_error(span, t1, t2))
            }

            // Union ~ T (T not a union) doesn't unify: unification is
            // equality, and a union is not any one of its arms. Putting a
            // value of an arm where the union is expected is subsumption
            // (`subsume`'s S-UnionR); accepting it here also accepted the
            // reverse — a `String | Number` where a `String` is needed.
            (Type::Union(_), _) | (_, Type::Union(_)) => Err(self.unification_error(span, t1, t2)),

            // Skolems must match exactly
            (Type::Var(TVarName::Skolem(n1)), Type::Var(TVarName::Skolem(n2))) if n1 == n2 => {
                Ok(())
            }

            // Primitives
            (Type::Number, Type::Number) => Ok(()),
            (Type::String, Type::String) => Ok(()),
            (Type::Boolean, Type::Boolean) => Ok(()),
            (Type::Undefined, Type::Undefined) => Ok(()),
            (Type::Null, Type::Null) => Ok(()),
            (Type::Regex, Type::Regex) => Ok(()),
            (Type::NewTarget, Type::NewTarget) => Ok(()),
            (Type::ArrowThis, Type::ArrowThis) => Ok(()),
            (Type::TypedArray(a), Type::TypedArray(b)) if a == b => Ok(()),

            // Functions
            (
                Type::Func {
                    this_type: this1,
                    params: params1,
                    ret: ret1,
                },
                Type::Func {
                    this_type: this2,
                    params: params2,
                    ret: ret2,
                },
            ) => {
                // Unify this types:
                // - None means "static function, doesn't use this"
                // - Static functions are compatible with any this type
                match (this1, this2) {
                    (None, None) => {} // Both static, nothing to unify
                    (None, Some(_)) | (Some(_), None) => {
                        self.note_inexact();
                        // One is static - compatible with any this
                    }
                    (Some(this_a), Some(this_b)) => {
                        if let Err(e) = self.unify_fn_this(span, this_a, this_b) {
                            return Err(self.fn_this_error(span, e, t1, t2));
                        }
                    }
                }

                // Unify parameters position-wise. Per-param presence
                // (Shape B per the destructive-unification follow-up:
                // see Garrigue 1994 "Labeled and optional arguments
                // for OCaml") lets two functions with different
                // arities unify when the surplus positions are
                // marked Abs / presence-polymorphic. Walk both lists
                // up to the longer length; positions present on only
                // one side require that side's presence to unify
                // with Abs.
                let n = params1.len().max(params2.len());
                // A parameter one side requires and the other lacks is a
                // wrong number of arguments.
                let arity = |_| -> IntyError {
                    TypeError::ArityMismatch {
                        expected: params1.len(),
                        found: params2.len(),
                        rest: None,
                        span,
                    }
                    .into()
                };
                for i in 0..n {
                    match (params1.get(i), params2.get(i)) {
                        (Some(p1), Some(p2)) => {
                            // Parameters named differently are compatible
                            // (a name is call-resolution metadata, not
                            // part of the type), but not the same: a
                            // binding linked to the other would lose the
                            // names a keyword argument is looked up by.
                            if p1.name != p2.name {
                                self.note_inexact();
                            }
                            self.unify_presence(span, &p1.presence, &p2.presence)
                                .map_err(arity)?;
                            self.unify(span, &p1.ty, &p2.ty)?;
                        }
                        (Some(p1), None) => {
                            // Surplus formal on the left side: its
                            // presence must reduce to Abs for the
                            // shorter side to be callable here.
                            self.unify_presence(span, &p1.presence, &crate::types::Presence::Abs)
                                .map_err(arity)?;
                        }
                        (None, Some(p2)) => {
                            self.unify_presence(span, &p2.presence, &crate::types::Presence::Abs)
                                .map_err(arity)?;
                        }
                        (None, None) => unreachable!(),
                    }
                }

                // Unify return types
                self.unify(span, ret1, ret2)
            }

            // Row types
            (Type::Row(r1), Type::Row(r2)) => self.unify_rows(span, r1, r2),

            // Arrays
            (Type::Array(e1), Type::Array(e2)) => self.unify(span, e1, e2),

            // Array with row type - arrays have structural properties like `length`
            (Type::Array(elem), Type::Row(row)) | (Type::Row(row), Type::Array(elem)) => {
                self.note_inexact();
                self.unify_array_with_row(span, elem, row)
            }

            // Promises
            (Type::Promise(i1), Type::Promise(i2)) => self.unify(span, i1, i2),

            // Maps
            (Type::Map(v1), Type::Map(v2)) => self.unify(span, v1, v2),

            // Tuples — structural congruence: same arity, components
            // unified pairwise. A different arity is a distinct type and
            // falls through to the mismatch error below (no width
            // subtyping).
            (Type::Tuple(a), Type::Tuple(b)) if a.len() == b.len() => {
                for (x, y) in a.iter().zip(b.iter()) {
                    self.unify(span, x, y)?;
                }
                Ok(())
            }

            // Same named type (recursive or nominal): unify arguments
            // invariantly. For nominal types this is the *only* way they
            // unify — identical brand id, matching args.
            (Type::Named(id1, args1), Type::Named(id2, args2)) if id1 == id2 => {
                // A generic class its group made, written without
                // arguments, is at its parameters (`complete_class_args`).
                let args1 = self.class_args(*id1, args1.clone());
                let args2 = self.class_args(*id2, args2.clone());
                if args1.len() != args2.len() {
                    return Err(self.unification_error(span, t1, t2));
                }
                for (a1, a2) in args1.iter().zip(args2.iter()) {
                    self.unify(span, a1, a2)?;
                }
                Ok(())
            }

            // Two named types with *different* ids. The two-Nominal case
            // is rejected up front (different brand identities never
            // interchange). For any case that involves an equirecursive
            // type — including (Nominal, Equirec), (Equirec, Nominal),
            // (Equirec, Equirec) — unrolling the equirecursive side and
            // recursing is sound. The coinductive assumption guards the
            // (Equirec, Equirec) sub-case against the alternating-unroll
            // infinite loop: two distinct recursive types of the same
            // shape would otherwise unroll forever (Brandt-Henglein
            // 1998; Pierce TAPL ch. 21).
            (Type::Named(id1, args1), Type::Named(id2, args2)) => {
                let n1 = self.is_nominal_type(*id1);
                let n2 = self.is_nominal_type(*id2);
                if n1 && n2 {
                    return Err(self.unification_error(span, t1, t2));
                }
                // The two instances, arguments included: `P<Number>` and
                // `Q<Number>` agreeing says nothing of `P<String>` and
                // `Q<Number>` (their unrollings' `next`). Finitely many
                // pairs: recursive aliases are non-expansive.
                let (a1, a2) = (args1.clone(), args2.clone());
                let assumption = if id1 < id2 {
                    UnfoldAssumption::NamedPair(*id1, a1, *id2, a2)
                } else {
                    UnfoldAssumption::NamedPair(*id2, a2, *id1, a1)
                };
                if self.unfold_assumptions.contains(&assumption) || self.unfolded(&assumption) {
                    self.assume(PairWait::Everything);
                    return Ok(());
                }
                self.unfold_assumptions.push(assumption);
                // Prefer unrolling the equirecursive side (definitionally
                // transparent); if both are equirecursive either works.
                let result = if !n1 {
                    match self.unroll_named(*id1, args1) {
                        Some(u) => self.unify(span, &u, t2),
                        None => Err(self.unification_error(span, t1, t2)),
                    }
                } else {
                    match self.unroll_named(*id2, args2) {
                        Some(u) => self.unify(span, t1, &u),
                        None => Err(self.unification_error(span, t1, t2)),
                    }
                };
                self.finish_unfold(&result);
                result
            }

            // Named vs anything else (a non-Named structural shape).
            (Type::Named(id, args), other) | (other, Type::Named(id, args)) => {
                if self.is_nominal_type(*id) {
                    // Nominal types have brand identity: they unify only
                    // with the same id (handled above), never by
                    // collapsing into a structurally-equivalent value
                    // — so `UserId` ≠ `Number`, and two distinct brands
                    // with identical shape stay distinct.
                    //
                    // One *bounded* exception: an **open-tailed row**
                    // constraint. Open rows with a flex tail are
                    // synthesized by inference (member-access
                    // fall-through in `rows.rs` posts
                    // `{prop: T | tail}` to demand a field on an
                    // un-resolved object), never authored by the user.
                    // When such a constraint flows back into a
                    // nominal-typed binding (the canonical case is a
                    // module-level `ROOT = Path(...)` whose use sites
                    // accumulated row constraints against the hoisted
                    // placeholder before the actual nominal type was
                    // bound; see `infer_stmt_list`'s hoisted-unify),
                    // unrolling and unifying lets the constraint resolve
                    // structurally against the instance row — exactly
                    // the transparency `infer_member_on_type` already
                    // gives at an immediate access site.
                    //
                    // A *closed* row is a concrete user-introduced value
                    // (object literal, fully-specified annotation), so
                    // it still fails — preserving nominal safety against
                    // structural duck-typing.
                    // A class not branded yet, its type the instance being
                    // inferred (`infer_object_members`), is that instance:
                    // any row meets it through it (the class's factory
                    // gives its instance's row until it is branded).
                    let provisional = self.provisional_classes.contains(id);
                    if let Type::Row(row) = other {
                        if provisional || matches!(row.tail, RowTail::Open(_)) {
                            self.note_inexact();
                            let assumption =
                                UnfoldAssumption::NamedRow(*id, args.clone(), other.clone());
                            if self.unfold_assumptions.contains(&assumption)
                                || self.unfolded(&assumption)
                            {
                                self.assume(PairWait::Everything);
                                return Ok(());
                            }
                            if let Some(unrolled) = self.unroll_named(*id, args) {
                                self.unfold_assumptions.push(assumption);
                                let r = self.unify_in_order(span, t1, &unrolled, other);
                                self.finish_unfold(&r);
                                return r;
                            }
                        }
                    }
                    Err(self.unification_error(span, t1, t2))
                } else if let Some(unrolled) = self.unroll_named(*id, args) {
                    // Equi-recursive type: unroll and unify structurally.
                    // Cycle-guarded so a recursive equi-type doesn't
                    // unroll forever against a row that mentions it.
                    let assumption = UnfoldAssumption::NamedRow(*id, args.clone(), other.clone());
                    if self.unfold_assumptions.contains(&assumption) || self.unfolded(&assumption) {
                        self.assume(PairWait::Everything);
                        return Ok(());
                    }
                    self.unfold_assumptions.push(assumption);
                    let r = self.unify_in_order(span, t1, &unrolled, other);
                    self.finish_unfold(&r);
                    r
                } else {
                    Err(self.unification_error(span, t1, t2))
                }
            }

            // Modules are nominally identified by source path. Two
            // namespace-import bindings of the same file unify; two
            // bindings of different files don't, even if their export
            // shapes happen to coincide. This matches ES module identity:
            // each file is its own module.
            (Type::Module(m1), Type::Module(m2)) => {
                if m1.source == m2.source {
                    Ok(())
                } else {
                    Err(self.unification_error(span, t1, t2))
                }
            }

            // Mismatch
            _ => Err(self.unification_error(span, t1, t2)),
        }
    }

    /// Bind a type variable to a type (with occurs check).
    fn var_bind(&mut self, span: Span, var: TVarId, ty: &Type) -> UnifyResult<()> {
        // Don't bind to itself
        if let Type::Var(TVarName::Flex(id)) = ty {
            if *id == var {
                return Ok(());
            }
        }

        // A row ending in `var` itself (`ρ = {F | ρ}`): `ρ` has the fields
        // `F`, and the rest is a new tail.
        if let Some(fields) = self.row_ends_in(var, ty) {
            if fields.is_empty() {
                return Ok(());
            }
            let rest = self.fresh_flex();
            let row = Type::Row(RowType::open_entries(fields, rest));
            return self.var_bind(span, var, &row);
        }

        // A type that can't reach `var` through the substitution (the
        // usual case) needs neither check below: each walks all the type
        // reaches (as `row_ends_in` doesn't), and neither looks inside a
        // recursive type's body.
        if !self.main_subst.may_reach(&TVarName::Flex(var), ty) {
            return self.extend_subst(span, TVarName::Flex(var), ty.clone());
        }

        // Check if this would create a recursive type inside a row
        if self.is_inside_row_type(var, ty) {
            // Create a recursive type
            return self.create_recursive_type(span, var, ty);
        }

        // Standard occurs check
        if self.occurs_in(var, ty) {
            return Err(TypeError::OccursCheck {
                var: format!("t{}", var),
                ty: ty.to_string(),
                span,
            }
            .into());
        }

        // Bind the variable
        self.extend_subst(span, TVarName::Flex(var), ty.clone())
    }

    /// Bind each free type variable of `t` to `Error` (see the `Error`
    /// arm of `unify_impl`). A row's tail stays as it is: it stands for
    /// fields, not for a type.
    pub(crate) fn absorb_error(&mut self, span: Span, t: &Type) {
        let t = self.zonk(t);
        self.absorb_error_in(span, &t);
    }

    fn absorb_error_in(&mut self, span: Span, t: &Type) {
        match t {
            Type::Var(TVarName::Flex(n)) => {
                let _ = self.extend_subst(span, TVarName::Flex(*n), Type::Error);
            }
            Type::Func {
                this_type,
                params,
                ret,
            } => {
                if let Some(this) = this_type {
                    self.absorb_error_in(span, this);
                }
                for p in params {
                    self.absorb_error_in(span, &p.ty);
                }
                self.absorb_error_in(span, ret);
            }
            Type::Row(row) => {
                for entry in row.props.values() {
                    self.absorb_error_in(span, &entry.ty);
                }
            }
            Type::Array(inner)
            | Type::Maybe(_, inner)
            | Type::Promise(inner)
            | Type::Map(inner) => self.absorb_error_in(span, inner),
            Type::Tuple(ts) | Type::Union(ts) | Type::Named(_, ts) => {
                for t in ts {
                    self.absorb_error_in(span, t);
                }
            }
            _ => {}
        }
    }

    /// Unify an array type with a row type.
    /// Arrays have structural properties like `length: Number`.
    fn unify_array_with_row(&mut self, span: Span, elem: &Type, row: &RowType) -> UnifyResult<()> {
        // A closed row is a record: a value with just these fields (an
        // object literal's, an annotation's), never an array, whatever its
        // fields are (`{}`, `{length: 3}`, `{verbose?: Boolean}` would
        // otherwise pass where an array is expected, and the other way).
        // Only an open row, the fields a value's uses need, may be one.
        if !matches!(row.tail, RowTail::Open(_)) {
            return Err(self.unification_error(
                span,
                &Type::Array(Box::new(elem.clone())),
                &Type::Row(row.clone()),
            ));
        }
        // Each property the row has is the array's, of the type a read of
        // it has (`length`, or a method: a row made of reads, `xs.map(f)`
        // on a value not known to be an array then, is one). A property
        // the row may lack needn't be there; one arrays don't have, the
        // row can't have.
        for (prop_name, entry) in &row.props {
            match self.array_member_type(elem, &prop_name.0) {
                Some(ty) => {
                    // `join` and `toString` convert each element (see
                    // `infer_member_on_type`).
                    if self.language == crate::ast::SourceLanguage::JavaScript
                        && matches!(prop_name.0.as_str(), "join" | "toString")
                    {
                        self.add_constraint(crate::types::TypePred::stringable(elem.clone()), span);
                    }
                    if self
                        .unify_presence(span, &entry.presence, &crate::types::Presence::Pre)
                        .is_err()
                    {
                        // Absent from the row: an array has it, though.
                        return Err(TypeError::FieldPresenceMismatch {
                            field: prop_name.0.clone(),
                            with: ShownType::ty(&Type::Array(Box::new(elem.clone()))),
                            without: ShownType::ty(&Type::Row(row.clone())),
                            member: None,
                            span,
                        }
                        .into());
                    }
                    self.unify_path.push(prop_name.0.clone());
                    let unified = self.unify(span, &entry.ty, &ty);
                    self.unify_path.pop();
                    unified?;
                }
                None if !matches!(
                    self.main_subst.resolve_presence(&entry.presence),
                    crate::types::Presence::Pre
                ) =>
                {
                    // A property the row may lack: the array lacks it.
                    self.unify_presence(span, &entry.presence, &crate::types::Presence::Abs)?;
                }
                None => {
                    return Err(TypeError::PropertyNotFound {
                        prop: prop_name.0.clone(),
                        obj_type: format!("{}[]", elem),
                        span,
                    }
                    .into());
                }
            }
        }

        // Handle the row tail
        match &row.tail {
            RowTail::Closed => {
                // Closed row with only known array properties - OK
                Ok(())
            }
            RowTail::Open(TVarName::Flex(id)) => {
                // Open row - bind the tail to a closed empty row
                // (arrays don't have additional arbitrary properties)
                self.extend_subst(
                    span,
                    TVarName::Flex(*id),
                    Type::Row(RowType::empty_closed()),
                )
            }
            RowTail::Open(TVarName::Skolem(_)) => {
                // Skolem tail can't be bound
                Err(self.unification_error(
                    span,
                    &Type::Array(Box::new(elem.clone())),
                    &Type::Row(row.clone()),
                ))
            }
            RowTail::Recursive(_, _) => {
                // Recursive tail doesn't make sense for arrays
                Err(self.unification_error(
                    span,
                    &Type::Array(Box::new(elem.clone())),
                    &Type::Row(row.clone()),
                ))
            }
        }
    }

    /// Unify how two rows hold the property `prop`: whether a store to it
    /// is allowed, and whether it is an own property (which a spread
    /// copies) rather than a member of a class's prototype.
    fn unify_field_flags(
        &mut self,
        span: Span,
        prop: &PropName,
        e1: &crate::types::FieldEntry,
        e2: &crate::types::FieldEntry,
    ) -> UnifyResult<()> {
        if self
            .unify_presence(span, &e1.writable, &e2.writable)
            .is_err()
        {
            return Err(TypeError::TypeMismatch {
                expected: format!("a property `{}` that can be assigned", prop.0),
                found: format!(
                    "a read-only property `{}` (a getter, or a class's method or getter)",
                    prop.0
                ),
                span,
            }
            .into());
        }
        if self.unify_presence(span, &e1.own, &e2.own).is_err() {
            return Err(TypeError::TypeMismatch {
                expected: format!("an own property `{}`", prop.0),
                found: format!(
                    "`{}` on a class's prototype (a method or getter, which a spread doesn't copy)",
                    prop.0
                ),
                span,
            }
            .into());
        }
        Ok(())
    }

    /// Unify two row types.
    fn unify_rows(&mut self, span: Span, r1: &RowType, r2: &RowType) -> UnifyResult<()> {
        // Two rows that end in the same tail, through the rows their tails
        // are bound to, differ only in the fields they list on the way:
        // compared as the one row each is (`flat_row`), so the shared tail
        // takes the fields only one lists. Taken a row at a time, each
        // extended the other's bound tail with a fresh one, without end.
        // So is a pair met deep in a unification: a row chain (a large
        // object's fields, added one at a time) taken a row at a time
        // binds a tail already bound at each step, unifying the rest of
        // the chain with the other row extended by a fresh tail, a level
        // deeper each time; where the chain ends in a recursive type, the
        // unrolling meets a new row each time and the walk didn't end
        // (Fresh's `App`: memory exhausted). Written as one row, the
        // fields only one side lists go to the other's tail once. (Not
        // always: written out, a large row costs a copy that linking two
        // tails doesn't.)
        // (Both maps sorted: the same names exactly when, as many, they
        // are the same in order.)
        let same_fields = r1.props.len() == r2.props.len() && r1.props.keys().eq(r2.props.keys());
        if !same_fields
            && (self.tail_is_bound(r1) || self.tail_is_bound(r2))
            && !self.same_tail(r1, r2)
            && (self.unify_depth > FLATTEN_DEPTH || {
                let end = self.row_end_root(r1);
                end.is_some() && end == self.row_end_root(r2)
            })
        {
            let flat1 = self.flat_row(r1.clone());
            let flat2 = self.flat_row(r2.clone());
            return self.unify_flat_rows(span, &flat1, &flat2);
        }
        self.unify_flat_rows(span, r1, r2)
    }

    /// The root of the tail `row` ends in, through the rows its tail is
    /// bound to; `None` for a closed row. (No copy of the rows: a row
    /// can't end in itself, `var_bind`, so the walk ends.)
    fn row_end_root(&mut self, row: &RowType) -> Option<TVarId> {
        let RowTail::Open(TVarName::Flex(mut v)) = row.tail.clone() else {
            return None;
        };
        loop {
            let root = self.var_table.find_if_present(v).unwrap_or(v);
            match self.var_table.bound(root) {
                Some(Type::Row(next)) => match &next.tail {
                    RowTail::Open(TVarName::Flex(w)) => v = *w,
                    _ => return None,
                },
                _ => return Some(root),
            }
        }
    }

    /// Whether the tail `v` is still free.
    fn is_free_tail(&mut self, v: TVarId) -> bool {
        let root = self.var_table.find_if_present(v).unwrap_or(v);
        self.var_table.bound(root).is_none()
    }

    /// Whether two rows have the same tail (the same variable's class).
    fn same_tail(&mut self, r1: &RowType, r2: &RowType) -> bool {
        match (&r1.tail, &r2.tail) {
            (RowTail::Open(TVarName::Flex(a)), RowTail::Open(TVarName::Flex(b))) => {
                a == b || self.var_table.find_if_present(*a) == self.var_table.find_if_present(*b)
            }
            _ => false,
        }
    }

    /// [`Self::unify_rows`] for rows whose tails are free, closed, bound to
    /// a type that isn't a row, or the same.
    fn unify_flat_rows(&mut self, span: Span, r1: &RowType, r2: &RowType) -> UnifyResult<()> {
        // The same fields (one shared map) and the same tail: the same
        // row, which unifies with itself binding nothing.
        if r1.props.identity() == r2.props.identity() && r1.tail == r2.tail {
            return Ok(());
        }
        // Both rows' fields, in name order: a merge of the two (sorted)
        // maps, which visits each name once, as a sorted list of both
        // rows' names did, without copying the names or looking each up.
        let mut fields1 = r1.props.iter().peekable();
        let mut fields2 = r2.props.iter().peekable();
        let mut next_field = || {
            let order = match (fields1.peek(), fields2.peek()) {
                (None, None) => return None,
                (Some(_), None) => std::cmp::Ordering::Less,
                (None, Some(_)) => std::cmp::Ordering::Greater,
                (Some((k1, _)), Some((k2, _))) => k1.cmp(k2),
            };
            Some(match order {
                std::cmp::Ordering::Less => {
                    let (prop, e1) = fields1.next().expect("peeked");
                    (prop, Some(e1), None)
                }
                std::cmp::Ordering::Greater => {
                    let (prop, e2) = fields2.next().expect("peeked");
                    (prop, None, Some(e2))
                }
                std::cmp::Ordering::Equal => {
                    let (prop, e1) = fields1.next().expect("peeked");
                    let (_, e2) = fields2.next().expect("peeked");
                    (prop, Some(e1), Some(e2))
                }
            })
        };

        // Walk every prop that appears on either side. The Remy '94
        // judgment unifies fields pointwise on both presence and type:
        //
        //   present on both:  unify presences, unify types
        //   only on r1:       if r2 is closed -> r1's presence must be Abs
        //                     (so omitting it from a closed row is OK only
        //                     when r1 also says it's absent / pres-poly);
        //                     if r2 is open  -> the field flows into r2's
        //                     tail with its current presence.
        //   only on r2:       symmetric.
        // A field only one row lists needs work here only when the other
        // row is closed (else that row's tail takes it, below). So when a
        // row is open, the fields only the other lists need none: only
        // the open row's own fields are visited, each looked up in the
        // other, when they are far fewer (`{m: t | ρ}` against a class's
        // instance, at each `x.m()`). The same fields, in the same order,
        // as the merge of both.
        let open1 = !matches!(r1.tail, RowTail::Closed);
        let open2 = !matches!(r2.tail, RowTail::Closed);
        let few = |a: &RowType, b: &RowType| a.props.len() * 4 < b.props.len();
        let visit_r1 = open1 && few(r1, r2);
        let visit_r2 = !visit_r1 && open2 && few(r2, r1);
        if visit_r1 {
            for (prop, e1) in r1.props.iter() {
                self.unify_field_pair(span, r1, r2, prop, Some(e1), r2.props.get(prop))?;
            }
        } else if visit_r2 {
            for (prop, e2) in r2.props.iter() {
                self.unify_field_pair(span, r1, r2, prop, r1.props.get(prop), Some(e2))?;
            }
        } else {
            while let Some((prop, e1, e2)) = next_field() {
                self.unify_field_pair(span, r1, r2, prop, e1, e2)?;
            }
        }

        // Unify tails
        match (&r1.tail, &r2.tail) {
            (RowTail::Closed, RowTail::Closed) => {
                // Under presence polymorphism the per-field pass above
                // is sufficient: any field present on one side and not
                // the other has already been unified against `Abs` (or
                // errored). A raw length comparison would reject pairs
                // that the field-by-field unification accepts (e.g.,
                // `{a}` against `{a, b?}` where `b`'s presence binds
                // to `Abs`).
                Ok(())
            }

            // One tail for both. The fields only one side lists, if any, are
            // the tail's (below, for one that is free).
            (RowTail::Open(v1), RowTail::Open(v2))
                if v1 == v2
                    && !(matches!(v1, TVarName::Flex(id) if self.is_free_tail(*id))
                        && !r1.props.keys().eq(r2.props.keys())) =>
            {
                Ok(())
            }

            (RowTail::Open(TVarName::Flex(id)), RowTail::Closed) => {
                // Bind the row variable to an empty row
                let extra_props = self.row_remainder(r2, r1);

                if extra_props.is_empty() {
                    self.extend_subst(
                        span,
                        TVarName::Flex(*id),
                        Type::Row(RowType::empty_closed()),
                    )
                } else {
                    self.extend_subst(
                        span,
                        TVarName::Flex(*id),
                        Type::Row(RowType::closed_entries(extra_props)),
                    )
                }
            }

            (RowTail::Closed, RowTail::Open(TVarName::Flex(id))) => {
                // Symmetric case
                let extra_props = self.row_remainder(r1, r2);

                if extra_props.is_empty() {
                    self.extend_subst(
                        span,
                        TVarName::Flex(*id),
                        Type::Row(RowType::empty_closed()),
                    )
                } else {
                    self.extend_subst(
                        span,
                        TVarName::Flex(*id),
                        Type::Row(RowType::closed_entries(extra_props)),
                    )
                }
            }

            (RowTail::Open(TVarName::Flex(id1)), RowTail::Open(TVarName::Flex(id2))) => {
                // The tails' roots (a variable the table doesn't hold, made
                // without it as tests do, is its own, and free).
                let root1 = self.var_table.find_if_present(*id1).unwrap_or(*id1);
                let root2 = self.var_table.find_if_present(*id2).unwrap_or(*id2);
                // A tail still bound is bound to a type that isn't a row
                // (a recursive type's): binding it unifies the two, which
                // unrolls the recursive type under its assumptions.
                let free = |s: &Self, r: TVarId| s.var_table.bound(r).is_none();
                if root1 == root2 && free(self, root1) {
                    // One tail for both: the fields only one side lists
                    // are the tail's (`ρ = {F | ρ}` says `ρ` has `F`).
                    let extra: BTreeMap<PropName, FieldEntry> = r1
                        .props
                        .iter()
                        .filter(|(k, _)| !r2.props.contains_key(*k))
                        .chain(r2.props.iter().filter(|(k, _)| !r1.props.contains_key(*k)))
                        .map(|(k, v)| (k.clone(), v.clone()))
                        .collect();
                    if extra.is_empty() {
                        return Ok(());
                    }
                    let rest = self.fresh_flex();
                    return self.extend_subst(
                        span,
                        TVarName::Flex(root1),
                        Type::Row(RowType::open_entries(extra, rest)),
                    );
                }
                // The fields, just unified, may have bound the tails so
                // that the two rows now end in the same one (each holds a
                // record both were spread from): one row each, as at
                // `unify_rows`. Extended by a fresh tail each, the shared
                // one would come to end in itself.
                if root1 != root2 {
                    let end = self.row_end_root(r1);
                    if end.is_some() && end == self.row_end_root(r2) {
                        let flat1 = self.flat_row(r1.clone());
                        let flat2 = self.flat_row(r2.clone());
                        return self.unify_flat_rows(span, &flat1, &flat2);
                    }
                }
                self.unify_open_tails(span, r1, r2, root1, root2)
            }

            (RowTail::Recursive(id1, args1), RowTail::Recursive(id2, args2)) if id1 == id2 => {
                // Same recursive type
                for (a1, a2) in args1.iter().zip(args2.iter()) {
                    self.unify(span, a1, a2)?;
                }
                Ok(())
            }

            _ => Err(self.unification_error(span, &Type::Row(r1.clone()), &Type::Row(r2.clone()))),
        }
    }

    /// One field of [`Self::unify_flat_rows`]: `prop` as `r1` (`e1`) and
    /// `r2` (`e2`) list it.
    fn unify_field_pair(
        &mut self,
        span: Span,
        r1: &RowType,
        r2: &RowType,
        prop: &PropName,
        e1: Option<&FieldEntry>,
        e2: Option<&FieldEntry>,
    ) -> UnifyResult<()> {
        match (e1, e2) {
            (Some(e1), Some(e2)) => {
                if self
                    .unify_presence(span, &e1.presence, &e2.presence)
                    .is_err()
                {
                    return Err(self.field_presence_error(span, prop, r1, r2));
                }
                self.unify_path.push(prop.0.clone());
                // (Whether it is assigned or read only is the member's.)
                let unified = self
                    .unify_field_flags(span, prop, e1, e2)
                    .and_then(|()| self.unify(span, &e1.ty, &e2.ty));
                let unified = unified.map_err(|e| self.at_member(e, &e1.ty, &e2.ty));
                self.unify_path.pop();
                unified?;
            }
            (Some(e1), None) => match &r2.tail {
                RowTail::Closed => {
                    // Field absent from r2 with no tail. To unify,
                    // r1's presence must commit to Abs.
                    if self
                        .unify_presence(span, &e1.presence, &crate::types::Presence::Abs)
                        .is_err()
                    {
                        return Err(TypeError::PropertyNotFound {
                            prop: prop.0.clone(),
                            obj_type: self.show(&Type::Row(r2.clone())),
                            span,
                        }
                        .into());
                    }
                }
                RowTail::Open(_) | RowTail::Recursive(_, _) => {
                    // Handled by the tail-extension below.
                }
            },
            (None, Some(e2)) => match &r1.tail {
                RowTail::Closed => {
                    if self
                        .unify_presence(span, &e2.presence, &crate::types::Presence::Abs)
                        .is_err()
                    {
                        return Err(TypeError::PropertyNotFound {
                            prop: prop.0.clone(),
                            obj_type: self.show(&Type::Row(r1.clone())),
                            span,
                        }
                        .into());
                    }
                }
                RowTail::Open(_) | RowTail::Recursive(_, _) => {}
            },
            (None, None) => unreachable!(),
        }
        Ok(())
    }

    /// `big`'s fields less those `small` lists too: what `small`'s open
    /// tail takes when the two meet. Shared, not copied: the whole map
    /// when they have no label in common, else the remainder kept for
    /// `big`'s map and those labels (`row_remainders`), as each `x.m()`
    /// of a class meets its instance with the same few labels. (A small
    /// `big` is copied, as cheap as the lookup.)
    fn row_remainder(&mut self, big: &RowType, small: &RowType) -> crate::types::Props {
        const SHARED_FROM: usize = 16;
        let labels: Vec<PropName> = small
            .props
            .keys()
            .filter(|k| big.props.contains_key(*k))
            .cloned()
            .collect();
        if labels.is_empty() {
            return big.props.clone();
        }
        let rest = || -> BTreeMap<PropName, FieldEntry> {
            big.props
                .iter()
                .filter(|(k, _)| !small.props.contains_key(*k))
                .map(|(k, v)| (k.clone(), v.clone()))
                .collect()
        };
        if big.props.len() < SHARED_FROM {
            return rest().into();
        }
        let key = (big.props.identity(), labels);
        if let Some((_, rest)) = self.row_remainders.get(&key) {
            return rest.clone();
        }
        // (Bounded: forgotten whole past a size, found again as needed.)
        if self.row_remainders.len() >= 16_384 {
            self.row_remainders.clear();
        }
        let made: crate::types::Props = rest().into();
        self.row_remainders
            .insert(key, (big.props.clone(), made.clone()));
        made
    }

    /// Whether `row`'s tail is a variable bound to a type (the row
    /// continues there).
    fn tail_is_bound(&mut self, row: &RowType) -> bool {
        match &row.tail {
            RowTail::Open(TVarName::Flex(v)) => self
                .var_table
                .find_if_present(*v)
                .is_some_and(|r| self.var_table.bound(r).is_some()),
            _ => false,
        }
    }

    /// `row` as one row: the fields of the rows its tail is bound to
    /// added, the first of each label kept, up to a tail that is free,
    /// closed, or bound to another type (a recursive type, left for
    /// `unify` to unroll under its assumptions). Ends: a row can't end in
    /// itself (`var_bind`).
    fn flat_row(&mut self, mut row: RowType) -> RowType {
        while let RowTail::Open(TVarName::Flex(v)) = row.tail.clone() {
            let rest = match self.zonk_head(&Type::Var(TVarName::Flex(v))) {
                Type::Row(rest) => rest,
                Type::Var(TVarName::Flex(w)) if w != v => {
                    row.tail = RowTail::Open(TVarName::Flex(w));
                    continue;
                }
                _ => break,
            };
            row.props.edit(|props| {
                for (k, e) in rest.props.iter() {
                    props.entry(k.clone()).or_insert_with(|| e.clone());
                }
            });
            row.tail = rest.tail;
        }
        row
    }

    /// The open-tail / open-tail case of [`Self::unify_rows`], once the
    /// tails' roots `root1` and `root2` are known to differ.
    fn unify_open_tails(
        &mut self,
        span: Span,
        r1: &RowType,
        r2: &RowType,
        root1: TVarId,
        root2: TVarId,
    ) -> UnifyResult<()> {
        // Calculate extra properties for each side
        let extra1 = self.row_remainder(r2, r1);
        let extra2 = self.row_remainder(r1, r2);

        // Fast path: when both rows have the same prop set
        // (extras both empty), the standard Rémy fresh-tail
        // dance reduces to bookkeeping — we'd allocate a
        // fresh `γ` and bind `root1 → Row{∅, γ}`,
        // `root2 → Row{∅, γ}` purely to record that root1
        // and root2 now share an unknown extension. Just
        // union them instead: `root1 → Var(root2)` makes
        // them members of the same equivalence class with
        // one fewer variable. This is the union-find merge
        // operation (Tarjan 1975) and converts the htmx
        // divergence cycle — which spent its time
        // re-allocating γ's for repeatedly-unified copies
        // of the same htmx row — into a constant-time
        // operation.
        if extra1.is_empty() && extra2.is_empty() {
            self.extend_subst(
                span,
                TVarName::Flex(root1),
                Type::Var(TVarName::Flex(root2)),
            )?;
            return Ok(());
        }

        // Both open with at least one side extending the
        // other: standard Rémy fresh-tail dance.
        let fresh = self.fresh_flex();

        // Bind both row variables. Use the path-compressed
        // roots rather than the original ids so the binding
        // lands on the canonical representative of each
        // equivalence class.
        self.extend_subst(
            span,
            TVarName::Flex(root1),
            Type::Row(RowType::open_entries(extra1, fresh.clone())),
        )?;
        self.extend_subst(
            span,
            TVarName::Flex(root2),
            Type::Row(RowType::open_entries(extra2, fresh)),
        )?;

        Ok(())
    }

    /// Create a recursive type when occurs check detects a row cycle.
    fn create_recursive_type(&mut self, span: Span, var: TVarId, ty: &Type) -> UnifyResult<()> {
        // Generate a new type ID
        let type_id = self.fresh_type_id();

        // Create the recursive type definition
        // The body is the type with the variable replaced by Named(type_id, [])
        let rec_ref = Type::Named(type_id, vec![]);

        // Create substitution to replace var with the recursive reference
        let mut subst = Subst::empty();
        subst.insert(TVarName::Flex(var), rec_ref.clone());
        let body = subst.apply(ty);

        let def = TypeDef::recursive(type_id, vec![], body);

        self.register_named_type(def);

        // Bind the original variable to the recursive type
        self.extend_subst(span, TVarName::Flex(var), rec_ref)?;
        // A function's `this` bound to its object makes one: it keeps
        // what made the function a method.
        self.note_rec_origins(type_id);
        Ok(())
    }

    /// Two types as a diagnostic shows them side by side: variables
    /// named `a`, `b`, … for this message (a number-kinded one as
    /// "Int or Number"); brands, recursive aliases and aliases whose body
    /// a type is by name; big records trimmed to the fields where the
    /// two differ.
    pub(crate) fn show_pair(&self, t1: &Type, t2: &Type) -> (String, String) {
        self.show_pair_focused(t1, t2, None)
    }

    /// [`Self::show_pair`], a large record trimmed to the field `focus`
    /// when given (else to the fields the two differ in).
    fn show_pair_focused(&self, t1: &Type, t2: &Type, focus: Option<&str>) -> (String, String) {
        let mut tidy = crate::types::TidyEnv::new();
        let (a, b) = (
            self.display_form(&mut tidy, t1),
            self.display_form(&mut tidy, t2),
        );
        if let Some(field) = focus {
            let mut ctx =
                self.diagnostic_printer(crate::fxhash::HashSet::from_iter([field.to_string()]));
            return (ctx.format_type(&a), ctx.format_type(&b));
        }
        // The fields a mismatch of two records is about: those both have,
        // with different types; else those the smaller has and the larger
        // lacks.
        let focus: crate::fxhash::HashSet<String> = match (&a, &b) {
            (Type::Row(r1), Type::Row(r2)) => {
                let differing: crate::fxhash::HashSet<String> = r1
                    .props
                    .iter()
                    .filter(|(k, e)| r2.props.get(*k).is_some_and(|e2| e2.ty != e.ty))
                    .map(|(k, _)| k.0.clone())
                    .collect();
                if differing.is_empty() {
                    let (small, large) = if r1.props.len() <= r2.props.len() {
                        (r1, r2)
                    } else {
                        (r2, r1)
                    };
                    small
                        .props
                        .keys()
                        .filter(|k| !large.props.contains_key(*k))
                        .map(|k| k.0.clone())
                        .collect()
                } else {
                    differing
                }
            }
            _ => Default::default(),
        };
        let mut ctx = self.diagnostic_printer(focus);
        (ctx.format_type(&a), ctx.format_type(&b))
    }

    /// A type as a diagnostic shows it (see [`Self::show_pair`]).
    pub(crate) fn show(&self, ty: &Type) -> String {
        let mut tidy = crate::types::TidyEnv::new();
        let shown = self.display_form(&mut tidy, ty);
        self.diagnostic_printer(Default::default())
            .format_type(&shown)
    }

    /// `ty` resolved and tidied for display.
    fn display_form(&self, tidy: &mut crate::types::TidyEnv, ty: &Type) -> Type {
        // Bounded: a diagnostic shows a large type's first fields anyway.
        let flat = self.main_subst.flatten_bounded(ty, DIAGNOSTIC_TYPE_BUDGET);
        tidy.tidy_type(&flat)
    }

    /// The printer diagnostics use: [`InferState::printer`], with records
    /// of more than eight fields trimmed to `focus`.
    fn diagnostic_printer(
        &self,
        focus: crate::fxhash::HashSet<String>,
    ) -> crate::types::PrettyContext {
        self.printer().trimming_rows(8, focus)
    }

    /// Two function types, `f1` and `f2`, disagree on `this` (`error`,
    /// from `unify_fn_this`): one doesn't use it, the other reads it. The
    /// error says which member of the types being compared they are (the
    /// comparison may span a whole class) and holds both functions.
    fn fn_this_error(&mut self, span: Span, error: IntyError, f1: &Type, f2: &Type) -> IntyError {
        let Some(TypeError::ThisMismatch { reads_this, .. }) = error.as_type() else {
            return error;
        };
        let reads_this = reads_this.clone();
        let f1_arrow = match f1 {
            Type::Func {
                this_type: Some(t), ..
            } => matches!(self.zonk_head(t), Type::ArrowThis),
            _ => false,
        };
        let (without, with) = if f1_arrow { (f1, f2) } else { (f2, f1) };
        let member = self.member_path();
        TypeError::ThisMismatch {
            reads_this,
            without_this: Some(self.error_type(without, &member)),
            with_this: Some(self.error_type(with, &member)),
            member,
            without_origins: Vec::new(),
            with_origins: Vec::new(),
            span,
        }
        .into()
    }

    /// A mismatch inside the member being compared (`unify_path`), not in
    /// a member of its own: the error shows the member's two types,
    /// `t1` and `t2` (`ask: (String) => String` against `(Number) =>
    /// Number`, not the parameters `String` and `Number`).
    ///
    /// A mismatch with no member of its own is in this member, past where
    /// the path stops (a parameter of its function, its array's
    /// elements): it is this member's too.
    fn at_member(&self, mut err: IntyError, t1: &Type, t2: &Type) -> IntyError {
        let Some(here) = self.member_path() else {
            return err;
        };
        let here = Some(here);
        match err.as_type_mut() {
            Some(TypeError::UnificationError {
                expected,
                found,
                member,
                context,
                ..
            }) if member.is_none() || *member == here => {
                // What the replaced types were, if it needs saying.
                if let (ShownType::Type(a), ShownType::Type(b)) = (&*expected, &*found) {
                    if let Some(note) = self.caught_note(a, b) {
                        context.get_or_insert(note);
                    }
                }
                *expected = ShownType::ty(t1);
                *found = ShownType::ty(t2);
                *member = here;
            }
            Some(TypeError::ThisMismatch {
                member,
                with_origins,
                ..
            }) if member.is_none() => {
                *member = here;
                // The member as its record holds it: a variable a method
                // call read it as (`o.m(…)`) says where it was used so.
                for t in [t1, t2] {
                    if let Type::Var(v) = t {
                        match self.type_origins.get(v) {
                            Some(o) if o.makes_method() && self.reads_this(t) == Some(true) => {
                                with_origins.push(o.clone())
                            }
                            _ => {}
                        }
                    }
                }
            }
            Some(TypeError::FieldPresenceMismatch { member, .. }) if member.is_none() => {
                *member = here
            }
            // Any other failure inside the member that compares its types
            // (a property its value lacks, an arity): a mismatch in it,
            // with its two types, and the failure as the reason. Without
            // the member the error says only that the two whole types
            // differ. (An infinite type, or a method called detached, says
            // more as it is.)
            Some(
                inner @ (TypeError::PropertyNotFound { .. }
                | TypeError::PropertyOfNullable { .. }
                | TypeError::PresenceMismatch { .. }
                | TypeError::NotAFunction { .. }
                | TypeError::ArityMismatch { .. }
                | TypeError::ConstraintNotSatisfied { .. }
                | TypeError::TypeMismatch { .. }
                | TypeError::BranchMismatch { .. }
                | TypeError::ArrayElementMismatch { .. }),
            ) => {
                let reason = format!("in `{}`: {inner}", here.as_deref().unwrap_or_default());
                let span = inner.span();
                return TypeError::UnificationError {
                    expected: ShownType::ty(t1),
                    found: ShownType::ty(t2),
                    member: here,
                    whole: None,
                    span,
                    context: Some(reason),
                    expected_origin: None,
                    found_origin: None,
                }
                .into();
            }
            _ => {}
        }
        err
    }

    /// The `this` of the function type `f` (a callable record's), as `f`
    /// holds it; `None` if `f` isn't (yet) a function.
    fn fn_this_slot<'a>(&'a self, f: &'a Type) -> Option<&'a Type> {
        match self.bound_head(f) {
            Type::Func { this_type, .. } => this_type.as_deref(),
            Type::Row(row) => row
                .props
                .get(&PropName(crate::types::CALLABLE_KEY.to_string()))
                .and_then(|e| self.fn_this_slot(&e.ty)),
            _ => None,
        }
    }

    /// Whether the function type `f` reads `this` (`None`: not known).
    fn reads_this(&self, f: &Type) -> Option<bool> {
        match self.bound_head(self.fn_this_slot(f)?) {
            Type::ArrowThis => Some(false),
            Type::Var(_) => None,
            _ => Some(true),
        }
    }

    /// `t`'s head through the variables it is bound to, read without
    /// compressing paths (for `&self` readers).
    fn bound_head<'a>(&'a self, mut t: &'a Type) -> &'a Type {
        for _ in 0..64 {
            match t {
                Type::Var(v) => match self.main_subst.get(v) {
                    Some(next) => t = next,
                    None => return t,
                },
                _ => return t,
            }
        }
        t
    }

    /// Where a member mismatch's two sides got their types, when the
    /// types themselves don't say (a generalised record's field types have
    /// no variables left): a property read that added the member to an
    /// open record, found from the whole types it is in (see
    /// [`Self::row_member_origin`]).
    fn add_member_origins(
        &self,
        member: &Option<String>,
        whole: &(ShownType, ShownType),
        expected_origin: &mut Option<crate::error::TypeOrigin>,
        found_origin: &mut Option<crate::error::TypeOrigin>,
    ) {
        let Some(member) = member else { return };
        for (side, origin) in [(&whole.0, expected_origin), (&whole.1, found_origin)] {
            if let (ShownType::Type(t), None) = (side, &*origin) {
                *origin = self.row_member_origin(t, member);
            }
        }
    }

    /// Where the function of a [`TypeError::ThisMismatch`] that reads
    /// `this`, `with`, got it, added to `origins`: see
    /// [`Self::method_origins`].
    fn add_method_origins(&self, with: &ShownType, origins: &mut Vec<crate::error::TypeOrigin>) {
        if let ShownType::Type(f) = with {
            if let Some(this) = self.fn_this_slot(f) {
                origins.extend(self.method_origins(this));
                super::state::tidy_origins(origins);
            }
        }
    }

    /// The member [`Self::unify`] is comparing, as a property path
    /// (`editor.say`; a function's call signature, an internal key, is
    /// left out): none at the top of the types compared.
    fn member_path(&self) -> Option<String> {
        // At a member's function, array, … (the path stops last): that
        // member. Past a record in them (a parameter's field): none.
        let path = match self.unify_path.iter().position(|p| p == PATH_STOP) {
            Some(stop) if stop + 1 == self.unify_path.len() => &self.unify_path[..stop],
            Some(_) => return None,
            None => &self.unify_path[..],
        };
        let names: Vec<&str> = path
            .iter()
            .map(String::as_str)
            .filter(|p| *p != crate::types::CALLABLE_KEY)
            .collect();
        (!names.is_empty()).then(|| names.join("."))
    }

    /// `prop` is present in one of `r1`, `r2` and absent from the other.
    fn field_presence_error(
        &self,
        span: Span,
        prop: &PropName,
        r1: &RowType,
        r2: &RowType,
    ) -> IntyError {
        let present = |r: &RowType| {
            r.props
                .get(prop)
                .map(|e| {
                    matches!(
                        self.main_subst.resolve_presence(&e.presence),
                        crate::types::Presence::Pre
                    )
                })
                .unwrap_or(false)
        };
        let (with, without) = if present(r1) { (r1, r2) } else { (r2, r1) };
        let member = self.member_path();
        let row = |r: &RowType| {
            if self.keeps_error_types(&member) {
                ShownType::Type(Box::new(Type::Row(r.clone())))
            } else {
                ShownType::Elided
            }
        };
        TypeError::FieldPresenceMismatch {
            field: prop.0.clone(),
            with: row(with),
            without: row(without),
            member,
            span,
        }
        .into()
    }

    /// Create a unification error: `t1` expected, `t2` found. It holds
    /// the two types as they are; [`Self::settle_error`] resolves them
    /// (an error kept past a snapshot's restore) and
    /// [`Self::render_error`] renders them (an error reported).
    pub(crate) fn unification_error(&self, span: Span, t1: &Type, t2: &Type) -> IntyError {
        let member = self.member_path();
        TypeError::UnificationError {
            expected: self.error_type(t1, &member),
            found: self.error_type(t2, &member),
            member,
            whole: None,
            span,
            context: None,
            expected_origin: None,
            found_origin: None,
        }
        .into()
    }

    /// A type an error at `member` holds: none ([`ShownType::Elided`])
    /// where the error won't be seen with it, which is where it isn't at a
    /// member and either speculating (`subsume` keeps only an error at a
    /// member) or past where the member path stops (`at_member` gives it
    /// its member's types).
    pub(crate) fn error_type(&self, t: &Type, member: &Option<String>) -> ShownType {
        if self.keeps_error_types(member) {
            ShownType::ty(t)
        } else {
            ShownType::Elided
        }
    }

    /// See [`Self::error_type`].
    fn keeps_error_types(&self, member: &Option<String>) -> bool {
        // A member that `at_member` will name, enclosing this comparison.
        let enclosed = self
            .unify_path
            .iter()
            .take_while(|p| *p != PATH_STOP)
            .any(|p| p != crate::types::CALLABLE_KEY);
        member.is_some() || (self.quiet == 0 && !enclosed)
    }

    /// Resolve the types `err` holds against the substitution as it is
    /// now, with their origins, for an error that outlives the bindings
    /// it was raised under (a speculative attempt's, kept after its
    /// snapshot is restored). The resolved types may still hold
    /// variables, which rendering resolves as they are then.
    pub(crate) fn settle_error(&self, err: &mut IntyError) {
        if let Some(e) = err.as_type_mut() {
            self.settle_type_error(e);
        }
    }

    fn settle_type_error(&self, err: &mut TypeError) {
        let settle = |t: &mut ShownType| {
            if let ShownType::Type(ty) = t {
                **ty = self.main_subst.flatten_bounded(ty, DIAGNOSTIC_TYPE_BUDGET);
            }
        };
        match err {
            TypeError::UnificationError {
                expected,
                found,
                member,
                whole,
                expected_origin,
                found_origin,
                ..
            } => {
                if let Some(w) = whole.as_deref_mut() {
                    self.add_member_origins(member, w, expected_origin, found_origin);
                    settle(&mut w.0);
                    settle(&mut w.1);
                }
                if let (ShownType::Type(t), None) = (&*expected, &*expected_origin) {
                    *expected_origin = self.get_origin(t).cloned();
                }
                if let (ShownType::Type(t), None) = (&*found, &*found_origin) {
                    *found_origin = self.get_origin(t).cloned();
                }
                settle(expected);
                settle(found);
            }
            TypeError::ThisMismatch {
                reads_this,
                without_this,
                with_this,
                with_origins,
                ..
            } => {
                if let Some(with) = with_this {
                    self.add_method_origins(with, with_origins);
                }
                settle(reads_this);
                without_this.iter_mut().for_each(settle);
                with_this.iter_mut().for_each(settle);
            }
            TypeError::FieldPresenceMismatch { with, without, .. }
            | TypeError::BranchMismatch {
                left: with,
                right: without,
                ..
            }
            | TypeError::ArrayElementMismatch {
                left: with,
                right: without,
                ..
            } => {
                settle(with);
                settle(without);
            }
            TypeError::RequiredBy { inner, .. } => self.settle_type_error(inner),
            _ => {}
        }
    }

    /// A caught exception's type is rigid on purpose: say why, when it
    /// is one of the two types that don't unify.
    fn caught_note(&self, t1: &Type, t2: &Type) -> Option<String> {
        if self.caught_exceptions.is_empty() {
            return None;
        }
        let caught = |t: &Type| {
            matches!(self.main_subst.flatten_bounded(t, 64), Type::Var(TVarName::Skolem(id))
                if self.caught_exceptions.contains(&id))
        };
        (caught(t1) || caught(t2)).then(|| {
            "a caught exception may be any value that was thrown, so it can be passed on, \
             tested and rethrown, but not used as a number, string or record; `String(e)` \
             gives its text"
                .to_string()
        })
    }

    /// Render the types `err` holds, as a diagnostic shows them (see
    /// [`Self::show_pair`]), with their origins and what a type that
    /// can't be used as asked is (a caught exception). Done once, when
    /// the error is reported ([`Self::push_error`]); an error already
    /// rendered is left as it is.
    pub fn render_error(&self, mut err: IntyError) -> IntyError {
        debug_assert!(
            !format!("{err:?}").contains("Elided"),
            "a reported error lost its types: {err:?}"
        );
        if let Some(e) = err.as_type_mut() {
            self.render_type_error(e);
        }
        err
    }

    fn render_type_error(&self, err: &mut TypeError) {
        match err {
            TypeError::UnificationError {
                expected,
                found,
                member,
                whole,
                context,
                expected_origin,
                found_origin,
                ..
            } => {
                if let Some(w) = whole.as_deref_mut() {
                    self.add_member_origins(member, w, expected_origin, found_origin);
                    if let (ShownType::Type(t1), ShownType::Type(t2)) = (&w.0, &w.1) {
                        // Trimmed to the member's field, at their top.
                        let field = member.as_deref().and_then(|m| m.split('.').next());
                        let (a, b) = self.show_pair_focused(t1, t2, field);
                        *w = (ShownType::Text(a), ShownType::Text(b));
                    }
                }
                let (ShownType::Type(t1), ShownType::Type(t2)) = (&*expected, &*found) else {
                    return;
                };
                // Only a type's own origin: searching the substitution
                // for any variable bound to an equal type (as this once
                // did) labelled a `Number` with wherever some unrelated
                // `Number` came from.
                if expected_origin.is_none() {
                    *expected_origin = self.get_origin(t1).cloned();
                }
                if found_origin.is_none() {
                    *found_origin = self.get_origin(t2).cloned();
                }
                if let Some(note) = self.caught_note(t1, t2) {
                    context.get_or_insert(note);
                }
                let (a, b) = self.show_pair(t1, t2);
                *expected = ShownType::Text(a);
                *found = ShownType::Text(b);
            }
            TypeError::ThisMismatch {
                reads_this,
                without_this,
                with_this,
                with_origins,
                ..
            } => {
                if let Some(with) = with_this {
                    self.add_method_origins(with, with_origins);
                }
                if let ShownType::Type(t) = &*reads_this {
                    *reads_this = ShownType::Text(
                        self.main_subst
                            .flatten_bounded(t, DIAGNOSTIC_TYPE_BUDGET)
                            .to_string(),
                    );
                }
                if let (Some(ShownType::Type(f1)), Some(ShownType::Type(f2))) =
                    (&*without_this, &*with_this)
                {
                    let (a, b) = self.show_pair(f1, f2);
                    *without_this = Some(ShownType::Text(a));
                    *with_this = Some(ShownType::Text(b));
                }
            }
            TypeError::FieldPresenceMismatch {
                field,
                with,
                without,
                ..
            } => {
                let (ShownType::Type(w), ShownType::Type(wo)) = (&*with, &*without) else {
                    return;
                };
                let focus = crate::fxhash::HashSet::from_iter([field.clone()]);
                let mut tidy = crate::types::TidyEnv::new();
                let w = self.display_form(&mut tidy, w);
                let wo = self.display_form(&mut tidy, wo);
                let mut ctx = self.diagnostic_printer(focus);
                *with = ShownType::Text(ctx.format_type(&w));
                *without = ShownType::Text(ctx.format_type(&wo));
            }
            TypeError::BranchMismatch { left, right, .. }
            | TypeError::ArrayElementMismatch { left, right, .. } => {
                if let (ShownType::Type(l), ShownType::Type(r)) = (&*left, &*right) {
                    let (a, b) = self.show_pair(l, r);
                    *left = ShownType::Text(a);
                    *right = ShownType::Text(b);
                }
            }
            TypeError::RequiredBy { inner, .. } => self.render_type_error(inner),
            _ => {}
        }
    }
}

/// Debug builds: whether two types are equal, exactly, through the
/// substitution (`link_bound` links only such): variables by their
/// class's root, a pair of bound variables or of named-type unrollings
/// met again taken as equal (coinduction), rows field by field through
/// their bound tails. `None` past a budget of work.
#[cfg(debug_assertions)]
#[derive(Default)]
struct EqualCheck {
    seen: crate::fxhash::HashSet<(TVarId, TVarId)>,
    unrolled: Vec<(Type, Type)>,
    steps: usize,
    depth: usize,
}

#[cfg(debug_assertions)]
impl EqualCheck {
    const BUDGET: usize = 50_000;
    const DEPTH: usize = 200;

    fn equal(&mut self, state: &mut InferState, a: &Type, b: &Type) -> Option<bool> {
        self.steps += 1;
        if self.steps > Self::BUDGET || self.depth > Self::DEPTH {
            return None;
        }
        self.depth += 1;
        let result = self.equal_inner(state, a, b);
        self.depth -= 1;
        result
    }

    fn equal_inner(&mut self, state: &mut InferState, a: &Type, b: &Type) -> Option<bool> {
        if let (Type::Var(TVarName::Flex(x)), Type::Var(TVarName::Flex(y))) = (a, b) {
            let (x, y) = (
                state.var_table.find_if_present(*x).unwrap_or(*x),
                state.var_table.find_if_present(*y).unwrap_or(*y),
            );
            if x == y || !self.seen.insert((x.min(y), x.max(y))) {
                return Some(true);
            }
        }
        let a = state.zonk_head(a);
        let a = Self::sum(state, a);
        let b = state.zonk_head(b);
        let b = Self::sum(state, b);
        match (&a, &b) {
            (Type::Var(x), Type::Var(y)) => Some(state.root_name(x) == state.root_name(y)),
            (Type::Named(i, xs), Type::Named(j, ys)) if i == j && xs.len() == ys.len() => {
                self.all(state, xs.iter().zip(ys.iter()))
            }
            (Type::Named(id, args), other) | (other, Type::Named(id, args))
                if !state.is_nominal_type(*id) =>
            {
                let key = (Type::Named(*id, args.clone()), other.clone());
                if self.unrolled.contains(&key) {
                    return Some(true);
                }
                self.unrolled.push(key);
                let unrolled = state.unroll_named_literal(*id, args)?;
                self.equal(state, &unrolled, other)
            }
            (Type::Row(r1), Type::Row(r2)) => {
                let r1 = self.flat(state, r1.clone())?;
                let r2 = self.flat(state, r2.clone())?;
                if r1.props.len() != r2.props.len() || !r1.props.keys().eq(r2.props.keys()) {
                    return Some(false);
                }
                let tails = match (&r1.tail, &r2.tail) {
                    (RowTail::Closed, RowTail::Closed) => true,
                    (RowTail::Open(x), RowTail::Open(y)) => {
                        state.root_name(x) == state.root_name(y)
                    }
                    (RowTail::Recursive(i, xs), RowTail::Recursive(j, ys)) => {
                        i == j
                            && xs.len() == ys.len()
                            && self.all(state, xs.iter().zip(ys.iter()))?
                    }
                    _ => false,
                };
                if !tails {
                    return Some(false);
                }
                for (e1, e2) in r1.props.values().zip(r2.props.values()) {
                    // (Each of a field's presences: whether it is there,
                    // takes stores, is the object's own.)
                    for (p1, p2) in e1.presences().into_iter().zip(e2.presences()) {
                        if state.main_subst.resolve_presence(p1)
                            != state.main_subst.resolve_presence(p2)
                        {
                            return Some(false);
                        }
                    }
                    if !self.equal(state, &e1.ty, &e2.ty)? {
                        return Some(false);
                    }
                }
                Some(true)
            }
            (
                Type::Func {
                    this_type: t1,
                    params: ps1,
                    ret: r1,
                },
                Type::Func {
                    this_type: t2,
                    params: ps2,
                    ret: r2,
                },
            ) => {
                if ps1.len() != ps2.len() {
                    return Some(false);
                }
                match (t1, t2) {
                    (Some(t1), Some(t2)) => {
                        if !self.equal(state, t1, t2)? {
                            return Some(false);
                        }
                    }
                    (None, None) => {}
                    _ => return Some(false),
                }
                for (p1, p2) in ps1.iter().zip(ps2.iter()) {
                    let q1 = state.main_subst.resolve_presence(&p1.presence);
                    let q2 = state.main_subst.resolve_presence(&p2.presence);
                    // (A parameter's name too: what a keyword argument
                    // is looked up by, which a link keeps only one of.)
                    if q1 != q2 || p1.name != p2.name || !self.equal(state, &p1.ty, &p2.ty)? {
                        return Some(false);
                    }
                }
                self.equal(state, r1, r2)
            }
            (Type::Array(x), Type::Array(y))
            | (Type::Promise(x), Type::Promise(y))
            | (Type::Map(x), Type::Map(y)) => self.equal(state, x, y),
            (Type::Maybe(z1, x), Type::Maybe(z2, y)) => {
                if z1 != z2 {
                    return Some(false);
                }
                self.equal(state, x, y)
            }
            (Type::Tuple(xs), Type::Tuple(ys)) | (Type::Union(xs), Type::Union(ys)) => {
                if xs.len() != ys.len() {
                    return Some(false);
                }
                self.all(state, xs.iter().zip(ys.iter()))
            }
            (Type::Module(m1), Type::Module(m2)) => Some(m1.source == m2.source),
            (x, y) => Some(x == y),
        }
    }

    /// A sum as `Type::maybe` makes it, its case looked at: `Null | Null`
    /// is `Null`, and `Null | (Null | t)` is `Null | t` (a variable bound
    /// to the nothing makes such a sum, `Null | a` once `a` is `Null`).
    fn sum(state: &mut InferState, t: Type) -> Type {
        let mut t = t;
        while let Type::Maybe(z, inner) = &t {
            match state.zonk_head(inner) {
                inner if inner == z.ty() => return inner,
                Type::Maybe(z2, inner2) if z2 == *z => t = Type::Maybe(*z, inner2),
                _ => break,
            }
        }
        t
    }

    /// `row` with the fields its tail is bound to, through rows and
    /// recursive types' unrollings (each merged as `flat_row` merges a
    /// row), to a tail that is free or closed; `None` for one bound to
    /// anything else.
    fn flat(&mut self, state: &mut InferState, mut row: RowType) -> Option<RowType> {
        for _ in 0..256 {
            let RowTail::Open(TVarName::Flex(v)) = row.tail.clone() else {
                return Some(row);
            };
            let mut rest = state.zonk_head(&Type::Var(TVarName::Flex(v)));
            for _ in 0..64 {
                match rest {
                    Type::Named(id, args) if !state.is_nominal_type(id) => {
                        rest = state.unroll_named_literal(id, &args)?;
                    }
                    other => {
                        rest = other;
                        break;
                    }
                }
            }
            match rest {
                Type::Row(rest) => {
                    let mut props = (*row.props).clone();
                    for (k, e) in rest.props.iter() {
                        props.entry(k.clone()).or_insert_with(|| e.clone());
                    }
                    row = RowType {
                        props: props.into(),
                        tail: rest.tail.clone(),
                    };
                }
                Type::Var(TVarName::Flex(w)) if w != v => {
                    row.tail = RowTail::Open(TVarName::Flex(w));
                    let root = state.var_table.find_if_present(w).unwrap_or(w);
                    if state.var_table.bound(root).is_none() {
                        return Some(row);
                    }
                }
                Type::Var(_) => return Some(row),
                _ => return None,
            }
        }
        None
    }

    fn all<'t>(
        &mut self,
        state: &mut InferState,
        pairs: impl Iterator<Item = (&'t Type, &'t Type)>,
    ) -> Option<bool> {
        for (x, y) in pairs {
            if !self.equal(state, x, y)? {
                return Some(false);
            }
        }
        Some(true)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_unify_same_primitive() {
        let mut state = InferState::new();
        let span = Span::new(0, 0);

        assert!(state.unify(span, &Type::Number, &Type::Number).is_ok());
        assert!(state.unify(span, &Type::String, &Type::String).is_ok());
    }

    #[test]
    fn test_unify_tuples_congruence() {
        let mut state = InferState::new();
        let span = Span::new(0, 0);

        // Same arity, components unify pairwise.
        let a = Type::Tuple(vec![Type::Number, Type::String]);
        let b = Type::Tuple(vec![Type::Number, Type::String]);
        assert!(state.unify(span, &a, &b).is_ok());

        // Component mismatch fails.
        let c = Type::Tuple(vec![Type::Number, Type::Boolean]);
        assert!(state.unify(span, &a, &c).is_err());

        // Different arity is a distinct type (no width subtyping).
        let d = Type::Tuple(vec![Type::Number, Type::String, Type::Boolean]);
        assert!(state.unify(span, &a, &d).is_err());

        // A tuple does not unify with an array.
        let arr = Type::array(Type::Number);
        assert!(state.unify(span, &a, &arr).is_err());

        // A fresh variable binds to a tuple.
        let v = state.fresh_type_var();
        assert!(state.unify(span, &v, &a).is_ok());
    }

    #[test]
    fn test_unify_different_primitives() {
        let mut state = InferState::new();
        let span = Span::new(0, 0);

        assert!(state.unify(span, &Type::Number, &Type::String).is_err());
    }

    #[test]
    fn test_unify_var_with_type() {
        let mut state = InferState::new();
        let span = Span::new(0, 0);

        let var = Type::flex(0);
        assert!(state.unify(span, &var, &Type::Number).is_ok());

        // After unification, applying subst should give Number
        assert_eq!(state.zonk(&var), Type::Number);
    }

    #[test]
    fn test_unify_vars() {
        let mut state = InferState::new();
        let span = Span::new(0, 0);

        let v1 = Type::flex(0);
        let v2 = Type::flex(1);

        assert!(state.unify(span, &v1, &v2).is_ok());

        // Both should resolve to the same type after unification
        assert_eq!(state.zonk(&v1), state.zonk(&v2));
    }

    #[test]
    fn test_unify_functions() {
        let mut state = InferState::new();
        let span = Span::new(0, 0);

        let f1 = Type::simple_func(vec![Type::Number], Type::flex(0));
        let f2 = Type::simple_func(vec![Type::Number], Type::String);

        assert!(state.unify(span, &f1, &f2).is_ok());

        // a0 should be bound to String
        assert_eq!(state.zonk(&Type::flex(0)), Type::String);
    }

    #[test]
    fn test_unify_arity_mismatch() {
        let mut state = InferState::new();
        let span = Span::new(0, 0);

        let f1 = Type::simple_func(vec![Type::Number], Type::Number);
        let f2 = Type::simple_func(vec![Type::Number, Type::Number], Type::Number);

        assert!(state.unify(span, &f1, &f2).is_err());
    }

    /// Shape B: a callee with a presence-polymorphic trailing param
    /// unifies with a call site that supplies fewer or more
    /// arguments. The presence variable binds to `Abs` (caller omits
    /// the optional arg) or `Pre` (caller supplies it). Matches
    /// Garrigue 1994's labeled+optional argument unification.
    #[test]
    fn optional_param_unifies_with_short_call() {
        let mut state = InferState::new();
        let span = Span::new(0, 0);

        // callee: (Number, Number with presence φ) => String
        let phi = state.fresh_pvar();
        let callee = crate::types::Type::raw_func_with_params(
            None,
            vec![
                crate::types::FuncParam::required(crate::types::Type::Number),
                crate::types::FuncParam::optional(phi.clone(), crate::types::Type::Number),
            ],
            crate::types::Type::String,
        );
        let callee = Type::wrap_callable(callee);

        // call site: (Number) => ret (1 arg supplied)
        let ret = state.fresh_type_var();
        let call_shape = state.callable_row_open(None, vec![Type::Number], ret.clone());

        assert!(
            state.unify(span, &callee, &call_shape).is_ok(),
            "1-arg call against (a, b?) => c must succeed"
        );
        // The presence variable should have resolved to Abs.
        let resolved_phi = state
            .main_subst
            .resolve_presence(&crate::types::Presence::Var(phi.clone()));
        assert_eq!(
            resolved_phi,
            crate::types::Presence::Abs,
            "trailing optional param's presence should be Abs after a short call"
        );
        // And the return type should have unified to String.
        assert_eq!(state.zonk(&ret), Type::String);
    }

    #[test]
    fn optional_param_unifies_with_full_call() {
        let mut state = InferState::new();
        let span = Span::new(0, 0);

        // callee: (Number, Number with presence φ) => String
        let phi = state.fresh_pvar();
        let callee = crate::types::Type::raw_func_with_params(
            None,
            vec![
                crate::types::FuncParam::required(crate::types::Type::Number),
                crate::types::FuncParam::optional(phi.clone(), crate::types::Type::Number),
            ],
            crate::types::Type::String,
        );
        let callee = Type::wrap_callable(callee);

        // call site: (Number, Number) => ret (2 args supplied)
        let ret = state.fresh_type_var();
        let call_shape =
            state.callable_row_open(None, vec![Type::Number, Type::Number], ret.clone());

        assert!(
            state.unify(span, &callee, &call_shape).is_ok(),
            "2-arg call against (a, b?) => c must succeed"
        );
        // φ resolves to Pre.
        let resolved_phi = state
            .main_subst
            .resolve_presence(&crate::types::Presence::Var(phi));
        assert_eq!(resolved_phi, crate::types::Presence::Pre);
        assert_eq!(state.zonk(&ret), Type::String);
    }

    #[test]
    fn required_param_rejects_short_call() {
        let mut state = InferState::new();
        let span = Span::new(0, 0);

        // callee: (Number, Number) => String — both Pre
        let callee = Type::simple_func(
            vec![crate::types::Type::Number, crate::types::Type::Number],
            crate::types::Type::String,
        );

        let ret = state.fresh_type_var();
        let call_shape = state.callable_row_open(None, vec![Type::Number], ret);

        assert!(
            state.unify(span, &callee, &call_shape).is_err(),
            "1-arg call against (a, b) => c must error — second param is required"
        );
    }

    /// A function that doesn't use `this` against one that reads it, deep
    /// in two records: the error names the member and shows both.
    #[test]
    fn this_mismatch_names_the_member() {
        let mut state = InferState::new();
        let span = Span::new(0, 0);
        let plain = Type::func(Type::ArrowThis, vec![Type::Number], Type::Number);
        let method = Type::func(
            Type::object([("n", Type::Number)]),
            vec![Type::Number],
            Type::Number,
        );
        let a = Type::object([("editor", Type::object([("say", plain)]))]);
        let b = Type::object([("editor", Type::object([("say", method)]))]);
        let err = state.unify(span, &a, &b).unwrap_err();
        let err = state.render_error(err);
        let text_of = |f: &Option<ShownType>| f.as_ref().map(|f| f.text().into_owned());
        match err.as_type() {
            Some(TypeError::ThisMismatch {
                member,
                without_this,
                with_this,
                ..
            }) => {
                assert_eq!(member.as_deref(), Some("editor.say"));
                assert_eq!(text_of(without_this).as_deref(), Some("(Number) => Number"));
                assert!(
                    text_of(with_this).is_some_and(|f| f.starts_with("(this: ")),
                    "{with_this:?}"
                );
            }
            other => panic!("expected ThisMismatch, got {other:?}"),
        }
        assert!(state.unify_path.is_empty(), "the path is unwound on errors");
        let text = err.to_string();
        assert!(text.contains("in member `editor.say`"), "{text}");
    }

    /// The member and its two types, of a mismatch deep in two records
    /// (rendered: `expected`, `found`).
    fn member_mismatch(err: IntyError) -> (Option<String>, String, String) {
        match err.as_type() {
            Some(TypeError::UnificationError {
                member,
                expected,
                found,
                ..
            }) => (
                member.clone(),
                expected.text().into_owned(),
                found.text().into_owned(),
            ),
            other => panic!("expected UnificationError, got {other:?}"),
        }
    }

    /// Two large records alike but for one member's type, nested: the
    /// error names that member and holds its types, not the records'.
    fn records_differing_in_one_member() -> (Type, Type) {
        let fields = |ask: Type| {
            let mut fields: Vec<(String, Type)> =
                (0..12).map(|i| (format!("f{i}"), Type::Number)).collect();
            fields.push(("ask".to_string(), ask));
            Type::object([(
                "editor",
                Type::object(fields.iter().map(|(n, t)| (n.as_str(), t.clone()))),
            )])
        };
        (
            fields(Type::simple_func(vec![Type::String], Type::Number)),
            fields(Type::simple_func(vec![Type::Number], Type::Number)),
        )
    }

    #[test]
    fn unification_error_names_the_member() {
        let mut state = InferState::new();
        let span = Span::new(0, 0);
        let (expected, found) = records_differing_in_one_member();
        let err = state.unify(span, &expected, &found).unwrap_err();
        assert!(state.unify_path.is_empty(), "the path is unwound on errors");
        let (member, e, f) = member_mismatch(state.render_error(err));
        assert_eq!(member.as_deref(), Some("editor.ask"));
        // The parameters differ: `ask`'s two types are shown.
        assert_eq!(
            (e.as_str(), f.as_str()),
            ("(String) => Number", "(Number) => Number")
        );
    }

    /// The same through `subsume` (a value passed where a type is
    /// expected), whose first, speculative attempt raised the precise
    /// error: it is kept, with expected and found the right way round.
    #[test]
    fn subsume_names_the_member() {
        let mut state = InferState::new();
        let span = Span::new(0, 0);
        let (expected, found) = records_differing_in_one_member();
        let err = state.subsume(span, &found, &expected).unwrap_err();
        let (member, e, f) = member_mismatch(state.render_error(err));
        assert_eq!(member.as_deref(), Some("editor.ask"));
        assert_eq!(
            (e.as_str(), f.as_str()),
            ("(String) => Number", "(Number) => Number")
        );
        let err = state.subsume(span, &found, &expected).unwrap_err();
        let shown = state.render_error(err).to_string();
        assert!(shown.contains("in member `editor.ask`"), "{shown}");
        assert!(!shown.contains("f11"), "the records aren't shown: {shown}");
    }

    /// A member's type bound by the attempt that failed (`t` := `Number`
    /// at `a`, then `t` against `String` at `b`) shows as it was then,
    /// though the attempt's bindings are undone.
    #[test]
    fn subsume_member_error_keeps_the_attempts_bindings() {
        let mut state = InferState::new();
        let span = Span::new(0, 0);
        let t = state.fresh_type_var();
        let expected = Type::object([("a", Type::Number), ("b", Type::String)]);
        let found = Type::object([("a", t.clone()), ("b", t)]);
        let err = state.subsume(span, &found, &expected).unwrap_err();
        let (member, e, f) = member_mismatch(state.render_error(err));
        assert_eq!(member.as_deref(), Some("b"));
        assert_eq!((e.as_str(), f.as_str()), ("String", "Number"));
    }

    /// Past a function's parameters the path stops: the member is the
    /// function, shown whole.
    #[test]
    fn member_path_stops_at_a_function() {
        let mut state = InferState::new();
        let span = Span::new(0, 0);
        let cb = |x: Type| {
            Type::object([(
                "cb",
                Type::simple_func(vec![Type::object([("x", x)])], Type::Number),
            )])
        };
        let (expected, found) = (cb(Type::String), cb(Type::Number));
        let err = state.subsume(span, &found, &expected).unwrap_err();
        let (member, e, f) = member_mismatch(state.render_error(err));
        assert_eq!(member.as_deref(), Some("cb"));
        assert_eq!(
            (e.as_str(), f.as_str()),
            ("({x: String}) => Number", "({x: Number}) => Number")
        );
    }

    /// A field missing deep in two records, and a `this` mismatch, through
    /// `subsume` too: named at their member.
    #[test]
    fn subsume_names_the_member_of_other_mismatches() {
        let mut state = InferState::new();
        let span = Span::new(0, 0);
        let expected = Type::object([(
            "inner",
            Type::Row(RowType {
                props: [
                    ("a".into(), FieldEntry::pre(Type::Number)),
                    ("b".into(), FieldEntry::absent(Type::Number)),
                ]
                .into_iter()
                .collect(),
                tail: crate::types::RowTail::Closed,
            }),
        )]);
        let found = Type::object([(
            "inner",
            Type::object([("a", Type::Number), ("b", Type::Number)]),
        )]);
        let err = state.subsume(span, &found, &expected).unwrap_err();
        match state.render_error(err).as_type() {
            Some(TypeError::FieldPresenceMismatch { member, field, .. }) => {
                assert_eq!((member.as_deref(), field.as_str()), (Some("inner"), "b"));
            }
            other => panic!("expected FieldPresenceMismatch, got {other:?}"),
        }

        let plain = Type::func(Type::ArrowThis, vec![Type::Number], Type::Number);
        let method = Type::func(
            Type::object([("n", Type::Number)]),
            vec![Type::Number],
            Type::Number,
        );
        let a = Type::object([("editor", Type::object([("say", plain)]))]);
        let b = Type::object([("editor", Type::object([("say", method)]))]);
        let err = state.subsume(span, &b, &a).unwrap_err();
        match state.render_error(err).as_type() {
            Some(TypeError::ThisMismatch { member, .. }) => {
                assert_eq!(member.as_deref(), Some("editor.say"));
            }
            other => panic!("expected ThisMismatch, got {other:?}"),
        }
    }

    #[test]
    fn test_unify_closed_rows() {
        let mut state = InferState::new();
        let span = Span::new(0, 0);

        let r1 = Type::object([("x", Type::Number), ("y", Type::String)]);
        let r2 = Type::object([("x", Type::Number), ("y", Type::String)]);

        assert!(state.unify(span, &r1, &r2).is_ok());
    }

    #[test]
    fn test_unify_open_row_with_closed() {
        let mut state = InferState::new();
        let span = Span::new(0, 0);

        // {x: Number | a0} unified with {x: Number, y: String}
        let r1 = Type::object_open([("x", Type::Number)], TVarName::Flex(0));
        let r2 = Type::object([("x", Type::Number), ("y", Type::String)]);

        assert!(state.unify(span, &r1, &r2).is_ok());

        // The row variable should be bound to {y: String}
        let row_var = state.zonk(&Type::flex(0));
        if let Type::Row(row) = row_var {
            assert!(row.has_prop(&"y".into()));
        } else {
            panic!("Expected row type");
        }
    }

    #[test]
    fn test_occurs_check_simple() {
        let mut state = InferState::new();
        let span = Span::new(0, 0);

        // Under the unified callable-row design, function values at top
        // level are `Row{<CALL>: Func{…}, Closed}`. A `var = func(var)`
        // unification therefore lands inside a row, which is the
        // documented "equirecursive" hatch — `is_inside_row_type`
        // routes it to `create_recursive_type` instead of the occurs
        // check. So this unification now succeeds, producing a μ-type.
        // To exercise the *non-row* occurs check that catches honest
        // cycles, we feed a raw `Type::Func` (sub-component form).
        let var = Type::flex(0);
        let func = Type::raw_static_func(vec![Type::flex(0)], Type::Number);

        assert!(state.unify(span, &var, &func).is_err());
    }

    #[test]
    fn test_unify_array_with_length_row() {
        let mut state = InferState::new();
        let span = Span::new(0, 0);

        // Array<Number> should unify with {length: Number | a}
        let arr = Type::array(Type::Number);
        let row = Type::object_open([("length", Type::Number)], TVarName::Flex(0));

        assert!(state.unify(span, &arr, &row).is_ok());

        // The row variable should be bound to an empty closed row
        let row_var = state.zonk(&Type::flex(0));
        if let Type::Row(row) = row_var {
            assert!(row.props.is_empty());
            assert!(matches!(row.tail, RowTail::Closed));
        } else {
            panic!("Expected row type, got {:?}", row_var);
        }
    }

    #[test]
    fn test_unify_array_with_closed_length_row() {
        let mut state = InferState::new();
        let span = Span::new(0, 0);

        // A closed row is a record, a value with just these fields, never
        // an array (`cur = {length: 3}` where `cur` is a `Number[]` was
        // accepted, and `cur.push(3)` threw).
        let arr = Type::array(Type::Number);
        let row = Type::object([("length", Type::Number)]);
        assert!(state.unify(span, &arr, &row).is_err());

        // An open one, the fields a value's uses need, may be an array.
        let tail = state.fresh_flex();
        let open = Type::object_open([("length", Type::Number)], tail);
        assert!(state.unify(span, &arr, &open).is_ok());
    }

    #[test]
    fn test_unify_array_with_wrong_property_fails() {
        let mut state = InferState::new();
        let span = Span::new(0, 0);

        // Array<Number> should NOT unify with {foo: Number}
        let arr = Type::array(Type::Number);
        let row = Type::object([("foo", Type::Number)]);

        assert!(state.unify(span, &arr, &row).is_err());
    }

    #[test]
    fn test_unify_array_length_type_mismatch() {
        let mut state = InferState::new();
        let span = Span::new(0, 0);

        // Array<Number> should NOT unify with {length: String}
        let arr = Type::array(Type::Number);
        let row = Type::object([("length", Type::String)]);

        assert!(state.unify(span, &arr, &row).is_err());
    }

    // --- Row-tail union shortcut (commit ae453b4) -----------------
    //
    // `unify_rows` `(Open α, Open β)` short-circuits to `α → Var(β)`
    // when both rows have the same prop names (extras are empty).
    // The literature-correct invariant is observable equality post-
    // unification: regardless of whether we allocated a fresh γ for
    // the common tail or just unioned the two tail vars, every
    // observer must see the two original rows resolve to the same
    // type. These tests pin that invariant.

    fn row_with_tail(
        props: &[(&str, crate::types::Type)],
        tail_id: crate::types::TVarId,
    ) -> crate::types::RowType {
        let entries: std::collections::BTreeMap<crate::types::PropName, crate::types::FieldEntry> =
            props
                .iter()
                .map(|(k, t)| {
                    (
                        crate::types::PropName((*k).to_string()),
                        crate::types::FieldEntry::pre(t.clone()),
                    )
                })
                .collect();
        crate::types::RowType::open_entries(entries, crate::types::TVarName::Flex(tail_id))
    }

    #[test]
    fn unify_open_open_same_shape_makes_rows_equal() {
        // Two rows with the same prop names and different open
        // tails. After unify_rows, applying the substitution to
        // either row must produce the same Type.
        let mut state = InferState::new();
        let span = Span::new(0, 0);

        let r1 = Type::Row(row_with_tail(
            &[("a", Type::Number), ("b", Type::String)],
            0,
        ));
        let r2 = Type::Row(row_with_tail(
            &[("a", Type::Number), ("b", Type::String)],
            1,
        ));

        state.unify(span, &r1, &r2).expect("same-shape rows unify");

        let r1_after = state.zonk(&r1);
        let r2_after = state.zonk(&r2);

        // The internal representation can vary (one tail might be
        // an alias of the other), but the resolved Types must be
        // equal under the substitution. `flatten_type` reads the
        // chain to fixed point — that's the observer the rest of
        // the system uses at boundaries.
        let f1 = state.flatten_type(&r1_after);
        let f2 = state.flatten_type(&r2_after);
        assert_eq!(f1, f2, "rows must resolve to the same type");
    }

    #[test]
    fn unify_open_open_same_shape_field_types_propagate() {
        // After the union, constraining one row's field type must
        // propagate to the other's. Bind α (in r1's `a` slot) to
        // a fresh tvar, then unify r2's `a` slot with Number — and
        // assert that the first tvar resolves to Number too.
        let mut state = InferState::new();
        let span = Span::new(0, 0);

        // Use fresh tvars so InferState's id counter stays consistent.
        let tail1 = state.fresh_flex();
        let tail2 = state.fresh_flex();
        let field_a_name = state.fresh_flex();
        let field_a = Type::Var(field_a_name);

        let r1 = Type::Row(crate::types::RowType::open_entries(
            std::iter::once((
                crate::types::PropName("a".to_string()),
                crate::types::FieldEntry::pre(field_a.clone()),
            ))
            .collect::<crate::types::Props>(),
            tail1,
        ));
        let r2 = Type::Row(crate::types::RowType::open_entries(
            std::iter::once((
                crate::types::PropName("a".to_string()),
                crate::types::FieldEntry::pre(Type::Number),
            ))
            .collect::<crate::types::Props>(),
            tail2,
        ));

        state.unify(span, &r1, &r2).expect("same-shape rows unify");

        // field_a was the type of r1's `a` field; it must have
        // unified with Number through the shared prop loop.
        assert_eq!(state.zonk(&field_a), Type::Number);
    }

    #[test]
    fn unify_open_open_different_shape_allocates_fresh() {
        // The shortcut only fires when both extras are empty. When
        // they're not, the Rémy fresh-tail dance has to run —
        // verify both rows still resolve compatibly.
        let mut state = InferState::new();
        let span = Span::new(0, 0);

        let r1 = Type::Row(row_with_tail(&[("a", Type::Number)], 0));
        let r2 = Type::Row(row_with_tail(&[("b", Type::String)], 1));

        state
            .unify(span, &r1, &r2)
            .expect("rows with disjoint props unify via tail extension");

        // After unification, both rows must have observable types
        // that agree on every common field. We use flatten_type to
        // see the merged shape from either side.
        let f1 = state.flatten_type(&r1);
        let f2 = state.flatten_type(&r2);

        // Both should be Row types and report `a: Number` and
        // `b: String` after the tail extension.
        let (props1, props2) = match (&f1, &f2) {
            (Type::Row(rr1), Type::Row(rr2)) => (rr1.props.clone(), rr2.props.clone()),
            _ => panic!("expected both sides to be Row, got {:?} and {:?}", f1, f2),
        };
        assert_eq!(props1, props2, "merged row shape must match on both sides");
        assert!(props1.contains_key(&crate::types::PropName("a".to_string())));
        assert!(props1.contains_key(&crate::types::PropName("b".to_string())));
    }

    // === Nominal types ===
    //
    // A nominal type carries brand identity: it unifies only with the
    // same brand id, never with its representation or with a distinct
    // brand of identical shape. Field access still sees through to the
    // representation. See `docs/pyi-import-mapping.md` §8.

    use crate::types::{TypeDef, TypeId};

    /// Declare a nominal type with the given representation and return a
    /// nullary reference to it.
    fn declare_nominal(state: &mut InferState, name: &str, repr: Type) -> Type {
        let id = state.fresh_type_id();
        state.register_named_type(TypeDef::nominal(id, name, vec![], repr));
        Type::Named(id, vec![])
    }

    #[test]
    fn nominal_unifies_with_itself() {
        let mut state = InferState::new();
        let span = Span::new(0, 0);
        let user_id = declare_nominal(&mut state, "UserId", Type::Number);
        assert!(state.unify(span, &user_id, &user_id.clone()).is_ok());
    }

    #[test]
    fn nominal_does_not_unify_with_its_representation() {
        let mut state = InferState::new();
        let span = Span::new(0, 0);
        let user_id = declare_nominal(&mut state, "UserId", Type::Number);
        // The whole point of a brand: a raw Number is not a UserId.
        assert!(state.unify(span, &user_id, &Type::Number).is_err());
        assert!(state.unify(span, &Type::Number, &user_id).is_err());
    }

    #[test]
    fn distinct_nominals_with_same_shape_do_not_unify() {
        let mut state = InferState::new();
        let span = Span::new(0, 0);
        let user_id = declare_nominal(&mut state, "UserId", Type::Number);
        let order_id = declare_nominal(&mut state, "OrderId", Type::Number);
        assert!(state.unify(span, &user_id, &order_id).is_err());
    }

    #[test]
    fn nominal_field_access_sees_through_to_representation() {
        let mut state = InferState::new();
        let span = Span::new(0, 0);
        // nominal Point = {x: Number, y: Number}
        let repr = Type::object([("x", Type::Number), ("y", Type::Number)]);
        let point = declare_nominal(&mut state, "Point", repr);
        // `p.x` reads through the brand to the representation row.
        let x_ty = state
            .infer_member_on_type(&point, "x", span)
            .expect("transparent field access on nominal type");
        assert_eq!(state.zonk(&x_ty), Type::Number);
    }

    #[test]
    fn equirecursive_named_still_unrolls() {
        // Regression guard: the nominal change must not disturb the
        // equi-recursive path. A non-nominal named type still unifies
        // structurally with its representation.
        let mut state = InferState::new();
        let span = Span::new(0, 0);
        let id = state.fresh_type_id();
        state.register_named_type(TypeDef::recursive(id, vec![], Type::Number));
        let named = Type::Named(id, vec![]);
        assert!(state.unify(span, &named, &Type::Number).is_ok());
    }

    #[test]
    fn a_pair_of_recursive_types_reached_along_many_paths_is_unified_once() {
        // Two families of recursive types of one shape, each type's fields
        // the next two of its family: `R0 ~ S0` meets `R1 ~ S1` and
        // `R2 ~ S2`, each of which meets the next two, … — every pair
        // along 2^k paths. A pair is unrolled and compared once per
        // outermost unification (`unify_unfolded`), not once per path
        // (fresh's `App` config against its `Orchestrator`: 15 s). Once
        // per path, this took 6 s at 28 types (a debug build), doubling
        // with each two more.
        let mut state = InferState::new();
        let span = Span::new(0, 0);
        const K: usize = 30;
        // `odd`: the last type's `n` is a string.
        let family = |state: &mut InferState, odd: bool| -> Vec<TypeId> {
            let ids: Vec<TypeId> = (0..K).map(|_| state.fresh_type_id()).collect();
            for i in 0..K {
                let n = if odd && i == K - 1 {
                    Type::String
                } else {
                    Type::Number
                };
                let body = Type::object([
                    ("f0", Type::Named(ids[(i + 1) % K], vec![])),
                    ("f1", Type::Named(ids[(i + 2) % K], vec![])),
                    ("n", n),
                ]);
                state.register_named_type(TypeDef::recursive(ids[i], vec![], body));
            }
            ids
        };
        let r = family(&mut state, false);
        let s = family(&mut state, false);
        let t = family(&mut state, true);
        let start = std::time::Instant::now();
        assert!(state
            .unify(span, &Type::Named(r[0], vec![]), &Type::Named(s[0], vec![]))
            .is_ok());
        assert!(
            start.elapsed() < std::time::Duration::from_secs(2),
            "took {:?}",
            start.elapsed()
        );
        // One pair that differs, deep in both, still fails the whole.
        assert!(state
            .unify(span, &Type::Named(r[0], vec![]), &Type::Named(t[0], vec![]))
            .is_err());
    }

    // === Nominal × open-row constraint (#71) ===
    //
    // The hoisted-unify path in `infer_stmt_list` meets a brand with the
    // open-tailed row constraints accumulated by use sites before the
    // declaration was inferred. Without unrolling that direction, the
    // canonical `ROOT = Path("..."); def f(): return ROOT.read_text()`
    // pattern fails to type-check. Closed rows (user-introduced values)
    // are still rejected, preserving nominal safety.

    #[test]
    fn nominal_unrolls_for_open_row_constraint() {
        let mut state = InferState::new();
        let span = Span::new(0, 0);
        // nominal Point = {x: Number, y: Number}
        let repr = Type::object([("x", Type::Number), ("y", Type::Number)]);
        let point = declare_nominal(&mut state, "Point", repr);
        // Open-tailed row demanding `x: Number` — the shape `rows.rs`
        // synthesizes when an unresolved object is member-accessed.
        let tail = state.fresh_flex();
        let constraint = Type::object_open([("x", Type::Number)], tail);
        assert!(state.unify(span, &point, &constraint).is_ok());
    }

    #[test]
    fn nominal_rejects_closed_row_value() {
        let mut state = InferState::new();
        let span = Span::new(0, 0);
        // nominal Point = {x: Number, y: Number}
        let repr = Type::object([("x", Type::Number), ("y", Type::Number)]);
        let point = declare_nominal(&mut state, "Point", repr);
        // A user-introduced value of structurally-equivalent shape is a
        // *closed* row — it must not collapse into the brand.
        let value = Type::object([("x", Type::Number), ("y", Type::Number)]);
        assert!(state.unify(span, &point, &value).is_err());
        assert!(state.unify(span, &value, &point).is_err());
    }

    #[test]
    fn nominal_open_row_constraint_with_wrong_field_type_fails() {
        let mut state = InferState::new();
        let span = Span::new(0, 0);
        let repr = Type::object([("x", Type::Number), ("y", Type::Number)]);
        let point = declare_nominal(&mut state, "Point", repr);
        // Field name matches but type disagrees — unrolling exposes the
        // mismatch through the structural unification.
        let tail = state.fresh_flex();
        let constraint = Type::object_open([("x", Type::String)], tail);
        assert!(state.unify(span, &point, &constraint).is_err());
    }

    #[test]
    fn nominal_open_row_missing_field_fails() {
        let mut state = InferState::new();
        let span = Span::new(0, 0);
        let repr = Type::object([("x", Type::Number)]);
        let point = declare_nominal(&mut state, "Point", repr);
        // Demanding a property the instance row doesn't have still fails:
        // unrolling produces a closed `{x: Number}` which can't satisfy
        // `{missing: T | _}`.
        let tail = state.fresh_flex();
        let constraint = Type::object_open([("missing", Type::Number)], tail);
        assert!(state.unify(span, &point, &constraint).is_err());
    }
}
