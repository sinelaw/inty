//! Rémy levels (OCaml's): which variables a generalisation may quantify,
//! known from the variables themselves instead of a walk over the
//! environment.
//!
//! Every type and presence variable has a level, the depth of the
//! generalisation points (a generalised `let`, a function group, a class
//! group) around the place it was made at; a named type's body has one
//! too. The invariant is that whatever the environment (or anything else
//! still live past a generalisation, such as an importer's bindings)
//! reaches is at the current level or shallower: a variable made inside a
//! generalisation point is deeper than the environment outside it until
//! something the environment reaches is bound to (or unified with) a type
//! mentioning it, and binding lowers every variable the bound type
//! reaches to the bound variable's level ([`InferState::lower_levels`]).
//! So at a generalisation at level `L`, a variable deeper than `L` is one
//! the environment doesn't reach.
//!
//! The walk that lowers levels stops at a bound variable, or a named
//! type, already at the target level or shallower (`Resolution::Bound`'s
//! level bounds what its type reaches), as OCaml's stops at a node of a
//! low enough level: each binding is walked at most once per level it is
//! lowered through. Nothing is written out.
//!
//! The levels are trail-logged with the bindings (`VarTable`), so a
//! speculative unification rolled back restores them too.

use super::state::InferState;
use super::var_table::{Level, VarTable, GENERIC_LEVEL};
use crate::fxhash::{HashMap, HashSet};
use crate::types::subst::Subst;
use crate::types::{PVarName, Presence, RowTail, TVarName, Type, TypeDef, TypeId, TypeScheme};
use std::sync::Arc;

/// Variables a lowering walk leaves alone: a scheme's quantified ones,
/// or a named type's parameters (bound by the scheme or the definition,
/// not free).
#[derive(Default)]
struct Bound {
    /// The roots of their classes: a type may hold one through a variable
    /// linked to it.
    vars: HashSet<crate::types::TVarId>,
    pvars: HashSet<PVarName>,
    /// Whether this is a named type's body: its parameters are left alone
    /// where reached through a binding too (what the body reaches is
    /// counted less its parameters), and its bindings deeper than the
    /// target are gone through rather than lowered, its generic part (a
    /// class's template, `brand_class_factory`) included. A scheme's
    /// quantified variables (`lower_scheme_levels`) are left alone only
    /// where met: its generic part, which reaches them, isn't lowered.
    through_bindings: bool,
}

/// The roots of `vars`' classes.
fn roots(table: &mut VarTable, vars: &[TVarName]) -> HashSet<crate::types::TVarId> {
    vars.iter()
        .filter_map(|v| table.find_if_present(v.id()))
        .collect()
}

/// One lowering walk: every free variable reached is lowered to `level`.
struct Lowering<'s> {
    table: &'s mut VarTable,
    subst: &'s Subst,
    named: &'s HashMap<TypeId, TypeDef>,
    class_params: &'s HashMap<TypeId, Vec<TVarName>>,
    level: Level,
    /// Bindings and named bodies still to be walked, each with what it
    /// leaves alone.
    work: Vec<(Work<'s>, Arc<Bound>)>,
    /// The bindings gone through without being lowered (see `var`).
    visited: HashSet<crate::types::TVarId>,
    /// Whether what is lowered is now live (bound into a variable, or
    /// held by an environment): it must reach nothing generic, which is
    /// a scheme's own (checked in debug builds). A scheme's own type, or
    /// what a rule at a generalisation lowers, may.
    live: bool,
}

enum Work<'s> {
    Binding(Arc<Type>),
    Body(&'s Type),
}

impl<'s> Lowering<'s> {
    fn run(&mut self) {
        while let Some((item, bound)) = self.work.pop() {
            match item {
                Work::Binding(ty) => self.ty(&ty, &bound),
                Work::Body(body) => self.ty(body, &bound),
            }
        }
    }

    fn var(&mut self, v: &TVarName, bound: &Arc<Bound>) {
        // A skolem is never bound nor quantified, but its level still
        // says whether the environment reaches it (which fixes what a
        // constraint on it determines).
        let Some(root) = self.table.find_if_present(v.id()) else {
            return;
        };
        // What a scheme quantifies is never lowered: it is no one's but
        // the scheme's, and instantiating the scheme copies it. Something
        // live holding it would be a scheme's type used without being
        // instantiated. (A class's body has a generic part of its own, its
        // template over its parameters, which unrolling copies: reached
        // in the body, through its parameters' `Bound`, it is the body's.)
        if self.table.root_level(root) == GENERIC_LEVEL {
            debug_assert!(
                !self.live || bound.through_bindings,
                "{v:?} is a scheme's own (generic), and a live type reaches it"
            );
            // A class body's template is its own, but what it shares (a
            // variable it doesn't copy: one the class captured from an
            // enclosing function) is the body's, as fixed as the rest of
            // it: the template's bindings are gone through, not lowered.
            if bound.through_bindings {
                if let Some((ty, _)) = self.table.bound_at(root) {
                    if self.visited.insert(root) {
                        self.work.push((Work::Binding(ty), bound.clone()));
                    }
                }
            }
            return;
        }
        if bound.vars.contains(&root) {
            // Left alone; but a parameter can be bound (a class's
            // receiver tail), and what its binding reaches is the body's
            // (the parameters are taken out of what the body reaches, not
            // cut off from it).
            if bound.through_bindings {
                if let Some((ty, level)) = self.table.bound_at(root) {
                    if level > self.level && self.visited.insert(root) {
                        self.work.push((Work::Binding(ty), bound.clone()));
                    }
                }
            }
            return;
        }
        if !bound.through_bindings || (bound.vars.is_empty() && bound.pvars.is_empty()) {
            if let Some((ty, _)) = self.table.lower_root(root, self.level) {
                self.work
                    .push((Work::Binding(ty), Arc::new(Bound::default())));
            }
            return;
        }
        // Inside a type with variables left alone (a body's parameters,
        // which may be bound: a class's receiver tails), a binding deeper
        // than the target is gone through, not lowered: what it reaches
        // isn't all lowered (its parameters aren't), so its level can't
        // say it is. (Each once: bindings can cycle.)
        match self.table.bound_at(root) {
            Some((_, level)) if level <= self.level => {}
            Some((ty, _)) => {
                if self.visited.insert(root) {
                    self.work.push((Work::Binding(ty), bound.clone()));
                }
            }
            None => {
                self.table.lower_root(root, self.level);
            }
        }
    }

    fn presence(&mut self, p: &Presence, bound: &Bound) {
        if let Presence::Var(v) = p {
            if bound.pvars.contains(v) {
                return;
            }
        }
        if let Presence::Var(v) = self.subst.resolve_presence(p) {
            if self.table.presence_level(v.id()) != GENERIC_LEVEL {
                self.table.lower_presence(v.id(), self.level);
            }
        }
    }

    fn named(&mut self, id: TypeId, args: &[Type], bound: &Arc<Bound>) {
        for a in args {
            self.ty(a, bound);
        }
        // A generic class written without its arguments (its group's
        // one instance of it: `complete_class_args`) is at its
        // parameters, which are then reached.
        if let Some(params) = self.class_params.get(&id) {
            for p in params.iter().skip(args.len()) {
                self.var(p, bound);
            }
        }
        let named = self.named;
        let Some(def) = named.get(&id) else {
            return;
        };
        if self.table.lower_named(id, self.level) {
            let params = Bound {
                vars: roots(self.table, &def.params),
                pvars: HashSet::default(),
                through_bindings: true,
            };
            self.work.push((Work::Body(&def.body), Arc::new(params)));
        }
    }

    fn ty(&mut self, ty: &Type, bound: &Arc<Bound>) {
        match ty {
            Type::Var(v) => self.var(v, bound),
            Type::Row(row) => {
                for e in row.props.values() {
                    for p in e.presences() {
                        self.presence(p, bound);
                    }
                    self.ty(&e.ty, bound);
                }
                match &row.tail {
                    RowTail::Closed => {}
                    RowTail::Open(v) => self.var(v, bound),
                    RowTail::Recursive(id, args) => self.named(*id, args, bound),
                }
            }
            Type::Func {
                this_type,
                params,
                ret,
            } => {
                if let Some(t) = this_type {
                    self.ty(t, bound);
                }
                for p in params {
                    self.presence(&p.presence, bound);
                    self.ty(&p.ty, bound);
                }
                self.ty(ret, bound);
            }
            Type::Array(t) | Type::Maybe(_, t) | Type::Promise(t) | Type::Map(t) => {
                self.ty(t, bound)
            }
            Type::Tuple(ts) | Type::Union(ts) => {
                for t in ts {
                    self.ty(t, bound);
                }
            }
            Type::Named(id, args) => self.named(*id, args, bound),
            // A module's exports' free variables, less each export's own
            // (generic: see `InferState::module_free`).
            Type::Module(_) => {
                for v in ty.free_vars() {
                    let generic = self
                        .table
                        .find_if_present(v.id())
                        .is_some_and(|root| self.table.root_level(root) == GENERIC_LEVEL);
                    if !generic {
                        self.var(&v, bound);
                    }
                }
                for p in ty.free_pvars() {
                    self.presence(&Presence::Var(p), bound);
                }
            }
            Type::Number
            | Type::String
            | Type::Boolean
            | Type::Undefined
            | Type::Null
            | Type::Regex
            | Type::NewTarget
            | Type::ArrowThis
            | Type::Literal(_)
            | Type::TypedArray(_)
            | Type::Error => {}
        }
    }
}

/// What a type reaches deeper than a level (see
/// [`InferState::deep_reach`]): the candidates of a generalisation at that
/// level, found through the bindings, not by writing the type out.
#[derive(Default, Debug)]
pub(crate) struct DeepReach {
    /// Free type variables (their roots), in order of id.
    pub(crate) vars: Vec<TVarName>,
    /// Free presence variables, in order of id.
    pub(crate) pvars: Vec<PVarName>,
    /// The named types reached on the way (their bodies aren't walked).
    pub(crate) named: Vec<TypeId>,
}

/// What a generalisation at `level` holds fixed: a variable or presence
/// at its level or shallower (after `lower_fixed_at_generalisation`).
pub(crate) struct GenFixed {
    level: Level,
}

impl GenFixed {
    pub(crate) fn new(level: Level) -> Self {
        GenFixed { level }
    }

    /// The generalisation's level.
    pub(crate) fn level(&self) -> Level {
        self.level
    }

    /// Whether type variable `v` (free) is fixed.
    pub(crate) fn var(&self, state: &InferState, v: &TVarName) -> bool {
        state.fixed_at(v, self.level)
    }

    /// Whether presence variable `p` (free) is fixed.
    pub(crate) fn pvar(&self, state: &InferState, p: &PVarName) -> bool {
        state.presence_var_level(p).is_none_or(|l| l <= self.level)
    }
}

impl InferState {
    /// A module namespace's free variables and presences, less each
    /// export's own. Its exports are schemes, with bodies that are graphs
    /// as any scheme's: what one quantifies (its generic part) is the
    /// export's, copied by each access to it (`ns.f`), and nothing else
    /// reaches it. (A namespace is bound by an import, at a module's top
    /// level, so a generic variable in it is never an enclosing scheme's.)
    pub(crate) fn module_free(&self, ty: &Type) -> (Vec<TVarName>, Vec<PVarName>) {
        let vars = ty
            .free_vars()
            .into_iter()
            .filter(|v| {
                self.var_table
                    .root_of(v.id())
                    .is_none_or(|root| self.var_table.root_level(root) != GENERIC_LEVEL)
            })
            .collect();
        let pvars = ty
            .free_pvars()
            .into_iter()
            .filter(
                |p| match self.main_subst.resolve_presence(&Presence::Var(p.clone())) {
                    Presence::Var(q) => self.var_table.presence_level(q.id()) != GENERIC_LEVEL,
                    _ => true,
                },
            )
            .collect();
        (vars, pvars)
    }

    /// What `types` reach deeper than `level`: the free variables (and
    /// presences, and named types) a generalisation at `level` may
    /// quantify, found through bindings as a graph (a binding at `level`
    /// or shallower reaches nothing deeper: the walk stops there). A
    /// generic class written without its arguments stands for it at its
    /// parameters (`complete_class_args`).
    pub(crate) fn deep_reach(&mut self, types: &[&Type], level: Level) -> DeepReach {
        let mut vars: HashSet<crate::types::TVarId> = HashSet::default();
        let mut pvars: HashSet<PVarName> = HashSet::default();
        let mut named: HashSet<TypeId> = HashSet::default();
        let mut visited: HashSet<crate::types::TVarId> = HashSet::default();
        let mut work: Vec<Arc<Type>> = types.iter().map(|t| Arc::new((*t).clone())).collect();
        // (A generic one, a scheme's, is deeper than any level: a type
        // generalised again, as a polymorphic annotation's is once its
        // initialiser is checked, quantifies it again.)
        let deep = |l: Level| l > level;
        while let Some(ty) = work.pop() {
            let mut stack: Vec<&Type> = vec![&ty];
            let mut found: Vec<TVarName> = Vec::new();
            while let Some(t) = stack.pop() {
                match t {
                    Type::Var(v) => found.push(v.clone()),
                    Type::Row(row) => {
                        for e in row.props.values() {
                            for p in e.presences() {
                                if let Presence::Var(q) = self.main_subst.resolve_presence(p) {
                                    if q.is_flex() && deep(self.var_table.presence_level(q.id())) {
                                        pvars.insert(q);
                                    }
                                }
                            }
                            stack.push(&e.ty);
                        }
                        match &row.tail {
                            RowTail::Closed => {}
                            RowTail::Open(v) => found.push(v.clone()),
                            RowTail::Recursive(id, args) => {
                                named.insert(*id);
                                stack.extend(args.iter());
                                if let Some(params) = self.class_params.get(id) {
                                    found.extend(params.iter().skip(args.len()).cloned());
                                }
                            }
                        }
                    }
                    Type::Func {
                        this_type,
                        params,
                        ret,
                    } => {
                        stack.extend(this_type.as_deref());
                        for p in params {
                            if let Presence::Var(q) = self.main_subst.resolve_presence(&p.presence)
                            {
                                if q.is_flex() && deep(self.var_table.presence_level(q.id())) {
                                    pvars.insert(q);
                                }
                            }
                            stack.push(&p.ty);
                        }
                        stack.push(ret);
                    }
                    Type::Array(t) | Type::Maybe(_, t) | Type::Promise(t) | Type::Map(t) => {
                        stack.push(t)
                    }
                    Type::Tuple(ts) | Type::Union(ts) => stack.extend(ts.iter()),
                    Type::Named(id, args) => {
                        named.insert(*id);
                        stack.extend(args.iter());
                        if let Some(params) = self.class_params.get(id) {
                            found.extend(params.iter().skip(args.len()).cloned());
                        }
                    }
                    // Less each export's own (`module_free`).
                    Type::Module(_) => {
                        let (vs, ps) = self.module_free(t);
                        found.extend(vs);
                        for q in ps {
                            if let Presence::Var(q) =
                                self.main_subst.resolve_presence(&Presence::Var(q))
                            {
                                if q.is_flex() && deep(self.var_table.presence_level(q.id())) {
                                    pvars.insert(q);
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
            for v in found {
                if !v.is_flex() {
                    continue;
                }
                let Some(root) = self.var_table.find_if_present(v.id()) else {
                    continue;
                };
                match self.var_table.bound_at(root) {
                    Some((bound, l)) => {
                        if deep(l) && visited.insert(root) {
                            work.push(bound);
                        }
                    }
                    None => {
                        if deep(self.var_table.root_level(root)) {
                            vars.insert(root);
                        }
                    }
                }
            }
        }
        let mut vars: Vec<TVarName> = vars.into_iter().map(TVarName::Flex).collect();
        vars.sort_by_key(|v| v.id());
        let mut pvars: Vec<PVarName> = pvars.into_iter().collect();
        pvars.sort_by_key(|p| p.id());
        let mut named: Vec<TypeId> = named.into_iter().collect();
        named.sort_unstable();
        DeepReach { vars, pvars, named }
    }

    /// The current level: how many generalisation points enclose what is
    /// being inferred.
    pub fn level(&self) -> Level {
        self.var_table.current_level()
    }

    /// Run `f` one level deeper: what it infers is what the
    /// generalisation after it may quantify. (A closure, so the level is
    /// left however `f` returns.)
    pub(crate) fn deeper<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        let outer = self.var_table.push_level();
        let result = f(self);
        self.var_table.pop_level(outer);
        result
    }

    /// `env` with `name` (under `key`) bound to `binding`, whose free part
    /// is lowered to the current level first: whatever an environment
    /// holds is at its level or shallower. (`rebind`, which declarations
    /// go through, does the same.)
    pub(crate) fn extend_env(
        &mut self,
        env: &crate::infer::TypeEnv,
        key: crate::infer::env::Key,
        name: &str,
        binding: crate::infer::env::Binding,
    ) -> crate::infer::TypeEnv {
        self.lower_scheme_levels(&binding.scheme, self.level());
        env.extend_key(key, name, binding)
    }

    /// `env` with the binding under `key` narrowed to `scheme`, lowered to
    /// the current level as [`Self::extend_env`] lowers a binding.
    pub(crate) fn narrow_env(
        &mut self,
        env: &crate::infer::TypeEnv,
        key: &crate::infer::env::Key,
        scheme: TypeScheme,
    ) -> crate::infer::TypeEnv {
        self.lower_scheme_levels(&scheme, self.level());
        env.narrow(key, scheme)
    }

    /// Lower every free variable `ty` reaches (through bindings, and the
    /// bodies of the named types it mentions) to `level`, if deeper.
    pub(crate) fn lower_levels(&mut self, ty: &Type, level: Level) {
        self.lower_levels_bound(ty, level, Bound::default(), true);
    }

    /// [`Self::lower_levels`] for what a rule at a generalisation fixes
    /// (a functional dependency, a pending `async` return): what a scheme
    /// already quantifies is left as it is.
    pub(crate) fn lower_fixed_levels(&mut self, ty: &Type, level: Level) {
        self.lower_levels_bound(ty, level, Bound::default(), false);
    }

    /// [`Self::lower_levels`] of what a scheme's type reaches besides its
    /// quantified variables.
    pub(crate) fn lower_scheme_levels(&mut self, scheme: &TypeScheme, level: Level) {
        if scheme.vars.is_empty() && scheme.pvars.is_empty() {
            return self.lower_levels(&scheme.body.ty, level);
        }
        let bound = Bound {
            vars: roots(&mut self.var_table, &scheme.vars),
            pvars: scheme.pvars.iter().cloned().collect(),
            through_bindings: false,
        };
        self.lower_levels_bound(&scheme.body.ty, level, bound, false);
    }

    fn lower_levels_bound(&mut self, ty: &Type, level: Level, bound: Bound, live: bool) {
        let mut walk = Lowering {
            table: &mut self.var_table,
            subst: &self.main_subst,
            named: &self.named_types,
            class_params: &self.class_params,
            level,
            work: Vec::new(),
            visited: HashSet::default(),
            live,
        };
        walk.ty(ty, &Arc::new(bound));
        walk.run();
    }

    /// Lower a presence variable's level (and that of the variable it
    /// resolves to) to `level`, if deeper.
    pub(crate) fn lower_presence_level(&mut self, p: &PVarName, level: Level) {
        if let Presence::Var(v) = self.main_subst.resolve_presence(&Presence::Var(p.clone())) {
            if self.var_table.presence_level(v.id()) != GENERIC_LEVEL {
                self.var_table.lower_presence(v.id(), level);
            }
        }
    }

    /// Lower named type `id`'s body (its free variables) to `level`, or,
    /// with `None`, to the level it has: after its body was defined or
    /// replaced. A type defined afresh gets the current level.
    /// (With a level, a body already at it or shallower isn't walked.)
    pub(crate) fn lower_named_body(&mut self, id: TypeId, level: Option<Level>) {
        let level = match level {
            Some(level) => {
                if !self.var_table.lower_named(id, level) {
                    return;
                }
                level
            }
            None => {
                let level = self
                    .var_table
                    .named_level(id)
                    .unwrap_or_else(|| self.level());
                self.var_table.lower_named(id, level);
                level
            }
        };
        let Some(def) = self.named_types.get(&id) else {
            return;
        };
        let bound = Bound {
            vars: roots(&mut self.var_table, &def.params),
            pvars: HashSet::default(),
            through_bindings: true,
        };
        let mut walk = Lowering {
            table: &mut self.var_table,
            subst: &self.main_subst,
            named: &self.named_types,
            class_params: &self.class_params,
            level,
            work: Vec::new(),
            visited: HashSet::default(),
            live: true,
        };
        walk.work.push((Work::Body(&def.body), Arc::new(bound)));
        walk.run();
    }

    /// A flex variable by its class's root (another variable stays as it
    /// is): the name every walk of the union-find table gives it.
    pub(crate) fn root_name(&self, v: &TVarName) -> TVarName {
        match v {
            TVarName::Flex(id) => TVarName::Flex(self.var_table.root_of(*id).unwrap_or(*id)),
            other => other.clone(),
        }
    }

    /// The level of a type variable: its class's (a bound one's is its
    /// binding's). `None` for one never allocated.
    pub(crate) fn var_level(&self, v: &TVarName) -> Option<Level> {
        self.var_table.level_of(v.id())
    }

    /// Whether a variable is fixed at a generalisation at `level`: at it
    /// or shallower. (One never allocated, a builtin's, is fixed.)
    pub(crate) fn fixed_at(&self, v: &TVarName, level: Level) -> bool {
        self.var_level(v).is_none_or(|l| l <= level)
    }

    /// At a generalisation at the current level, before choosing what to
    /// quantify: lower to it what is fixed with what the environment
    /// reaches, though the levels don't say so yet.
    ///
    /// - The bodies of the named types `ty` mentions, or a pending
    ///   constraint reaches: instantiating a scheme doesn't copy them, so
    ///   a variable in one is shared by every instance.
    /// - What a pending constraint's functional dependencies determine
    ///   from types the environment fixes (`fd_determined`): a
    ///   property read off a fixed receiver is as fixed as the receiver.
    pub(crate) fn lower_fixed_at_generalisation(&mut self, ty: &Type) {
        let level = self.level();
        let reaches = self.pending_constraint_reaches();
        let mut named: Vec<TypeId> = self.deep_reach(&[ty], level).named;
        for r in reaches.iter().flat_map(|rs| rs.iter()) {
            named.extend(r.named.iter().copied());
        }
        named.sort_unstable();
        named.dedup();
        for id in named {
            self.lower_named_body(id, Some(level));
        }
        // (Lowering levels doesn't change the substitution, so the
        // constraints' reaches stay as they are.)
        loop {
            let mut lower_vars: Vec<TVarName> = Vec::new();
            let mut lower_pvars: Vec<PVarName> = Vec::new();
            for (c, rs) in self.pending_constraints.iter().zip(reaches.iter()) {
                for r in super::state::fd_determined(c.pred.class, rs, |v| self.fixed_at(v, level))
                {
                    // (What a scheme already quantifies, a peer's in a
                    // group, is the scheme's, and isn't lowered.)
                    let lowered = |l: Level| l > level && l != GENERIC_LEVEL;
                    lower_vars.extend(
                        r.vars
                            .iter()
                            .filter(|v| self.var_level(v).is_some_and(lowered))
                            .cloned(),
                    );
                    lower_pvars.extend(
                        r.pvars
                            .iter()
                            .filter(|p| self.presence_var_level(p).is_some_and(lowered))
                            .cloned(),
                    );
                }
            }
            if lower_vars.is_empty() && lower_pvars.is_empty() {
                break;
            }
            for v in lower_vars {
                self.lower_fixed_levels(&Type::Var(v), level);
            }
            for p in lower_pvars {
                self.lower_presence_level(&p, level);
            }
        }
    }

    /// The level of a presence variable, through what it is bound to.
    pub(crate) fn presence_var_level(&self, p: &PVarName) -> Option<Level> {
        match self.main_subst.resolve_presence(&Presence::Var(p.clone())) {
            Presence::Var(v) => Some(self.var_table.presence_level(v.id())),
            _ => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::span::Span;
    use crate::types::{FieldEntry, PropName, RowType};

    fn record(field: &str, ty: Type) -> Type {
        Type::Row(RowType::closed(
            [(PropName(field.to_string()), ty)].into_iter().collect(),
        ))
    }

    /// A variable made deeper and bound into a shallower one's type is at
    /// the shallower level: what the environment holds, its variables
    /// included, is never deeper than the environment.
    #[test]
    fn binding_lowers_what_the_type_reaches() {
        let mut state = InferState::new();
        let outer = state.fresh_flex();
        let (inner, innermost) = state.deeper(|s| {
            let inner = s.fresh_flex();
            let innermost = s.deeper(|s| s.fresh_flex());
            // `inner` bound to a type holding `innermost`.
            s.extend_subst(
                Span::default(),
                inner.clone(),
                record("x", Type::Var(innermost.clone())),
            )
            .expect("binds");
            (inner, innermost)
        });
        assert_eq!(state.var_level(&innermost), Some(1));
        state
            .extend_subst(Span::default(), outer.clone(), Type::Var(inner.clone()))
            .expect("binds");
        assert_eq!(state.var_level(&inner), Some(0));
        assert_eq!(state.var_level(&innermost), Some(0));
    }

    /// A rolled-back unification restores the levels it lowered.
    #[test]
    fn a_rolled_back_binding_restores_levels() {
        let mut state = InferState::new();
        let outer = state.fresh_flex();
        let inner = state.deeper(|s| s.fresh_flex());
        let snap = state.snapshot_inference();
        state
            .extend_subst(
                Span::default(),
                outer.clone(),
                record("x", Type::Var(inner.clone())),
            )
            .expect("binds");
        assert_eq!(state.var_level(&inner), Some(0));
        state.restore_snapshot(snap);
        assert_eq!(state.var_level(&inner), Some(1));
    }

    /// A presence variable bound to another lowers it; a named type's
    /// body is lowered with the type, its parameters left alone.
    #[test]
    fn presences_and_named_bodies_are_lowered() {
        let mut state = InferState::new();
        let shallow = state.fresh_pvar();
        let (deep, param, free) =
            state.deeper(|s| (s.fresh_pvar(), s.fresh_flex(), s.fresh_flex()));
        state
            .extend_subst_presence(Span::default(), shallow, Presence::Var(deep.clone()))
            .expect("binds");
        assert_eq!(state.presence_var_level(&deep), Some(0));

        let id = state.fresh_type_id();
        let body = Type::Row(RowType {
            props: [
                (
                    PropName("p".into()),
                    FieldEntry::pre(Type::Var(param.clone())),
                ),
                (
                    PropName("f".into()),
                    FieldEntry::pre(Type::Var(free.clone())),
                ),
            ]
            .into_iter()
            .collect(),
            tail: RowTail::Closed,
        });
        state.deeper(|s| s.register_named_type(TypeDef::recursive(id, vec![param.clone()], body)));
        assert_eq!(state.var_table.named_level(id), Some(1));
        state.lower_levels(&Type::Named(id, vec![Type::Number]), 0);
        assert_eq!(state.var_table.named_level(id), Some(0));
        assert_eq!(state.var_level(&free), Some(0));
        assert_eq!(state.var_level(&param), Some(1));
    }

    /// A scheme bound in the environment has its free part lowered to the
    /// environment's level, its quantified variables left alone.
    #[test]
    fn a_bound_scheme_keeps_its_quantified_variables_deeper() {
        let mut state = InferState::new();
        let (q, f) = state.deeper(|s| (s.fresh_flex(), s.fresh_flex()));
        let scheme = TypeScheme::poly(
            vec![q.clone()],
            Type::Tuple(vec![Type::Var(q.clone()), Type::Var(f.clone())]),
        );
        state.lower_scheme_levels(&scheme, 0);
        assert_eq!(state.var_level(&q), Some(1));
        assert_eq!(state.var_level(&f), Some(0));
    }
}
