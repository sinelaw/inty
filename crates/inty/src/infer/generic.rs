//! The generic part of a scheme (OCaml's `generic_level`): what a
//! generalisation quantifies, and what instantiating the scheme copies.
//!
//! A generalisation at level `L` quantifies variables deeper than `L`
//! (see `levels.rs`). It then marks them, and every binding whose type
//! reaches one, with [`GENERIC_LEVEL`]: those are the scheme's own.
//! Everything else the scheme's type reaches is shared with the rest of
//! the program (what the environment fixes), and stays so.
//!
//! Instantiating copies exactly the generic part: a quantified variable
//! becomes a fresh one, a generic binding a fresh variable bound to the
//! copy of its type (memoised by variable, so a type shared within the
//! scheme stays shared in the copy, and a cycle of bindings is copied as
//! a cycle), and anything else is the scheme's own type, shared. So a
//! binding that reaches a quantified variable (where a written-out type
//! cut a cycle) is copied with it, rather than shared by every instance
//! while the variable it reaches is not: each instance is the scheme's
//! type at fresh variables, whole.
//!
//! Generic cells are never lowered (`levels.rs`): nothing live holds them,
//! only the scheme, whose instances are copies.

use super::state::InferState;
use super::var_table::{Level, GENERIC_LEVEL};
use crate::fxhash::{HashMap, HashSet};
use crate::span::Span;
use crate::types::subst::ApplySubstGuard;
use crate::types::{
    FieldEntry, FuncParam, PVarName, Presence, RowTail, RowType, TVarId, TVarName, Type, TypePred,
    TypeScheme,
};
use std::sync::Arc;

impl InferState {
    /// Mark what a generalisation at `level` quantifies, and every binding
    /// deeper than `level` reaching it from `types` (the scheme's type and
    /// its predicates' types), generic.
    pub(crate) fn mark_generic(
        &mut self,
        types: &[&Type],
        vars: &[TVarName],
        pvars: &[PVarName],
        level: Level,
    ) {
        for v in vars {
            if let Some(root) = self.var_table.find_if_present(v.id()) {
                self.var_table.mark_generic(root);
            }
        }
        for p in pvars {
            if let Presence::Var(q) = self.main_subst.resolve_presence(&Presence::Var(p.clone())) {
                self.var_table.mark_presence_generic(q.id());
            }
        }
        // The bindings deeper than `level` the types reach (one shallower
        // reaches nothing deeper), each with the bindings its own type
        // mentions, and whether it mentions a generic variable itself.
        let mut walk = GenericWalk::default();
        for ty in types {
            walk.ty(self, ty, None, level);
        }
        while let Some((cell, ty)) = walk.work.pop() {
            walk.ty(self, &ty, Some(cell), level);
        }
        // A binding reaching a generic one, or a generic variable, is
        // generic: from those that mention one directly, back along what
        // mentions them.
        let mut mentioned_by: HashMap<TVarId, Vec<TVarId>> = HashMap::default();
        for (cell, mentions) in &walk.mentions {
            for m in mentions {
                mentioned_by.entry(*m).or_default().push(*cell);
            }
        }
        let mut generic: Vec<TVarId> = walk.direct.iter().copied().collect();
        let mut marked: HashSet<TVarId> = walk.direct.clone();
        while let Some(cell) = generic.pop() {
            for by in mentioned_by.get(&cell).into_iter().flatten() {
                if marked.insert(*by) {
                    generic.push(*by);
                }
            }
        }
        let mut marked: Vec<TVarId> = marked.into_iter().collect();
        marked.sort_unstable();
        for cell in marked {
            self.var_table.mark_generic(cell);
        }
    }

    /// Mark what `scheme` quantifies, and what reaches it, generic, at
    /// the current level's generalisation.
    pub(crate) fn mark_scheme_generic(&mut self, scheme: &TypeScheme) {
        if scheme.is_mono() {
            return;
        }
        let mut types: Vec<&Type> = vec![&scheme.body.ty];
        types.extend(scheme.body.preds.iter().flat_map(|p| p.types.iter()));
        let level = self.level();
        self.mark_generic(&types, &scheme.vars, &scheme.pvars, level);
    }

    /// Instantiate `scheme` (copy its generic part, see the module
    /// docs): its type, which fresh type replaced each quantified
    /// variable (in order), and its predicates at the copy. With
    /// `skolem`, quantified variables become skolems (rigid), as for
    /// checking against the scheme.
    pub(crate) fn copy_scheme(
        &mut self,
        scheme: &TypeScheme,
        skolem: bool,
    ) -> (Type, Vec<(TVarName, Type)>, Vec<TypePred>) {
        let mut copy = SchemeCopy {
            skolem,
            names: HashMap::default(),
            roots: HashMap::default(),
            presences: HashMap::default(),
            quantified_pvars: scheme.pvars.iter().cloned().collect(),
        };
        // The quantified variables first, in order, so each instance's
        // fresh variables are numbered as they were.
        let mut instantiation = Vec::with_capacity(scheme.vars.len());
        for var in &scheme.vars {
            let fresh = copy.fresh_var(self);
            instantiation.push((var.clone(), fresh.clone()));
            copy.names.insert(var.clone(), fresh.clone());
            if let Some(root) = self.var_table.find_if_present(var.id()) {
                copy.roots.insert(root, fresh);
            }
        }
        for pvar in &scheme.pvars {
            let fresh = copy.fresh_presence(self);
            if self.never_absent.contains(&pvar.id()) {
                self.never_absent.insert(fresh.id());
            }
            copy.presences.insert(pvar.clone(), fresh);
        }
        let preds = scheme
            .body
            .preds
            .iter()
            .map(|p| TypePred {
                class: p.class,
                types: p.types.iter().map(|t| copy.ty(self, t)).collect(),
                origin: p.origin,
                literal_args: p.literal_args.clone(),
                literal: p.literal.clone(),
                stored: p.stored,
            })
            .collect();
        let ty = copy.ty(self, &scheme.body.ty);
        (ty, instantiation, preds)
    }
}

impl InferState {
    /// A named type's body `body` at its parameters `params` replaced by
    /// `args` (`unroll_named`): a copy of its generic part (a class's
    /// body is marked generic over its parameters when it is branded,
    /// `brand_class_factory`), as instantiating a scheme copies its own,
    /// with the arguments where it has fresh variables. What isn't generic
    /// is shared, as a body written out shared what its bindings reached.
    pub(crate) fn copy_named_body(
        &mut self,
        body: &Type,
        params: &[TVarName],
        args: &[Type],
    ) -> Type {
        let mut copy = SchemeCopy {
            skolem: false,
            names: HashMap::default(),
            roots: HashMap::default(),
            presences: HashMap::default(),
            quantified_pvars: HashSet::default(),
        };
        // (A parameter given no argument, a generic class written without
        // them, is itself: `complete_class_args`.)
        for (i, param) in params.iter().enumerate() {
            let arg = args
                .get(i)
                .cloned()
                .unwrap_or_else(|| Type::Var(param.clone()));
            copy.names.insert(param.clone(), arg.clone());
            if let Some(root) = self.var_table.find_if_present(param.id()) {
                copy.roots.insert(root, arg);
            }
        }
        copy.ty(self, body)
    }
}

/// The walk of [`InferState::mark_generic`].
#[derive(Default)]
struct GenericWalk {
    /// The bindings met, by root, and the bindings their types mention.
    mentions: HashMap<TVarId, HashSet<TVarId>>,
    /// The bindings whose type mentions a generic variable (or
    /// presence) itself.
    direct: HashSet<TVarId>,
    /// Bindings still to be walked.
    work: Vec<(TVarId, Arc<Type>)>,
}

impl GenericWalk {
    fn var(&mut self, state: &mut InferState, v: &TVarName, owner: Option<TVarId>, level: Level) {
        let Some(root) = state.var_table.find_if_present(v.id()) else {
            return;
        };
        match state.var_table.bound_at(root) {
            // A binding at the generalisation's level or shallower
            // reaches nothing deeper; a generic one is generic already.
            Some((ty, l)) if l > level => {
                if let Some(owner) = owner {
                    self.mentions.entry(owner).or_default().insert(root);
                }
                if l == GENERIC_LEVEL {
                    self.direct.insert(root);
                }
                if let std::collections::hash_map::Entry::Vacant(e) = self.mentions.entry(root) {
                    e.insert(HashSet::default());
                    self.work.push((root, ty));
                }
            }
            Some(_) => {}
            None => {
                if state.var_table.root_level(root) == GENERIC_LEVEL {
                    if let Some(owner) = owner {
                        self.direct.insert(owner);
                    }
                }
            }
        }
    }

    fn presence(&mut self, state: &InferState, p: &Presence, owner: Option<TVarId>) {
        if let (Some(owner), Presence::Var(v)) = (owner, state.main_subst.resolve_presence(p)) {
            if state.var_table.presence_level(v.id()) == GENERIC_LEVEL {
                self.direct.insert(owner);
            }
        }
    }

    fn ty(&mut self, state: &mut InferState, ty: &Type, owner: Option<TVarId>, level: Level) {
        match ty {
            Type::Var(v) => self.var(state, v, owner, level),
            Type::Row(row) => {
                for e in row.props.values() {
                    for p in e.presences() {
                        self.presence(state, p, owner);
                    }
                    self.ty(state, &e.ty, owner, level);
                }
                match &row.tail {
                    RowTail::Closed => {}
                    RowTail::Open(v) => self.var(state, v, owner, level),
                    RowTail::Recursive(id, args) => self.named(state, *id, args, owner, level),
                }
            }
            Type::Func {
                this_type,
                params,
                ret,
            } => {
                if let Some(t) = this_type {
                    self.ty(state, t, owner, level);
                }
                for p in params {
                    self.presence(state, &p.presence, owner);
                    self.ty(state, &p.ty, owner, level);
                }
                self.ty(state, ret, owner, level);
            }
            Type::Array(t) | Type::Maybe(_, t) | Type::Promise(t) | Type::Map(t) => {
                self.ty(state, t, owner, level)
            }
            Type::Tuple(ts) | Type::Union(ts) => {
                for t in ts {
                    self.ty(state, t, owner, level);
                }
            }
            Type::Named(id, args) => self.named(state, *id, args, owner, level),
            // Less each export's own (`module_free`): an export's
            // generic part is its scheme's, not the one being marked.
            Type::Module(_) => {
                let (vars, pvars) = state.module_free(ty);
                for v in vars {
                    self.var(state, &v, owner, level);
                }
                for p in pvars {
                    self.presence(state, &Presence::Var(p), owner);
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

    /// A named type's arguments; a generic class written without its
    /// arguments stands for it at its parameters (`complete_class_args`).
    /// Its body is no scheme's: its variables are fixed (`levels.rs`).
    fn named(
        &mut self,
        state: &mut InferState,
        id: crate::types::TypeId,
        args: &[Type],
        owner: Option<TVarId>,
        level: Level,
    ) {
        for a in args {
            self.ty(state, a, owner, level);
        }
        let missing: Vec<TVarName> = state
            .class_params
            .get(&id)
            .map(|params| params.iter().skip(args.len()).cloned().collect())
            .unwrap_or_default();
        for p in missing {
            self.var(state, &p, owner, level);
        }
    }
}

/// One instantiation (see [`InferState::copy_scheme`]).
struct SchemeCopy {
    skolem: bool,
    /// What each quantified variable, by name, became.
    names: HashMap<TVarName, Type>,
    /// What each generic root (a quantified variable's, or a generic
    /// binding's) became: a fresh variable, bound for a binding.
    roots: HashMap<TVarId, Type>,
    /// What each quantified (or generic) presence variable became.
    presences: HashMap<PVarName, PVarName>,
    quantified_pvars: HashSet<PVarName>,
}

impl SchemeCopy {
    fn fresh_var(&self, state: &mut InferState) -> Type {
        Type::Var(if self.skolem {
            state.fresh_skolem()
        } else {
            state.fresh_flex()
        })
    }

    fn fresh_presence(&self, state: &mut InferState) -> PVarName {
        if self.skolem {
            state.fresh_pvar_skolem()
        } else {
            state.fresh_pvar()
        }
    }

    fn var(&mut self, state: &mut InferState, v: &TVarName) -> Type {
        if let Some(t) = self.names.get(v) {
            return t.clone();
        }
        let Some(root) = state.var_table.find_if_present(v.id()) else {
            return Type::Var(v.clone());
        };
        if let Some(t) = self.roots.get(&root) {
            return t.clone();
        }
        match state.var_table.bound_at(root) {
            // A generic binding: a fresh variable bound to its type's
            // copy, made known before the copy (a cycle comes back to it).
            Some((ty, GENERIC_LEVEL)) => {
                let fresh = state.fresh_flex();
                self.roots.insert(root, Type::Var(fresh.clone()));
                let copied = self.ty(state, &ty);
                state
                    .extend_subst(Span::default(), fresh.clone(), copied)
                    .expect("a fresh variable binds");
                Type::Var(fresh)
            }
            Some(_) => Type::Var(v.clone()),
            // A generic variable the scheme doesn't list (one a peer of
            // its group quantified, reached through what they share) is
            // the scheme's as much.
            None if state.var_table.root_level(root) == GENERIC_LEVEL => {
                let fresh = self.fresh_var(state);
                self.roots.insert(root, fresh.clone());
                fresh
            }
            None => Type::Var(v.clone()),
        }
    }

    fn presence(&mut self, state: &mut InferState, p: &Presence) -> Presence {
        let Presence::Var(v) = p else {
            return p.clone();
        };
        if let Some(q) = self.presences.get(v) {
            return Presence::Var(q.clone());
        }
        if self.quantified_pvars.contains(v) {
            let fresh = self.fresh_presence(state);
            if state.never_absent.contains(&v.id()) {
                state.never_absent.insert(fresh.id());
            }
            self.presences.insert(v.clone(), fresh.clone());
            return Presence::Var(fresh);
        }
        match state.main_subst.resolve_presence(p) {
            Presence::Var(q) if state.var_table.presence_level(q.id()) == GENERIC_LEVEL => {
                let fresh = self.fresh_presence(state);
                if state.never_absent.contains(&q.id()) || state.never_absent.contains(&v.id()) {
                    state.never_absent.insert(fresh.id());
                }
                self.presences.insert(q.clone(), fresh.clone());
                self.presences.insert(v.clone(), fresh.clone());
                Presence::Var(fresh)
            }
            _ => p.clone(),
        }
    }

    fn ty(&mut self, state: &mut InferState, ty: &Type) -> Type {
        // As deep as substitution goes (past it, an error, which the
        // driver reports).
        let Some(_guard) = ApplySubstGuard::try_enter() else {
            return Type::Error;
        };
        match ty {
            Type::Var(v) => self.var(state, v),
            Type::Row(row) => {
                let props: std::collections::BTreeMap<_, _> = row
                    .props
                    .iter()
                    .map(|(k, e)| {
                        let entry = FieldEntry {
                            presence: self.presence(state, &e.presence),
                            ty: self.ty(state, &e.ty),
                            writable: self.presence(state, &e.writable),
                            own: self.presence(state, &e.own),
                        };
                        (k.clone(), entry)
                    })
                    .collect();
                let tail = match &row.tail {
                    RowTail::Closed => RowTail::Closed,
                    RowTail::Open(v) => match self.var(state, v) {
                        Type::Var(w) => RowTail::Open(w),
                        // (A variable copies to a variable.)
                        other => unreachable!("a row tail copied to {other:?}"),
                    },
                    RowTail::Recursive(id, args) => {
                        let args = self.named_args(state, *id, args);
                        RowTail::Recursive(*id, args)
                    }
                };
                Type::Row(RowType {
                    props: props.into(),
                    tail,
                })
            }
            Type::Func {
                this_type,
                params,
                ret,
            } => Type::Func {
                this_type: this_type.as_ref().map(|t| Box::new(self.ty(state, t))),
                params: params
                    .iter()
                    .map(|p| FuncParam {
                        presence: self.presence(state, &p.presence),
                        ty: self.ty(state, &p.ty),
                        name: p.name.clone(),
                    })
                    .collect(),
                ret: Box::new(self.ty(state, ret)),
            },
            Type::Array(t) => Type::Array(Box::new(self.ty(state, t))),
            Type::Maybe(z, t) => Type::Maybe(*z, Box::new(self.ty(state, t))),
            Type::Promise(t) => Type::Promise(Box::new(self.ty(state, t))),
            Type::Map(t) => Type::Map(Box::new(self.ty(state, t))),
            Type::Tuple(ts) => Type::Tuple(ts.iter().map(|t| self.ty(state, t)).collect()),
            Type::Union(ts) => {
                let members: Vec<Type> = ts.iter().map(|t| self.ty(state, t)).collect();
                Type::union(members)
            }
            Type::Named(id, args) => Type::Named(*id, self.named_args(state, *id, args)),
            // A module's exports are schemes of their own: what this one
            // quantifies is replaced in them, as substitution does. (What
            // an export quantifies is its own, copied by each access to
            // it, not by this copy: `module_free`.)
            Type::Module(_) => {
                let mut subst = crate::types::Subst::empty();
                let (vars, pvars) = state.module_free(ty);
                for v in vars {
                    let copied = self.var(state, &v);
                    if copied != Type::Var(v.clone()) {
                        subst.insert(v, copied);
                    }
                }
                for p in pvars {
                    let copied = self.presence(state, &Presence::Var(p.clone()));
                    if copied != Presence::Var(p.clone()) {
                        subst.insert_presence(p, copied);
                    }
                }
                subst.apply(ty)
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
            | Type::Error => ty.clone(),
        }
    }

    /// A named type's arguments copied (its body is no scheme's). A
    /// generic class written without its arguments (its group's one
    /// instance of it) is at its parameters, which are copied with the
    /// rest (as `complete_class_args` completes a type written out).
    fn named_args(
        &mut self,
        state: &mut InferState,
        id: crate::types::TypeId,
        args: &[Type],
    ) -> Vec<Type> {
        let mut copied: Vec<Type> = args.iter().map(|a| self.ty(state, a)).collect();
        let missing: Vec<TVarName> = state
            .class_params
            .get(&id)
            .map(|params| params.iter().skip(args.len()).cloned().collect())
            .unwrap_or_default();
        for p in missing {
            copied.push(self.var(state, &p));
        }
        copied
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::types::PropName;

    fn record(fields: &[(&str, Type)]) -> Type {
        Type::Row(RowType::closed(
            fields
                .iter()
                .map(|(k, t)| (PropName(k.to_string()), t.clone()))
                .collect(),
        ))
    }

    fn bound_to(state: &mut InferState, v: &Type) -> Type {
        let Type::Var(v) = state.zonk_head(v) else {
            return state.zonk_head(v);
        };
        Type::Var(v)
    }

    /// A binding a scheme's type holds that reaches a quantified variable
    /// (where a written-out type cut a cycle) is the scheme's: each
    /// instance has its own copy, at its own fresh variable.
    #[test]
    fn a_binding_reaching_a_quantified_variable_is_copied() {
        let mut state = InferState::new();
        let (q, b) = state.deeper(|s| (s.fresh_flex(), s.fresh_flex()));
        state
            .extend_subst(
                Span::default(),
                b.clone(),
                record(&[("x", Type::Var(q.clone()))]),
            )
            .expect("binds");
        let scheme = TypeScheme::poly(vec![q.clone()], Type::array(Type::Var(b.clone())));
        state.mark_scheme_generic(&scheme);
        assert_eq!(state.var_level(&b), Some(GENERIC_LEVEL));
        let one = state.instantiate(&scheme);
        let two = state.instantiate(&scheme);
        let field = |state: &mut InferState, t: &Type| -> Type {
            let Type::Array(elem) = t else {
                panic!("{t:?}")
            };
            let Type::Row(row) = state.zonk_head(elem) else {
                panic!()
            };
            row.props[&PropName("x".into())].ty.clone()
        };
        let (x1, x2) = (field(&mut state, &one), field(&mut state, &two));
        assert_ne!(x1, x2);
        assert_ne!(x1, Type::Var(q.clone()));
        state
            .unify(Span::default(), &x1, &Type::Number)
            .expect("unifies");
        assert!(
            matches!(state.zonk_head(&x2), Type::Var(_)),
            "the other instance is apart"
        );
        assert!(
            matches!(state.zonk_head(&Type::Var(q)), Type::Var(_)),
            "the scheme is apart"
        );
    }

    /// What a scheme's type shares with the environment (a binding at
    /// the generalisation's level, reaching nothing quantified) is shared
    /// by every instance, not copied.
    #[test]
    fn a_binding_the_environment_shares_is_shared() {
        let mut state = InferState::new();
        let (s, c) = (state.fresh_flex(), state.fresh_flex());
        state
            .extend_subst(Span::default(), c.clone(), record(&[("y", Type::Var(s))]))
            .expect("binds");
        let q = state.deeper(|st| st.fresh_flex());
        let scheme = TypeScheme::poly(
            vec![q.clone()],
            Type::Tuple(vec![Type::Var(q), Type::Var(c.clone())]),
        );
        state.mark_scheme_generic(&scheme);
        assert_eq!(state.var_level(&c), Some(0));
        let Type::Tuple(parts) = state.instantiate(&scheme) else {
            panic!()
        };
        assert_eq!(parts[1], Type::Var(c));
    }

    /// Within one instance, a binding met twice is copied once (sharing
    /// is kept), and a cycle of bindings is copied as a cycle.
    #[test]
    fn a_copy_keeps_sharing_and_cycles() {
        let mut state = InferState::new();
        let (q, b, t) = state.deeper(|s| (s.fresh_flex(), s.fresh_flex(), s.fresh_flex()));
        // b ↦ {x: q | t}, t ↦ {back: b}: a cycle through two bindings.
        state
            .extend_subst(
                Span::default(),
                b.clone(),
                Type::Row(RowType::open(
                    [(PropName("x".into()), Type::Var(q.clone()))]
                        .into_iter()
                        .collect(),
                    t.clone(),
                )),
            )
            .expect("binds");
        state
            .extend_subst(
                Span::default(),
                t.clone(),
                record(&[("back", Type::Var(b.clone()))]),
            )
            .expect("binds");
        let scheme = TypeScheme::poly(
            vec![q.clone()],
            Type::Tuple(vec![Type::Var(b.clone()), Type::Var(b.clone())]),
        );
        state.mark_scheme_generic(&scheme);
        assert_eq!(state.var_level(&t), Some(GENERIC_LEVEL));
        let Type::Tuple(parts) = state.instantiate(&scheme) else {
            panic!()
        };
        assert_eq!(parts[0], parts[1], "one copy of b");
        assert_ne!(parts[0], Type::Var(b.clone()));
        // The copy's tail's `back` is the copy itself.
        let Type::Row(row) = state.zonk_head(&parts[0]) else {
            panic!()
        };
        let RowTail::Open(tail) = &row.tail else {
            panic!()
        };
        let Type::Row(tail_row) = state.zonk_head(&Type::Var(tail.clone())) else {
            panic!()
        };
        let back = &tail_row.props[&PropName("back".into())].ty;
        assert_eq!(bound_to(&mut state, back), bound_to(&mut state, &parts[0]));
    }

    /// Marking is undone with the trail, as any level write.
    #[test]
    fn marking_is_rolled_back() {
        let mut state = InferState::new();
        let q = state.deeper(|s| s.fresh_flex());
        let snap = state.snapshot_inference();
        state.mark_scheme_generic(&TypeScheme::poly(vec![q.clone()], Type::Var(q.clone())));
        assert_eq!(state.var_level(&q), Some(GENERIC_LEVEL));
        state.restore_snapshot(snap);
        assert_eq!(state.var_level(&q), Some(1));
    }

    /// A scheme bound in an environment keeps what it quantifies generic:
    /// lowering what it shares with the environment leaves it alone.
    #[test]
    fn binding_a_scheme_leaves_its_generic_part() {
        let mut state = InferState::new();
        let (q, b) = state.deeper(|s| (s.fresh_flex(), s.fresh_flex()));
        state
            .extend_subst(
                Span::default(),
                b.clone(),
                record(&[("x", Type::Var(q.clone()))]),
            )
            .expect("binds");
        let scheme = TypeScheme::poly(vec![q.clone()], Type::Var(b.clone()));
        state.mark_scheme_generic(&scheme);
        state.lower_scheme_levels(&scheme, 0);
        assert_eq!(state.var_level(&q), Some(GENERIC_LEVEL));
        assert_eq!(state.var_level(&b), Some(GENERIC_LEVEL));
    }
}
