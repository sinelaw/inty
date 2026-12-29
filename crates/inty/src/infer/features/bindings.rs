//! Variable bindings: declarations, assignment, value restriction.

use crate::fxhash::HashSet;

use crate::ast::{AnnotationKind, AssignOp, Expr, PropDef, VarDeclarator, VarKind};
use crate::error::TypeError;
use crate::span::Span;
use crate::types::{PropName, TVarName, Type, TypePred, TypeScheme};

use super::super::env::{Mutability, TypeEnv};
use super::super::state::InferState;
use super::super::type_parser::parse_type_annotation_with_preds;
use super::super::InferResult;

/// If `lhs` is an assignment target whose binding resolves to a polymorphic
/// scheme, return that scheme. Used by `infer_assign` to drive a subsumption
/// check (skolemize-and-unify) on the RHS.
///
/// Returns `Some` for:
/// - `Expr::Ident` whose binding's scheme has bound type variables.
/// - `Expr::Member` `name.prop` where `name`'s scheme is polymorphic *and*
///   `prop`'s field type uses at least one of the scheme's bound variables —
///   in which case the field's polytype is the field type quantified over
///   exactly those variables.
///
/// Returns `None` for monomorphic targets (existing unification path is
/// sufficient) and for LHS shapes we don't model (computed members, deeply
/// nested members, etc.) — those fall back to the existing path.
fn lhs_polytype(state: &InferState, env: &TypeEnv, lhs: &Expr) -> Option<TypeScheme> {
    let scheme_of =
        |name: &str, span: Span| env.lookup_key(&state.key_of(span, name)).map(|b| &b.scheme);
    match lhs {
        Expr::Ident { name, span } => {
            let scheme = scheme_of(name, *span)?;
            if scheme.vars.is_empty() {
                None
            } else {
                Some(scheme.clone())
            }
        }
        Expr::Member { .. } => {
            // Walk the member chain to the root identifier, collecting the
            // property path in source order. Handles arbitrarily nested
            // LHSs like `obj.a.b.f = ...` so a polytype living several
            // levels deep can't slip past the subsumption check.
            let mut path: Vec<&str> = Vec::new();
            let mut cur = lhs;
            let (root_name, root_span) = loop {
                match cur {
                    Expr::Ident { name, span } => break (name, *span),
                    Expr::Member {
                        object, property, ..
                    } => {
                        path.push(property);
                        cur = object.as_ref();
                    }
                    _ => return None,
                }
            };
            path.reverse();

            let obj_scheme = scheme_of(root_name, root_span)?;
            if obj_scheme.vars.is_empty() {
                return None;
            }
            let mut cur_ty = &obj_scheme.body.ty;
            for prop in &path {
                let row = match cur_ty {
                    Type::Row(row) => row,
                    _ => return None,
                };
                let prop_key = PropName((*prop).to_string());
                cur_ty = &row.props.get(&prop_key)?.ty;
            }
            let field_ty = cur_ty.clone();
            let field_free = field_ty.free_vars();
            let mut field_vars: Vec<TVarName> = obj_scheme
                .vars
                .iter()
                .filter(|v| field_free.contains(v))
                .cloned()
                .collect();
            field_vars.sort_by_key(|v| v.id());
            if field_vars.is_empty() {
                return None;
            }
            let field_var_set: HashSet<TVarName> = field_vars.iter().cloned().collect();
            let preds: Vec<TypePred> = obj_scheme
                .body
                .preds
                .iter()
                .filter(|p| p.free_vars().iter().any(|v| field_var_set.contains(v)))
                .cloned()
                .collect();
            Some(TypeScheme::qualified(field_vars, preds, field_ty))
        }
        _ => None,
    }
}

/// Check if an expression is a syntactic value (for the value restriction).
///
/// Syntactic values can be safely generalized because they don't perform
/// any computation that could create mutable state with polymorphic type.
/// The nothing an initialiser is, when it is `null` or `undefined`.
fn nothing_literal(expr: &Expr) -> Option<crate::types::Nothing> {
    use crate::ast::Literal;
    use crate::types::Nothing;
    match expr {
        Expr::Lit {
            value: Literal::Null,
            ..
        } => Some(Nothing::Null),
        Expr::Lit {
            value: Literal::Undefined,
            ..
        } => Some(Nothing::Undefined),
        Expr::Ident { name, .. } if name == "undefined" => Some(Nothing::Undefined),
        _ => None,
    }
}

fn is_syntactic_value(expr: &Expr) -> bool {
    match expr {
        // Literals are values
        Expr::Lit { .. } => true,

        // Variables are values
        Expr::Ident { .. } => true,

        // `this` is a value
        Expr::This { .. } => true,

        // Functions are values
        Expr::Function { .. } => true,

        // Array literals are values if all elements are values
        Expr::Array { elements, .. } => elements
            .iter()
            .all(|e| e.as_ref().is_none_or(is_syntactic_value)),

        // Object literals are values if all property values are values
        Expr::Object { properties, .. } => properties.iter().all(|p| match p {
            PropDef::Property { value, .. } => is_syntactic_value(value),
            // Getters/setters/methods are function-like, so they're values
            PropDef::Getter { .. } | PropDef::Setter { .. } | PropDef::Method { .. } => true,
            // A spread is a value iff its argument is — the merge
            // itself is pure (no side effects beyond evaluating the
            // operand).
            PropDef::Spread { argument, .. } => is_syntactic_value(argument),
        }),

        // A spread's value-ness is the spread argument's value-ness.
        // (Reachable only when a spread expression is bound directly,
        // which the inference rules reject; covered for completeness
        // so the value-restriction predicate is total.)
        Expr::Spread { argument, .. } => is_syntactic_value(argument),

        // Unary operations on values are values (e.g., -1, !true)
        Expr::Unary { argument, .. } => is_syntactic_value(argument),

        // Template literals are values if all expressions are values
        Expr::TemplateLiteral { expressions, .. } => expressions.iter().all(is_syntactic_value),

        // Everything else is NOT a syntactic value:
        // - Function calls
        // - Member access
        // - Binary operations (could have side effects)
        // - Assignments
        // - etc.
        _ => false,
    }
}

/// Check if an expression is a mutable container literal.
///
/// Mutable containers (arrays and objects) should not be generalized when
/// assigned to mutable (`var`) variables because their contents can be
/// mutated through indexing (e.g., `arr[i] = ...`), which would break
/// the polymorphic type by requiring all uses to share the same element type.
///
/// Functions, while syntactic values, are NOT mutable containers because
/// their "contents" (code) cannot be mutated at runtime.
fn is_mutable_container_literal(expr: &Expr) -> bool {
    match expr {
        // Array literals are mutable containers
        Expr::Array { .. } => true,

        // Object literals are mutable containers
        Expr::Object { .. } => true,

        // Everything else is not a mutable container
        // (functions, literals, identifiers, etc.)
        _ => false,
    }
}

impl InferState {
    /// Check if an assignment target is valid (not an immutable binding or polymorphic property).
    pub(in crate::infer) fn check_assignment_target(
        &self,
        env: &TypeEnv,
        left: &Expr,
        span: Span,
    ) -> InferResult<()> {
        match left {
            // Direct assignment to a variable
            Expr::Ident { name, span: at } => {
                if let Some(binding) = env.lookup_key(&self.key_of(*at, name)) {
                    if binding.mutability == Mutability::Immutable {
                        return Err(TypeError::AssignmentToConstant {
                            name: name.clone(),
                            span,
                        }
                        .into());
                    }
                }
            }

            // Property assignment: obj.prop = ...
            //
            // Writes through polymorphic record fields used to be rejected
            // unconditionally for immutable bindings here. Under the rank-N
            // annotation rule (polytypes only via explicit annotation; see
            // `infer_stmt_var`) plus the subsumption check in `infer_assign`,
            // those writes are now checked against the field's declared
            // polytype instead, so the rejection is no longer needed.
            //
            // TODO(modules): if the object's scheme body is `Type::Module(_)`,
            // reject every property assignment unconditionally with a
            // dedicated "cannot assign to module export" error. ESM
            // bindings are immutable on the importer side; today the
            // assignment falls through and tends to fail later as a
            // unification mismatch instead of a clean diagnostic.
            Expr::Member { .. } => {}

            // Computed property assignment: obj[expr] = ...
            // We don't check this because we can't statically determine the property
            Expr::ComputedMember { .. } => {}

            // A pattern, in an expression (`f([a, b] = e)`): each name.
            Expr::Array { elements, .. } => {
                for e in elements.iter().flatten() {
                    self.check_assignment_target(env, e, span)?;
                }
            }
            Expr::Object { properties, .. } => {
                for p in properties {
                    if let PropDef::Property { value, .. } = p {
                        self.check_assignment_target(env, value, span)?;
                    }
                }
            }
            Expr::Assign { left, .. } => self.check_assignment_target(env, left, span)?,
            Expr::Spread { argument, .. } => self.check_assignment_target(env, argument, span)?,

            // Other expressions - no special checks
            _ => {}
        }

        Ok(())
    }

    /// Say that the read of `receiver.property` just posed, of a receiver
    /// not known yet, whose result is `result`, is a store's target.
    fn mark_stored(&mut self, receiver: &Type, property: &str, result: &Type) {
        if !matches!(self.zonk_head(receiver), Type::Var(TVarName::Flex(_))) {
            return;
        }
        let posed = self.pending_constraints.iter_mut().rev().find(|c| {
            c.pred
                .as_has_prop()
                .is_some_and(|(_, name, r)| name == property && r == result)
        });
        if let Some(c) = posed {
            c.pred.stored = true;
        }
    }

    /// The type of an assignment's target (`x`, `r.p`, `c[i]`), whose
    /// receiver must take the store: an object's property (`FieldWrite`),
    /// an element of a container that isn't a string (`IndexWrite`).
    /// `store_only` when the assignment doesn't read the target first
    /// (`=`, `??=`, `||=`, whose result is what is stored or a truthy old
    /// value): a `Dict<V>`'s entry is then the `V` it stores, not the `V |
    /// Undefined` a read gives.
    pub(in crate::infer) fn infer_store_target(
        &mut self,
        env: &TypeEnv,
        target: &Expr,
        span: Span,
        store_only: bool,
    ) -> InferResult<Type> {
        self.last_index_container = None;
        self.last_member_receiver = None;
        let recording = std::mem::replace(&mut self.recording_member_receiver, true);
        let ty = self.infer_expr(env, target);
        self.recording_member_receiver = recording;
        let ty = ty?;
        match target {
            Expr::ComputedMember { property, .. } => {
                if let Some(container) = self.last_index_container.take() {
                    // A JavaScript `Dict<V>`'s entry is read as `V |
                    // Undefined` (the key may be missing) but stores a
                    // `V`: an `undefined` stored would come back out of
                    // `Object.values`.
                    if let Some(value) = self.js_dict_value(&container) {
                        self.require_index_write(&container, span)?;
                        return Ok(if store_only { value } else { ty });
                    }
                    self.require_index_write(&container, span)?;
                    // A literal key names the property stored to.
                    if let Expr::Lit {
                        value: crate::ast::Literal::String(key),
                        ..
                    } = property.as_ref()
                    {
                        if matches!(self.zonk_head(&container), Type::Row(_)) {
                            self.require_field_write(&container, key, span)?;
                        }
                    }
                }
            }
            Expr::Member { property, .. } => {
                if let Some(receiver) = self.last_member_receiver.take() {
                    // `d.key = v` on a `Dict<V>` stores that key, as
                    // `d["key"] = v` does.
                    if let Some(value) = self.js_dict_value(&receiver) {
                        return Ok(if store_only { value } else { ty });
                    }
                    if store_only {
                        self.mark_stored(&receiver, property, &ty);
                    }
                    // A store through a union (`p.onmessage = f`, `p` a
                    // worker or a port) stores to each arm's field: the
                    // value must fit all of them, one type.
                    if let Type::Union(arms) = self.zonk_head(&receiver) {
                        let stored = self.fresh_type_var();
                        for arm in &arms {
                            let arm = self.zonk_head(arm);
                            self.require_field_write(&arm, property, span)?;
                            // The field's own type: an optional one is now
                            // there, a `T` (a read would give `T |
                            // Undefined`).
                            let field = match self.record_field(&arm, property) {
                                Some(entry) => entry.ty,
                                None => self.infer_member_on_type(&arm, property, span)?,
                            };
                            self.unify(span, &stored, &field)?;
                        }
                        return Ok(stored);
                    }
                    // An optional field (`f?: T`) is read as `T |
                    // Undefined`, but a store decides that it is there and
                    // stores a `T`.
                    let field = self.record_field(&receiver, property);
                    self.require_field_write(&receiver, property, span)?;
                    if let (Some(field), true) = (field, store_only) {
                        return Ok(self.zonk_head(&field.ty));
                    }
                }
            }
            _ => {}
        }
        Ok(ty)
    }

    /// The field `name` of the record `receiver` (or of the record a
    /// non-nominal alias names), presence and all.
    pub(crate) fn record_field(
        &mut self,
        receiver: &Type,
        name: &str,
    ) -> Option<crate::types::FieldEntry> {
        let receiver = match self.zonk_head(receiver) {
            Type::Named(id, args) if !self.is_nominal_type(id) => self.unroll_named(id, &args)?,
            t => t,
        };
        self.row_field_entry(&receiver, name)
    }

    /// The value type `V` of a JavaScript `Dict<V>`, the type its entries
    /// store; `None` for any other type.
    pub(crate) fn js_dict_value(&mut self, container: &Type) -> Option<Type> {
        if self.language != crate::ast::SourceLanguage::JavaScript {
            return None;
        }
        // Only the head decides: the receiver of a store may be a large
        // row (a DOM element's), which resolving whole copies.
        match &*crate::infer::zonk::zonk_head_cow(&mut self.var_table, container) {
            Type::Map(value) => Some((**value).clone()),
            _ => None,
        }
    }

    /// Infer the type of an assignment.
    /// Remember what a plain `x = e` assigned (see `assigned_values`).
    fn record_assigned_value(&mut self, op: AssignOp, left: &Expr, value: &Type) {
        if let (AssignOp::Assign, Expr::Ident { span, .. }) = (op, left) {
            self.assigned_values
                .insert((span.start, span.end), value.clone());
        }
    }

    pub(in crate::infer) fn infer_assign(
        &mut self,
        env: &TypeEnv,
        op: AssignOp,
        left: &Expr,
        right: &Expr,
        span: Span,
    ) -> InferResult<Type> {
        // A variable is stored to at its own type, not one a test or an
        // earlier write narrowed it to (a binding written once, see
        // `after_sole_write`); its value is read in `env` as it is.
        let unnarrowed;
        let store_env = match left {
            Expr::Ident { name, span } => {
                unnarrowed = env.unnarrowed(&self.key_of(*span, name));
                &unnarrowed
            }
            _ => env,
        };
        // Check for assignment to immutable bindings
        self.check_assignment_target(env, left, span)?;

        // An object literal assigned to a variable of a known type (a
        // record, a union of records, a `Dict`) is checked against it, as
        // where the variable is initialised: `o = {}` where `o` is an `{a?:
        // Number}` leaves `a` out of this value only. (Subsumed, it decided
        // that no value of the type has `a`.) So is a parameter's default,
        // which is such an assignment (`(opts = {}) => …`).
        if let (AssignOp::Assign, Expr::Object { .. }, Expr::Ident { name, span: at }) =
            (op, right, left)
        {
            let known = store_env
                .lookup_key(&self.key_of(*at, name))
                .filter(|b| b.scheme.is_mono())
                .map(|b| b.scheme.ty().clone());
            if let Some(left_type) = known {
                if matches!(
                    self.zonk_head(&left_type),
                    Type::Row(_)
                        | Type::Union(_)
                        | Type::Maybe(..)
                        | Type::Map(_)
                        | Type::Named(..)
                ) {
                    let ty = self.check_expr(env, right, &left_type)?;
                    self.record_assigned_value(op, left, &ty);
                    return Ok(self.zonk_head_into(left_type));
                }
            }
        }

        // A function assigned to a slot of a known function type (an event
        // handler: `ws.onmessage = (m) => …`) is checked against it, as a
        // callback argument is: its parameters get the slot's types.
        if op == AssignOp::Assign
            && matches!(right, Expr::Function { .. })
            && matches!(left, Expr::Member { .. } | Expr::Ident { .. })
            && lhs_polytype(self, store_env, left).is_none()
        {
            let left_type = self.infer_store_target(store_env, left, span, true)?;
            if crate::infer::features::functions::extract_callable(&self.zonk_head(&left_type))
                .is_some()
            {
                self.check_expr(env, right, &left_type)?;
                self.record_assigned_value(op, left, &left_type);
                return Ok(self.zonk_head_into(left_type));
            }
            let right_type = self.infer_expr(env, right)?;
            self.subsume(span, &right_type, &left_type)?;
            self.record_assigned_value(op, left, &right_type);
            return Ok(self.zonk_head_into(left_type));
        }

        let right_type = self.infer_expr(env, right)?;
        self.record_assigned_value(op, left, &right_type);

        // Subsumption check: if the LHS resolves to a polymorphic scheme
        // (a polymorphic var, or a polymorphic property of a polymorphic
        // record), the RHS must be at-least-as-polymorphic. We enforce
        // this by *skolemizing* the binding's polytype and unifying the
        // resulting rigid type with the RHS. Assigning a less-polymorphic
        // value fails because skolems only unify with themselves — see
        // unify.rs:96 for the rule. Without this, reassignment silently
        // pins fresh-instantiated copies of the polytype while the
        // binding's stored scheme stays unchanged, so later uses
        // re-instantiate at the original (now-stale) polymorphism and
        // produce inferred types that disagree with runtime values.
        // Logical-assignment ops (`??=`, `&&=`, `||=`) constrain LHS and
        // RHS to the same type just like plain `=` — the only runtime
        // difference is short-circuiting on the LHS test, which doesn't
        // affect typing. Route them through the same polytype
        // skolemize/escape path that `=` uses.
        if matches!(
            op,
            AssignOp::Assign
                | AssignOp::NullishAssign
                | AssignOp::LogicalAndAssign
                | AssignOp::LogicalOrAssign
        ) {
            if let Some(expected) = lhs_polytype(self, store_env, left) {
                let env_free_before = env.free_vars();
                let (skolems, expected_ty) = self.skolemize(&expected);
                self.unify(span, &expected_ty, &right_type)?;
                // Skolem escape check (Peyton Jones et al. 2007 §4
                // "checkSigma"): if any of our fresh skolems leaked into a
                // flex var that was free in the env before this check,
                // the RHS would have constrained an outer binding to the
                // skolemized form of x's polytype. Reject — the assignment
                // isn't truly polymorphic.
                if !skolems.is_empty() {
                    let skolem_set: HashSet<TVarName> = skolems.into_iter().collect();
                    for v in &env_free_before {
                        if !v.is_flex() {
                            continue;
                        }
                        let after = self.zonk_head(&Type::Var(v.clone()));
                        if after.free_vars().iter().any(|s| skolem_set.contains(s)) {
                            return Err(TypeError::EscapedSkolem { span }.into());
                        }
                    }
                }
                return Ok(self.zonk_head_into(expected_ty));
            }
        }

        let store_only = matches!(
            op,
            AssignOp::Assign | AssignOp::NullishAssign | AssignOp::LogicalOrAssign
        );
        let left_type = self.infer_store_target(store_env, left, span, store_only)?;
        // `x &&= v` and `x ||= v` test `x`, as `&&` and `||` do.
        if matches!(op, AssignOp::LogicalAndAssign | AssignOp::LogicalOrAssign) {
            self.require_testable(&left_type, span)?;
        }

        match op {
            AssignOp::Assign
            | AssignOp::NullishAssign
            | AssignOp::LogicalAndAssign
            | AssignOp::LogicalOrAssign => {
                // RHS subsumes into LHS: the LHS already has its
                // declared/widened type, the RHS is whatever the
                // right expression synthesised. `Lit ≤ Base` lets a
                // string literal flow into a `String`-typed binding.
                //
                // Special case: when the LHS is still an unbound flex
                // variable (e.g. `var x;` then later `x = 42`), this
                // assignment is effectively the binding's first
                // initialisation. Widen the RHS so the variable lands
                // on its base type, matching what `var x = 42` would
                // give. So, too, when it is a sum whose value is such a
                // variable (`let x = null;` then `x = "a"`): `x` is then
                // a `String | Null`, not a `"a" | Null`.
                //
                // The short-circuit ops (`??=`, `&&=`, `||=`) share
                // this rule: at the type level they look identical to
                // `=`, the runtime test only decides whether the
                // assignment actually fires.
                let lhs_resolved = self.zonk_head(&left_type);
                let lhs_value = match &lhs_resolved {
                    Type::Maybe(_, value) => self.zonk_head(value),
                    other => other.clone(),
                };
                let rhs_for_assign =
                    if matches!(lhs_value, Type::Var(crate::types::TVarName::Flex(_))) {
                        self.widen(span, &right_type)
                    } else {
                        right_type.clone()
                    };
                self.subsume(span, &rhs_for_assign, &left_type)?;
            }

            AssignOp::AddAssign => {
                // Like +: widen operands so `n += 1` doesn't get
                // pinned to a singleton type.
                // `x += y` stores `x + y` back in `x`.
                let left_widened = self.widen(span, &left_type);
                let right_widened = self.widen(span, &right_type);
                self.unify_operands(span, (&left_widened, left), (&right_widened, right))?;
                let result = self.infer_add(span, &left_widened, &right_widened)?;
                self.subsume(span, &result, &left_type)?;
            }

            // `x ∘= y` stores `x ∘ y` back in `x`: `n /= 2` needs a
            // `Number` `n`.
            AssignOp::SubAssign | AssignOp::MulAssign | AssignOp::ModAssign => {
                let left_widened = self.widen(span, &left_type);
                let right_widened = self.widen(span, &right_type);
                let result = self.arith(span, (&left_widened, left), (&right_widened, right))?;
                self.subsume(span, &result, &left_type)?;
            }
            AssignOp::DivAssign | AssignOp::PowAssign => {
                self.require_num_operand(span, (&left_type, left))?;
                self.require_num_operand(span, (&right_type, right))?;
                self.subsume(span, &Type::Number, &left_type)?;
            }

            AssignOp::LShiftAssign
            | AssignOp::RShiftAssign
            | AssignOp::URShiftAssign
            | AssignOp::BitAndAssign
            | AssignOp::BitOrAssign
            | AssignOp::BitXorAssign => {
                self.require_num_operand(span, (&left_type, left))?;
                self.require_num_operand(span, (&right_type, right))?;
                self.subsume(span, &Type::Number, &left_type)?;
            }
        }

        Ok(self.zonk_head_into(left_type))
    }

    /// Handle a `var` / `let` / `const` declaration statement.
    pub(in crate::infer) fn infer_stmt_var(
        &mut self,
        env: &TypeEnv,
        kind: VarKind,
        declarations: &[VarDeclarator],
    ) -> InferResult<(Type, TypeEnv)> {
        let mut new_env = env.clone();

        for decl in declarations {
            // Check if this is a declaration (no init, with type annotation).
            // An annotated `let x;` is not: it is a variable, `undefined`
            // until something is stored in it, so it is `T | Undefined`.
            let annotated_let = kind == VarKind::Let
                && decl.init.is_none()
                && (decl.type_annotation.is_some() || decl.type_ast.is_some());
            let is_declaration = !annotated_let
                && decl.init.is_none()
                && (decl.type_annotation.is_some() || decl.type_ast.is_some());
            // The annotation's variables, and everything the initialiser's
            // inference makes, are one level deeper than the binding: what
            // generalising the binding may quantify.
            let (annotated_type, polymorphic_annotation) =
                self.deeper(|this| this.declarator_annotation(env, decl))?;
            let annotated_type = match annotated_type {
                Some((ty, span)) if annotated_let => {
                    Some((Type::union(vec![ty, Type::Undefined]), span))
                }
                // A `let` that starts out `null` (`undefined`) and is
                // assigned later: `let text = null; try { text = … }`. It
                // holds nothing or a value the assignments decide, `Null |
                // a`, as an unannotated `let x;` holds what they store.
                // (Typed by its `null`, it was `Null`, and any value
                // stored was an error.)
                None if kind != VarKind::Const
                    && self.resolution.written_at(decl.span, &decl.name) =>
                {
                    match decl.init.as_ref().and_then(nothing_literal) {
                        Some(z) => {
                            let value = self.deeper(|this| this.fresh_type_var());
                            Some((Type::Maybe(z, Box::new(value)), decl.span))
                        }
                        None => None,
                    }
                }
                other => other,
            };

            // A polymorphic annotation's scheme, which the binding gets (found
            // at the binding's level: it generalises the annotation).
            let annotated_scheme = match (&decl.init, &annotated_type) {
                (Some(init), Some((ann_ty, ann_span))) if polymorphic_annotation => self
                    .check_polymorphic_annotation(&new_env, kind, decl, init, ann_ty, *ann_span)?,
                _ => None,
            };
            let var_type = self.deeper(|this| {
                this.declarator_type(
                    &new_env,
                    decl,
                    is_declaration,
                    annotated_type,
                    annotated_scheme.is_some(),
                )
            })?;
            let extends = is_declaration
                && decl
                    .type_annotation
                    .as_ref()
                    .is_some_and(|a| a.kind == crate::ast::AnnotationKind::Extend);
            let scheme = if extends {
                let merged = self.extend_declaration(&new_env, decl, &var_type)?;
                self.generalize(&new_env, &merged)
            } else if let Some(scheme) = annotated_scheme {
                scheme
            } else if is_declaration {
                self.generalize(&new_env, &var_type)
            } else {
                match &decl.init {
                    Some(init)
                        if is_syntactic_value(init)
                            && (kind == VarKind::Const
                                || !self.resolution.written_at(decl.span, &decl.name))
                            && (self.config.generalize_mutable_var_containers
                                || !is_mutable_container_literal(init)) =>
                    {
                        self.generalize(&new_env, &var_type)
                    }
                    _ => TypeScheme::mono(var_type),
                }
            };

            // A monomorphic binding's type is held through a variable: every
            // use shares it, as the substitution holds it, rather than each
            // copying it as a tree (`{x: a0, y: a0}` nested is twice as
            // large a tree at each level; through a variable, a few cells).
            // (A declaration's type is its annotation's, as large as its
            // text, and read without the state by what loads a library.)
            let scheme = if decl.init.is_some() && scheme.is_mono() && scheme.body.preds.is_empty()
            {
                TypeScheme::mono(self.held_through_variable(decl.span, scheme.body.ty)?)
            } else {
                scheme
            };

            // Determine mutability:
            // 1. const declarations are always immutable
            // 2. Declarations (no init, with type annotation) are immutable
            //    (per the design doc, they represent external APIs)
            // 3. var declarations with init are mutable
            let mutability = match kind {
                VarKind::Const => Mutability::Immutable,
                VarKind::Var | VarKind::Let if is_declaration => Mutability::Immutable,
                VarKind::Var | VarKind::Let => Mutability::Mutable,
            };
            // Also persist the generalised scheme so LSP/inlay hints
            // can recover predicates after the scope is gone.
            self.record_decl_scheme(decl.span, scheme.clone());
            new_env = self.bind(&new_env, decl.span, &decl.name, scheme, mutability)?;
            // (An annotated binding's type is its annotation's, and one
            // assigned later has the assigned values' too.)
            if let (Some(init), None, None) = (&decl.init, &decl.type_annotation, &decl.type_ast) {
                if kind == VarKind::Const || !self.resolution.written_at(decl.span, &decl.name) {
                    self.record_literal_fields(decl.span, &decl.name, init);
                }
            }
            if is_declaration {
                if let Some(key) = new_env.key_of_name(&decl.name).cloned() {
                    self.ambient.insert(key.clone());
                    new_env = new_env.mark_ambient(&key);
                    // A class declared so, or a library's constructor that
                    // is one, may be extended (see `Binding::extendable`).
                    let class = decl
                        .type_annotation
                        .as_ref()
                        .is_some_and(|a| a.kind == AnnotationKind::Class);
                    if class || EXTENDABLE_LIBRARY_CLASSES.contains(&decl.name.as_str()) {
                        new_env = new_env.mark_extendable(&key);
                    }
                }
            }
        }

        Ok((Type::Undefined, new_env))
    }

    /// `/** extend const NAME: {fields} */ const NAME;`: the record an
    /// earlier declaration of `NAME` gives it (the standard library's
    /// `window`), with `fields` (`extra`) added. A field it already has
    /// must have the same type.
    fn extend_declaration(
        &mut self,
        env: &TypeEnv,
        decl: &VarDeclarator,
        extra: &Type,
    ) -> InferResult<Type> {
        let span = decl.span;
        let not_a_record = |what: &str| -> crate::error::IntyError {
            crate::error::TypeError::Module {
                message: format!(
                    "`extend const {}` adds fields to an earlier declaration of a record: {what}",
                    decl.name
                ),
                span,
            }
            .into()
        };
        if env.lookup(&decl.name).is_none() {
            return Err(not_a_record("there is none"));
        }
        // Read as a use of the name is (a library's declaration may be
        // loaded at its first use).
        let existing = self.infer_expr(
            env,
            &Expr::Ident {
                name: decl.name.clone(),
                span: Span::new(span.start, span.start),
            },
        )?;
        let existing = match self.zonk_head(&existing) {
            Type::Named(id, args) if !self.is_nominal_type(id) => self
                .unroll_named(id, &args)
                .unwrap_or(Type::Named(id, args)),
            t => t,
        };
        let (Type::Row(mut row), Type::Row(extra)) = (existing, self.zonk_head(extra)) else {
            return Err(not_a_record("its type isn't a record"));
        };
        for (name, entry) in extra.props.iter() {
            match row.props.get(name).cloned() {
                Some(old) => self.unify(span, &old.ty, &entry.ty)?,
                None => {
                    let (name, entry) = (name.clone(), entry.clone());
                    row.props.edit(|props| props.insert(name, entry));
                }
            }
        }
        Ok(Type::Row(row))
    }

    /// `ty` held through a fresh variable bound to it, when it is compound
    /// (what a use would otherwise copy as a tree); else `ty`.
    fn held_through_variable(&mut self, span: Span, ty: Type) -> InferResult<Type> {
        match ty {
            Type::Row(_)
            | Type::Func { .. }
            | Type::Array(_)
            | Type::Tuple(_)
            | Type::Union(_)
            | Type::Maybe(_, _)
            | Type::Promise(_)
            | Type::Map(_) => {
                let var = self.fresh_flex();
                self.extend_subst(span, var.clone(), ty)?;
                Ok(Type::Var(var))
            }
            other => Ok(other),
        }
    }

    /// A declarator's annotation, parsed (`None` without one), and whether
    /// it is polymorphic: it quantifies type variables and says no
    /// constraints on them (`/** const id: <a>(a) => a */`), so its
    /// initialiser is checked with them rigid.
    fn declarator_annotation(
        &mut self,
        env: &TypeEnv,
        decl: &VarDeclarator,
    ) -> InferResult<(Option<(Type, Span)>, bool)> {
        let mut polymorphic_annotation = false;

        // Parse the annotation up-front (if any) so we can use it
        // as the *expected* type when checking the initialiser
        // bidirectionally — that's how an object-literal RHS can
        // keep its singleton field types when the annotation
        // pins them.
        //
        // A Python variable annotation (`x: int = …`) arrives as the
        // shared TypeAst IR; the JS/`.d.js` string form is parsed by
        // `type_parser`. A declarator carries at most one.
        let annotated_type: Option<(Type, Span)> = if let Some(type_ast) = &decl.type_ast {
            Some((
                self.lower_type_ast_in_env_with_span(type_ast, env, decl.span),
                decl.span,
            ))
        } else if let Some(annotation) = decl
            .type_annotation
            .as_ref()
            .filter(|a| a.kind == AnnotationKind::Class)
        {
            let annotation_span = Span::new(annotation.span.start, annotation.span.end);
            let ty = self.class_annotation_type(env, &annotation.content, annotation_span)?;
            let ty = self.declared_callbacks_detached(&ty);
            Some((ty, annotation_span))
        } else if let Some((annotation_span, (ann_ty, var_map, next_pvar, preds))) =
            decl.type_annotation.as_ref().and_then(|annotation| {
                let annotation_span = Span::new(annotation.span.start, annotation.span.end);
                let parsed = parse_type_annotation_with_preds(
                    &annotation.content,
                    annotation_span,
                    annotation.content_start,
                    self.next_var_id(),
                    self.next_pvar_id(),
                    &self.type_aliases,
                );
                self.annotation_or_report(parsed)
                    .map(|parsed| (annotation_span, parsed))
            })
        {
            self.bump_pvar_id_to(next_pvar);
            if let Some(&max) = var_map.values().max() {
                self.bump_var_id_to(max + 1);
            }
            polymorphic_annotation = !var_map.is_empty() && preds.is_empty();
            if polymorphic_annotation {
                let names = var_map.iter();
                self.annotation_type_params.insert(
                    annotation_span,
                    names
                        .map(|(name, id)| (name.clone(), TVarName::Flex(*id)))
                        .collect(),
                );
            }
            // `<a> where Plus a => …`: the declared scheme's constraints,
            // taken into it when the binding is generalised.
            for pred in preds {
                self.add_constraint(pred, annotation_span);
            }
            // Checked against an initialiser, a function type says
            // what `this` it is called with; a declaration keeps its.
            let ann_ty = if decl.init.is_some() {
                crate::infer::lower::annotation_this(&ann_ty, &Type::ArrowThis)
            } else {
                self.declared_callbacks_detached(&ann_ty)
            };
            Some((ann_ty, annotation_span))
        } else {
            None
        };
        Ok((annotated_type, polymorphic_annotation))
    }

    /// A declarator's type, at the binding's level plus one (see
    /// `infer_stmt_var`): its initialiser's, checked against its
    /// annotation (`annotated_type`) if it has one, or its annotation's
    /// when that is `polymorphic` (checked already). Recorded for the
    /// declaration; with the constraints a generalisation needs simplified.
    fn declarator_type(
        &mut self,
        env: &TypeEnv,
        decl: &VarDeclarator,
        is_declaration: bool,
        annotated_type: Option<(Type, Span)>,
        polymorphic: bool,
    ) -> InferResult<Type> {
        let var_type = match (&decl.init, &annotated_type) {
            (Some(_), Some((ann_ty, _))) if polymorphic => ann_ty.clone(),
            (Some(init), Some((ann_ty, _))) => {
                // Bidirectional check: pushes the annotation into
                // the initialiser so e.g. an object literal's
                // primitive fields keep their singleton types
                // when the annotation asks for them. A function's
                // optional parameters are its callers' to leave out.
                self.declared_function = matches!(init, Expr::Function { .. });
                let checked = self.check_expr(env, init, ann_ty);
                self.declared_function = false;
                checked?
            }
            (Some(init), None) => self.infer_expr(env, init)?,
            (None, _) => self.fresh_type_var(),
        };

        // If there was an annotation, the annotation governs the
        // resulting type. Otherwise apply fresh-literal widening:
        // `var k = "circle"` becomes `k : String`, not
        // `k : "circle"`. The annotation is the escape hatch when
        // the user wants to keep the singleton type.
        let var_type = if let Some((ann_ty, ann_span)) = annotated_type {
            // The check_expr above already enforced the
            // subsumption when an init was present; for
            // declaration-only forms we still need a sanity
            // subsume against the fresh var (no-op here, but
            // keeps the same diagnostic flow).
            if decl.init.is_none() {
                self.subsume(ann_span, &var_type, &ann_ty)?;
            }
            // Its head only: what is inside is read through the
            // substitution, and resolving a declaration's type whole
            // (a document holding elements, events holding elements,
            // …) writes it out as a tree.
            self.zonk_head(&ann_ty)
        } else {
            self.widen(decl.span, &var_type)
        };

        // Record the type for this declaration
        self.record_decl_type(decl.span, var_type.clone());

        // Determine if we should generalize:
        // 1. Declarations (no init, with type annotation) are always
        //    generalized because they represent external bindings whose
        //    polytype is explicitly stated. Writes through annotated
        //    polymorphic record fields are then subsumption-checked at
        //    the assignment site (see `infer_assign`).
        // 2. Definitions with syntactic-value initializers are generalized
        //    EXCEPT for mutable container literals (arrays, object
        //    literals), regardless of var/let/const. Container fields and
        //    elements can be mutated via aliasing — e.g.
        //    `var alias = c; alias.f = ...` writes through to `c` — so
        //    giving them a polytype lets writes silently violate the
        //    polymorphism. Polymorphic record/array storage must be
        //    opted in via an explicit type annotation (case 1).
        // 3. A `let` or `var` that is written after its initialiser is
        //    never generalized: an assignment unifies with its one
        //    type. (Generalizing it would leave each assignment to be
        //    checked at least as polymorphic as the initialiser, which
        //    no typing rule can state: the rules could always pick a
        //    less general type for the binding.)
        if is_declaration || decl.init.as_ref().is_some_and(is_syntactic_value) {
            self.simplify_has_props()?;
        }
        Ok(var_type)
    }

    /// A binding annotated with a polymorphic scheme
    /// (`/** const id: <a>(a) => a */ const id = (x) => x;`), as the Lean
    /// model's `HasTypeS.letPoly` and its inference (`lean/Inty/Infer.lean`):
    /// the initialiser, a value, is checked against the annotation with its
    /// type variables rigid (skolems); the constraints on known types are
    /// decided, and no skolem may escape into the context or into the
    /// constraints left. The binding is never assigned (a `const`, or a
    /// `let` no assignment writes), and gets the annotation's scheme, which
    /// the initialiser sees for its own name (polymorphic recursion, which
    /// the model, without recursive bindings, doesn't have).
    ///
    /// `None` when the model has no rule for the binding (an initialiser
    /// that isn't a value, or a binding that is assigned): the caller checks
    /// it with the annotation's variables flexible, as for one with
    /// constraints.
    fn check_polymorphic_annotation(
        &mut self,
        env: &TypeEnv,
        kind: VarKind,
        decl: &VarDeclarator,
        init: &Expr,
        ann_ty: &Type,
        ann_span: Span,
    ) -> InferResult<Option<TypeScheme>> {
        let is_value = matches!(
            init,
            Expr::Lit { .. } | Expr::Ident { .. } | Expr::Function { .. }
        );
        let written = kind != VarKind::Const && self.resolution.written_at(decl.span, &decl.name);
        if !is_value || written {
            return Ok(None);
        }
        let scheme = self.generalize(env, ann_ty);
        let env_free_before = env.free_vars();
        // The initialiser is inferred one level deeper, as any is.
        self.deeper(|this| -> InferResult<()> {
            // Rigid, as the scheme's callers choose them: its type
            // variables, and its optional fields' presences (`{p?: T}`: a
            // caller may leave the field out, so the initialiser can't
            // decide it is there).
            let (skolems, rigid_ty) = this.skolemize(&scheme);
            let self_env = env.extend_key(
                this.key_of(decl.span, &decl.name),
                &decl.name,
                super::super::env::Binding::immutable(scheme.clone()),
            );
            this.declared_function = matches!(init, Expr::Function { .. });
            let checked = this.with_type_params(ann_span, &scheme, &skolems, |this| {
                this.check_expr(&self_env, init, &rigid_ty)
            });
            this.declared_function = false;
            checked?;
            this.simplify_has_props()?;
            this.reject_escaped_skolems(&env_free_before, skolems, ann_span)
        })?;
        Ok(Some(scheme))
    }

    /// After checking against an annotation with its type variables rigid,
    /// no skolem may have escaped: into the type of a variable free in the
    /// context before the check (`env_free_before`), or into a constraint
    /// left pending.
    pub(in crate::infer) fn reject_escaped_skolems(
        &mut self,
        env_free_before: &HashSet<TVarName>,
        skolems: Vec<TVarName>,
        ann_span: Span,
    ) -> InferResult<()> {
        let skolem_set: HashSet<TVarName> = skolems.into_iter().collect();
        // What the context's variables reach through the substitution
        // (through each binding, not only a variable's own: a skolem a
        // binding of a variable in its type holds has escaped too), in one
        // walk, as only the union is wanted.
        let mut reached = crate::types::subst::Reach::default();
        let mut walk = crate::types::subst::ReachWalk::default();
        for v in env_free_before.iter().filter(|v| v.is_flex()) {
            self.main_subst
                .reach_in(&Type::Var(v.clone()), &mut reached, &mut walk);
        }
        if reached.vars.iter().any(|s| skolem_set.contains(s)) {
            return Err(TypeError::EscapedSkolem { span: ann_span }.into());
        }
        // And what the pending constraints reach (kept up to date, rather
        // than each constraint's types written out again here).
        let escaped = self
            .pending_constraint_reaches()
            .iter()
            .flat_map(|rs| rs.iter())
            .any(|r| r.vars.iter().any(|s| skolem_set.contains(s)));
        if escaped {
            return Err(TypeError::EscapedSkolem { span: ann_span }.into());
        }
        Ok(())
    }

    /// The type of an external class `Name`, declared without a body by
    /// `/** class Name<T, …>(params) extends Base { members } */`
    /// (`content` is what follows the name): a constructor taking
    /// `params` (or the base's, without them) whose instances have
    /// `members` and, with `extends`, every field of a `Base` instance a
    /// member doesn't redeclare. The base must itself be declared without
    /// a value (`const Base;` under an annotation, or another external
    /// class), so no code inty checks runs on the subclass's instances
    /// with another class's instance as `this`.
    fn class_annotation_type(
        &mut self,
        env: &TypeEnv,
        content: &str,
        span: Span,
    ) -> InferResult<Type> {
        let malformed = |message: String| -> crate::error::IntyError {
            TypeError::TypeAnnotationParse { message, span }.into()
        };
        // The members, `{ … }`: the first brace outside brackets.
        let mut depth = 0i32;
        let mut members_at = None;
        for (i, c) in content.char_indices() {
            match c {
                '(' | '[' | '<' => depth += 1,
                ')' | ']' | '>' => depth -= 1,
                '{' if depth == 0 => {
                    members_at = Some(i);
                    break;
                }
                _ => {}
            }
        }
        let Some(members_at) = members_at else {
            return Err(malformed(
                "an external class declaration needs its members, `{ … }`".to_string(),
            ));
        };
        let (head, members) = (content[..members_at].trim(), content[members_at..].trim());
        let (head, base) = match head.rsplit_once("extends") {
            Some((pre, base))
                if pre.is_empty()
                    || pre.ends_with(|c: char| c.is_whitespace() || c == ')' || c == '>') =>
            {
                let base = base.trim();
                if base.is_empty()
                    || !base
                        .chars()
                        .all(|c| c.is_alphanumeric() || c == '_' || c == '$')
                {
                    return Err(malformed(format!(
                        "`extends` takes the name of a declared class or constructor, not `{}`",
                        base
                    )));
                }
                (pre.trim(), Some(base.to_string()))
            }
            _ => (head, None),
        };
        let (type_params, params) = match head.find('(') {
            Some(i) => (head[..i].trim(), Some(head[i..].trim())),
            None => (head, None),
        };
        if !(type_params.is_empty() || type_params.starts_with('<') && type_params.ends_with('>')) {
            return Err(malformed(format!(
                "unexpected `{}` in a class declaration",
                type_params
            )));
        }
        let ctor = format!("{}{} => {}", type_params, params.unwrap_or("()"), members);
        let (ctor_ty, var_map, next_pvar, preds) = parse_type_annotation_with_preds(
            &ctor,
            span,
            None,
            self.next_var_id(),
            self.next_pvar_id(),
            &self.type_aliases,
        )?;
        self.bump_pvar_id_to(next_pvar);
        if let Some(&max) = var_map.values().max() {
            self.bump_var_id_to(max + 1);
        }
        for pred in preds {
            self.add_constraint(pred, span);
        }
        // Only `new` calls a class, and its methods are on its prototype:
        // read-only (a store would make an own property, which a spread
        // copies) and not copied by a spread.
        let mut ctor_ty = ctor_ty;
        super::super::type_parser::set_callable_this(&mut ctor_ty, Type::NewTarget);
        prototype_methods(&mut ctor_ty);
        let Some((_, own_params, own_ret)) = super::functions::extract_callable(&ctor_ty) else {
            return Err(malformed(
                "an external class's members must be an object type".to_string(),
            ));
        };
        let Some(base) = base else {
            return Ok(ctor_ty);
        };
        let declared = env.lookup_binding(&base).is_some_and(|b| b.ambient);
        let scheme = match env.lookup(&base) {
            Some(scheme) if declared => scheme.clone(),
            _ => {
                return Err(TypeError::InvalidSyntax {
                    message: format!(
                        "`{}` isn't a class or constructor declared without a body, so a \
                         class can't extend it",
                        base
                    ),
                    span,
                }
                .into())
            }
        };
        let base_ty = self.instantiate(&scheme);
        let base_ty = self.zonk(&base_ty);
        let Some((_, base_params, base_ret)) = super::functions::extract_callable(&base_ty) else {
            return Err(malformed(format!("`{}` isn't a constructor", base)));
        };
        let base_ret = self.zonk(&base_ret);
        let mut instance = self.coerce_to_row(&base_ret, span)?;
        let Type::Row(own) = self.zonk(&own_ret) else {
            return Err(malformed(
                "an external class's members must be an object type".to_string(),
            ));
        };
        instance.props.edit(|props| {
            for (k, v) in own.props.iter() {
                props.insert(k.clone(), v.clone());
            }
        });
        instance.tail = own.tail;
        let ctor = Type::Func {
            this_type: Some(Box::new(Type::NewTarget)),
            params: if params.is_some() {
                own_params
            } else {
                base_params
            },
            ret: Box::new(Type::Row(instance)),
        };
        // In the representation the parsed signature has (a callable row).
        Ok(match ctor_ty {
            Type::Row(mut row) => {
                let key = PropName(crate::types::CALLABLE_KEY.to_string());
                row.props.edit(|props| {
                    if let Some(entry) = props.get_mut(&key) {
                        entry.ty = ctor;
                    }
                });
                Type::Row(row)
            }
            _ => ctor,
        })
    }
}

/// The constructors the standard library declares as values (`const
/// Error: (message?: String) => Error`) that are classes a class may extend
/// (see `Binding::extendable`). Declared by any library, under these names.
const EXTENDABLE_LIBRARY_CLASSES: &[&str] = &[
    "Error",
    "TypeError",
    "RangeError",
    "SyntaxError",
    "ReferenceError",
];

/// Mark the function-typed members of an external class's instances (the
/// result of its constructor type) as prototype methods.
fn prototype_methods(ctor: &mut Type) {
    match ctor {
        Type::Row(row) => row.props.edit(|props| {
            if let Some(e) = props.get_mut(&PropName(crate::types::CALLABLE_KEY.to_string())) {
                prototype_methods_of(&mut e.ty);
            }
        }),
        Type::Func { .. } => prototype_methods_of(ctor),
        _ => {}
    }
}

/// [`prototype_methods`] of a constructor's function type.
fn prototype_methods_of(call: &mut Type) {
    let Type::Func { ret, .. } = call else {
        return;
    };
    let Type::Row(instance) = ret.as_mut() else {
        return;
    };
    instance.props.edit(|props| {
        for entry in props.values_mut() {
            if super::functions::extract_callable(&entry.ty).is_some() {
                entry.own = crate::types::Presence::Abs;
                entry.writable = crate::types::Presence::Abs;
            }
        }
    });
}
