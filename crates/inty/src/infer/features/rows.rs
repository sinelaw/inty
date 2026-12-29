//! Object literals, member access, and row polymorphism.

use crate::fxhash::HashMap;
use std::collections::BTreeMap;

use crate::ast::{AnnotationKind, Expr, Literal, PropDef, PropKey};
use crate::span::Span;
use crate::types::{
    FieldEntry, LitValue, Presence, PropName, RowTail, RowType, TVarId, TVarName, Type, TypePred,
    TypeScheme,
};

use super::super::env::TypeEnv;
use super::super::state::InferState;
use super::super::type_parser::{parse_type_annotation_with_typeof, TypeOfTable};
use super::super::InferResult;

/// Render a [`TypeError`] from the annotation parser as a short
/// warning message. We keep just the human-readable text; the span
/// is supplied separately when the warning is logged.
fn format_parse_error(e: &crate::error::TypeError) -> String {
    use crate::error::TypeError;
    match e {
        TypeError::TypeAnnotationParse { message, .. } => message.clone(),
        other => format!("{}", other),
    }
}

/// Scan a type-annotation content string for `typeof IDENT` references
/// and return the bare identifiers in source order. Whitespace-only
/// matches and identifiers that appear inside string-literal type
/// expressions are accepted as false positives — they don't cause
/// harm (we'd attempt a lookup, find nothing, and the parser would
/// error at parse time, which is the desired behaviour).
///
/// JSDoc / TS convention requires `typeof` as a keyword preceding the
/// identifier with at least one whitespace separator. We match that
/// shape so `typeofKey: T` (a row property literally named `typeofKey`)
/// doesn't false-positive.
fn collect_typeof_names(content: &str) -> Vec<String> {
    let bytes = content.as_bytes();
    let mut out = Vec::new();
    let mut i = 0;
    while i + 6 < bytes.len() {
        if &bytes[i..i + 6] != b"typeof" {
            i += 1;
            continue;
        }
        let prefix_ok = i == 0
            || matches!(
                bytes[i - 1],
                b' ' | b'\t' | b'\n' | b'\r' | b'(' | b',' | b'|' | b'<' | b'{'
            );
        let after = bytes[i + 6];
        let suffix_ok = matches!(after, b' ' | b'\t' | b'\n' | b'\r');
        if !prefix_ok || !suffix_ok {
            i += 6;
            continue;
        }
        let mut j = i + 6;
        while j < bytes.len() && matches!(bytes[j], b' ' | b'\t' | b'\n' | b'\r') {
            j += 1;
        }
        let id_start = j;
        while j < bytes.len()
            && (bytes[j].is_ascii_alphanumeric() || bytes[j] == b'_' || bytes[j] == b'$')
        {
            j += 1;
        }
        if j > id_start {
            out.push(content[id_start..j].to_string());
        }
        i = j.max(i + 6);
    }
    out
}

/// Whether `e` is a simple value: a literal, a name, a sign or `!` of
/// one, a member read off a name, or an array or object literal (plain
/// fields) of simple values. Checking one calls nothing and makes no
/// function (see `InferState::check_record_literal`).
fn simple_literal_value(e: &Expr) -> bool {
    match e {
        Expr::Lit { .. } | Expr::Ident { .. } => true,
        Expr::Unary { argument, .. } => {
            matches!(argument.as_ref(), Expr::Lit { .. } | Expr::Ident { .. })
        }
        Expr::Member { object, .. } => matches!(object.as_ref(), Expr::Ident { .. }),
        Expr::Array { elements, .. } => elements.iter().all(|e| {
            e.as_ref()
                .is_some_and(|e| !matches!(e, Expr::Spread { .. }) && simple_literal_value(e))
        }),
        Expr::Object { properties, .. } => properties.iter().all(|p| match p {
            PropDef::Property {
                key: PropKey::Ident(_) | PropKey::String(_),
                value,
                type_annotation: None,
                type_ast: None,
                ..
            } => simple_literal_value(value),
            _ => false,
        }),
        _ => false,
    }
}

impl InferState {
    /// Pre-instantiate every `typeof X` reference found in `content`
    /// into a lookup table the type parser consults at parse time.
    /// Identifiers absent from `env` are silently skipped — the parser
    /// will then produce a clean `is not a value in scope` error
    /// pointing at the annotation span (better than failing in the
    /// scanner where we have less context).
    pub(in crate::infer) fn build_typeof_table(
        &mut self,
        env: &TypeEnv,
        content: &str,
    ) -> TypeOfTable {
        let mut table: TypeOfTable = HashMap::default();
        for name in collect_typeof_names(content) {
            if table.contains_key(&name) {
                continue;
            }
            if let Some(scheme) = env.lookup(&name).cloned() {
                let ty = self.instantiate(&scheme);
                table.insert(name, ty);
            }
        }
        table
    }

    /// Infer the type of an object literal.
    ///
    /// Properties are walked in source order. Object spreads
    /// (`...expr`) merge the spread argument's row in right-bias
    /// fashion: keys later in source order overwrite earlier ones,
    /// where the operand has them (see `merge_spread`).
    pub(in crate::infer) fn infer_object(
        &mut self,
        env: &TypeEnv,
        properties: &[PropDef],
        span: Span,
    ) -> InferResult<Type> {
        self.infer_object_expecting(env, properties, span, None)
    }

    /// [`Self::infer_object`], with each field written out (not
    /// annotated) that `expected` has checked against that field's type,
    /// as `try_check_object` checks a literal without spreads: so a
    /// callback written after a spread may take fewer parameters than its
    /// slot passes. The field's type is the slot's. (The object is then
    /// fitted to the expected type as a whole by the caller.)
    pub(in crate::infer) fn infer_object_expecting(
        &mut self,
        env: &TypeEnv,
        properties: &[PropDef],
        span: Span,
        expected: Option<&RowType>,
    ) -> InferResult<Type> {
        // A literal passed to a member of `this` in a method
        // (`this.walk(…, () => done)`) is checked against that member's
        // parameter once `this` has its members, below (see
        // `this_member_args`).
        self.this_member_args.push(Vec::new());
        let made = self.infer_object_members(env, properties, span, expected);
        let mut waiting = self.this_member_args.pop().unwrap_or_default();
        let made = made?;
        // (Checking one may wait for another: until none waits.)
        while !waiting.is_empty() {
            self.this_member_args.push(Vec::new());
            let checked = waiting
                .iter()
                .try_for_each(|(at, arg, param)| self.check_argument(at, arg, param));
            waiting = self.this_member_args.pop().unwrap_or_default();
            checked?;
        }
        Ok(made)
    }

    /// [`Self::infer_object_expecting`]'s object, its members inferred.
    fn infer_object_members(
        &mut self,
        env: &TypeEnv,
        properties: &[PropDef],
        span: Span,
        expected: Option<&RowType>,
    ) -> InferResult<Type> {
        // Create a shared 'this' type for all methods in this object
        // This ensures that when one method's 'this' is unified with the object type,
        // all methods are connected, avoiding infinite types during method chaining.
        // It is known to be an object (it becomes this one), so it starts
        // as an open row: `this.field` reads in the methods extend it
        // directly, as they always did, rather than waiting as `HasProp`s
        // on a bare variable — which the finished literal could only bind
        // through a non-parametric recursive type, freezing a factory's
        // type variables.
        // A class's instance (the literal its factory returns): while its
        // group is inferred, the class's own type, named in an annotation
        // (`/** this.pane: Pane */`, `=> Pane`) or made by `new`, is this
        // instance, so `this` is a `Pane` there. Branding the class
        // replaces it with the class's type.
        let class = self.provisional_class_type((span.start, span.end));
        let shared_this = match class {
            Some(id) => self.named_types[&id].body.clone(),
            None => Type::Row(RowType::empty_open(self.fresh_flex())),
        };

        // The methods and getters are checked after the fields, as a
        // recursive record is typed: `this` is the object, with every
        // field's type known (each method's is joined when it is checked).
        // So a method sees every field's type, whatever the order the
        // members are written in, and a test on a value read off a field
        // narrows as one on the same value read off a parameter of known
        // type. Field values never depend on the methods' types, and
        // defining a method runs no code, so checking them later changes
        // nothing else. With a spread, which may replace members written
        // before it, the members are checked where they are written.
        // A derived class's instance starts with its base's (see
        // `crate::types::EXTEND_BASE`): not a spread, which would leave its
        // prototype's members out.
        let base = match properties.first() {
            Some(PropDef::Spread {
                argument: Expr::Call {
                    callee, arguments, ..
                },
                ..
            }) if matches!(callee.as_ref(), Expr::Ident { name, .. } if name == crate::types::EXTEND_BASE) => {
                Some(self.extended_base(env, arguments)?)
            }
            _ => None,
        };
        let skip = usize::from(base.is_some());
        // The members the class writes itself (each may redeclare one of
        // the base's).
        let written: std::collections::BTreeSet<PropName> = properties[skip..]
            .iter()
            .filter_map(|p| match p {
                PropDef::Property { key, .. }
                | PropDef::Method { key, .. }
                | PropDef::Getter { key, .. } => Some(self.prop_key_to_name(key)),
                _ => None,
            })
            .collect();
        let has_spread = properties[skip..]
            .iter()
            .any(|p| matches!(p, PropDef::Spread { .. }));
        let mut deferred: Vec<usize> = Vec::new();

        let mut props: BTreeMap<PropName, FieldEntry> = base.clone().unwrap_or_default();
        let mut row_tail: RowTail = RowTail::Closed;
        // True if any spread was processed — even a closed-row spread
        // counts; the result is closed but `row_tail` may have been
        // set and then overridden back to Closed.
        let mut had_spread = false;
        let mut spread_of_error = false;
        // The result of a spread waiting on its operand (`Spread`): the
        // fields written after it are merged over it, not added beside it,
        // since the operand may have them too.
        let mut waiting_spread: Option<TVarName> = None;

        for (i, prop) in properties.iter().enumerate().skip(skip) {
            match prop {
                PropDef::Property {
                    key,
                    value,
                    type_annotation,
                    type_ast,
                    span: prop_span,
                } => {
                    let prop_name = self.prop_key_to_name(key);
                    let slot = expected
                        .filter(|_| type_annotation.is_none() && type_ast.is_none())
                        .and_then(|row| row.props.get(&prop_name))
                        .map(|e| e.ty.clone());
                    self.member_function = matches!(value, Expr::Function { .. });
                    let value_type = match &slot {
                        Some(slot) => {
                            self.declared_function = matches!(value, Expr::Function { .. });
                            let t = self.check_expr(env, value, slot);
                            self.declared_function = false;
                            t
                        }
                        None => self.infer_expr(env, value),
                    };
                    self.member_function = false;
                    let value_type = value_type?;
                    if let Some(slot) = slot {
                        let slot = self.zonk_head(&slot);
                        props.insert(prop_name, FieldEntry::pre(slot));
                        continue;
                    }
                    // IR-channel annotation (Python `field: T`): lower the
                    // shared `TypeAst` to a `Type` through the canonical
                    // bridge — the same path params and method returns use
                    // — then unify the initialiser against it. An
                    // annotation-only field is seeded with a placeholder
                    // initialiser (`undefined`); in that case the
                    // declaration alone types the field and the
                    // placeholder is not checked, mirroring the JSDoc
                    // `@type` + placeholder convention below.
                    if let Some(ast) = type_ast {
                        let ann_span = Span::new(prop_span.start, prop_span.end);
                        let annotated = self.lower_type_ast_in_env_with_span(ast, env, ann_span);
                        let is_placeholder = matches!(
                            value,
                            Expr::Lit {
                                value: Literal::Null | Literal::Undefined,
                                ..
                            }
                        );
                        if !is_placeholder {
                            // Annotation first so the message reads
                            // "expected <annotated>, found <value>".
                            self.subsume(ann_span, &value_type, &annotated)?;
                        }
                        let prop_type = self.zonk(&annotated);
                        // A field declared more than once in the same class
                        // body (e.g. `bar: int` and `bar: str`) must agree:
                        // unify the declarations rather than letting the
                        // last one silently win. Only same-key Python field
                        // declarations carry a `type_ast`, so this can't
                        // disturb JS object-literal duplicate semantics.
                        if let Some(existing) = props.get(&prop_name) {
                            let existing_ty = existing.ty.clone();
                            self.unify(ann_span, &existing_ty, &prop_type)?;
                        }
                        props.insert(prop_name, FieldEntry::pre(prop_type));
                        continue;
                    }
                    // If the property carries an inline annotation, parse
                    // it and unify with the value's inferred type so the
                    // annotation is enforced the same way a variable
                    // declaration's annotation is.
                    let prop_type = if let Some(ann) = type_annotation {
                        let ann_span = Span::new(ann.span.start, ann.span.end);
                        // Pre-instantiate any `typeof X` references so
                        // the parser sees a flat lookup table; saves
                        // threading `&mut InferState` into the parser.
                        let typeof_table = self.build_typeof_table(env, &ann.content);
                        let parse_result = parse_type_annotation_with_typeof(
                            &ann.content,
                            ann_span,
                            ann.content_start,
                            self.next_var_id(),
                            self.next_pvar_id(),
                            &self.type_aliases,
                            &typeof_table,
                        );
                        let is_jsdoc = ann.kind == AnnotationKind::JsDoc;
                        let (annotated_type, var_map, next_pvar) = match parse_result {
                            Ok(triple) => triple,
                            Err(e) if is_jsdoc => {
                                // JSDoc annotations are best-effort hints
                                // (TypeScript ignores unrecognised JSDoc
                                // tags); a `@type` that references a
                                // TypeScript-only alias inty doesn't
                                // model shouldn't fail the whole field.
                                // Surface the parse failure as a
                                // non-fatal warning and fall back to the
                                // value's synthesised type.
                                self.warn(
                                    ann_span,
                                    format!(
                                        "ignoring `@type` annotation: {}",
                                        format_parse_error(&e)
                                    ),
                                );
                                let inferred = self.widen(value.span(), &value_type);
                                props.insert(prop_name, FieldEntry::pre(inferred));
                                continue;
                            }
                            // An annotation that doesn't parse is reported,
                            // and the field's type is unknown (`Error`): the
                            // rest of the object (a class's instance) is
                            // still checked, and what reads the field isn't
                            // reported again.
                            Err(e) => {
                                self.push_error(e.into());
                                props.insert(prop_name, FieldEntry::pre(Type::Error));
                                continue;
                            }
                        };
                        self.bump_pvar_id_to(next_pvar);
                        if let Some(&max) = var_map.values().max() {
                            self.bump_var_id_to(max + 1);
                        }
                        // A function property's annotation, as an object
                        // type's member, is of a function that uses no
                        // `this`: called on the object or taken off it.
                        let annotated_type =
                            crate::infer::lower::annotation_this(&annotated_type, &Type::ArrowThis);
                        // The initialiser is checked against the annotation whatever
                        // its form (`@type` or `/*: T */`), as a `const`'s is: a field
                        // declared `() => R` that starts as `null` throws when called
                        // before it is filled, so it is declared `(() => R) | Null`.
                        // Annotation first: it's what the user wrote, so the error
                        // reads "expected <annotated>, found <value>".
                        self.subsume(ann_span, &value_type, &annotated_type)?;
                        self.zonk(&annotated_type)
                    } else {
                        // Synthesis-mode object literal: widen primitive
                        // singleton field values so e.g. `{value: 0}`
                        // synthesises as `{value: Number}`. Without this,
                        // mutation through methods (`this.value = v`)
                        // would be pinned to the initial literal. The
                        // bidirectional path (`check_object` from
                        // `infer_call`) bypasses this widening so a
                        // tagged-union argument like `{kind: "circle"}`
                        // keeps its singleton field — that's what makes
                        // discriminated unions work at call sites.
                        self.widen(value.span(), &value_type)
                    };
                    props.insert(prop_name, FieldEntry::pre(prop_type));
                }

                PropDef::Method { .. } | PropDef::Getter { .. } => {
                    if has_spread {
                        let (name, entry) = self.infer_object_member(env, prop, &shared_this)?;
                        props.insert(name, entry);
                    } else {
                        deferred.push(i);
                    }
                }

                PropDef::Setter { key, span, .. } => {
                    // A setter's property reads `undefined` (with no
                    // getter) and a store runs its body, which inty
                    // doesn't model: rejected.
                    return Err(crate::error::TypeError::InvalidSyntax {
                        message: format!(
                            "a setter (`set {}(…)`) is not supported: inty doesn't model \
                             accessors that run on a store",
                            self.prop_key_to_name(key).0
                        ),
                        span: *span,
                    }
                    .into());
                }

                PropDef::Spread {
                    argument,
                    span: spread_span,
                } => {
                    had_spread = true;
                    let arg_ty = self.infer_expr(env, argument)?;
                    let resolved = self.zonk(&arg_ty);
                    // A spread of a value whose type failed (an import
                    // from a module with errors): the object's fields
                    // aren't known, so the object's type is `Error` too.
                    if matches!(resolved, Type::Error) {
                        spread_of_error = true;
                        continue;
                    }
                    if let Some(expected) = expected {
                        self.fit_spread_fields(
                            *spread_span,
                            &arg_ty,
                            expected,
                            &properties[i + 1..],
                        )?;
                    }
                    if let Some(base) = waiting_spread.take() {
                        (props, row_tail) = self.merge_written_fields(*spread_span, base, props)?;
                    }
                    let so_far = RowType {
                        props: std::mem::take(&mut props).into(),
                        tail: row_tail,
                    };
                    if matches!(resolved, Type::Var(TVarName::Flex(_))) {
                        // An operand of a type not known yet: which fields it
                        // writes over is decided once it is (the model's
                        // `Merge`, slot by slot), so a function spreading its
                        // parameter takes objects of any fields.
                        let result = self.fresh_tvar_name();
                        self.add_constraint(
                            TypePred::spread(
                                resolved,
                                Type::Row(so_far),
                                Type::Var(result.clone()),
                            ),
                            *spread_span,
                        );
                        row_tail = RowTail::Open(result.clone());
                        waiting_spread = Some(result);
                        // A spread's result is an object: no call
                        // signature, whatever the operand turns out to be
                        // (as `merge_spread` makes the operand's absent).
                        props.insert(
                            PropName(crate::types::CALLABLE_KEY.to_string()),
                            FieldEntry::absent(self.fresh_type_var()),
                        );
                    } else {
                        let spread_row = self.coerce_to_row(&resolved, *spread_span)?;
                        let merged = self.merge_spread(*spread_span, so_far, spread_row)?;
                        props = std::sync::Arc::unwrap_or_clone(merged.props.into_map());
                        row_tail = merged.tail;
                    }
                }
            }
        }

        // A field of the base's that the class sets: the value only has to
        // fit the base's type (`this.cur = null` over `cur: Number | Null`),
        // which the field keeps, as the methods (checked next) see it.
        if let Some(base) = &base {
            for (name, entry) in base {
                let Some(own) = props.get(name).filter(|_| written.contains(name)).cloned() else {
                    continue;
                };
                if own.ty == entry.ty || self.main_subst.resolve_presence(&entry.own).is_abs() {
                    continue;
                }
                let snap = self.snapshot_inference();
                if self
                    .quietly(|st| st.subsume(span, &own.ty, &entry.ty))
                    .is_ok()
                {
                    if let Some(e) = props.get_mut(name) {
                        e.ty = entry.ty.clone();
                    }
                } else {
                    self.restore_snapshot(snap);
                }
            }
        }
        if !deferred.is_empty() {
            // `this` is the object: its fields now (those no method or
            // getter of the same name replaces), its methods as each is
            // checked, and nothing else once it is complete (below).
            let members: std::collections::BTreeSet<PropName> = deferred
                .iter()
                .map(|&i| match &properties[i] {
                    PropDef::Method { key, .. } | PropDef::Getter { key, .. } => {
                        self.prop_key_to_name(key)
                    }
                    _ => unreachable!("only methods and getters are deferred"),
                })
                .collect();
            let mut fields: BTreeMap<PropName, FieldEntry> = props
                .iter()
                .filter(|(k, _)| !members.contains(*k))
                .map(|(k, e)| (k.clone(), e.clone()))
                .collect();
            // An annotated method (`/** method run(id: String) => R */`)
            // is its annotation's type from the start: a call of it
            // through `this` in any member is checked against it, before
            // its own body is (which then has to fit it). Taken from its
            // first call, its parameters were the arguments' types.
            let mut annotated: BTreeMap<PropName, Type> = BTreeMap::new();
            for &i in &deferred {
                let replaced = properties[i + 1..].iter().any(|p| {
                    matches!(p, PropDef::Property { key, .. }
                        if Some(self.prop_key_to_name(key)) == Self::member_name(self, &properties[i]))
                });
                if replaced {
                    continue;
                }
                if let Some((name, entry)) = self.annotated_member(&properties[i], &shared_this) {
                    annotated.insert(name.clone(), entry.ty.clone());
                    fields.insert(name, entry);
                }
            }
            // (With none, `this` is already the empty open row it starts
            // as: binding its tail to another empty one would only chain
            // the two.)
            if !fields.is_empty() {
                let fields = Type::Row(RowType::open_entries(fields, self.fresh_flex()));
                self.unify(span, &shared_this, &fields)?;
            }
            for &i in &deferred {
                let (name, mut entry) =
                    self.infer_object_member(env, &properties[i], &shared_this)?;
                // An annotated method's body fits its annotation (as a
                // function's does: a narrower result is fine), and the
                // member is the annotation's type.
                if let (Some(declared), PropDef::Method { span: at, .. }) =
                    (annotated.get(&name), &properties[i])
                {
                    self.subsume(*at, &entry.ty, declared)?;
                    entry = entry.with_ty(declared.clone());
                }
                // A field written after it replaces it.
                let replaced = properties[i + 1..].iter().any(|p| {
                    matches!(p, PropDef::Property { key, .. } if self.prop_key_to_name(key) == name)
                });
                if !replaced {
                    props.insert(name, entry);
                }
            }
        }
        if spread_of_error {
            self.unify(span, &shared_this, &Type::Error)?;
            return Ok(Type::Error);
        }
        if let Some(base) = waiting_spread.take() {
            (props, row_tail) = self.merge_written_fields(span, base, props)?;
        }
        // A member the class redeclares has the base's type: the base's
        // own code (a library's) may still read it.
        // And it is the same kind of member: an own field of the instance
        // or one of the prototype, one that takes stores or not. (A field
        // set over the base's getter throws; one of the base's fields that
        // the class makes a getter throws when the base's constructor sets
        // it; and a spread copies an own field, not a prototype's.)
        if let Some(base) = &base {
            for (name, entry) in base {
                let Some(own) = props.get(name).filter(|_| written.contains(name)).cloned() else {
                    continue;
                };
                // A method or getter of the base's prototype isn't
                // overridden: the base's own code (its constructor among
                // it) would call the class's on an instance whose fields
                // the class hasn't set yet.
                if self.main_subst.resolve_presence(&entry.own).is_abs() {
                    return Err(crate::error::TypeError::TypeMismatch {
                        expected: format!(
                            "a class that doesn't override `{}`, a method or getter of its base \
                             (the base's code may call it before the class's fields are set)",
                            name.0
                        ),
                        found: "an override".to_string(),
                        span,
                    }
                    .into());
                }
                if own.ty != entry.ty {
                    self.unify(span, &entry.ty, &own.ty)?;
                }
                let same_kind = self
                    .unify_presence(span, &entry.own, &own.own)
                    .and_then(|()| self.unify_presence(span, &entry.writable, &own.writable));
                if same_kind.is_err() {
                    return Err(crate::error::TypeError::TypeMismatch {
                        expected: format!(
                            "a redeclared `{}` of the same kind as the base's (an own field or \
                             one of the prototype, writable or not)",
                            name.0
                        ),
                        found: "a member of another kind".to_string(),
                        span,
                    }
                    .into());
                }
            }
        }
        let final_row = match row_tail {
            RowTail::Open(var) => RowType::open_entries(props, var),
            // Closed and Recursive both produce a closed row at the
            // surface — Recursive doesn't arise from a fresh row
            // var introduced by spread inference, but if a user
            // spreads a recursive-typed value the result is still
            // soundly closed for the keys we know about.
            _ => RowType::closed_entries(props),
        };
        let obj_type = Type::Row(final_row);

        // Unify the shared 'this' with the complete object type so
        // method bodies that mention `this.foo` see the correct
        // row. This is the equi-recursive bit.
        self.unify(span, &shared_this, &obj_type)?;

        let _ = had_spread;
        // A class's instance is its class's type (provisional until the
        // class is branded): what its constructor returns, so what a peer
        // makes with `new` is the class, the same type it is after.
        if let Some(id) = class {
            self.class_records.insert(id, obj_type);
            return Ok(Type::Named(id, Vec::new()));
        }
        Ok(self.zonk_head_into(obj_type))
    }

    /// The name of a method or getter member.
    /// The members of a derived class's base instance (see
    /// `crate::types::EXTEND_BASE`), from `EXTEND_BASE(B, instance)`: every
    /// field of `instance`'s type, its prototype's included. `B` must be
    /// declared without a body (an external class, a library's
    /// constructor): a checked class's methods would run with this class's
    /// instance, which has more fields, as `this`.
    fn extended_base(
        &mut self,
        env: &TypeEnv,
        arguments: &[Expr],
    ) -> InferResult<BTreeMap<PropName, FieldEntry>> {
        let [Expr::Ident {
            name: base,
            span: base_span,
        }, instance] = arguments
        else {
            unreachable!("the parser writes EXTEND_BASE(B, instance)");
        };
        let key = self.key_of(*base_span, base);
        let declared = env.lookup_key(&key).is_some_and(|b| b.extendable);
        if !declared {
            return Err(crate::error::TypeError::InvalidSyntax {
                message: format!(
                    "`{base}` isn't a class declared without a body, so a class can't extend it: a \
                     checked class's methods are checked with its own instance as `this`, and \
                     would run on this one's, and a function declared without a body needn't \
                     be a class (declare the base as one, `/** class {base} {{ … }} */ class \
                     {base};`, or use a factory function)"
                ),
                span: *base_span,
            }
            .into());
        }
        let ty = self.infer_expr(env, instance)?;
        let ty = match self.zonk(&ty) {
            Type::Named(id, args) => self
                .unroll_named(id, &args)
                .unwrap_or(Type::Named(id, args)),
            t => t,
        };
        let row = self.coerce_to_row(&ty, *base_span)?;
        let props = std::sync::Arc::unwrap_or_clone(row.props.into_map());
        Ok(props)
    }

    fn member_name(&self, prop: &PropDef) -> Option<PropName> {
        match prop {
            PropDef::Method { key, .. } | PropDef::Getter { key, .. } => {
                Some(self.prop_key_to_name(key))
            }
            _ => None,
        }
    }

    /// An annotated method's name and entry, its type its annotation's
    /// with the `this` it will be checked with (the object `this_ty`, or
    /// none for one whose body doesn't mention `this`; see
    /// `infer_object_member`). `None` for anything else, or an annotation
    /// that doesn't parse (reported when the method is checked).
    fn annotated_member(
        &mut self,
        prop: &PropDef,
        this_ty: &Type,
    ) -> Option<(PropName, FieldEntry)> {
        let PropDef::Method {
            key,
            body,
            type_annotation: Some(annotation),
            proto,
            ..
        } = prop
        else {
            return None;
        };
        let span = Span::new(annotation.span.start, annotation.span.end);
        let (ty, var_map, next_pvar) = super::super::type_parser::parse_type_annotation_with_pvars(
            &annotation.content,
            span,
            annotation.content_start,
            self.next_var_id(),
            self.next_pvar_id(),
            &self.type_aliases,
        )
        .ok()?;
        if let Some(&max) = var_map.values().max() {
            self.bump_var_id_to(max + 1);
        }
        self.bump_pvar_id_to(next_pvar);
        let this = if crate::ast::free_idents::mentions_this_in_stmt(body) {
            this_ty.clone()
        } else {
            Type::ArrowThis
        };
        let ty = crate::infer::lower::annotation_this(&ty, &this);
        let entry = if *proto {
            FieldEntry::proto(ty)
        } else {
            FieldEntry::pre(ty)
        };
        Some((self.prop_key_to_name(key), entry))
    }

    /// Check a method or getter of an object literal whose `this` is
    /// `this_ty`: its name and its entry in the object's row.
    fn infer_object_member(
        &mut self,
        env: &TypeEnv,
        prop: &PropDef,
        this_ty: &Type,
    ) -> InferResult<(PropName, FieldEntry)> {
        match prop {
            PropDef::Method {
                key,
                params,
                body,
                return_type_ast,
                type_annotation,
                proto,
                span: method_span,
            } => {
                let prop_name = self.prop_key_to_name(key);
                // Infer method with the shared 'this' type. A Python
                // method's `-> T` return annotation (if any) is checked
                // here too.
                // A method that never mentions `this` uses none: it can
                // be called on the object or taken off it.
                // (A class's, by its own `this`: a static one has none, but
                // may make an object whose methods do.)
                let reads_this = crate::ast::free_idents::mentions_this_in_stmt(body)
                    && (!*proto || crate::ast::visit::has_own_this(params, body));
                let this = if reads_this {
                    this_ty.clone()
                } else {
                    Type::ArrowThis
                };
                self.member_function = true;
                self.annotated_method = type_annotation.is_some();
                let method_type = self.infer_function_with_this(
                    env,
                    None,
                    params,
                    body,
                    type_annotation,
                    return_type_ast.as_ref(),
                    this,
                    *method_span,
                );
                self.member_function = false;
                self.annotated_method = false;
                let method_type = method_type?;
                // A class's method is on its prototype; an object
                // literal's is its own data property.
                let entry = if *proto {
                    FieldEntry::proto(method_type)
                } else {
                    FieldEntry::pre(method_type)
                };
                Ok((prop_name, entry))
            }
            PropDef::Getter {
                key,
                body,
                proto,
                span,
            } => {
                let prop_name = self.prop_key_to_name(key);
                // Bind `this` in the getter body to the shared
                // instance row so `this.foo` references see the
                // surrounding object's fields (same trick as
                // methods, but the getter's value type is just
                // the body's return type — there's no callable
                // wrapper). Inferred through a `return`-collection
                // frame so the getter's `return`s don't leak into an
                // enclosing function's return type.
                let getter_env = self.extend_env(
                    env,
                    crate::infer::env::Key::Name("this".to_string()),
                    "this",
                    crate::infer::env::Binding::mutable(TypeScheme::mono(this_ty.clone())),
                );
                self.member_function = true;
                let ret_type = self.infer_body_return_type(&getter_env, body, true, *span);
                self.member_function = false;
                let ret_type = ret_type?;
                // A getter is read, not stored to: a store throws. A
                // class's getter is on its prototype.
                let entry = if *proto {
                    FieldEntry::proto(ret_type)
                } else {
                    FieldEntry::getter(ret_type)
                };
                Ok((prop_name, entry))
            }
            _ => unreachable!("only methods and getters are checked as members"),
        }
    }

    /// The fields written after a spread whose operand isn't known yet,
    /// merged over its result `base`: they win over whatever it has.
    fn merge_written_fields(
        &mut self,
        span: Span,
        base: TVarName,
        written: BTreeMap<PropName, FieldEntry>,
    ) -> InferResult<(BTreeMap<PropName, FieldEntry>, RowTail)> {
        if written.is_empty() {
            return Ok((written, RowTail::Open(base)));
        }
        // A written field is there, so it wins over whatever the spread
        // gives, and keeps its own entry: a getter stays one (a spread's
        // copy rule, which makes every field a value's, is the operand's).
        // The spread's result keeps the rest, beyond the written labels.
        let base_row =
            self.extend_row_with(span, RowType::empty_open(base), written.keys().cloned())?;
        let base_row = self.row_view(base_row);
        let mut props = std::sync::Arc::unwrap_or_clone(base_row.props.into_map());
        props.extend(written);
        Ok((props, base_row.tail))
    }

    /// Resolve `Spread(operand, so_far, result)` (`{...so_far,
    /// ...operand}` is a `result`) once the operand's type is known: as
    /// a spread of a value of that type. While it is a variable it waits.
    pub(crate) fn resolve_spread(
        &mut self,
        operand: &Type,
        so_far: &Type,
        result: &Type,
        span: Span,
    ) -> InferResult<()> {
        let operand = self.zonk(operand);
        if matches!(operand, Type::Var(TVarName::Flex(_))) {
            self.add_constraint(
                TypePred::spread(operand, so_far.clone(), result.clone()),
                span,
            );
            return Ok(());
        }
        let spread_row = self.coerce_to_row(&operand, span)?;
        let so_far_row = self.coerce_to_row(so_far, span)?;
        let mut merged = self.merge_spread(span, so_far_row, spread_row)?;
        // The literal's row holds the absent call signature beside
        // `result` (its tail), so `result` doesn't: kept, it would meet
        // the operand's tail, which may be `result`'s own (`x = {...x}`),
        // in a cycle.
        merged
            .props
            .edit(|props| props.remove(&PropName(crate::types::CALLABLE_KEY.to_string())));
        let merged = match merged.tail {
            RowTail::Open(var) => RowType::open_entries(merged.props, var),
            _ => RowType::closed_entries(merged.props),
        };
        self.unify(span, result, &Type::Row(merged))
    }

    /// The row of `{...so_far, ...spread}`: the operand's fields win,
    /// except where it may lack one.
    ///
    /// Field by field (`e` before, `v` the operand's): a present `v`
    /// wins, an absent one leaves `e`; where `v` may be either, `e` and
    /// `v` must agree on the type, and the result is present if `e` is
    /// (otherwise their presences must agree too, as a presence can't be
    /// "either"). An open row's unknown part may hold any label the other
    /// side names, so it is first extended with those labels, at fresh
    /// presences and types; two open rows then share their unknown parts.
    /// (Taking the operand's tail alone, as this used to, was unsound:
    /// with `function f(o) { return {a: 1, ...o}; }`, `f({a: "s"}).a`
    /// was a number.) A recursive tail counts as closed, as it does for
    /// the finished literal.
    fn merge_spread(
        &mut self,
        span: Span,
        so_far: RowType,
        spread: RowType,
    ) -> InferResult<RowType> {
        // The operand is an object, not a function: a spread copies own
        // properties, never a call signature (`{...f}` was callable, and
        // `dynamics` doesn't spread a function), so its call signature,
        // its unknown part's included, is absent.
        let callable = PropName(crate::types::CALLABLE_KEY.to_string());
        let spread = self.row_view(spread);
        let mut spread = self.extend_row_with(span, spread, std::iter::once(callable.clone()))?;
        let operand = Type::Row(spread.clone());
        let call_entry = spread.props.edit(|props| props.remove(&callable));
        if let Some(call) = &call_entry {
            if self
                .unify_presence(span, &call.presence, &Presence::Abs)
                .is_err()
            {
                return Err(crate::error::TypeError::TypeMismatch {
                    expected: "an object".to_string(),
                    found: self.show(&operand),
                    span,
                }
                .into());
            }
        }
        let so_far = self.extend_row_with(span, so_far, spread.props.keys().cloned())?;
        let spread = self.row_view(spread);
        let spread = self.extend_row_with(span, spread, so_far.props.keys().cloned())?;
        let mut so_far = self.row_view(so_far);
        let tail = match (so_far.tail.clone(), spread.tail.clone()) {
            (RowTail::Open(a), RowTail::Open(b)) => {
                self.unify(
                    span,
                    &Type::Row(RowType::empty_open(a)),
                    &Type::Row(RowType::empty_open(b.clone())),
                )?;
                RowTail::Open(b)
            }
            (RowTail::Open(a), _) | (_, RowTail::Open(a)) => RowTail::Open(a),
            _ => RowTail::Closed,
        };
        let mut merged_props = so_far.props.take_map();
        for (k, v) in spread.props {
            // What the spread copies of the operand's property: an own one
            // (a getter's value too) as a field that holds a value; a
            // member of a class's prototype, nothing. A property not
            // known to be on the prototype is taken as an own one.
            let vp = match self.main_subst.resolve_presence(&v.own) {
                Presence::Abs => Presence::Abs,
                own => {
                    if matches!(own, Presence::Var(_)) {
                        self.unify_presence(span, &own, &Presence::Pre)?;
                    }
                    self.main_subst.resolve_presence(&v.presence)
                }
            };
            let copy = FieldEntry {
                presence: vp.clone(),
                ty: v.ty.clone(),
                writable: Presence::Pre,
                own: Presence::Pre,
            };
            let merged = match merged_props.remove(&k) {
                None => copy,
                Some(e) => {
                    let ep = self.main_subst.resolve_presence(&e.presence);
                    match (ep, vp) {
                        (_, Presence::Pre) => copy,
                        (_, Presence::Abs) => e,
                        (Presence::Abs, _) => copy,
                        (Presence::Pre, _) => {
                            self.unify(span, &e.ty, &v.ty)?;
                            e
                        }
                        (ep @ Presence::Var(_), vp) => {
                            self.unify_presence(span, &ep, &vp)?;
                            self.unify(span, &e.ty, &v.ty)?;
                            copy
                        }
                    }
                }
            };
            merged_props.insert(k, merged);
        }
        // An open result shares a tail with the operand, whose call
        // signature was just made absent: the result's is absent too, as
        // the same entry, so that `x = {...x}` unifies the two rows
        // without a cycle through the tail.
        if let (RowTail::Open(_), Some(call)) = (&tail, call_entry) {
            merged_props.entry(callable).or_insert(FieldEntry {
                presence: Presence::Abs,
                ..call
            });
        }
        Ok(RowType {
            props: merged_props.into(),
            tail,
        })
    }

    /// The fields of a spread's operand (`arg`) that the object keeps
    /// (no member written after it, `after`, replaces them) fitted to the
    /// expected record's now, before the members written after the spread
    /// are checked against their slots: the operand often says what the
    /// slots' type variables are (`{ ...listProps(items), onActivate:
    /// (it) => … }`, where `items` says what `it` is). The object as a
    /// whole is fitted to the expected type afterwards anyway, so this
    /// only moves that earlier. After another spread it waits (a later
    /// spread may replace them).
    fn fit_spread_fields(
        &mut self,
        span: Span,
        arg: &Type,
        expected: &RowType,
        after: &[PropDef],
    ) -> InferResult<()> {
        if after.iter().any(|p| matches!(p, PropDef::Spread { .. })) {
            return Ok(());
        }
        let written: std::collections::BTreeSet<PropName> = after
            .iter()
            .filter_map(|p| match p {
                PropDef::Property { key, .. }
                | PropDef::Method { key, .. }
                | PropDef::Getter { key, .. }
                | PropDef::Setter { key, .. } => Some(self.prop_key_to_name(key)),
                PropDef::Spread { .. } => None,
            })
            .collect();
        let mut operand = self.zonk_head(arg);
        if let Type::Named(id, args) = &operand {
            if !self.is_nominal_type(*id) {
                if let Some(unrolled) = self.unroll_named(*id, args) {
                    operand = unrolled;
                }
            }
        }
        if !matches!(operand, Type::Row(_)) {
            return Ok(());
        }
        for (name, slot) in &expected.props {
            if written.contains(name) || name.0 == crate::types::CALLABLE_KEY {
                continue;
            }
            let Some(entry) = self.row_field_entry(&operand, &name.0) else {
                continue;
            };
            // Only a field the spread copies for sure: present, an own one.
            if !self.main_subst.resolve_presence(&entry.presence).is_pre()
                || !self.main_subst.resolve_presence(&entry.own).is_pre()
            {
                continue;
            }
            self.subsume(span, &entry.ty, &slot.ty)?;
        }
        Ok(())
    }

    /// `row`, its open tail extended with those of `labels` it doesn't
    /// name, each at a fresh presence and type.
    fn extend_row_with(
        &mut self,
        span: Span,
        row: RowType,
        labels: impl Iterator<Item = PropName>,
    ) -> InferResult<RowType> {
        let RowTail::Open(tail) = row.tail.clone() else {
            return Ok(row);
        };
        let mut extra = BTreeMap::new();
        for k in labels.filter(|k| !row.props.contains_key(k)) {
            let entry = FieldEntry {
                presence: Presence::Var(self.fresh_pvar()),
                ty: self.fresh_type_var(),
                writable: Presence::Var(self.fresh_pvar()),
                own: Presence::Var(self.fresh_pvar()),
            };
            extra.insert(k, entry);
        }
        if extra.is_empty() {
            return Ok(row);
        }
        let rest = self.fresh_flex();
        self.unify(
            span,
            &Type::Row(RowType::empty_open(tail)),
            &Type::Row(RowType::open_entries(extra, rest)),
        )?;
        Ok(self.row_view(row))
    }

    /// `row` with the fields its bound tail variables hold (zonking
    /// leaves a bound tail in place).
    fn row_view(&mut self, row: RowType) -> RowType {
        let mut row = row;
        while let RowTail::Open(v) = row.tail.clone() {
            match self.zonk_head(&Type::Var(v.clone())) {
                Type::Row(rest) => {
                    row.props.edit(|props| {
                        for (k, e) in rest.props.iter() {
                            props.entry(k.clone()).or_insert_with(|| e.clone());
                        }
                    });
                    row.tail = rest.tail;
                }
                Type::Var(w) if w != v => row.tail = RowTail::Open(w),
                // The rest is a recursive record: a class's instance, whose
                // methods give it, that the class's own body made.
                Type::Named(id, args) => match self.unroll_named(id, &args) {
                    Some(rest @ Type::Row(_)) => {
                        let Type::Row(rest) = rest else {
                            unreachable!("a row");
                        };
                        row.props.edit(|props| {
                            for (k, e) in rest.props.iter() {
                                props.entry(k.clone()).or_insert_with(|| e.clone());
                            }
                        });
                        row.tail = rest.tail;
                    }
                    _ => break,
                },
                _ => break,
            }
        }
        row
    }

    /// Whether `expr` is an object literal of the shape of the record
    /// `ty` (a closed record, or an alias of one): it writes each field
    /// the record must have, and no other. Such a literal beside a value
    /// of type `ty` (the default in `m.get(k) ?? {sel: 0, from: null}`,
    /// a branch of `c ? s : {…}`) is meant as one, so it is checked
    /// against `ty`, as if annotated, rather than synthesised and joined:
    /// synthesised, its `null` is a `Null` field, and a record with a
    /// `String | Null` field doesn't join one (fields are invariant). A
    /// literal of another shape is synthesised and joined as before
    /// (giving a union of the two records, say).
    pub(in crate::infer) fn object_literal_of_record_shape(
        &mut self,
        expr: &Expr,
        ty: &Type,
    ) -> bool {
        if self.language != crate::ast::SourceLanguage::JavaScript {
            return false;
        }
        let Expr::Object { properties, .. } = expr else {
            return false;
        };
        // (Plain `key: value` fields only.)
        let Some(keys) = Self::written_keys(properties) else {
            return false;
        };
        let mut resolved = self.zonk_head(ty);
        if let Type::Named(id, args) = &resolved {
            if self.is_nominal_type(*id) {
                return false;
            }
            match self.unroll_named(*id, args) {
                Some(unrolled) => resolved = unrolled,
                None => return false,
            }
        }
        let Type::Row(row) = resolved else {
            return false;
        };
        if !row.is_closed() {
            return false;
        }
        keys.iter()
            .all(|k| row.props.contains_key(&PropName(k.clone())))
            && row.props.iter().all(|(k, e)| {
                keys.contains(&k.0)
                    || !matches!(self.main_subst.resolve_presence(&e.presence), Presence::Pre)
            })
    }

    /// `expr`, an object literal of the shape of the record `ty` (see
    /// [`Self::object_literal_of_record_shape`]) whose values are simple,
    /// checked against `ty`: `Some(ty)` if it fits. If it doesn't (`{kind:
    /// "b", v: 0}` beside a `{kind: "a", v: Number}`), the attempt is
    /// undone and `None` returned, and the caller synthesises and joins
    /// the literal as before (making a union, say). Only a literal of
    /// simple values (see `simple_literal_value`) is tried: checking one
    /// generalises nothing and reads no function, so undoing it is
    /// whole; another is synthesised.
    pub(in crate::infer) fn check_record_literal(
        &mut self,
        env: &TypeEnv,
        expr: &Expr,
        ty: &Type,
    ) -> Option<Type> {
        if !simple_literal_value(expr) || !self.object_literal_of_record_shape(expr, ty) {
            return None;
        }
        let snap = self.snapshot_inference();
        let (errors, warnings) = (self.errors.len(), self.warnings.len());
        match self.quietly(|s| s.check_expr(env, expr, ty)) {
            Ok(_) if self.errors.len() == errors => Some(self.zonk_head(ty)),
            _ => {
                self.restore_snapshot(snap);
                self.errors.truncate(errors);
                self.warnings.truncate(warnings);
                None
            }
        }
    }

    /// Bidirectional checking for an object literal against an
    /// expected row (or union of rows). Returns `Ok(Some(ty))` when
    /// the contextual rule applies, `Ok(None)` when the caller
    /// should fall back to plain synthesis (e.g. expected is a fresh
    /// var, a primitive, or anything other than a row/union of
    /// rows). Errors are real type errors and propagate.
    ///
    /// The "checking" specifically means: each property value is
    /// checked against the expected per-field type (`check_expr`),
    /// not synthesised then subsumed. This propagates singleton
    /// literal types into property values that the synthesis path
    /// (`infer_object`) would have widened.
    ///
    /// Limitations: only handles plain `PropDef::Property` entries.
    /// Methods, getters, setters, and spreads bail to the synthesis
    /// fallback — if the user wants those, they'll go through the
    /// synthesis-mode widening rule.
    /// Whether `name` is an optional field (`name?: T`) of `declared`, the
    /// record an object literal at `span` is checked against: undecided
    /// there, or decided present for this literal by a call that filled
    /// in its argument's optional fields (`fill_optional_fields`).
    fn is_optional_field(&mut self, declared: &Type, name: &PropName, span: Span) -> bool {
        if let Type::Row(row) = declared {
            if let Some(e) = row.props.get(name) {
                if matches!(
                    self.main_subst.resolve_presence(&e.presence),
                    crate::types::Presence::Var(_)
                ) {
                    return true;
                }
            }
        }
        self.pending_optional_params
            .iter()
            .any(|(_, present, at, slot)| {
                *present
                    && *at == span
                    && matches!(slot, crate::infer::OptionalSlot::Field(k) if *k == name.0)
            })
    }

    /// `err` is a value that doesn't fit the optional field `name?: T`:
    /// when it would fit `T | Undefined`, the `Undefined` is why, and the
    /// note says what `?` means. A field written `undefined` is there, so
    /// `{x: 0, ...o}` would be `undefined` too, and inty types it `T`.
    fn note_undefined_in_optional_field(
        &mut self,
        env: &TypeEnv,
        value: &Expr,
        name: &PropName,
        field: &Type,
        err: &mut crate::error::IntyError,
    ) {
        // Only a simple value is checked again, and undone: checking one
        // generalises nothing and solves no constraint (see
        // `check_record_literal`), where a call's would, which a
        // speculative check mustn't (`restore_snapshot`).
        if self.quiet > 0 || !simple_literal_value(value) {
            return;
        }
        let snap = self.snapshot_inference();
        let (errors, warnings) = (self.errors.len(), self.warnings.len());
        let with_undefined = Type::maybe(crate::types::Nothing::Undefined, field.clone());
        let fits = self
            .quietly(|s| s.check_expr(env, value, &with_undefined))
            .is_ok()
            && self.errors.len() == errors;
        self.restore_snapshot(snap);
        self.errors.truncate(errors);
        self.warnings.truncate(warnings);
        if !fits {
            return;
        }
        let (name, ty) = (&name.0, self.display_type(field));
        let note = format!(
            "`{name}?: {ty}` is a field that may be left out, not one that may be \
             `undefined`: leave `{name}` out, or declare it `{name}?: {ty} | Undefined`"
        );
        if let Some(crate::error::TypeError::UnificationError { context, .. }) = err.as_type_mut() {
            *context = Some(match context.take() {
                Some(c) => format!("{c}; {note}"),
                None => note,
            });
        }
    }

    pub(in crate::infer) fn try_check_object(
        &mut self,
        env: &TypeEnv,
        properties: &[PropDef],
        span: Span,
        expected: &Type,
    ) -> InferResult<Option<Type>> {
        // Distribute over a union: pick the unique arm whose row
        // shape (key set) the literal's keys fit: each key the literal
        // writes is the arm's, and each of the arm's it leaves out is
        // optional (`l?: T`), as the single-row case below takes it.
        if let Type::Union(members) = expected {
            let lit_keys: std::collections::BTreeSet<PropName> = properties
                .iter()
                .filter_map(|p| match p {
                    PropDef::Property { key, .. }
                    | PropDef::Method { key, .. }
                    | PropDef::Getter { key, .. }
                    | PropDef::Setter { key, .. } => Some(self.prop_key_to_name(key)),
                    PropDef::Spread { .. } => None,
                })
                .collect();
            let mut shaped: Vec<Type> = Vec::new();
            // Of those, the arms whose keys are exactly the literal's: one
            // of them is the arm when the tag doesn't decide (`{a}` is
            // `{a} | {a, b?}`'s first arm).
            let mut exact: Vec<Type> = Vec::new();
            for m in members {
                let mut m_resolved = self.zonk_head(m);
                // A recursive alias arm (`B | Null`) is its unrolling.
                if let Type::Named(id, args) = &m_resolved {
                    if !self.is_nominal_type(*id) {
                        if let Some(unrolled) = self.unroll_named(*id, args) {
                            m_resolved = unrolled;
                        }
                    }
                }
                if let Type::Row(row) = &m_resolved {
                    if !row.is_closed() {
                        continue;
                    }
                    // A field is required, optional (undecided), or absent
                    // (an optional one a call's argument leaves out, filled
                    // in before it is checked).
                    use crate::types::Presence;
                    let mut fits = lit_keys.iter().all(|k| row.props.contains_key(k));
                    let mut present = 0;
                    for (k, e) in row.props.iter() {
                        let p = self.main_subst.resolve_presence(&e.presence);
                        match (lit_keys.contains(k), p) {
                            (true, Presence::Abs) | (false, Presence::Pre) => fits = false,
                            (_, Presence::Abs) => {}
                            _ => present += 1,
                        }
                    }
                    if !fits {
                        continue;
                    }
                    if present == lit_keys.len() {
                        exact.push(m_resolved.clone());
                    }
                    shaped.push(m_resolved.clone());
                }
            }
            if shaped.len() == 1 {
                return self.try_check_object(env, properties, span, &shaped[0]);
            }
            // Several arms of the literal's shape: a discriminated union,
            // whose arm is the one whose tag the literal writes, a string or
            // a boolean literal in a field where each arm has a literal type
            // of one (the Lean model's `ObjCase.variant`).
            for prop in properties {
                let PropDef::Property { key, value, .. } = prop else {
                    continue;
                };
                let tag = match value {
                    Expr::Lit {
                        value: Literal::String(s),
                        ..
                    } => LitValue::String(s.clone()),
                    Expr::Lit {
                        value: Literal::Boolean(b),
                        ..
                    } => LitValue::Bool(*b),
                    _ => continue,
                };
                let name = self.prop_key_to_name(key);
                // The arms' types of the field: a tag field only if each
                // is a string or a boolean literal, all different.
                let tags: Vec<Option<LitValue>> = shaped
                    .iter()
                    .map(|arm| match arm {
                        Type::Row(row) => {
                            row.props
                                .get(&name)
                                .and_then(|e| match self.zonk_head(&e.ty) {
                                    Type::Literal(
                                        l @ (LitValue::String(_) | LitValue::Bool(_)),
                                    ) => Some(l),
                                    _ => None,
                                })
                        }
                        _ => None,
                    })
                    .collect();
                let distinct = tags
                    .iter()
                    .enumerate()
                    .all(|(i, a)| tags[..i].iter().all(|b| b != a));
                if tags.iter().any(Option::is_none) || !distinct {
                    continue;
                }
                return match tags.iter().position(|t| t.as_ref() == Some(&tag)) {
                    Some(i) => {
                        let arm = shaped[i].clone();
                        self.try_check_object(env, properties, span, &arm)
                    }
                    None => Ok(None),
                };
            }
            if exact.len() == 1 {
                return self.try_check_object(env, properties, span, &exact[0]);
            }
            // Otherwise defer to synthesis, where S-UnionR with the
            // exactly-one disambiguator can sort it out (or fail loudly).
            return Ok(None);
        }

        // Single row case: push expected per-field types into each
        // property value. Bail to synthesis on any complexity we
        // don't model (methods, spreads, missing/extra keys).
        // An optional field (`keep?: T`) is there or not as the literal
        // writes it, for this literal only (as a call fills a function's
        // optional parameters): one it leaves out is absent, not missing.
        let filled = match (expected, Self::written_keys(properties)) {
            (Type::Row(r), Some(keys)) if r.is_closed() => {
                Some(self.fill_optional_fields(expected, &keys, span))
            }
            _ => None,
        };
        let declared = expected;
        let expected = filled.as_ref().unwrap_or(expected);
        let expected_row = match expected {
            Type::Row(r) if r.is_closed() => r,
            _ => return Ok(None),
        };

        let mut props: BTreeMap<PropName, Type> = BTreeMap::new();
        // The first key the expected record doesn't have, and where it is
        // written. The literal is then not of the expected type whatever
        // its other fields are, but those are still checked against their
        // slots, so the error names that key rather than another field
        // whose value synthesis types differently (`headers: {…}` where a
        // `Dict<String>` is expected, beside an unknown `keepalive`).
        let mut extra: Vec<(PropName, &Expr, Span)> = Vec::new();
        for prop in properties {
            match prop {
                PropDef::Property {
                    key,
                    value,
                    type_annotation,
                    type_ast,
                    span: prop_span,
                } => {
                    // An IR-channel field annotation (Python `field: T`)
                    // isn't modelled on this bidirectional path; defer to
                    // synthesis (`infer_object`), which lowers and unifies
                    // it. In practice such fields only arise inside class
                    // factories, which synthesise their row anyway.
                    if type_ast.is_some() {
                        return Ok(None);
                    }
                    let prop_name = self.prop_key_to_name(key);
                    let Some(expected_prop_ty) =
                        expected_row.props.get(&prop_name).map(|e| e.ty.clone())
                    else {
                        // A key not in the expected record: the literal is
                        // rejected below, once nothing else sends it to
                        // synthesis (which would infer the value again).
                        // With a spread, synthesis decides.
                        if properties
                            .iter()
                            .any(|p| matches!(p, PropDef::Spread { .. }))
                        {
                            return Ok(None);
                        }
                        extra.push((prop_name, value, *prop_span));
                        continue;
                    };
                    if let Some(ann) = type_annotation {
                        // An inline annotation overrides the
                        // contextual expected — we still check the
                        // value against the user-stated type.
                        let ann_span = Span::new(ann.span.start, ann.span.end);
                        let typeof_table = self.build_typeof_table(env, &ann.content);
                        let is_jsdoc = ann.kind == AnnotationKind::JsDoc;
                        let parse_result = parse_type_annotation_with_typeof(
                            &ann.content,
                            ann_span,
                            ann.content_start,
                            self.next_var_id(),
                            self.next_pvar_id(),
                            &self.type_aliases,
                            &typeof_table,
                        );
                        let (annotated_type, var_map, next_pvar) = match parse_result {
                            Ok(triple) => triple,
                            Err(e) if is_jsdoc => {
                                self.warn(
                                    ann_span,
                                    format!(
                                        "ignoring `@type` annotation: {}",
                                        format_parse_error(&e)
                                    ),
                                );
                                let value_type = self.check_expr(env, value, &expected_prop_ty)?;
                                props.insert(prop_name, value_type);
                                continue;
                            }
                            // (Reported, the field unknown, as in synthesis.)
                            Err(e) => {
                                self.push_error(e.into());
                                self.check_expr(env, value, &expected_prop_ty)?;
                                props.insert(prop_name, Type::Error);
                                continue;
                            }
                        };
                        self.bump_pvar_id_to(next_pvar);
                        if let Some(&max) = var_map.values().max() {
                            self.bump_var_id_to(max + 1);
                        }
                        // A function property's annotation, as an object
                        // type's member, is of a function that uses no
                        // `this`: called on the object or taken off it.
                        let annotated_type =
                            crate::infer::lower::annotation_this(&annotated_type, &Type::ArrowThis);
                        let value_type = self.check_expr(env, value, &annotated_type)?;
                        self.subsume(ann_span, &value_type, &expected_prop_ty)?;
                        props.insert(prop_name, self.zonk(&annotated_type));
                    } else {
                        // A fresh object's field slot has the expected
                        // type; the value only has to fit it (a literal
                        // into a `Number` field is a value flowing, not a
                        // shared slot being reinterpreted).
                        self.declared_function = matches!(value, Expr::Function { .. });
                        let checked = self.check_expr(env, value, &expected_prop_ty);
                        self.declared_function = false;
                        if let Err(mut e) = checked {
                            if self.is_optional_field(declared, &prop_name, span) {
                                self.note_undefined_in_optional_field(
                                    env,
                                    value,
                                    &prop_name,
                                    &expected_prop_ty,
                                    &mut e,
                                );
                            }
                            return Err(e);
                        }
                        let slot = self.zonk_head(&expected_prop_ty);
                        props.insert(prop_name, slot);
                    }
                }
                // An object literal's own method (not a class's): like a
                // property, it only has to fit its slot, so one that uses
                // no `this` fits a method's slot (`m: (this: T) => R`) as
                // well as a plain function's. One that reads `this` reads
                // the object, which has the expected type.
                PropDef::Method {
                    key,
                    params,
                    body,
                    return_type_ast,
                    type_annotation,
                    proto: false,
                    span: method_span,
                } => {
                    let prop_name = self.prop_key_to_name(key);
                    let Some(expected_prop_ty) =
                        expected_row.props.get(&prop_name).map(|e| e.ty.clone())
                    else {
                        return Ok(None);
                    };
                    let this = if crate::ast::free_idents::mentions_this_in_stmt(body) {
                        expected.clone()
                    } else {
                        Type::ArrowThis
                    };
                    self.member_function = true;
                    self.annotated_method = type_annotation.is_some();
                    let method_type = self.infer_function_with_this(
                        env,
                        None,
                        params,
                        body,
                        type_annotation,
                        return_type_ast.as_ref(),
                        this,
                        *method_span,
                    );
                    self.member_function = false;
                    self.annotated_method = false;
                    let method_type = method_type?;
                    self.subsume(*method_span, &method_type, &expected_prop_ty)?;
                    let slot = self.zonk_head(&expected_prop_ty);
                    props.insert(prop_name, slot);
                }
                _ => {
                    // Class methods, getters, setters, spreads: synthesis
                    // fallback knows how to handle them; we don't (yet)
                    // push contextual types into them.
                    return Ok(None);
                }
            }
        }

        // Make sure every expected key is present (closed row
        // matching). Missing keys are a hard error here — we've
        // already committed to checking-mode for the visible props.
        let absent = |e: &FieldEntry| matches!(e.presence, crate::types::Presence::Abs);
        if expected_row
            .props
            .iter()
            .any(|(k, e)| !props.contains_key(k) && !absent(e))
        {
            return Ok(None); // synthesis will produce the right error
        }

        // The keys the expected record lacks: their values synthesised (for
        // the message), the first reported.
        let first_extra = extra.first().map(|(name, _, at)| (name.clone(), *at));
        for (name, value, at) in extra {
            let value_type = self.infer_expr(env, value)?;
            let value_type = self.widen(at, &value_type);
            props.insert(name, value_type);
        }
        let result = Type::Row(crate::types::RowType::closed(props));
        if let Some((field, at)) = first_extra {
            return Err(crate::error::TypeError::FieldPresenceMismatch {
                field: field.0,
                with: crate::error::ShownType::ty(&result),
                without: crate::error::ShownType::ty(declared),
                member: None,
                span: at,
            }
            .into());
        }
        // Final sanity check against the expected row — any
        // outstanding constraints (e.g. from row-tail variables)
        // resolve here.
        self.subsume(span, &result, expected)?;
        Ok(Some(self.zonk_head(&result)))
    }

    /// Infer `Expr::RestRow { source, excluded }` — the synthetic
    /// node emitted when desugaring `const {a, ...rest} = obj`. The
    /// source's type must be a row (or a free variable, in which
    /// case we pin it to a row). The result is that row with
    /// `excluded` keys removed; the tail (open or closed) is
    /// preserved so a row variable still carries "the rest of the
    /// caller's row" through.
    pub(in crate::infer) fn infer_rest_row(
        &mut self,
        env: &TypeEnv,
        source: &Expr,
        excluded: &[String],
        span: Span,
    ) -> InferResult<Type> {
        let source_ty = self.infer_expr(env, source)?;
        let row = self.coerce_to_row(&source_ty, span)?;
        // As a spread, it copies own properties only: no member of a
        // class's prototype, no static, no call signature.
        let row = self.merge_spread(span, RowType::empty_closed(), row)?;
        let mut new_props = row.props.clone();
        new_props.edit(|props| {
            for key in excluded {
                props.remove(&PropName(key.clone()));
            }
        });
        let new_row = RowType {
            props: new_props,
            tail: row.tail,
        };
        Ok(Type::Row(new_row))
    }

    /// Resolve a type that's expected to be a row (because an
    /// object spread or destructuring rest is operating on it).
    /// If the type is already a row, return it unchanged. If it's
    /// a free type variable, unify it with a fresh open row.
    /// Otherwise reject with a span-anchored diagnostic.
    pub(in crate::infer) fn coerce_to_row(
        &mut self,
        ty: &Type,
        span: Span,
    ) -> InferResult<RowType> {
        let resolved = self.zonk_head(ty);
        match resolved {
            Type::Row(row) => Ok(row),
            // A class instance (or any brand) spreads its fields, as
            // field access sees through the brand.
            Type::Named(id, args) if self.is_nominal_type(id) => {
                match self.unroll_named(id, &args) {
                    Some(unrolled) => self.coerce_to_row(&unrolled, span),
                    None => Err(crate::error::TypeError::TypeMismatch {
                        expected: format!("{}", Type::Row(RowType::empty_closed())),
                        found: self.show(&Type::Named(id, args)),
                        span,
                    }
                    .into()),
                }
            }
            Type::Var(_) => {
                // Open row of unknown shape; pin the type variable
                // to a fresh open row so it can be merged in.
                let row_var = self.fresh_tvar_name();
                let row = RowType::empty_open(row_var);
                let row_ty = Type::Row(row.clone());
                self.unify(span, &resolved, &row_ty)?;
                Ok(row)
            }
            other => Err(crate::error::TypeError::TypeMismatch {
                expected: format!("{}", Type::Row(RowType::empty_closed())),
                found: format!("{}", other),
                span,
            }
            .into()),
        }
    }

    /// Generate a fresh row-tail variable name. Mirrors the bare
    /// type-var helper but flagged as a row variable through its
    /// usage in `RowTail::Open`. (It must allocate the id: returning
    /// `next_var_id()` without doing so handed the same variable to the
    /// next `fresh_flex`, tying unrelated types together.)
    fn fresh_tvar_name(&mut self) -> TVarName {
        self.fresh_flex()
    }

    /// Convert a property key to a property name.
    fn prop_key_to_name(&self, key: &PropKey) -> PropName {
        match key {
            PropKey::Ident(s) => PropName(s.clone()),
            PropKey::String(s) => PropName(s.clone()),
            PropKey::Number(n) => PropName(n.to_string()),
        }
    }

    /// Infer the type of a member access (obj.prop).
    pub(in crate::infer) fn infer_member(
        &mut self,
        env: &TypeEnv,
        object: &Expr,
        property: &str,
        span: Span,
    ) -> InferResult<Type> {
        let obj_type = self.infer_expr(env, object)?;
        let obj_type = self.zonk_head(&obj_type);
        // (After the object's own members.) Only a store's target needs
        // it (see `infer_store_target`).
        if self.recording_member_receiver {
            self.last_member_receiver = Some(obj_type.clone());
        }
        self.infer_member_on_type(&obj_type, property, span)
    }

    /// Look up a property on a (substituted) object type. Used by
    /// `infer_member` after evaluating the object expression, by
    /// optional-chain handling for each segment, by call-expression
    /// handling to extract the method type without re-inferring the
    /// receiver, and recursively for union elimination.
    /// The type of the property `property` of an array of `elem`s: its
    /// `length`, or one of its methods, as the program's language has
    /// them; `None` for a property arrays don't have.
    pub(crate) fn array_member_type(&mut self, elem: &Type, property: &str) -> Option<Type> {
        if property == "length" {
            return Some(Type::Number);
        }
        // What iterating it gives (a record of reads iterated, which an
        // array may turn out to be: see `resolve_iterable`).
        if property == crate::types::ITER_KEY {
            return Some(elem.clone());
        }
        // The primitive-method surface is language-specific: Python
        // `list` vs JavaScript `Array` (issue #67). Lua has no
        // method-call surface on sequences (yet).
        let method = match self.language {
            crate::ast::SourceLanguage::Python | crate::ast::SourceLanguage::Starlark => {
                crate::builtins::python_list_method_type(self, elem, property)
            }
            crate::ast::SourceLanguage::JavaScript => {
                crate::builtins::array_method_type(self, elem, property)
            }
            crate::ast::SourceLanguage::Lua => None,
        }?;
        Some(self.declared_callbacks_detached(&method))
    }

    /// A member of the standard library's `FinalizationRegistry<T>`
    /// (`obj_type`), each read with a fresh type for what it takes that
    /// the registry doesn't fix: `register(target, held: T, token?)` and
    /// `unregister(token) => Boolean`, a method of the registry. `None`
    /// for anything else.
    fn finalization_member(&mut self, obj_type: &Type, property: &str) -> Option<Type> {
        use crate::types::FuncParam;
        let Type::Named(id, args) = obj_type else {
            return None;
        };
        let registry = self
            .stdlib_aliases
            .get("FinalizationRegistry")?
            .nominal_id?;
        let ([held], true) = (args.as_slice(), *id == registry) else {
            return None;
        };
        let held = held.clone();
        let (params, ret) = match property {
            "register" => {
                let target = self.fresh_type_var();
                let token = self.fresh_type_var();
                let optional = self.fresh_pvar();
                (
                    vec![
                        FuncParam::required(target),
                        FuncParam::required(held),
                        FuncParam::optional(optional, token),
                    ],
                    Type::Undefined,
                )
            }
            "unregister" => (
                vec![FuncParam::required(self.fresh_type_var())],
                Type::Boolean,
            ),
            _ => return None,
        };
        // A method of the registry: its `this` is the receiver as a call
        // binds it, the brand seen through (`method_receiver`).
        let this = self
            .unroll_named(*id, args)
            .unwrap_or_else(|| obj_type.clone());
        Some(Type::wrap_callable(Type::raw_func_with_params(
            Some(this),
            params,
            ret,
        )))
    }

    pub(crate) fn infer_member_on_type(
        &mut self,
        obj_type: &Type,
        property: &str,
        span: Span,
    ) -> InferResult<Type> {
        // Error sentinel propagates through member access. A binding
        // that already failed produces `Type::Error`; any `.foo` /
        // `.bar` reached from it is also `Error`, so subsequent uses
        // don't generate noise.
        if matches!(obj_type, Type::Error) {
            let _ = property;
            let _ = span;
            return Ok(Type::Error);
        }

        // Singleton literal types are values of their base type — every
        // operation defined on `String` is defined on `Lit("hi")`.
        // Route property lookups through the base so e.g.
        // `"hello".length` works after `infer_literal` started
        // synthesising singletons.
        if let Type::Literal(lit) = obj_type {
            return self.infer_member_on_type(&lit.base_type(), property, span);
        }
        if let Some(member) = self.finalization_member(obj_type, property) {
            return Ok(member);
        }

        // Union elimination: read the property from every member and
        // join the results. Fails if any member lacks the property at
        // a compatible type. This is the load-bearing rule that lets
        // users *do* something with a union after they've formed one.
        if let Type::Union(members) = obj_type {
            let mut result: Option<Type> = None;
            for m in members {
                let m_resolved = self.zonk_head(m);
                let prop_ty = self.infer_member_on_type(&m_resolved, property, span)?;
                result = Some(match result {
                    None => prop_ty,
                    Some(acc) => self.union_of(span, &acc, &prop_ty),
                });
            }
            // The empty union (`never`) can be accessed at any property
            // — it's unreachable. Synthesise `never` for the result.
            return Ok(result.unwrap_or_else(Type::never));
        }

        // Built-in prototype methods on primitive carriers. Each match
        // arm returns a fresh function type; polymorphic methods bind
        // their type variables when the surrounding call unifies.
        use crate::ast::SourceLanguage;
        let language = self.language;
        match obj_type {
            // `d.key` on a JavaScript `Dict<V>` reads that key.
            Type::Map(value) if language == SourceLanguage::JavaScript => {
                return Ok(self.dict_read(value));
            }
            // Python / Starlark: a dict's methods (its entries are read by
            // subscript, not as attributes).
            Type::Map(value) if language.is_python_like() => {
                if let Some(ty) = crate::builtins::python_dict_method_type(self, value, property) {
                    return Ok(self.declared_callbacks_detached(&ty));
                }
            }
            Type::Array(elem_ty) => {
                if let Some(ty) = self.array_member_type(elem_ty, property) {
                    // `join` and `toString` convert each element.
                    if language == SourceLanguage::JavaScript
                        && matches!(property, "join" | "toString")
                    {
                        self.require_stringable(elem_ty, span)?;
                    }
                    return Ok(ty);
                }
            }
            Type::Number if language == SourceLanguage::JavaScript => {
                if let Some(ty) = crate::builtins::number_method_type(self, property) {
                    return Ok(ty);
                }
            }
            Type::Boolean if language == SourceLanguage::JavaScript => {
                if let Some(ty) = crate::builtins::boolean_method_type(property) {
                    return Ok(ty);
                }
            }
            Type::String => {
                if property == "length" {
                    return Ok(Type::Number);
                }
                let method = match language {
                    SourceLanguage::Python | SourceLanguage::Starlark => {
                        crate::builtins::python_string_method_type(self, property)
                    }
                    SourceLanguage::JavaScript => {
                        crate::builtins::string_method_type(self, property)
                    }
                    SourceLanguage::Lua => None,
                };
                if let Some(ty) = method {
                    return Ok(self.declared_callbacks_detached(&ty));
                }
            }
            Type::Promise(inner_ty) => {
                if let Some(ty) =
                    crate::builtins::promise_method_type(self, inner_ty, property, span)?
                {
                    return Ok(self.declared_callbacks_detached(&ty));
                }
            }
            Type::TypedArray(kind) => {
                if let Some(ty) = crate::builtins::typed_array_member_type(self, *kind, property) {
                    return Ok(self.declared_callbacks_detached(&ty));
                }
            }
            Type::Regex => {
                // Regex.prototype methods. `test` is a Boolean
                // predicate; `match`/`exec` would return
                // `match-info | Null` in JS, but inty has no nullable
                // types — for now we type them optimistically (assume a
                // match), letting downstream code that checks
                // `=== null` fail to narrow.
                if let Some(ty) = crate::builtins::regex_method_type(self, property) {
                    return Ok(self.declared_callbacks_detached(&ty));
                }
            }
            Type::Row(row) => {
                // Direct hit in the row's own props is the common case
                // and avoids creating unnecessary type variables.
                if let Some(entry) = row.props.get(&PropName(property.to_string())) {
                    let entry = entry.clone();
                    return self.read_field_entry(&entry, span);
                }
                // Otherwise the property may live in a row reached
                // through the tail (e.g., a flex tail bound by an
                // earlier unification to another row).
                if let Some(entry) = self.lookup_entry_in_row_tail(row, property) {
                    return self.read_field_entry(&entry, span);
                }
                // `f.toString()`: a function's source text.
                if language == SourceLanguage::JavaScript
                    && property == "toString"
                    && matches!(row.tail, crate::types::RowTail::Closed)
                    && row.props.keys().any(crate::types::is_callable_key)
                {
                    return Ok(crate::builtins::with_receiver(
                        Type::simple_func(vec![], Type::String),
                        Type::Row(row.clone()),
                    ));
                }
                // If property still not found and row is closed, the
                // unification fall-through below will report it.
            }
            Type::Module(m) => {
                if let Some(scheme) = m.exports.get(property) {
                    let ty = self.instantiate(scheme);
                    return Ok(self.zonk_head_into(ty));
                }
                return Err(crate::error::TypeError::Module {
                    message: format!("module {:?} has no export named {:?}", m.source, property),
                    span,
                }
                .into());
            }
            // Nominal types have brand identity but *transparent* field
            // access: unroll to the representation (e.g. a class's
            // instance row) and read the property from there. The value's
            // type stays nominal everywhere else — only this read sees
            // through. Equi-recursive named types are intentionally left
            // to the row-constraint fall-through below, which already
            // handles them by unrolling during unification.
            Type::Named(id, args) if self.is_nominal_type(*id) => {
                if let Some(unrolled) = self.unroll_named(*id, args) {
                    return self.infer_member_on_type(&unrolled, property, span);
                }
            }
            // A recursive alias of a union (`type T = {kind: "a", kids: T[]}
            // | {kind: "b"}`): read the property from each member, as for
            // the union written out. A row fall-through would try to make
            // the whole union one row.
            Type::Named(id, args) => match self.unroll_named(*id, args) {
                Some(unrolled @ Type::Union(_)) => {
                    return self.infer_member_on_type(&unrolled, property, span);
                }
                // A record alias with an optional field `property`: read it
                // from the record, so that the read doesn't decide whether
                // the field is there (see `read_field_entry`).
                Some(Type::Row(row))
                    if row
                        .props
                        .get(&PropName(property.to_string()))
                        .is_some_and(|e| {
                            matches!(
                                self.main_subst.resolve_presence(&e.presence),
                                Presence::Var(_)
                            )
                        }) =>
                {
                    return self.infer_member_on_type(&Type::Row(row), property, span);
                }
                _ => {}
            },
            _ => {}
        }

        let result_type = self.fresh_type_var();

        if let Type::Var(var) = &result_type {
            self.record_origin(
                var.clone(),
                crate::error::TypeOrigin::PropertyAccess {
                    property: property.to_string(),
                    span,
                },
            );
        }

        // A receiver whose type isn't known yet: don't decide here that
        // it's an object. Record `HasProp(receiver, property, result)`
        // and resolve it once the receiver's type is known (see
        // `resolve_has_prop`) — so a parameter used as `s.slice(i)` can
        // still be a string, and every access gets its own copy of a
        // built-in method's type.
        let receiver = self.zonk_head(obj_type);
        if matches!(receiver, Type::Var(TVarName::Flex(_))) {
            self.add_constraint(
                TypePred::has_prop(receiver, property, result_type.clone()),
                span,
            );
            return Ok(result_type);
        }

        // A value that may be nothing has no members: say so, and how to
        // get the value out, rather than report the object shape the sum
        // can't unify with.
        if let Type::Maybe(nothing, inner) = &receiver {
            // `T | Null | Undefined` is a sum of a sum: name both nothings.
            let (mut null, mut undefined) = (false, false);
            let mut sum: (&crate::types::Nothing, &Type) = (nothing, inner);
            loop {
                match sum.0 {
                    crate::types::Nothing::Null => null = true,
                    crate::types::Nothing::Undefined => undefined = true,
                }
                match sum.1 {
                    Type::Maybe(n, t) => sum = (n, t),
                    _ => break,
                }
            }
            return Err(crate::error::TypeError::PropertyOfNullable {
                prop: property.to_string(),
                obj_type: self.show(&receiver),
                nothing: match (null, undefined) {
                    (true, true) => "null or undefined",
                    (true, false) => "null",
                    _ => "undefined",
                },
                span,
            }
            .into());
        }

        // A primitive without the property (its built-ins were looked up
        // above): say so, rather than report the object shape it can't
        // unify with.
        if matches!(
            receiver,
            Type::Number
                | Type::Boolean
                | Type::Null
                | Type::Undefined
                | Type::String
                | Type::Regex
                | Type::TypedArray(_)
        ) {
            return Err(crate::error::TypeError::PropertyNotFound {
                prop: property.to_string(),
                obj_type: self.show(&receiver),
                span,
            }
            .into());
        }

        // Otherwise (open rows that don't yet name the property, and
        // shapes unification can unroll): pose the property access as a
        // row constraint and let unification resolve it.
        let row_var = self.fresh_flex();
        self.note_field_read(&row_var, property, &result_type);
        let entry = self.read_entry(result_type.clone());
        let expected_row = Type::Row(RowType::open_entries(
            BTreeMap::from([(PropName(property.to_string()), entry)]),
            row_var,
        ));

        // The access needs the row: it is what's expected, the receiver
        // what's found.
        self.unify(span, &expected_row, obj_type)?;

        Ok(self.zonk_head_into(result_type))
    }

    /// What reading the field `entry` gives. A present field gives its
    /// type. An optional one (`f?: T`, a presence variable) gives
    /// `T | Undefined` in JavaScript, as a `Dict`'s entry does, and leaves
    /// its presence alone: a read doesn't decide that the field is there,
    /// so a caller may still leave it out. An absent one is an error.
    fn read_field_entry(&mut self, entry: &FieldEntry, span: Span) -> InferResult<Type> {
        let presence = self.main_subst.resolve_presence(&entry.presence);
        if matches!(presence, Presence::Var(_))
            && self.language == crate::ast::SourceLanguage::JavaScript
        {
            self.optional_reads.insert((span.start, span.end));
            let ty = self.zonk_head(&entry.ty);
            return Ok(Type::union(vec![ty, Type::Undefined]));
        }
        // Otherwise the read demands presence: if it was already `Abs`
        // that is a structured presence-mismatch error.
        self.unify_presence(span, &presence, &Presence::Pre)?;
        Ok(self.zonk_head(&entry.ty))
    }

    /// The field a read of a property of type `ty` needs: present, of any
    /// kind (a field that holds a value, a getter, a class's method).
    pub(crate) fn read_entry(&mut self, ty: Type) -> FieldEntry {
        FieldEntry {
            presence: Presence::Pre,
            ty,
            writable: Presence::Var(self.fresh_pvar()),
            own: Presence::Var(self.fresh_pvar()),
        }
    }

    /// The field a store to a property of type `ty` needs: present, and
    /// one that takes stores (not a getter, nor a class's method).
    pub(crate) fn write_entry(&mut self, ty: Type) -> FieldEntry {
        FieldEntry {
            presence: Presence::Pre,
            ty,
            writable: Presence::Pre,
            own: Presence::Var(self.fresh_pvar()),
        }
    }

    /// The field `name` of `ty`, a record (or a variable bound to one),
    /// in its own props or along its tail.
    pub(crate) fn row_field_entry(&mut self, ty: &Type, name: &str) -> Option<FieldEntry> {
        let head = crate::infer::zonk::zonk_head_cow(&mut self.var_table, ty);
        let Type::Row(row) = &*head else {
            return None;
        };
        match row.props.get(&PropName(name.to_string())) {
            Some(entry) => Some(entry.clone()),
            None => self.lookup_entry_in_row_tail(row, name),
        }
    }

    /// The field `property` in a row reached through `row`'s tail (a flex
    /// tail bound by an earlier unification to another row), presence and all.
    fn lookup_entry_in_row_tail(&self, row: &RowType, property: &str) -> Option<FieldEntry> {
        use crate::fxhash::HashSet;
        let prop_name = PropName(property.to_string());
        let mut visited: HashSet<TVarId> = HashSet::default();
        let mut current_tail = &row.tail;

        loop {
            match current_tail {
                RowTail::Closed => return None,
                RowTail::Open(TVarName::Flex(id)) => {
                    // Avoid infinite loops
                    if visited.contains(id) {
                        return None;
                    }
                    visited.insert(*id);

                    // Look up what this variable is bound to
                    let ty = self.main_subst.get(&TVarName::Flex(*id))?;
                    match ty {
                        Type::Row(tail_row) => {
                            // Check if property is in this row
                            if let Some(entry) = tail_row.props.get(&prop_name) {
                                return Some(entry.clone());
                            }
                            // Continue with this row's tail
                            current_tail = &tail_row.tail;
                        }
                        Type::Var(TVarName::Flex(next_id)) => {
                            // The variable is bound to another variable, follow it
                            if visited.contains(next_id) {
                                return None;
                            }
                            visited.insert(*next_id);
                            if let Some(Type::Row(tail_row)) =
                                self.main_subst.get(&TVarName::Flex(*next_id))
                            {
                                if let Some(entry) = tail_row.props.get(&prop_name) {
                                    return Some(entry.clone());
                                }
                                current_tail = &tail_row.tail;
                                continue;
                            }
                            return None;
                        }
                        _ => return None,
                    }
                }
                RowTail::Open(TVarName::Skolem(_)) => return None,
                RowTail::Recursive(_, _) => return None,
            }
        }
    }
}
