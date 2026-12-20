//! Inference rules for nullish coalescing (`??`) and optional
//! chaining (`?.` / `?.()` / `?.[k]`).
//!
//! ## `a ?? b`
//!
//! As in the model (`unwrap`, `lean/Inty/Typing.lean`): with `a : τ`,
//! `Strip τ σ` gives what `a` holds besides nothing — the value `σ` of a
//! sum `σ | Null` or `σ | Undefined`, or `τ` itself when it isn't a sum
//! — and the result is `σ` and the type `B` of `b` joined like the
//! branches of a conditional, or, if they don't join and both are known,
//! `σ | B` (what can come out, as `||`'s result is). A `b` that is an
//! object literal of the shape of the record `σ` (each field it must have,
//! no other) is checked against `σ` instead, and the result is `σ`: so
//! `m.get(k) ?? {sel: 0, from: null}` is an `S` with `from: String | Null`.
//! A `τ` still unknown poses
//! the `Strip` and waits; an `a` that is always nothing (`Null`,
//! `Undefined`) is an error.
//!
//! ## `a?.b`, `a?.()`, `a?.[k]`
//!
//! With `a : T | Null | Undefined`, the result is `T_b | Undefined`
//! where `T_b` is the type of the access against the non-nullish
//! part of `a`'s type. If `a` isn't nullable, no `Undefined` is
//! introduced — `?.` types identically to `.`. The whole chain is a
//! single AST node so once any optional segment fires, the rest of
//! the chain inherits the `Undefined` carry.

use crate::ast::{ChainSegment, Expr};
use crate::infer::{InferResult, InferState, TypeEnv};
use crate::span::Span;
use crate::types::Type;

impl InferState {
    /// Infer `a ?? b`.
    pub(in crate::infer) fn infer_nullish_coalesce(
        &mut self,
        env: &TypeEnv,
        left: &Expr,
        right: &Expr,
        span: Span,
    ) -> InferResult<Type> {
        let left_ty = self.infer_expr(env, left)?;
        let value = self.strip_sum(left.span(), &left_ty)?;
        // A record literal of `a`'s value's shape is a value of that
        // type (see `object_literal_of_record_shape`).
        if self.object_literal_of_record_shape(right, &value) {
            self.check_expr(env, right, &value)?;
            return Ok(self.zonk_head_into(value));
        }
        let right_ty = self.infer_expr(env, right)?;
        // The two joined, as the branches of a conditional are; if they
        // don't join and both are known, what can come out: `a`'s value
        // or `b` (as `||` gives its left's truthy part or its right), so
        // `xs.at(0) ?? null` is `T | Null`. (With an unknown side they
        // must agree, as before: nothing is guessed.)
        let snap = self.snapshot_inference();
        let errors = self.errors.len();
        match self.quietly(|s| s.join(span, &value, &right_ty)) {
            Ok(joined) if self.errors.len() == errors => return Ok(joined),
            _ => {
                self.restore_snapshot(snap);
                self.errors.truncate(errors);
            }
        }
        // (A literal `b` widened, as `||`'s operands are: `?? 0` gives a
        // `Number`.)
        let (v, r) = (
            self.zonk_head(&value),
            self.zonk_head(&right_ty.widen_fresh_literals()),
        );
        if !matches!(v, Type::Var(_)) && !matches!(r, Type::Var(_)) {
            return Ok(self.union_of(span, &v, &r));
        }
        self.join(span, &value, &right_ty)
    }

    /// What a value of type `ty` holds besides nothing: the `σ` of
    /// `Strip ty σ` (posed, if `ty` is still a variable).
    pub(in crate::infer) fn strip_sum(&mut self, span: Span, ty: &Type) -> InferResult<Type> {
        let sigma = self.fresh_type_var();
        self.resolve_strip(ty, &sigma, span)?;
        Ok(self.zonk_head_into(sigma))
    }

    /// Infer an optional-chain expression.
    pub(in crate::infer) fn infer_optional_chain(
        &mut self,
        env: &TypeEnv,
        head: &Expr,
        segments: &[ChainSegment],
        span: Span,
    ) -> InferResult<Type> {
        let head_ty = self.infer_expr(env, head)?;
        let head_resolved = self.zonk(&head_ty);
        let (mut current, head_was_nullable) = strip_nullish(&head_resolved);

        // The chain's result is `T_last | Undefined` only when at
        // least one optional segment encounters a nullable carrier
        // (or the head was nullable AND the first segment is
        // optional — otherwise the head's nullability would error
        // at the first non-optional access). A non-nullable carrier
        // makes `?.X` provably unreachable, so it doesn't widen.
        let mut may_short_circuit = false;
        let mut prev_was_nullable = head_was_nullable;

        for seg in segments {
            // Peel any nullishness off the running carrier. After the
            // first optional fires, subsequent steps see the
            // non-null tail; non-optional steps inherit whether
            // earlier optional fires occurred via
            // `may_short_circuit`.
            let (carrier, _) = strip_nullish(&current);

            let optional = matches!(
                seg,
                ChainSegment::Member { optional: true, .. }
                    | ChainSegment::Computed { optional: true, .. }
                    | ChainSegment::Call { optional: true, .. }
            );

            if optional && prev_was_nullable {
                may_short_circuit = true;
            }

            match seg {
                ChainSegment::Member {
                    property,
                    span: seg_span,
                    ..
                } => {
                    current = self.infer_member_on_type(&carrier, property, *seg_span)?;
                }
                ChainSegment::Computed {
                    property,
                    span: seg_span,
                    ..
                } => {
                    let key_ty = self.infer_expr(env, property)?;
                    current = self.index_into_type(&carrier, &key_ty, *seg_span)?;
                }
                ChainSegment::Call {
                    arguments,
                    span: seg_span,
                    ..
                } => {
                    let mut arg_types = Vec::with_capacity(arguments.len());
                    for a in arguments {
                        arg_types.push(self.infer_expr(env, a)?);
                    }
                    current = self.call_on_type(&carrier, &arg_types, *seg_span)?;
                }
            }

            // The chain so far (`o?.a` in `o?.a.b`) is an expression
            // too: record its type, as `infer_expr` records the whole
            // chain's (which, recorded last, keeps the whole span).
            if let Some(types) = self.expr_types.as_mut() {
                let seg_span = match seg {
                    ChainSegment::Member { span, .. }
                    | ChainSegment::Computed { span, .. }
                    | ChainSegment::Call { span, .. } => span,
                };
                types.insert((head.span().start, seg_span.end), current.clone());
            }

            // The next segment sees the result of this step. It is
            // nullable iff this step itself produced a nullable
            // carrier (e.g. an `Array.prototype.find` call returning
            // `T | Undefined`).
            let (_, next_nullable) = strip_nullish(&current);
            prev_was_nullable = next_nullable;
        }

        let _ = span;
        if may_short_circuit {
            Ok(join_with_undefined(&current))
        } else {
            Ok(current)
        }
    }

    /// Function call against a concrete carrier type. The carrier
    /// must unify with `(arg_types) => result`.
    fn call_on_type(
        &mut self,
        carrier: &Type,
        arg_types: &[Type],
        span: Span,
    ) -> InferResult<Type> {
        let result = self.fresh_type_var();
        // Expected callable shape — open callable row so the carrier
        // can be any function-like value (plain function or
        // constructor with statics). See state.rs::callable_row_open.
        let expected = self.callable_row_open(None, arg_types.to_vec(), result.clone());
        self.unify(span, carrier, &expected)?;
        Ok(self.zonk_head_into(result))
    }
}

/// Strip `Null` and `Undefined` from a type. Returns `(non_nullish,
/// had_any_nullish_member)`. If the type is itself `Null` or
/// `Undefined`, the non-nullish part is the empty union (`never`).
pub(in crate::infer) fn strip_nullish(ty: &Type) -> (Type, bool) {
    match ty {
        Type::Null | Type::Undefined => (Type::never(), true),
        Type::Maybe(_, inner) => (strip_nullish(inner).0, true),
        Type::Union(members) => {
            let mut kept = Vec::with_capacity(members.len());
            let mut had = false;
            for m in members {
                if matches!(m, Type::Null | Type::Undefined) {
                    had = true;
                } else {
                    kept.push(m.clone());
                }
            }
            (Type::union(kept), had)
        }
        _ => (ty.clone(), false),
    }
}

/// `T | Undefined`: `T` as an `Optional` sum, unless it holds
/// `undefined` already.
fn join_with_undefined(ty: &Type) -> Type {
    Type::union([ty.clone(), Type::Undefined])
}
