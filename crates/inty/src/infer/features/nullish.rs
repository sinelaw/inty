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
//! no other) and fits `σ` is a `σ`, and so is the result: so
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
//! the chain inherits the `Undefined` carry. A call in a chain is
//! checked as any other (`infer_call_of`), on the object its callee was
//! read from, if any.

use crate::ast::{ChainSegment, Expr};
use crate::infer::features::functions::Callee;
use crate::infer::{InferResult, InferState, TypeEnv};
use crate::span::Span;
use crate::types::{HeldLiteral, TVarName, Type, TypePred};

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
        // A record literal of `a`'s value's shape that fits it is a value
        // of that type (see `check_record_literal`).
        if let Some(ty) = self.check_record_literal(env, right, &value) {
            return Ok(ty);
        }
        let right_ty = self.infer_expr(env, right)?;
        // `a ?? null`, of an `a` not known yet: its value or `null`,
        // whatever its value turns out to be.
        if let (Type::Var(_), nothing @ (Type::Null | Type::Undefined)) =
            (self.zonk_head(&value), self.zonk_head(&right_ty))
        {
            return Ok(Type::union([value, nothing]));
        }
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
    ) -> InferResult<Type> {
        // (Not this chain's calls': one's result may be `undefined` here.)
        self.call_expected = None;
        // Where what the function read last records starts, which its call
        // settles (`p.then?.(f)`: see `settle_promise_results`).
        let mut promise_mark = self.promise_results.len();
        // A head read from an object (`o.f?.(x)`) is called on it.
        let (outer_member, outer_index) = (
            self.last_member_receiver.take(),
            self.last_index_container.take(),
        );
        let recording = std::mem::replace(&mut self.recording_member_receiver, true);
        let head_ty = self.infer_expr(env, head);
        self.recording_member_receiver = recording;
        let mut receiver = match head {
            Expr::Member { .. } => self.last_member_receiver.take(),
            Expr::ComputedMember { .. } => self.last_index_container.take(),
            _ => None,
        };
        self.last_member_receiver = outer_member;
        self.last_index_container = outer_index;
        let mut current = head_ty?;
        // The chain's result is `T_last | Undefined` only when at least one
        // optional segment encounters a nullable carrier. A non-nullable
        // carrier makes `?.X` provably unreachable, so it doesn't widen;
        // one not known yet decides it once it is (`waiting`).
        let mut may_short_circuit = false;
        let mut waiting: Vec<(Type, Span)> = Vec::new();

        let mut rest = segments.iter().peekable();
        while let Some(mut seg) = rest.next() {
            let optional = matches!(
                seg,
                ChainSegment::Member { optional: true, .. }
                    | ChainSegment::Computed { optional: true, .. }
                    | ChainSegment::Call { optional: true, .. }
            );

            // `?.` reads what its carrier holds besides nothing; `.` reads
            // the carrier itself (`o?.a.b` stops at an `o` that is nothing,
            // and throws at an `a` that is).
            current = self.zonk_arms(&current);
            let carrier = match current.clone() {
                unknown @ Type::Var(TVarName::Flex(_)) if optional => {
                    waiting.push((unknown.clone(), head.span()));
                    self.strip_sum(head.span(), &unknown)?
                }
                _ if optional => {
                    let (carrier, nullable) = strip_nullish(&current);
                    may_short_circuit |= nullable;
                    carrier
                }
                _ => current.clone(),
            };

            match seg {
                ChainSegment::Member { property, span, .. } => {
                    // A method call, `o?.m(x)`, whose object isn't known
                    // yet, waits for it as `o.m(x)` does.
                    if let Some(ChainSegment::Call {
                        arguments,
                        optional: false,
                        span: call_span,
                    }) = rest.peek()
                    {
                        let part = self.literal_parts.len();
                        let method = Expr::Member {
                            object: Box::new(Expr::Ident {
                                name: HeldLiteral::part_name(part),
                                span: *span,
                            }),
                            property: property.clone(),
                            span: *span,
                        };
                        self.literal_parts.push((None, carrier));
                        let called = self.infer_call(env, &method, arguments, &[], *call_span);
                        self.literal_parts.truncate(part);
                        current = called?;
                        // (The method, `o?.m`, is an expression too.)
                        if let Some(types) = self.expr_types.as_mut() {
                            if let Some(m) = types.get(&(span.start, span.end)).cloned() {
                                types.insert((head.span().start, span.end), m);
                            }
                        }
                        seg = rest.next().expect("just peeked");
                        receiver = None;
                    } else {
                        promise_mark = self.promise_results.len();
                        current = self.infer_member_on_type(&carrier, property, *span)?;
                        receiver = Some(carrier);
                    }
                }
                ChainSegment::Computed { property, span, .. } => {
                    let key_ty = self.infer_expr(env, property)?;
                    promise_mark = self.promise_results.len();
                    current = self.index_into_type(&carrier, &key_ty, *span)?;
                    receiver = Some(carrier);
                }
                // `f?.(x)`: the call `f(x)` of what `f` holds, or, of an
                // `o.f?.(x)`, the method call.
                ChainSegment::Call {
                    arguments, span, ..
                } => {
                    let callee = Callee {
                        expr: std::ptr::eq(seg, &segments[0]).then_some(head),
                        ty: carrier,
                        receiver: receiver.take(),
                        deferred_this: None,
                        expected_result: None,
                        promise_mark,
                    };
                    current = self.infer_call_of(env, callee, arguments, &[], *span)?;
                    promise_mark = self.promise_results.len();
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
        }

        if may_short_circuit {
            return Ok(join_with_undefined(&current));
        }
        for (carrier, at) in waiting {
            let result = self.fresh_type_var();
            self.add_constraint(TypePred::chain(carrier, current, result.clone()), at);
            current = result;
        }
        Ok(current)
    }

    /// Resolve `Chain τ r ρ` (see [`crate::types::ClassName::Chain`]).
    pub(crate) fn resolve_chain(
        &mut self,
        carrier: &Type,
        read: &Type,
        result: &Type,
        span: Span,
    ) -> InferResult<()> {
        let mut known = self.zonk_head(carrier);
        if matches!(known, Type::Var(TVarName::Flex(_))) {
            self.add_constraint(
                TypePred::chain(carrier.clone(), read.clone(), result.clone()),
                span,
            );
            return Ok(());
        }
        if let Type::Named(id, args) = &known {
            if !self.is_nominal_type(*id) {
                if let Some(unrolled) = self.unroll_named(*id, args) {
                    known = self.zonk_head(&unrolled);
                }
            }
        }
        let read = self.zonk_head(read);
        if strip_nullish(&known).1 {
            self.resolve_or_undefined(&read, result, span)
        } else {
            self.subsume(span, &read, result)
        }
    }

    /// Resolve a [`TypePred::or_undefined`].
    pub(crate) fn resolve_or_undefined(
        &mut self,
        read: &Type,
        result: &Type,
        span: Span,
    ) -> InferResult<()> {
        let read = self.zonk_head(read);
        if matches!(read, Type::Var(TVarName::Flex(_))) {
            self.add_constraint(TypePred::or_undefined(read, result.clone()), span);
            return Ok(());
        }
        self.subsume(span, &join_with_undefined(&read), result)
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
