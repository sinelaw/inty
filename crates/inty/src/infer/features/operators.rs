//! Unary and binary operators.

use crate::ast::{BinOp, Expr, UnaryOp};
use crate::error::TypeError;
use crate::span::Span;
use crate::types::{LitValue, Type};

use super::super::env::TypeEnv;
use super::super::state::InferState;
use super::super::InferResult;

impl InferState {
    /// Infer the type of a unary expression.
    pub(in crate::infer) fn infer_unary(
        &mut self,
        env: &TypeEnv,
        op: UnaryOp,
        argument: &Expr,
        span: Span,
    ) -> InferResult<Type> {
        let arg_type = if matches!(
            op,
            UnaryOp::PreInc | UnaryOp::PreDec | UnaryOp::PostInc | UnaryOp::PostDec
        ) {
            self.infer_store_target(env, argument, span, false)?
        } else {
            self.infer_tested(env, argument, op == UnaryOp::Not)?
        };

        match op {
            // `-3` is the literal `-3`.
            UnaryOp::Neg if matches!(arg_type, Type::Literal(LitValue::Number(_))) => {
                let Type::Literal(LitValue::Number(n)) = arg_type else {
                    unreachable!()
                };
                Ok(Type::Literal(LitValue::Number(-n)))
            }
            UnaryOp::Neg | UnaryOp::Pos => {
                self.require_num_operand(span, (&arg_type, argument))?;
                Ok(Type::Number)
            }

            UnaryOp::Not => {
                // `!` works on any type that may be tested, returns boolean
                self.require_testable(&arg_type, argument.span())?;
                Ok(Type::Boolean)
            }

            // Bitwise operators work on 32-bit integers.
            UnaryOp::BitNot => {
                self.require_num_operand(span, (&arg_type, argument))?;
                Ok(Type::Number)
            }

            UnaryOp::Typeof => {
                // typeof works on any type, returns string
                Ok(Type::String)
            }

            UnaryOp::Void => {
                // void evaluates expr and returns undefined
                Ok(Type::Undefined)
            }

            UnaryOp::Delete => {
                // `delete o.k` has no sound counterpart in inty's row
                // algebra: a successful delete leaves `o`'s static row
                // unchanged, so a later read of `o.k` would pass
                // type-checking but fail at runtime. Emit a soft
                // diagnostic at the delete site and return
                // `Type::Error`, which is absorbed by anything
                // downstream (member access, calls, type-class
                // constraints) and prevents the spurious "well-typed"
                // signal that pure parse-acceptance would imply. The
                // diagnostic joins `state.errors`; inference of the
                // surrounding statement still succeeds so the rest of
                // the file gets checked.
                let _ = arg_type;
                self.push_error(
                    TypeError::InvalidSyntax {
                        message: "delete is not supported — construct a new \
                            object literal omitting the field instead, e.g. \
                            `const { a: _drop, ...rest } = o;`"
                            .to_string(),
                        span,
                    }
                    .into(),
                );
                Ok(Type::Error)
            }

            UnaryOp::PreInc | UnaryOp::PreDec | UnaryOp::PostInc | UnaryOp::PostDec => {
                self.require_num_operand(span, (&arg_type, argument))?;
                Ok(Type::Number)
            }

            UnaryOp::Await => {
                // `await e` is what awaiting `e` gives (`Await`): a
                // promise's value, a thenable's, or `e` itself.
                //
                // But not of a type parameter's value: the parameter may
                // stand for a promise, and `await` would then give its
                // value in the parameter's place (`[await x]` an `R[]`,
                // holding numbers for an `R` of `Promise<Number>`). A
                // promise made of one (`return x`, `Promise.resolve(x)`)
                // is a `Promise<R>`, which holds the same either way.
                if self.is_type_parameter_value(&arg_type) {
                    return Err(crate::error::TypeError::ConstraintNotSatisfied {
                        class: "Await (a type parameter may stand for a promise, whose value \
                                `await` would give in its place: declare it `Promise<T>`, \
                                or await it where its type is known)"
                            .to_string(),
                        ty: self.zonk(&arg_type).to_string(),
                        span,
                    }
                    .into());
                }
                let value = self.fresh_type_var();
                self.resolve_await(&arg_type, &value, span)?;
                Ok(self.zonk_head_into(value))
            }
        }
    }

    /// Whether `ty` is an annotation's type parameter (a skolem), or a sum
    /// or a union with one among its arms.
    fn is_type_parameter_value(&mut self, ty: &Type) -> bool {
        match self.zonk_head(ty) {
            Type::Var(crate::types::TVarName::Skolem(_)) => true,
            Type::Maybe(_, value) => self.is_type_parameter_value(&value),
            Type::Union(arms) => arms.iter().any(|a| self.is_type_parameter_value(a)),
            _ => false,
        }
    }

    /// Whether awaiting a value of type `ty` calls its `then` (see
    /// `resolve_await`): it does for an object (a record, or a class's
    /// instance) whose `then` is a function whose first parameter is a
    /// function, as `PromiseLike<T>`'s is, and awaiting gives what that
    /// callback is passed (`undefined` for a callback taking nothing). An
    /// object whose `then` may be left out, or whose `then` (or its
    /// callback) isn't known yet, can't be told; anything else is no
    /// thenable (a `then` that is no function included: awaiting gives the
    /// object).
    pub(crate) fn thenable(&mut self, ty: &Type) -> Thenable {
        let row = match self.zonk_head(ty) {
            Type::Row(row) => row,
            Type::Named(id, args) => match self.unroll_named(id, &args) {
                Some(Type::Row(row)) => row,
                _ => return Thenable::No,
            },
            _ => return Thenable::No,
        };
        let Some(then) = row.props.get(&crate::types::PropName("then".to_string())) else {
            return Thenable::No;
        };
        match self.main_subst.resolve_presence(&then.presence) {
            crate::types::Presence::Pre => {}
            crate::types::Presence::Abs => return Thenable::No,
            crate::types::Presence::Var(_) => return Thenable::Unknown,
        }
        let then = self.zonk_head(&then.ty);
        if matches!(then, Type::Var(crate::types::TVarName::Flex(_))) {
            return Thenable::Unknown;
        }
        let Some((_, params, _)) = crate::infer::features::functions::extract_callable(&then)
        else {
            return Thenable::No;
        };
        let Some(first) = params.first() else {
            return Thenable::No;
        };
        let on_fulfilled = self.zonk_head(&first.ty);
        if matches!(on_fulfilled, Type::Var(crate::types::TVarName::Flex(_))) {
            return Thenable::Unknown;
        }
        let Some((_, params, _)) =
            crate::infer::features::functions::extract_callable(&on_fulfilled)
        else {
            return Thenable::No;
        };
        Thenable::Value(match params.first() {
            Some(p) => self.zonk_head(&p.ty),
            None => Type::Undefined,
        })
    }

    /// [`Self::infer_expr`] of an expression that is `only_tested` for
    /// truth (see `InferState::only_tested`).
    pub(in crate::infer) fn infer_tested(
        &mut self,
        env: &TypeEnv,
        expr: &Expr,
        only_tested: bool,
    ) -> InferResult<Type> {
        self.only_tested = only_tested && matches!(expr, Expr::Binary { .. });
        self.infer_expr(env, expr)
    }

    /// Infer the type of a binary expression.
    pub(in crate::infer) fn infer_binary(
        &mut self,
        env: &TypeEnv,
        op: BinOp,
        left: &Expr,
        right: &Expr,
        span: Span,
    ) -> InferResult<Type> {
        let logical = matches!(op, BinOp::And | BinOp::Or);
        let only_tested = std::mem::take(&mut self.only_tested) && logical;
        self.right_operand_env = None;
        let left_type = self.infer_tested(env, left, only_tested)?;
        let left_right_env = self.right_operand_env.take();
        if logical {
            self.require_testable(&left_type, left.span())?;
        }
        // Where the right operand runs: `env` where the left is truthy
        // (`&&`), or falsy (`||`). Of an `a && b` on the left, that is
        // where `b` ran, and `b` is truthy too (which says what all of
        // `a && b` does, without saying again what `a` did).
        let right_env = |state: &mut Self| {
            let holds = matches!(op, BinOp::And);
            match (left, left_right_env) {
                (
                    Expr::Binary {
                        op: inner,
                        right: inner_right,
                        ..
                    },
                    Some(env),
                ) if *inner == op => state.env_given(&env, inner_right, holds),
                _ => state.env_given(env, left, holds),
            }
        };
        // The right operand of `&&` runs only when the left is truthy,
        // that of `||` only when it is falsy: `node !== null && node.ok`.
        let right_type = match op {
            // `a || {…}`, the literal of the shape of the record `a` holds
            // when truthy and fitting it: that record is the result (as
            // for `??`, see `check_record_literal`).
            BinOp::Or if matches!(right, Expr::Object { .. }) => {
                let right_env = right_env(self);
                let part = self.zonk_arms(&left_type.widen_fresh_literals());
                if let Some(part) = logical_part(&part, true) {
                    if let Some(ty) = self.check_record_literal(&right_env, right, &part) {
                        self.right_operand_env = None;
                        return Ok(ty);
                    }
                }
                let ty = self.infer_expr(&right_env, right)?;
                self.right_operand_env = Some(right_env);
                ty
            }
            BinOp::And | BinOp::Or => {
                let right_env = right_env(self);
                let ty = self.infer_tested(&right_env, right, only_tested)?;
                self.right_operand_env = Some(right_env);
                ty
            }
            _ => self.infer_expr(env, right)?,
        };

        // Record origins for the operands
        let op_str = format!("{:?}", op);
        if let Type::Var(var) = &left_type {
            if !self.type_origins.contains_key(var) {
                self.record_origin(
                    var.clone(),
                    crate::error::TypeOrigin::BinaryOp {
                        operator: op_str.clone(),
                        side: "left".to_string(),
                        span,
                    },
                );
            }
        }
        if let Type::Var(var) = &right_type {
            if !self.type_origins.contains_key(var) {
                self.record_origin(
                    var.clone(),
                    crate::error::TypeOrigin::BinaryOp {
                        operator: op_str.clone(),
                        side: "right".to_string(),
                        span,
                    },
                );
            }
        }

        match op {
            // Arithmetic: numbers in, a number out.
            BinOp::Sub | BinOp::Mul | BinOp::Mod | BinOp::FloorDiv | BinOp::Div | BinOp::Pow => {
                self.arith(span, (&left_type, left), (&right_type, right))
            }

            // Plus is overloaded (Number or String)
            BinOp::Add => {
                // Widen operands first so `1 + 2` resolves to Number
                // rather than getting pinned to `Lit(1)` by the first
                // subsume and then failing the second. The result of
                // `+` is the operand's *base* type — the singleton
                // is meaningless once arithmetic happens.
                let left_widened = self.widen(span, &left_type);
                let right_widened = self.widen(span, &right_type);
                self.unify_operands(span, (&left_widened, left), (&right_widened, right))?;
                self.infer_add(span, &left_widened, &right_widened)
            }

            // Comparison (return boolean): of two numbers or of two
            // strings, as `+` takes them (`Plus`), and nothing else.
            // JavaScript compares any two values after coercing them
            // (`"10" < 9`, `true < 2`, `[2] < [10]`); inty is stricter
            // and takes no coercion. Both are widened to their base
            // first, so `1 < 2` doesn't unify `Lit(1) ~ Lit(2)`.
            BinOp::Lt | BinOp::Gt | BinOp::LtEq | BinOp::GtEq => {
                let left_widened = self.widen(span, &left_type);
                let right_widened = self.widen(span, &right_type);
                self.unify_operands(span, (&left_widened, left), (&right_widened, right))?;
                self.resolve_plus(&left_widened, span)?;
                Ok(Type::Boolean)
            }

            // Equality
            BinOp::EqEq | BinOp::NotEq | BinOp::EqEqEq | BinOp::NotEqEq => {
                // Equality works on any types (but should be same for ===)
                if matches!(op, BinOp::EqEqEq | BinOp::NotEqEq) {
                    // Before unifying, record comparison origins for both sides
                    let op_str = if matches!(op, BinOp::EqEqEq) {
                        "==="
                    } else {
                        "!=="
                    };

                    // Apply substitution to get the actual type variables
                    // Heads only: an operand may be large (a DOM element).
                    let left_subst = self.zonk_head(&left_type);
                    let right_subst = self.zonk_head(&right_type);

                    // If left side is a variable, record comparison origin
                    if let Type::Var(var) = &left_subst {
                        self.record_origin(
                            var.clone(),
                            crate::error::TypeOrigin::Comparison {
                                operator: op_str.to_string(),
                                compared_to: right_subst.to_string(),
                                span,
                            },
                        );
                    }

                    // If right side is a variable and left side is a concrete type, record comparison origin
                    if let Type::Var(var) = &right_subst {
                        self.record_origin(
                            var.clone(),
                            crate::error::TypeOrigin::Comparison {
                                operator: op_str.to_string(),
                                compared_to: left_subst.to_string(),
                                span,
                            },
                        );
                    }

                    // `===` is total in JavaScript: comparing values
                    // of disjoint types simply returns `false`.
                    // Trying to enforce a "common type" via
                    // subsume_either would reject `Lit("a") ===
                    // Lit("b")` even though it's perfectly
                    // well-defined (always false). The narrowing
                    // analysis already emits an "always false"
                    // warning for such cases — see
                    // `warn_if_narrowing_unreachable`. So we don't
                    // type-check the operands here; we just make
                    // sure both sides type-check on their own
                    // (which they did above) and produce Boolean.
                    let _ = (left_subst, right_subst);
                }
                Ok(Type::Boolean)
            }

            // Logical
            BinOp::And | BinOp::Or => {
                // && and || return one of their operands.
                // Widen first so `true && false` doesn't try to
                // unify `Lit(true) ~ Lit(false)`.
                let left_type = left_type.widen_fresh_literals();
                let right_type = right_type.widen_fresh_literals();
                // With both types known, the result is what can come
                // out: `a && b` is `a` when `a` is falsy, else `b`;
                // `a || b` is `a` when it is truthy, else `b`. So
                // `cond && maybeObj` is `Boolean | Undefined | {…}` and
                // `name || "Guest"` a `String`. (With an unknown side
                // they must agree, as before: nothing is guessed.)
                let (l, r) = (self.zonk_arms(&left_type), self.zonk_head(&right_type));
                if !matches!(l, Type::Var(_)) && !matches!(r, Type::Var(_)) {
                    if let Some(part) = logical_part(&l, matches!(op, BinOp::Or)) {
                        return Ok(match part {
                            Type::Union(ref m) if m.is_empty() => r,
                            part => self.union_of(span, &part, &r),
                        });
                    }
                }
                // (Only tested, there is nothing to agree on.)
                if only_tested {
                    self.require_testable(&right_type, right.span())?;
                    return Ok(Type::Boolean);
                }
                let op_name = if matches!(op, BinOp::And) { "&&" } else { "||" };
                if let Err(mut err) = self.subsume_either(span, &left_type, &right_type) {
                    // Add helpful context about the && or || operator
                    if let Some(TypeError::UnificationError { context, .. }) = err.as_type_mut() {
                        let msg = [
                            format!("In JavaScript, `{}` returns one of its operands", op_name),
                            "(not a boolean), so both operands must have".to_string(),
                            "compatible types.".to_string(),
                            "".to_string(),
                            format!("Left side has type:  {}", left_type),
                            format!("Right side has type: {}", right_type),
                            "".to_string(),
                            "These types cannot be unified.".to_string(),
                        ]
                        .join("\n");
                        *context = Some(msg);
                    }
                    return Err(err);
                }
                Ok(self.zonk_head_into(left_type))
            }

            // Bitwise
            BinOp::BitAnd
            | BinOp::BitOr
            | BinOp::BitXor
            | BinOp::LShift
            | BinOp::RShift
            | BinOp::URShift => {
                self.require_num_operand(span, (&left_type, left))?;
                self.require_num_operand(span, (&right_type, right))?;
                Ok(Type::Number)
            }

            // Membership
            // JavaScript's `k in o`: `o` must be an object (a primitive or
            // nothing throws); any `k` is converted to a key. (Python's
            // `in` tests a string for a part of it too.)
            BinOp::In => {
                if self.language == crate::ast::SourceLanguage::JavaScript {
                    self.require_keyed(&right_type, span)?;
                }
                Ok(Type::Boolean)
            }

            // JavaScript's `x instanceof C`: `C` must be an object too.
            BinOp::Instanceof => {
                if self.language == crate::ast::SourceLanguage::JavaScript {
                    self.require_keyed(&right_type, span)?;
                }
                Ok(Type::Boolean)
            }
        }
    }

    /// The two operands of `+` or a comparison have one type. Neither
    /// side is what the other is expected to be, but a value that may be
    /// nothing (`T | Null`) is never what an operator takes: when one
    /// operand is such a sum and the other isn't, the sum is what's found
    /// (`expected 'Number', found 'Number | Null'`), at that operand,
    /// whichever side it is on. If that operand reads a property, the error
    /// says how to narrow it.
    pub(in crate::infer) fn unify_operands(
        &mut self,
        span: Span,
        (left, left_expr): (&Type, &Expr),
        (right, right_expr): (&Type, &Expr),
    ) -> InferResult<()> {
        let nullable = |s: &mut Self, t: &Type| matches!(s.zonk_head(t), Type::Maybe(..));
        let (value, sum, sum_expr) = match (nullable(self, left), nullable(self, right)) {
            (true, false) => (right, left, left_expr),
            (false, true) => (left, right, right_expr),
            _ => return self.unify(span, left, right),
        };
        self.unify(sum_expr.span(), value, sum).map_err(|mut err| {
            self.note_unnarrowed_property(sum_expr, sum, value, &mut err);
            err
        })
    }

    /// `left + right` (operands widened): both operands have one type,
    /// the result's, which has `+` (`Plus`): a number or a string, so
    /// `1 + "a"` is rejected; on a variable the constraint waits.
    pub(in crate::infer) fn infer_add(
        &mut self,
        span: Span,
        left: &Type,
        right: &Type,
    ) -> InferResult<Type> {
        self.unify(span, left, right)?;
        self.resolve_plus(left, span)?;
        Ok(self.zonk_head(left))
    }
}

/// The part of `ty` that `a && b` (`truthy = false`: the falsy values) or
/// `a || b` (`truthy = true`: the truthy values) returns as `a` itself.
/// `None` when a part of `ty` isn't known yet.
fn logical_part(ty: &Type, truthy: bool) -> Option<Type> {
    let members = ty.arms();
    let mut kept = Vec::new();
    for m in members {
        let keep = match &m {
            Type::Var(_) | Type::Error => return None,
            Type::Null | Type::Undefined => !truthy,
            Type::Literal(LitValue::Bool(b)) => *b == truthy,
            Type::Literal(LitValue::Number(n)) => (*n != 0.0 && !n.is_nan()) == truthy,
            Type::Literal(LitValue::String(s)) => s.is_empty() != truthy,
            // Either way.
            Type::Boolean | Type::Number | Type::String => true,
            // Objects, arrays, functions, promises, … are always truthy.
            _ => truthy,
        };
        if keep {
            kept.push(m);
        }
    }
    Some(match kept.len() {
        0 => Type::never(),
        1 => kept.pop().expect("one"),
        _ => InferState::normalise_union_members(kept),
    })
}

/// What awaiting a value does with its `then` ([`InferState::thenable`]).
pub enum Thenable {
    /// It is a thenable: awaiting gives what it resolves to, this.
    Value(Type),
    /// It is no thenable: awaiting gives it.
    No,
    /// It can't be told yet, or at all: its `then` may be left out, or
    /// isn't known.
    Unknown,
}
