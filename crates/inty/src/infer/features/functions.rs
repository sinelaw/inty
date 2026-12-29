//! Function expressions, calls, `new`, and function declarations.

use crate::fxhash::HashMap;

use crate::ast::free_idents::free_identifiers_in_function_body;
use crate::ast::{
    ExportDecl, Expr, Literal, Param, PropDef, PropKey, Stmt, TypeAnnotation, VarDeclarator,
    VarKind,
};
use crate::span::Span;
use crate::types::{
    ClassName, FieldEntry, LiteralFn, PropName, RowType, TVarName, Type, TypePred, TypeScheme,
    CALLABLE_KEY,
};

use super::super::env::{Mutability, TypeEnv};
use super::super::state::InferState;
use super::super::type_parser::{
    parse_type_annotation_with_preds, parse_type_annotation_with_pvars,
};
use super::super::InferResult;

/// The static members of the class whose factory's body `body` is, if it
/// has some (see [`crate::types::STATICS`]).
fn static_members(body: &Stmt) -> Option<&[PropDef]> {
    let Stmt::Block { body, .. } = body else {
        return None;
    };
    match body.first()? {
        Stmt::Expr {
            expression: Expr::Call {
                callee, arguments, ..
            },
            ..
        } if matches!(callee.as_ref(), Expr::Ident { name, .. } if name == crate::types::STATICS) => {
            match arguments.as_slice() {
                [Expr::Object { properties, .. }] => Some(properties),
                _ => None,
            }
        }
        _ => None,
    }
}

/// Borrow-able view of a function declaration that abstracts over
/// `Stmt::FunctionDecl`, `Stmt::Export { declaration:
/// ExportDecl::Function }` and a function-valued `const` (see
/// [`const_function_decl`]). Hoisting and group inference need to treat
/// these forms uniformly so peer forward references and mutual recursion
/// type-check, and so a function-valued `const` has its principal
/// (generalised) type before the hoisted functions that use it.
#[allow(clippy::type_complexity)]
pub(in crate::infer) fn function_decl_parts(
    stmt: &Stmt,
) -> Option<(
    &str,
    &[Param],
    &Stmt,
    &Option<TypeAnnotation>,
    Option<&crate::types::TypeAst>,
    Span,
)> {
    match stmt {
        Stmt::FunctionDecl {
            name,
            params,
            body,
            type_annotation,
            return_type_ast,
            name_span: _,
            span,
        } => Some((
            name.as_str(),
            params.as_slice(),
            body.as_ref(),
            type_annotation,
            return_type_ast.as_ref(),
            *span,
        )),
        Stmt::Export {
            declaration:
                ExportDecl::Function {
                    name,
                    params,
                    body,
                    type_annotation,
                    name_span: _,
                    span,
                },
            ..
        } => Some((
            name.as_str(),
            params.as_slice(),
            body.as_ref(),
            type_annotation,
            None,
            *span,
        )),
        _ => const_function_decl(stmt).map(|(decl, params, body, type_annotation, span)| {
            (
                decl.name.as_str(),
                params,
                body,
                type_annotation,
                None,
                span,
            )
        }),
    }
}

/// `const f = <anonymous function>` — a single-declarator, unannotated
/// `const` whose initialiser is a function (or arrow) expression.
///
/// For *typing* this behaves exactly like `function f`: the binding
/// can't be reassigned and the initialiser has no effects, so inferring
/// it in dependency order rather than source order changes nothing but
/// which types are known when. It matters because `infer_stmt_list`
/// infers every hoisted `function` before any source-order statement: a
/// hoisted function that calls `f` would otherwise see only `f`'s
/// monomorphic placeholder, pinning `f` to that one use. (Runtime TDZ is
/// unaffected — inty doesn't model it for placeholders either.)
#[allow(clippy::type_complexity)]
pub(in crate::infer) fn const_function_decl(
    stmt: &Stmt,
) -> Option<(
    &VarDeclarator,
    &[Param],
    &Stmt,
    &Option<TypeAnnotation>,
    Span,
)> {
    let Stmt::Var {
        kind: VarKind::Const,
        declarations,
        ..
    } = stmt
    else {
        return None;
    };
    let [decl] = declarations.as_slice() else {
        return None;
    };
    if decl.type_annotation.is_some() || decl.type_ast.is_some() {
        return None;
    }
    match &decl.init {
        Some(Expr::Function {
            name: None,
            params,
            body,
            type_annotation,
            arrow: _,
            span,
        }) => Some((
            decl,
            params.as_slice(),
            body.as_ref(),
            type_annotation,
            *span,
        )),
        _ => None,
    }
}

/// Whether a hoisted function is an arrow function (`const f = () => …`).
pub(in crate::infer) fn hoisted_is_arrow(stmt: &Stmt) -> bool {
    matches!(
        const_function_decl(stmt).map(|(decl, ..)| &decl.init),
        Some(Some(Expr::Function { arrow: true, .. }))
    )
}

/// Where a hoisted function's name is declared, for its binding key: the
/// statement for `function f`, the declarator for `const f = …`.
pub(in crate::infer) fn hoisted_key_span(stmt: &Stmt) -> Option<Span> {
    match stmt {
        Stmt::FunctionDecl { span, .. }
        | Stmt::Export {
            declaration: ExportDecl::Function { span, .. },
            ..
        } => Some(*span),
        _ => const_function_decl(stmt).map(|(decl, ..)| decl.span),
    }
}

/// `function f` can be reassigned; a function-valued `const` cannot, nor a
/// class-valued one.
fn hoisted_mutability(stmt: &Stmt) -> super::super::env::Mutability {
    if const_function_decl(stmt).is_some() || stmt.is_constant_class() {
        super::super::env::Mutability::Immutable
    } else {
        super::super::env::Mutability::Mutable
    }
}

/// Which function-valued `const`s in a statement list are inferred with
/// the hoisted functions (statement indices).
///
/// Only those whose bodies don't depend — directly or through other such
/// `const`s — on a binding of this scope that is still a monomorphic
/// placeholder during hoisted inference (any other `var` / `let` /
/// `const`). A `const` that does, e.g. `const g = () => alias(1)` after
/// `const alias = id`, is left in source order so it sees that binding's
/// real (possibly polymorphic) type, exactly as before.
pub(in crate::infer) fn hoistable_const_functions(stmts: &[Stmt]) -> crate::fxhash::HashSet<usize> {
    use crate::fxhash::HashSet;
    let mut candidates: HashSet<usize> = stmts
        .iter()
        .enumerate()
        .filter(|(_, s)| const_function_decl(s).is_some())
        .map(|(i, _)| i)
        .collect();
    let mut placeholders: HashSet<String> = HashSet::default();
    for (i, stmt) in stmts.iter().enumerate() {
        if candidates.contains(&i) {
            continue;
        }
        let decls = match stmt {
            Stmt::Var { declarations, .. } => declarations,
            Stmt::Export {
                declaration: ExportDecl::Var { declarations, .. },
                ..
            } => declarations,
            _ => continue,
        };
        placeholders.extend(decls.iter().map(|d| d.name.clone()));
    }
    let free: crate::fxhash::HashMap<usize, HashSet<String>> = candidates
        .iter()
        .map(|&i| {
            let (decl, params, body, _, _) = const_function_decl(&stmts[i]).expect("candidate");
            (
                i,
                free_identifiers_in_function_body(Some(&decl.name), params, body),
            )
        })
        .collect();
    loop {
        let blocked: Vec<usize> = candidates
            .iter()
            .copied()
            .filter(|i| free[i].iter().any(|n| placeholders.contains(n)))
            .collect();
        if blocked.is_empty() {
            return candidates;
        }
        for i in blocked {
            candidates.remove(&i);
            let (decl, ..) = const_function_decl(&stmts[i]).expect("candidate");
            placeholders.insert(decl.name.clone());
        }
    }
}

/// Where a hoistable declaration's name is recorded for the LSP /
/// decorator (`record_decl_type`): the identifier after the `function`
/// keyword, or the declarator of a function-valued `const`.
fn hoisted_name_span(stmt: &Stmt, name: &str, span: Span) -> Span {
    if let Some((decl, ..)) = const_function_decl(stmt) {
        return decl.span;
    }
    stmt.function_name_span()
        .unwrap_or_else(|| crate::ast::function_name_span(None, span, name))
}

/// What a call calls, typed (see [`InferState::infer_call_of`]).
pub(in crate::infer) struct Callee<'a> {
    /// As written, if one expression of the program is it.
    pub expr: Option<&'a Expr>,
    pub ty: Type,
    /// The object a method is called on; `None` for a detached call.
    pub receiver: Option<Type>,
    /// The call's `this`, where the method's `HasProp`, still waiting for
    /// the receiver, is to bind it.
    pub deferred_this: Option<Type>,
    /// What the call's result is checked against, if known.
    pub expected_result: Option<Type>,
    /// Where in `promise_results` the callee's own start.
    pub promise_mark: usize,
}

impl InferState {
    /// Infer the type of a function expression.
    /// Infer a function-like body in its own `return`-collection frame and
    /// derive the type it returns: the join of every explicit `return`'s
    /// value, plus `Undefined` when control can fall off the end. A body
    /// that diverges with no `return` (e.g. `while True: …`) yields a
    /// fresh type variable: it gives no value, so any type will do. When `widen`, each
    /// returned literal is widened to its base (the unannotated-inference
    /// rule) *before* joining, so `return 0; return n - 1;` doesn't try to
    /// unify `Lit(0)` with `Number`.
    ///
    /// Used for plain functions, object/class methods, and getters — any
    /// body whose `return`s must not leak into an enclosing function frame.
    pub(in crate::infer) fn infer_body_return_type(
        &mut self,
        body_env: &TypeEnv,
        body: &Stmt,
        widen: bool,
        span: Span,
    ) -> InferResult<Type> {
        self.infer_body_return_type_expecting(body_env, body, widen, None, span)
    }

    /// [`Self::infer_body_return_type`] where the return type is known
    /// (annotated): each `return` is checked against `expected` rather
    /// than the returns joined.
    pub(in crate::infer) fn infer_body_return_type_expecting(
        &mut self,
        body_env: &TypeEnv,
        body: &Stmt,
        widen: bool,
        expected: Option<Type>,
        span: Span,
    ) -> InferResult<Type> {
        let member = std::mem::take(&mut self.member_function);
        self.return_value_stack.push(Vec::new());
        self.return_expected_stack.push(expected);
        let body_result = self.infer_stmt(body_env, body);
        self.return_expected_stack.pop();
        let returns = self
            .return_value_stack
            .pop()
            .expect("return frame balanced");
        body_result?;

        let mut parts = returns;
        if !definitely_returns(body, &self.exhaustive_switches) {
            parts.push(self.unit_type.clone());
        }
        if widen {
            for p in parts.iter_mut() {
                *p = self.widen(span, p);
            }
        }
        Ok(if parts.is_empty() {
            if member {
                // A member's: the object's type holds it as it is, so a
                // type variable would be fixed by its first use (`fail`
                // used as a number, then as a string); `never` joins with
                // any type where the call's value is used.
                Type::never()
            } else {
                // A body that never completes (it only throws, or loops
                // forever) gives no value: any type is its result, a type
                // variable a binding generalises, as the Lean model leaves
                // it. (`never`, the empty union, unified with no other
                // return type: `c ? f : g` with `g` returning a number was
                // refused.)
                self.fresh_type_var()
            }
        } else {
            let mut acc = parts[0].clone();
            for t in &parts[1..] {
                acc = self.join(span, &acc, t)?;
            }
            acc
        })
    }

    #[allow(clippy::too_many_arguments)]
    pub(in crate::infer) fn infer_function(
        &mut self,
        env: &TypeEnv,
        name: Option<&str>,
        params: &[Param],
        body: &Stmt,
        type_annotation: &Option<TypeAnnotation>,
        return_type_ast: Option<&crate::types::TypeAst>,
        arrow: bool,
        span: Span,
    ) -> InferResult<Type> {
        // An arrow function has no `this` of its own, and isn't a
        // constructor.
        let this_type = if arrow {
            Type::ArrowThis
        } else if name.is_some() && self.class_decls.contains(&span) {
            // A class is called by `new` alone, in its own body too.
            Type::NewTarget
        } else {
            self.fresh_type_var()
        };
        // A class's static members (its body's first statement, see
        // `infer_statics_marker`) are its own, whatever it is nested in.
        let statics = static_members(body).map(|m| self.unknown_statics(m));
        let class = statics.is_some();
        if class {
            self.class_statics.push(statics);
        }
        let inferred = self.infer_function_with_this(
            env,
            name,
            params,
            body,
            type_annotation,
            return_type_ast,
            this_type,
            span,
        );
        if !class {
            return inferred;
        }
        let statics = self.class_statics.pop().flatten();
        Ok(self.with_statics(inferred?, statics))
    }

    /// Infer the type of a function expression with a pre-specified
    /// `this` type. Object-literal methods use this to ensure every
    /// method in the literal shares the same `this`; for free functions,
    /// `infer_function` calls this with a fresh `this` variable.
    #[allow(clippy::too_many_arguments)]
    pub(in crate::infer) fn infer_function_with_this(
        &mut self,
        env: &TypeEnv,
        name: Option<&str>,
        params: &[Param],
        body: &Stmt,
        type_annotation: &Option<TypeAnnotation>,
        return_type_ast: Option<&crate::types::TypeAst>,
        this_type: Type,
        span: Span,
    ) -> InferResult<Type> {
        self.infer_function_expecting(
            env,
            name,
            params,
            body,
            type_annotation,
            return_type_ast,
            this_type,
            None,
            span,
        )
    }

    /// Check a function literal against a known function type — an
    /// annotation (`/** const f: () => S */ const f = () => …`) or the
    /// parameter it is passed to (`xs.map((x, i) => …)`). The expected
    /// parameter types are the literal's (so its body sees them), each
    /// `return` is checked against the expected result (so a returned
    /// `{n: xs.length}` fits `{n: Number}`), and a literal with fewer
    /// parameters than expected ignores the extra arguments, as
    /// JavaScript does (`xs.map(() => 0)`): its type takes them anyway.
    #[allow(clippy::too_many_arguments)]
    pub(in crate::infer) fn check_function_literal(
        &mut self,
        env: &TypeEnv,
        name: Option<&str>,
        params: &[Param],
        body: &Stmt,
        expected_params: Vec<crate::types::FuncParam>,
        expected_ret: Type,
        arrow: bool,
        span: Span,
    ) -> InferResult<Type> {
        let this_type = if arrow {
            Type::ArrowThis
        } else {
            self.fresh_type_var()
        };
        // A concise arrow (`(e) => list.push(e)`) where the result is
        // `Undefined` runs for its effect: its value is discarded, like a
        // TypeScript `void` callback's. A block body still returns what
        // it says.
        let discarded;
        let body = match (self.zonk_head(&expected_ret), concise_body(body)) {
            (Type::Undefined, Some((expr, ret_span))) => {
                let mut stmts = match body {
                    Stmt::Block { body, .. } => body[..body.len() - 1].to_vec(),
                    _ => unreachable!("a concise body is a block"),
                };
                stmts.push(Stmt::Expr {
                    expression: expr.clone(),
                    span: ret_span,
                });
                discarded = Stmt::Block {
                    body: stmts,
                    span: ret_span,
                };
                &discarded
            }
            _ => body,
        };
        self.infer_function_expecting(
            env,
            name,
            params,
            body,
            &None,
            None,
            this_type,
            Some((expected_params, expected_ret)),
            span,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn infer_function_expecting(
        &mut self,
        env: &TypeEnv,
        name: Option<&str>,
        params: &[Param],
        body: &Stmt,
        type_annotation: &Option<TypeAnnotation>,
        return_type_ast: Option<&crate::types::TypeAst>,
        this_type: Type,
        expected: Option<(Vec<crate::types::FuncParam>, Type)>,
        span: Span,
    ) -> InferResult<Type> {
        // (Taken here, so that nothing inferred before the body, such as a
        // parameter's default, takes it.)
        let member = std::mem::take(&mut self.member_function);
        let method = std::mem::take(&mut self.annotated_method);
        let record_field = std::mem::take(&mut self.declared_function);
        // A body says whether a function is a method: one that mentions
        // `this` reads it. Recorded, so that a call that met this
        // function's `this` before it was known calls it on its receiver
        // (`settle_receivers`).
        if let Type::Var(TVarName::Flex(id)) = &this_type {
            if let Some(at) = crate::ast::free_idents::first_this_in_stmt(body) {
                self.method_this_vars.push(*id);
                self.record_origin(
                    TVarName::Flex(*id),
                    crate::error::TypeOrigin::ThisInBody { span: at },
                );
            }
        }
        let param_types: Vec<Type> = params
            .iter()
            .enumerate()
            .map(|(idx, param)| {
                let ty = self.fresh_type_var();
                if let Type::Var(var) = &ty {
                    self.record_origin(
                        var.clone(),
                        crate::error::TypeOrigin::Parameter {
                            param_name: param.name.clone(),
                            param_index: idx,
                            span,
                        },
                    );
                }
                ty
            })
            .collect();

        let ret_type = self.fresh_type_var();

        let parsed_annotation = type_annotation.as_ref().and_then(|annotation| {
            let annotation_span = Span::new(annotation.span.start, annotation.span.end);
            let parsed = parse_type_annotation_with_pvars(
                &annotation.content,
                annotation_span,
                annotation.content_start,
                self.next_var_id(),
                self.next_pvar_id(),
                &self.type_aliases,
            );
            self.annotation_or_report(parsed)
                .map(|parsed| (annotation_span, parsed))
        });
        // A parameter the annotation declares optional (`b?: T`) is
        // optional to callers, and inside the body it is `T | Undefined`
        // unless it has a default (`b = e`).
        // So is one the expected type declares optional (a literal checked
        // against a record's `f: (n: Number, m?: Number) => R`).
        let expected_optional: Vec<bool> = match &expected {
            Some((ps, _)) if record_field => ps
                .iter()
                .map(|p| matches!(p.presence, crate::types::Presence::Var(_)))
                .collect(),
            _ => Vec::new(),
        };
        let annotated_optional: Vec<bool> = match &parsed_annotation {
            Some((_, (annotated, _, _))) => match extract_callable(annotated) {
                Some((_, ps, _)) => ps
                    .iter()
                    .map(|p| matches!(p.presence, crate::types::Presence::Var(_)))
                    .collect(),
                None => Vec::new(),
            },
            None => Vec::new(),
        };
        let optional_at = |i: usize| {
            annotated_optional.get(i).copied().unwrap_or(false)
                || expected_optional.get(i).copied().unwrap_or(false)
        };

        // Build the function type up front so the body can refer to it
        // (recursion via `name`) and so any annotation can be unified
        // against it before the body is checked. Parameters with a
        // default value (`def f(x=1)`) become presence-polymorphic so a
        // call may omit the trailing argument; the rest are required.
        let mut func_params: Vec<crate::types::FuncParam> = params
            .iter()
            .zip(param_types.iter())
            .enumerate()
            .map(|(idx, (param, ty))| {
                let fp = if param.optional || optional_at(idx) {
                    let pvar = self.fresh_pvar();
                    // Python's are left alone (its callbacks are called
                    // with what their type says).
                    if self.language == crate::ast::SourceLanguage::JavaScript {
                        self.never_absent.insert(pvar.id());
                    }
                    crate::types::FuncParam::optional(pvar, ty.clone())
                } else {
                    crate::types::FuncParam::required(ty.clone())
                };
                // Record the parameter name for keyword-argument resolution.
                fp.with_name(param.name.clone())
            })
            .collect();
        // Checked against an expected type: the parameters are the
        // expected ones, and the arguments the literal doesn't name are
        // accepted and ignored.
        let mut expected_ret = None;
        if let Some((expected_params, ret)) = expected {
            for (i, ep) in expected_params.iter().enumerate() {
                match param_types.get(i) {
                    Some(ty) if !params[i].optional => {
                        self.unify(params[i].span, ty, &ep.ty)?;
                        // An optional one's presence is the expected one's.
                        if optional_at(i) {
                            self.unify_presence(
                                params[i].span,
                                &func_params[i].presence,
                                &ep.presence,
                            )?;
                        }
                    }
                    // A JavaScript one with a default (`(opts = {}) => …`
                    // where an `opts?: O` is expected) is the expected one,
                    // an `O`. Its default, lowered to an assignment at the
                    // body's start, is checked against it there
                    // (`infer_assign`). (The expected type is kept whole,
                    // an `Undefined` in it included: parameters are
                    // invariant, so the literal fits its slot only so.)
                    Some(ty) if self.language == crate::ast::SourceLanguage::JavaScript => {
                        self.unify(params[i].span, ty, &ep.ty)?;
                        self.unify_presence(
                            params[i].span,
                            &func_params[i].presence,
                            &ep.presence,
                        )?;
                    }
                    Some(_) => {}
                    // A required argument the literal ignores. (An
                    // optional one is simply absent from its type.)
                    None if ep.presence.is_pre() => func_params.push(crate::types::FuncParam {
                        presence: ep.presence.clone(),
                        ty: ep.ty.clone(),
                        name: None,
                    }),
                    None => {}
                }
            }
            let ret = self.zonk_head(&ret);
            if !matches!(ret, Type::Var(TVarName::Flex(_))) {
                expected_ret = Some(ret);
            }
        }
        let func_type = Type::wrap_callable(Type::raw_func_with_params(
            Some(this_type.clone()),
            func_params,
            ret_type.clone(),
        ));

        // A parameter with a (non-`None`) default constrains its type:
        // the parameter is unified with the default's *widened* type
        // (so `def f(x=1)` gives `x: Number`, not the literal `1`). The
        // default is evaluated in the defining scope. `=None` defaults
        // carry no `default` expression by construction, so they impose
        // no constraint — Python's idiomatic optional parameter.
        for (param, ty) in params.iter().zip(param_types.iter()) {
            // An explicit annotation (`def f(x: int)`) pins the
            // parameter's type. Lowered from the shared TypeAst IR;
            // unmodelled annotations lower to a fresh variable and so
            // impose no constraint (never a false positive).
            if let Some(type_ast) = &param.type_ast {
                let annotated = self.lower_type_ast_in_env_with_span(type_ast, env, param.span);
                self.unify(param.span, ty, &annotated)?;
            }
            if let Some(default) = &param.default {
                let default_type = self.infer_expr(env, default)?;
                let widened = self.widen(default.span(), &default_type);
                self.unify(param.span, ty, &widened)?;
            }
        }

        // A return annotation (`def f() -> T`) pins the return type; the
        // body's result must subsume into it (enforced after the body is
        // checked, below). Unmodelled annotations lower to a fresh
        // variable and impose no constraint.
        if let Some(ret_ast) = return_type_ast {
            let annotated_ret = self.lower_type_ast_in_env_with_span(ret_ast, env, span);
            self.unify(span, &ret_type, &annotated_ret)?;
        }
        if let Some(ret) = &expected_ret {
            self.unify(span, &ret_type, ret)?;
        }

        if let Some((annotation_span, (annotated_type, var_map, next_pvar))) = parsed_annotation {
            if let Some(&max) = var_map.values().max() {
                self.bump_var_id_to(max + 1);
            }
            self.bump_pvar_id_to(next_pvar);

            // Function annotation: pins the function's signature to
            // the declared one, which is called detached unless it says
            // otherwise (a method's, with the method's `this`). Subsume
            // rather than unify so a body annotated to return `String`
            // can hold a literal.
            let called_with = if method {
                this_type.clone()
            } else {
                Type::ArrowThis
            };
            let annotated_type =
                crate::infer::lower::annotation_this(&annotated_type, &called_with);
            self.subsume(annotation_span, &func_type, &annotated_type)?;
        }

        // An arrow function's `this` is its enclosing function's.
        let mut body_env = if matches!(this_type, Type::ArrowThis) {
            env.clone()
        } else {
            self.extend_env(
                env,
                crate::infer::env::Key::Name("this".to_string()),
                "this",
                crate::infer::env::Binding::mutable(TypeScheme::mono(this_type)),
            )
        };

        // The function's own name first, so a parameter of the same name
        // shadows it (`function f(f) { return f; }` returns the argument).
        // A named function expression's own name is immutable: assigning
        // to it is a `TypeError` in strict mode. A declaration's name is
        // the enclosing scope's, which can be reassigned. A class's own
        // name is a constant in the class, declaration or not.
        if let Some(fn_name) = name {
            let constant =
                self.resolution.constant_at(span, fn_name) || self.resolution.is_class(span);
            let mutability = if constant {
                Mutability::Immutable
            } else {
                Mutability::Mutable
            };
            // A class's has its static members, which its body infers.
            let statics = static_members(body)
                .and_then(|_| self.class_statics.last().cloned())
                .flatten();
            let own_type = self.with_statics(func_type.clone(), statics);
            body_env = self.bind(
                &body_env,
                span,
                fn_name,
                TypeScheme::mono(own_type),
                mutability,
            )?;
        }

        for (idx, (param, ty)) in params.iter().zip(param_types.iter()).enumerate() {
            let ty = if optional_at(idx) && !param.optional {
                Type::union(vec![ty.clone(), Type::Undefined])
            } else {
                ty.clone()
            };
            let ty = &ty;
            body_env = self.bind(
                &body_env,
                param.span,
                &param.name,
                TypeScheme::mono(ty.clone()),
                Mutability::Mutable,
            )?;
            // Record per-param type for the LSP / hover. Keyed by the
            // param's name span so we can look it up at any reference
            // to the parameter.
            self.record_decl_type(param.span, ty.clone());
        }

        // Infer the body and derive its return type from the explicit
        // `return`s plus a fall-through `Undefined`. The body's
        // *completion* value is intentionally not used as the implicit
        // return: a function that falls off the end returns
        // `None`/`undefined`, regardless of any trailing expression
        // statement's type.
        let annotated =
            type_annotation.is_some() || return_type_ast.is_some() || expected_ret.is_some();
        // An annotated return type is pushed into the `return`s.
        let expected_ret = match self.zonk_head(&ret_type) {
            Type::Var(crate::types::TVarName::Flex(_)) => None,
            t if annotated => Some(t),
            _ => None,
        };
        self.member_function = member;
        let inferred_ret =
            self.infer_body_return_type_expecting(&body_env, body, !annotated, expected_ret, span)?;

        // Without an annotation the return is a fresh-literal widening site
        // (`function f() { return "hi"; }` returns `String`, not
        // `Lit("hi")`); `infer_body_return_type` widens for us. With an
        // annotation the declared return governs and the body subsumes.
        if annotated {
            self.subsume(span, &inferred_ret, &ret_type)?;
        } else {
            self.unify(span, &ret_type, &inferred_ret)?;
        }

        // Function declarations aren't expressions, so `infer_expr`
        // never records them; key the type by the function's own span
        // so code generators can read a declaration's signature too.
        if let Some(types) = self.expr_types.as_mut() {
            types.insert((span.start, span.end), func_type.clone());
        }

        Ok(self.zonk_head_into(func_type))
    }

    /// Python / Starlark `d.get(k, default)` on a receiver already known
    /// to be a `Dict`, with a default that isn't `None`: the value type,
    /// with no `None` (see [`crate::builtins::dict_get_with_default`]).
    /// `None` for any other call, which takes `get`'s general type.
    fn dict_get_with_default(
        &mut self,
        receiver: &Type,
        property: &str,
        arguments: &[Expr],
        keywords: &[(String, Expr)],
    ) -> Option<Type> {
        let Type::Map(value) = receiver else {
            return None;
        };
        let defaulted = matches!(
            arguments,
            [_, default] if !matches!(default, Expr::Lit { value: crate::ast::Literal::Null, .. })
        );
        (self.language.is_python_like() && property == "get" && defaulted && keywords.is_empty())
            .then(|| crate::builtins::dict_get_with_default(value))
    }

    /// Python / Starlark `r.get("key", default?)` on a receiver already
    /// known to be a record (a dict literal, or a value whose type says
    /// it is one), with a literal key: the field's type. The record type
    /// says the field is there, so the result is never `None`; a key the
    /// record doesn't have is the missing-field error a subscript gets.
    /// The default, never used, may be the field's type or `None`.
    ///
    /// `None` (not this rule) for any other call: a non-literal key, a
    /// record with a `get` field of its own, a class instance, or a
    /// receiver whose type isn't known yet at the call.
    fn record_get(
        &mut self,
        receiver: &Type,
        property: &str,
        arguments: &[Expr],
        keywords: &[(String, Expr)],
    ) -> Option<InferResult<Type>> {
        if !self.language.is_python_like()
            || property != "get"
            || !keywords.is_empty()
            || !(1..=2).contains(&arguments.len())
        {
            return None;
        }
        let Expr::Lit {
            value: crate::ast::Literal::String(key),
            span: key_span,
        } = &arguments[0]
        else {
            return None;
        };
        // A record, or a recursive structural alias of one (not a class,
        // whose instances aren't dicts).
        let row = match receiver {
            Type::Row(_) => receiver.clone(),
            Type::Named(id, args) if self.named_types.get(id).is_some_and(|d| !d.nominal) => {
                self.unroll_named(*id, args)?
            }
            _ => return None,
        };
        let row = self.zonk_head(&row);
        if !matches!(row, Type::Row(_)) || self.row_field_entry(&row, "get").is_some() {
            return None;
        }
        Some((|| {
            let field = self.infer_member_on_type(&row, key, *key_span)?;
            let pvar = self.fresh_pvar();
            let default = Type::union([field.clone(), Type::Null]);
            Ok(Type::simple_func_with_params(
                vec![
                    crate::types::FuncParam::required(Type::String),
                    crate::types::FuncParam::optional(pvar, default),
                ],
                field,
            ))
        })())
    }

    /// Infer the type of a function call.
    pub(in crate::infer) fn infer_call(
        &mut self,
        env: &TypeEnv,
        callee: &Expr,
        arguments: &[Expr],
        keywords: &[(String, Expr)],
        span: Span,
    ) -> InferResult<Type> {
        // Only this call's: not one in its callee or its arguments.
        let expected_result = self.call_expected.take();
        if let Some(result) = self.infer_array_from(env, callee, arguments, keywords) {
            return result;
        }
        if let Some(result) = self.infer_object_assign(env, callee, arguments, keywords) {
            return result;
        }
        if let Some(result) = self.infer_wasm_instantiate(env, callee, arguments, keywords, span) {
            return result;
        }
        if let Some(result) = self.infer_statics_marker(env, callee, arguments) {
            return result;
        }
        if let Some(result) = self.infer_generator_marker(env, callee, arguments, None, span) {
            return result;
        }
        // `import("x")` (see `crate::types::DYNAMIC_IMPORT`): a promise of
        // the module's namespace record.
        if let (Expr::Ident { name, .. }, [namespace]) = (callee, arguments) {
            if name == crate::types::DYNAMIC_IMPORT {
                let ty = self.infer_expr(env, namespace)?;
                return Ok(Type::promise(ty));
            }
        }
        // A rest parameter's arguments (see `crate::types::REST_ARGS`):
        // one type, `T`, collected into a `T[]`.
        if let Expr::Ident { name, .. } = callee {
            if name == crate::types::REST_ARGS {
                let element = self.fresh_type_var();
                for arg in arguments {
                    let ty = self.infer_expr(env, arg)?;
                    self.unify(arg.span(), &element, &ty)?;
                }
                return Ok(Type::array(element));
            }
        }
        if let (Expr::Ident { name, .. }, [value]) = (callee, arguments) {
            if name == crate::types::ASYNC_RETURN {
                let ty = self.infer_expr(env, value)?;
                return self.async_return(ty, span);
            }
        }
        // `then` / `catch` callbacks this call's callee records (see
        // `builtins::promise_method_type`) are settled at its end.
        let promise_mark = self.promise_results.len();
        // For method calls, we need to infer the object only once to avoid creating
        // different fresh type variables. We'll manually extract the method type.
        let mut deferred_this: Option<Type> = None;
        let (callee_type, obj_type_for_this) = match callee {
            Expr::Member {
                object,
                property,
                span: member_span,
            } => {
                // Infer object once
                let obj_type = self.infer_expr(env, object)?;
                // Only its head: a receiver may be a large row (a DOM
                // element's), and resolving it whole copies it.
                let obj_type_applied = self.zonk_head(&obj_type);

                if matches!(obj_type_applied, Type::Var(TVarName::Flex(_))) {
                    // A receiver whose type isn't known yet: the method and
                    // the call's `this` both wait for it (`HasProp`).
                    let method_type = self.fresh_type_var();
                    let this = self.fresh_type_var();
                    // Where the member was read as a method, and where
                    // its `this` was bound to the object (when the
                    // constraint is resolved).
                    for v in [&method_type, &this] {
                        if let Type::Var(v) = v {
                            self.record_origin(
                                v.clone(),
                                crate::error::TypeOrigin::MethodCall {
                                    method: property.clone(),
                                    span: *member_span,
                                },
                            );
                        }
                    }
                    let mut method = TypePred::has_method(
                        obj_type_applied.clone(),
                        property,
                        method_type.clone(),
                        this.clone(),
                    );
                    // Checked against the method's parameters once it is
                    // known, as they would be now.
                    let literals: Vec<_> = arguments.iter().map(literal_fn).collect();
                    if literals.iter().any(Option::is_some) {
                        method.literal_args = Some(literals.into());
                    }
                    self.add_constraint(method, *member_span);
                    deferred_this = Some(this);
                    (method_type, Some(obj_type_applied))
                } else if let Some(method_type) =
                    self.dict_get_with_default(&obj_type_applied, property, arguments, keywords)
                {
                    (method_type, Some(obj_type_applied))
                } else if let Some(method_type) =
                    self.record_get(&obj_type_applied, property, arguments, keywords)
                {
                    (method_type?, Some(obj_type_applied))
                } else {
                    // Get method type from the object without re-inferring
                    let method_type =
                        self.infer_member_on_type(&obj_type_applied, property, *member_span)?;
                    (method_type, Some(obj_type_applied))
                }
            }
            Expr::ComputedMember {
                object,
                property,
                span: member_span,
            } => {
                // Infer object once
                let obj_type = self.infer_expr(env, object)?;
                let obj_type_applied = self.zonk_head(&obj_type);

                // Get computed member type
                let index_type = self.infer_expr(env, property)?;
                let result_type = self.fresh_type_var();
                self.add_constraint(
                    TypePred::indexable(obj_type_applied.clone(), index_type, result_type.clone()),
                    *member_span,
                );

                (result_type, Some(obj_type_applied))
            }
            _ => {
                // Not a method call, infer normally
                (self.infer_expr(env, callee)?, None)
            }
        };
        // A method's callee (`obj.m`) is typed here, not by `infer_expr`:
        // record it as that would.
        if let Some(types) = self.expr_types.as_mut() {
            let callee_span = callee.span();
            types
                .entry((callee_span.start, callee_span.end))
                .or_insert_with(|| callee_type.clone());
        }
        let callee = Callee {
            expr: Some(callee),
            ty: callee_type,
            receiver: obj_type_for_this,
            deferred_this,
            expected_result,
            promise_mark,
        };
        self.infer_call_of(env, callee, arguments, keywords, span)
    }

    /// The call of `callee`, already typed (see [`Self::infer_call`]).
    pub(in crate::infer) fn infer_call_of(
        &mut self,
        env: &TypeEnv,
        callee: Callee,
        arguments: &[Expr],
        keywords: &[(String, Expr)],
        span: Span,
    ) -> InferResult<Type> {
        let Callee {
            expr: callee,
            ty: callee_type,
            receiver: obj_type_for_this,
            deferred_this,
            expected_result,
            promise_mark,
        } = callee;
        // A callee of a type not known yet: the call gives it the shape
        // of a function, with a `this` nothing has said anything about.
        let callee_unknown =
            self.head_is(&callee_type, |t| matches!(t, Type::Var(TVarName::Flex(_))));

        // Error sentinel propagates through calls. If the callee
        // already failed to infer, every `Error(args)` site
        // re-produces `Error` so a single upstream failure doesn't
        // spawn one diagnostic per call site.
        if self.head_is(&callee_type, |t| matches!(t, Type::Error)) {
            // Still walk the argument expressions so any standalone
            // type errors *inside* them surface — recovery is
            // best-effort, not silence-everything.
            for arg in arguments {
                let _ = self.infer_expr(env, arg);
            }
            return Ok(Type::Error);
        }

        // Keyword arguments take a dedicated path: they're resolved to
        // parameter positions by *name* against the callee's named params,
        // which the synthesised-row positional path below can't see.
        if !keywords.is_empty() {
            return self.infer_keyword_call(
                env,
                &callee_type,
                obj_type_for_this,
                arguments,
                keywords,
                span,
            );
        }

        // Bidirectional checking (Peyton Jones 2007 §4): pin down the
        // callee's signature first with fresh parameter variables, then
        // check each argument against its resolved parameter type via
        // `subsume`. This pushes the expected param type into the
        // argument's checking judgement so a value like
        // `{kind: "circle", r: 10}` can match a discriminated-union arm
        // through subsumption (S-UnionR) rather than failing because
        // its top-level shape only equals one arm modulo literal
        // widening — which `unify` alone can't see through.
        //
        // Synthesis order is unchanged for the spread case: an
        // `...expr` argument is synthesised before we know the
        // parameter type because we need to extract its element type.
        let param_vars: Vec<Type> = (0..arguments.len())
            .map(|_| self.fresh_type_var())
            .collect();
        // A member of `this` called in a method of an object whose members
        // aren't known yet (see `this_member_args`).
        let on_unfinished_this = !self.this_member_args.is_empty()
            && matches!(callee, Some(Expr::Member { object, .. }) if matches!(object.as_ref(), Expr::This { .. }));

        // Fresh types for this and return
        let this_type = self.fresh_type_var();
        let ret_type = self.fresh_type_var();

        // Expected callable shape — an *open* callable row so the
        // callee can carry additional fields (e.g. `String`, a
        // constructor with statics). Row polymorphism's fresh tail
        // absorbs whatever extras the callee happens to have.
        let expected_func = self.callable_row_open(
            Some(this_type.clone()),
            param_vars.clone(),
            ret_type.clone(),
        );

        // Unify callee with expected function type. After this, each
        // `param_vars[i]` is bound to the callee's i-th parameter
        // type (which may itself contain unresolved variables for a
        // polymorphic callee — those resolve as we check the args).
        // The parameters declared optional (`b?: T`), by position, with
        // their names where the annotation gives them: an argument that
        // doesn't fit one may be an `undefined` passed in it.
        let optional_params = self.optional_params(&callee_type);
        let callee_type = self.fill_optional_params(&callee_type, arguments.len(), span);
        self.unify(span, &callee_type, &expected_func)
            .map_err(|e| self.rest_arity(e, &callee_type))?;
        if let Some(expected) = &expected_result {
            self.expect_array_result(span, &ret_type, expected);
        }
        // A method call of a callee not known yet leaves its `this`
        // waiting (below); a call of the same callee in its arguments
        // (`this.g(this.g(v))`) sees it waiting already.
        let waiting_mark = self.calls_waiting_this.len();
        if callee_unknown && deferred_this.is_none() && obj_type_for_this.is_some() {
            self.calls_waiting_this.push(this_type.clone());
        }

        // Check each argument against its resolved parameter type.
        // `check_expr` is the bidirectional entry point: for object
        // literals against a row/union-of-rows, it pushes the
        // expected per-field types into the property values so
        // singleton literal types survive (`{kind: "circle"}` keeps
        // `kind: "circle"`, not the widened `kind: String`). For
        // every other shape it falls back to synth + subsume.
        //
        // `...expr` (Expr::Spread) in argument position unwraps the
        // inner array to its element type and is treated as a single
        // argument — inty has no variadic call shape, so a spread
        // can't expand into N arguments. Callers that rely on
        // variadic semantics will see an arity error from the unify
        // above; callers that want a single-arg function fed from an
        // array's element will type-check correctly.
        //
        // A literal whose parameter isn't known yet is checked after the
        // other arguments: they may say what it is (`watch(app, (e) =>
        // …)`, where `watch` passes the callback on to a method of `app`),
        // as it is where the parameter's type is written.
        let waits = |state: &mut Self, arg: &Expr, param: &Type| {
            !callee_unknown
                && !on_unfinished_this
                && matches!(
                    arg,
                    Expr::Function { .. } | Expr::Object { .. } | Expr::Array { .. }
                )
                && matches!(state.zonk_head(param), Type::Var(TVarName::Flex(_)))
        };
        let (last, first): (Vec<usize>, Vec<usize>) =
            (0..arguments.len()).partition(|&i| waits(self, &arguments[i], &param_vars[i]));
        let first_literal = last.first().copied().filter(|_| !first.is_empty());
        for i in first.into_iter().chain(last) {
            let (arg, param) = (&arguments[i], &param_vars[i]);
            if first_literal == Some(i) {
                self.simplify_has_props()?;
            }
            // One passed on to a method not known yet is a function literal
            // passed to that method.
            if let Some(literal) = literal_fn(arg) {
                for (constraint, at) in self.passed_on(param) {
                    self.pending_constraints[constraint]
                        .pred
                        .mark_literal_arg(at, literal);
                }
            }
            match arg {
                Expr::Spread {
                    argument,
                    span: spread_span,
                } => {
                    let inner = self.infer_expr(env, argument)?;
                    let elem = self.fresh_type_var();
                    self.unify(*spread_span, &inner, &Type::Array(Box::new(elem.clone())))?;
                    let elem_resolved = self.zonk_head(&elem);
                    let expected = self.zonk_head(param);
                    self.subsume(*spread_span, &elem_resolved, &expected)?;
                }
                Expr::Function { .. } | Expr::Object { .. } | Expr::Array { .. }
                    if on_unfinished_this
                        && matches!(self.zonk_head(param), Type::Var(TVarName::Flex(_))) =>
                {
                    if let Some(waiting) = self.this_member_args.last_mut() {
                        waiting.push((env.clone(), arg.clone(), param.clone()));
                    }
                }
                // A callee not known yet, or one that passes the argument on
                // to a method not known yet: checked against its parameter
                // once that is (see `ClassName::Literal`).
                Expr::Object { .. } | Expr::Array { .. }
                    if matches!(self.zonk_head(param), Type::Var(TVarName::Flex(_)))
                        && ((callee_unknown
                            && matches!(arg, Expr::Object { .. })
                            && literal_of_literals(arg))
                            || (holds(arg) && !self.passed_on(param).is_empty())) =>
                {
                    self.hold_literal(env, arg, param)?;
                }
                Expr::Object { .. } => self.check_argument(env, arg, param)?,
                _ if self.closed_row_keys(env, arg).is_some() => {
                    // So does a value of a known record type (an options
                    // object bound to a `const`).
                    let keys = self.closed_row_keys(env, arg).unwrap_or_default();
                    let param = self.fill_optional_fields(param, &keys, arg.span());
                    self.check_expr(env, arg, &param)
                        .map_err(|e| self.locate_in_value(arg, e))?;
                }
                _ if self.is_buffer_source(param) => {
                    // Bytes (`decode(input)`, `WebAssembly.compile`): an
                    // argument whose type isn't known yet is taken to be a
                    // `Uint8Array`, rather than made the whole union, which
                    // nothing else it is used as would fit.
                    let given = self.infer_expr(env, arg)?;
                    if matches!(self.zonk_head(&given), Type::Var(TVarName::Flex(_))) {
                        let bytes = Type::TypedArray(crate::types::TypedArrayKind::Uint8);
                        self.unify(arg.span(), &given, &bytes)?;
                    }
                    let param = self.zonk_head(param);
                    self.subsume(arg.span(), &given, &param)
                        .map_err(|e| self.locate_in_value(arg, e))?;
                }
                _ => {
                    // `check_expr` resolves what it is checked against.
                    self.check_expr(env, arg, param).map_err(|mut e| {
                        if let Some(Some(name)) = optional_params.get(i) {
                            self.note_undefined_in_optional_param(arg, name, param, &mut e);
                        }
                        self.locate_in_value(arg, e)
                    })?;
                }
            }
        }

        // If this is a method call, also unify 'this' with the object type
        // This happens AFTER the main unification, so type variables in the
        // method signature have already been connected to the return type.
        // For a free call (no `obj_type_for_this`), pin `this` to
        // `Undefined`: at runtime a free invocation has no receiver,
        // so a callee whose body actually references `this.foo` —
        // i.e. whose `this` was inferred to a concrete row — would
        // crash. Unifying with `Undefined` is a no-op when the
        // callee's `this` is still a fresh variable (truly
        // `this`-agnostic functions are unaffected) and produces a
        // type error when it's a concrete row, catching detached
        // method calls like `var f = obj.m; f();` at type-check time.
        if self.head_is(&this_type, |t| matches!(t, Type::NewTarget)) {
            return Err(crate::error::TypeError::TypeMismatch {
                expected: "`new` (a class can only be called with `new`)".to_string(),
                found: "a call without `new`".to_string(),
                span,
            }
            .into());
        }
        self.calls_waiting_this.truncate(waiting_mark);
        if let Some(this) = deferred_this {
            // Bound to the receiver when its `HasProp` resolves.
            self.unify_this(span, &this_type, &this)?;
        } else if let Some(obj_type) = obj_type_for_this {
            let obj_for_this = self.method_receiver(&obj_type);
            // A callee not known yet (a callback stored in a field) may
            // use no `this` or read the receiver: the call doesn't decide
            // which, or a callback stored in a class's field would become
            // a method of that class. Its `this` waits, as a detached
            // call's does (`settle_receivers`).
            // (A callee whose `this` an earlier such call left waiting,
            // `this.g(…)` called twice before `g` is known, leaves it
            // waiting too, rather than deciding it.)
            match self.zonk_head(&this_type) {
                Type::Var(v) if v.is_flex() && (callee_unknown || self.receiver_pending(&v)) => {
                    self.pending_receivers
                        .push(crate::infer::state::PendingReceiver {
                            this: Type::Var(v),
                            receiver: obj_for_this.into_owned(),
                            span,
                        })
                }
                this => {
                    // A `this` not known yet: this call makes the callee
                    // a method of the receiver.
                    if let (
                        Type::Var(v @ TVarName::Flex(_)),
                        Some(Expr::Member {
                            property,
                            span: member_span,
                            ..
                        }),
                    ) = (this, callee)
                    {
                        self.record_origin(
                            v,
                            crate::error::TypeOrigin::MethodCall {
                                method: property.clone(),
                                span: *member_span,
                            },
                        );
                    }
                    self.unify_this(span, &this_type, &obj_for_this)?
                }
            }
        } else {
            self.detached_this(span, &this_type, callee)?;
        }

        self.settle_promise_results(promise_mark, arguments.len(), span)?;

        // The call may have pinned down receivers of pending property
        // reads — the callee's instantiated predicates, or a method's
        // `this` — so resolve those now: the result type is then known
        // to what follows.
        self.simplify_has_props()?;
        // Its head: a result may be a large row (`appendChild`'s, a DOM
        // element's), which resolving whole copies.
        Ok(self.zonk_head_into(ret_type))
    }

    /// `Object.assign(target, source)` with a `target` whose fields are all
    /// known (a record, not a class's instance): the target, with the fields
    /// of `source` too, when that is a record. A field that both have is
    /// stored over the target's, so it must fit that one.
    ///
    /// The result has the target's own type, as the library declares, with
    /// any other target, and with one that has methods reading `this`: they
    /// are typed for the fields it had. `None` for any other call (or an
    /// `Object` the program binds itself).
    fn infer_object_assign(
        &mut self,
        env: &TypeEnv,
        callee: &Expr,
        arguments: &[Expr],
        keywords: &[(String, Expr)],
    ) -> Option<InferResult<Type>> {
        use crate::types::{FieldEntry, Presence, RowTail, RowType};
        let Expr::Member {
            object, property, ..
        } = callee
        else {
            return None;
        };
        let Expr::Ident { name, span } = object.as_ref() else {
            return None;
        };
        if name != "Object"
            || property != "assign"
            || !keywords.is_empty()
            || arguments.len() != 2
            || arguments.iter().any(|a| matches!(a, Expr::Spread { .. }))
            || !self.ambient.contains(&self.key_of(*span, name))
        {
            return None;
        }
        Some((|| {
            let target = self.infer_expr(env, &arguments[0])?;
            let source = self.infer_expr(env, &arguments[1])?;
            let span = arguments[1].span();
            let Type::Row(into) = self.zonk(&target) else {
                return Ok(target);
            };
            if !matches!(into.tail, RowTail::Closed) {
                return Ok(target);
            }
            let callable = into.props.keys().any(crate::types::is_callable_key);
            let mut props = into.props.clone().into_map().as_ref().clone();
            let mut adds = false;
            for from in self.assigned_records(&source, &into) {
                for (name, field) in from.props.iter() {
                    if name.0 == crate::types::CALLABLE_KEY
                        || self.main_subst.resolve_presence(&field.own) == Presence::Abs
                    {
                        continue;
                    }
                    let there = self.main_subst.resolve_presence(&field.presence);
                    if there == Presence::Abs {
                        continue;
                    }
                    if callable && matches!(name.0.as_str(), "name" | "length") {
                        return Err(crate::error::TypeError::TypeMismatch {
                            expected: format!("a property `{}` that can be assigned", name.0),
                            found: format!("a function's own `{}`, which is read-only", name.0),
                            span,
                        }
                        .into());
                    }
                    match into.props.get(name) {
                        Some(old)
                            if self.main_subst.resolve_presence(&old.presence) != Presence::Abs =>
                        {
                            self.unify_presence(span, &old.writable, &Presence::Pre)?;
                            self.subsume(span, &field.ty, &old.ty)?;
                        }
                        _ => {
                            adds = true;
                            props.insert(
                                name.clone(),
                                FieldEntry {
                                    presence: field.presence.clone(),
                                    ty: field.ty.clone(),
                                    writable: Presence::Pre,
                                    own: Presence::Pre,
                                },
                            );
                        }
                    }
                }
            }
            let reads_this = |ty: &Type| matches!(extract_callable(ty), Some((Some(this), ..)) if !matches!(this, Type::ArrowThis));
            let single = matches!(self.zonk_head(&source), Type::Row(_) | Type::Named(..));
            if !adds || !single || into.props.values().any(|f| reads_this(&f.ty)) {
                return Ok(target);
            }
            Ok(Type::Row(RowType::closed_entries(props)))
        })())
    }

    /// The records that `Object.assign` may store the fields of, given a
    /// `source`: its own, a class instance's or a recursive type's, each
    /// member's of a union, or one with every field of the target (`into`)
    /// at a `Dict`'s values' type. None for a source not known yet.
    fn assigned_records(
        &mut self,
        source: &Type,
        into: &crate::types::RowType,
    ) -> Vec<crate::types::RowType> {
        match self.zonk(source) {
            Type::Row(row) => vec![row],
            Type::Named(id, args) => match self.unroll_named(id, &args) {
                Some(unrolled) => self.assigned_records(&unrolled, into),
                None => vec![],
            },
            Type::Union(members) => members
                .iter()
                .flat_map(|m| self.assigned_records(m, into))
                .collect(),
            // `null` and `undefined` have no fields.
            Type::Maybe(_, value) => self.assigned_records(&value, into),
            Type::Map(value) => {
                let mut row = into.clone();
                row.props.edit(|props| {
                    props.retain(|name, _| !crate::types::is_callable_key(name));
                    for field in props.values_mut() {
                        field.ty = value.as_ref().clone();
                        field.own = crate::types::Presence::Pre;
                    }
                });
                vec![row]
            }
            _ => vec![],
        }
    }

    /// A call of the standard library's `Array.from`, whose result
    /// depends on whether it is given a map function, which no one
    /// function type says:
    ///
    /// - `Array.from(it)`: `it` is iterated (`Iterable it e`), giving an
    ///   `e[]`;
    /// - `Array.from(it, f)`: `f` is called with each element and its
    ///   index (it may take only the element), giving an array of its
    ///   results; an array-like `it` (`{length: n}`, with no
    ///   `[Symbol.iterator]`) has `undefined` elements.
    ///
    /// `Float32Array.from(it, f)` (any typed array) is typed the same way,
    /// `f` giving numbers; without `f` it has the type the library declares.
    ///
    /// `None` for any other call (or an `Array` the program binds itself).
    fn infer_array_from(
        &mut self,
        env: &TypeEnv,
        callee: &Expr,
        arguments: &[Expr],
        keywords: &[(String, Expr)],
    ) -> Option<InferResult<Type>> {
        let Expr::Member {
            object,
            property,
            span,
        } = callee
        else {
            return None;
        };
        let Expr::Ident {
            name,
            span: name_span,
        } = object.as_ref()
        else {
            return None;
        };
        let typed = crate::types::TypedArrayKind::from_name(name);
        if (name != "Array" && (typed.is_none() || arguments.len() != 2))
            || property != "from"
            || !keywords.is_empty()
            || !(1..=2).contains(&arguments.len())
            || arguments.iter().any(|a| matches!(a, Expr::Spread { .. }))
            || !self.ambient.contains(&self.key_of(*name_span, name))
        {
            return None;
        }
        let span = *span;
        Some((|| {
            let source = self.infer_expr(env, &arguments[0])?;
            let element = self.fresh_type_var();
            // An array-like object: a record with a `length`, which isn't
            // iterable, read by index (`undefined`s for `{length: n}`).
            let array_like = arguments.len() == 2
                && match crate::infer::zonk::zonk_head_cow(&mut self.var_table, &source).as_ref() {
                    Type::Row(_) => {
                        self.row_field_entry(&source, crate::types::ITER_KEY)
                            .is_none()
                            && self.row_field_entry(&source, "length").is_some()
                    }
                    _ => false,
                };
            if array_like {
                let length = self
                    .row_field_entry(&source, "length")
                    .expect("just found")
                    .ty;
                self.subsume(arguments[0].span(), &length, &Type::Number)?;
                self.unify(span, &element, &Type::Undefined)?;
            } else {
                self.require_iterable(&source, &element, arguments[0].span())?;
            }
            let Some(map_fn) = arguments.get(1) else {
                return Ok(Type::array(self.zonk_head(&element)));
            };
            let result = match typed {
                Some(_) => Type::Number,
                None => self.fresh_type_var(),
            };
            let index = self.fresh_pvar();
            let element = self.zonk_head(&element);
            let callback = self.callable_row_open_with_params(
                vec![
                    crate::types::FuncParam::required(element),
                    crate::types::FuncParam::optional(index, Type::Number),
                ],
                result.clone(),
            );
            self.check_expr(env, map_fn, &callback)?;
            Ok(match typed {
                Some(kind) => Type::TypedArray(kind),
                None => Type::array(self.zonk_head(&result)),
            })
        })())
    }

    /// Check a call's argument `arg` against its parameter `param`. An
    /// object literal fills or leaves out the expected record's optional
    /// fields for this call only, as a call does a function's optional
    /// parameters.
    pub(crate) fn check_argument(
        &mut self,
        env: &TypeEnv,
        arg: &Expr,
        param: &Type,
    ) -> InferResult<()> {
        let param = match arg {
            Expr::Object { properties, .. } => match Self::written_keys(properties) {
                Some(keys) => self.fill_optional_fields(param, &keys, arg.span()),
                None => param.clone(),
            },
            _ => param.clone(),
        };
        self.check_expr(env, arg, &param)
            .map_err(|e| self.locate_in_value(arg, e))?;
        Ok(())
    }

    /// Whether `ty` is the standard library's `BufferSource` (any typed
    /// array or an `ArrayBuffer`).
    ///
    /// Only heads are resolved: its members (`ArrayBuffer`, the typed
    /// arrays) are shallow types, and a parameter's type written out whole
    /// can be exponentially large (a record whose methods' receivers are
    /// itself): resolving each argument's whole exhausted memory.
    pub(in crate::infer) fn is_buffer_source(&mut self, ty: &Type) -> bool {
        let Some(Type::Union(want)) = self
            .stdlib_aliases
            .get("BufferSource")
            .map(|d| d.body.clone())
        else {
            return false;
        };
        let Type::Union(members) = self.zonk_head(ty) else {
            return false;
        };
        members.len() == want.len()
            && members
                .iter()
                .zip(&want)
                .all(|(m, w)| self.zonk_head(m) == *w)
    }

    /// What a generator's iterator is, `Iterator<T>` (the stdlib's), for
    /// elements `element`; without the stdlib, a record iterating them.
    pub(crate) fn iterator_type(&mut self, element: Type) -> Type {
        use crate::types::{FieldEntry, PropName, RowType, ITER_KEY};
        match self.stdlib_aliases.get("Iterator").cloned() {
            Some(def) if def.params.len() == 1 => match def.rec_id.or(def.nominal_id) {
                Some(id) => Type::Named(id, vec![element]),
                None => {
                    let subst = HashMap::from_iter([(def.params[0], element)]);
                    super::super::type_parser::substitute_alias_body(&def.body, &subst, &mut || {
                        self.fresh_pvar()
                    })
                }
            },
            _ => Type::Row(RowType::closed_entries(std::collections::BTreeMap::from([
                (PropName(ITER_KEY.to_string()), FieldEntry::pre(element)),
            ]))),
        }
    }

    /// The library's `Generator<element, returns>`: what a generator that
    /// returns a value gives. `None` without the library.
    fn generator_type(&mut self, element: Type, returns: Type) -> Option<Type> {
        let def = self.stdlib_aliases.get("Generator")?;
        match (def.nominal_id, def.params.len()) {
            (Some(id), 2) => Some(Type::Named(id, vec![element, returns])),
            _ => None,
        }
    }

    /// Whether `e` is a new generator, one no `next()` was called on: a
    /// call of a generator function by the name it is declared with (never
    /// reassigned). `Some(true)` if that function returns a value.
    fn made_by_generator(&self, e: &Expr) -> Option<bool> {
        let Expr::Call { callee, .. } = e else {
            return None;
        };
        let Expr::Ident { name, span } = callee.as_ref() else {
            return None;
        };
        let id = self.resolution.local_at(*span, name)?;
        let returns = *self.generator_functions.get(&id)?;
        self.resolution.is_stable(id).then_some(returns)
    }

    /// Record each `yield*` in `e`, an expression whose value nothing
    /// reads, whose own value isn't read either (`c && (yield* it);`).
    pub(in crate::infer) fn note_dropped_yields(&mut self, e: &Expr) {
        use crate::ast::BinOp;
        match e {
            Expr::Call { callee, span, .. } => {
                if matches!(callee.as_ref(), Expr::Ident { name, .. } if name == crate::types::YIELD_STAR)
                {
                    self.dropped_yields.insert((span.start, span.end));
                }
            }
            Expr::Binary {
                op: BinOp::And | BinOp::Or,
                right,
                ..
            }
            | Expr::NullishCoalesce { right, .. } => self.note_dropped_yields(right),
            Expr::Conditional {
                consequent,
                alternate,
                ..
            } => {
                self.note_dropped_yields(consequent);
                self.note_dropped_yields(alternate);
            }
            Expr::Sequence { expressions, .. } => {
                expressions.iter().for_each(|e| self.note_dropped_yields(e))
            }
            _ => {}
        }
    }

    /// What `yield* it` gives: what `it`, if a `Generator`, returned; else
    /// `undefined`. A `Generator` that already ended gives `undefined` too,
    /// so its `R` is all there is only where `it` is a new one (`made`, by
    /// [`Self::made_by_generator`]). Where `it`'s type isn't known yet (it
    /// may be a generator returning anything), a type nothing is known of,
    /// which no use can take for another.
    fn yield_star_value(&mut self, it: &Type, made: Option<bool>) -> Type {
        if made == Some(false) {
            return Type::Undefined;
        }
        let id = self
            .stdlib_aliases
            .get("Generator")
            .and_then(|def| def.nominal_id);
        match self.zonk_head(it) {
            Type::Named(n, args) if Some(n) == id && args.len() == 2 => {
                let returned = self.zonk_head(&args[1]);
                if made.is_some() {
                    returned
                } else {
                    Type::union(vec![returned, Type::Undefined])
                }
            }
            Type::Var(_) if id.is_some() => Type::Var(self.fresh_skolem()),
            _ => Type::Undefined,
        }
    }

    /// `STATICS({…})`, a class's static members (see
    /// [`crate::types::STATICS`]): the record they make is kept for the
    /// class whose factory this is in (`infer_function`). `None` for
    /// any other call.
    pub(in crate::infer) fn infer_statics_marker(
        &mut self,
        env: &TypeEnv,
        callee: &Expr,
        arguments: &[Expr],
    ) -> Option<InferResult<Type>> {
        match (callee, arguments) {
            (Expr::Ident { name, .. }, [members]) if name == crate::types::STATICS => {
                Some(self.infer_expr(env, members).and_then(|record| {
                    if let Some(known) = self.class_statics.last().cloned().flatten() {
                        self.unify(members.span(), &known, &record)?;
                    }
                    if let Some(class) = self.class_statics.last_mut() {
                        *class = Some(record);
                    }
                    Ok(Type::Undefined)
                }))
            }
            _ => None,
        }
    }

    /// The record of the static members `members`, of types to be
    /// inferred.
    fn unknown_statics(&mut self, members: &[PropDef]) -> Type {
        let mut entries = std::collections::BTreeMap::new();
        for member in members {
            if let PropDef::Method {
                key: PropKey::Ident(name),
                ..
            }
            | PropDef::Getter {
                key: PropKey::Ident(name),
                ..
            } = member
            {
                let ty = self.fresh_type_var();
                entries.insert(PropName(name.clone()), FieldEntry::proto(ty));
            }
        }
        Type::Row(RowType::closed_entries(entries))
    }

    /// The class's type `ty`, a constructor, with its static members'
    /// (`statics`, the record they make).
    fn with_statics(&mut self, ty: Type, statics: Option<Type>) -> Type {
        let Some(statics) = statics else {
            return ty;
        };
        let (Type::Row(mut row), Type::Row(statics)) =
            (self.zonk_head(&ty), self.zonk_head(&statics))
        else {
            return ty;
        };
        row.props.edit(|props| {
            for (name, entry) in statics.props.iter() {
                props.insert(name.clone(), entry.clone());
            }
        });
        Type::Row(row)
    }

    /// The calls a generator is lowered to (see
    /// [`crate::types::GENERATOR`]): `GENERATOR(() => body)`, an
    /// `Iterator<T>` of what `body`'s `yield`s give (`expected`, when
    /// known, says what `T` is before the body is inferred, so each
    /// `yield`'s value is checked against it); `YIELD(e)`, `e` one of the
    /// innermost generator's elements; `YIELD_STAR(it)`, each element of
    /// the iterable `it` one. A `yield` gives `undefined` (what `next()`
    /// is called with), a `yield*` what `it` returned. `None` for any other
    /// call.
    pub(in crate::infer) fn infer_generator_marker(
        &mut self,
        env: &TypeEnv,
        callee: &Expr,
        arguments: &[Expr],
        expected: Option<&Type>,
        span: Span,
    ) -> Option<InferResult<Type>> {
        let Expr::Ident { name, .. } = callee else {
            return None;
        };
        let name = name.as_str();
        if ![
            crate::types::GENERATOR,
            crate::types::YIELD,
            crate::types::YIELD_STAR,
        ]
        .contains(&name)
        {
            return None;
        }
        Some((|| {
            if name == crate::types::GENERATOR {
                let element = self.fresh_type_var();
                let returns = self.fresh_type_var();
                // An annotation that says `Generator<T, R>` says what is
                // returned too, and any other that nothing is.
                let generator = self.generator_type(element.clone(), returns.clone());
                let declared = match (expected.map(|e| self.zonk_head(e)), &generator) {
                    (Some(Type::Named(id, _)), Some(Type::Named(g, _))) => id == *g,
                    _ => false,
                };
                if let Some(expected) = expected {
                    let given = match &generator {
                        Some(g) if declared => g.clone(),
                        _ => self.iterator_type(element.clone()),
                    };
                    self.unify(span, &given, expected)?;
                }
                self.generator_elements.push((element.clone(), false));
                let body = arguments
                    .first()
                    .map(|f| self.infer_expr(env, f))
                    .transpose();
                let yielded = self.generator_elements.pop().is_some_and(|(_, y)| y);
                let body = body?;
                // One that never yields gives nothing: its elements are of
                // no type (`never`), not of any type a use picks.
                // (An annotation that says what it would yield stands.)
                let undecided = matches!(self.zonk_head(&element), Type::Var(TVarName::Flex(_)));
                if !yielded && undecided {
                    self.unify(span, &element, &Type::Union(Vec::new()))?;
                }
                let returned = arguments.first().and_then(|f| match f {
                    Expr::Function { body, .. } => crate::ast::visit::own_return_value(body),
                    _ => None,
                });
                let result = match (&body, returned) {
                    (Some(f), Some(_)) => {
                        let f = self.zonk_head_into(f.clone());
                        match extract_callable(&f) {
                            Some((_, _, ret)) => self.zonk_head(&ret),
                            None => Type::Undefined,
                        }
                    }
                    _ => Type::Undefined,
                };
                let at = returned.map_or(span, |e| e.span());
                if declared {
                    self.subsume(at, &result, &returns)?;
                    return Ok(self.zonk_head_into(generator.expect("declared as one")));
                }
                if matches!(result, Type::Undefined) {
                    let iterator = self.iterator_type(element);
                    return Ok(self.zonk_head_into(iterator));
                }
                // Checked against `Iterator<T>`, or without the library's
                // `Generator`: there is no `R` for the value.
                let returns_nothing = expected
                    .is_some_and(|e| !matches!(self.zonk_head(e), Type::Var(TVarName::Flex(_))));
                let (Some(generator), false) = (generator, returns_nothing) else {
                    self.subsume(at, &result, &Type::Undefined)?;
                    let iterator = self.iterator_type(element);
                    return Ok(self.zonk_head_into(iterator));
                };
                self.unify(at, &returns, &result)?;
                return Ok(self.zonk_head_into(generator));
            }
            let element = match self.generator_elements.last_mut() {
                Some((element, yielded)) => {
                    *yielded = true;
                    element.clone()
                }
                None => self.fresh_type_var(),
            };
            let element = self.zonk_head(&element);
            match (name, arguments) {
                (_, []) => self.subsume(span, &Type::Undefined, &element)?,
                (n, [value]) if n == crate::types::YIELD => {
                    self.check_expr(env, value, &element)
                        .map_err(|e| self.locate_in_value(value, e))?;
                }
                (_, [iterable]) => {
                    let it = self.infer_expr(env, iterable)?;
                    let made = self.made_by_generator(iterable);
                    // A call of a generator that returns a value gives a
                    // `Generator`, also in its own body, where its type
                    // isn't known yet.
                    if made == Some(true)
                        && matches!(self.zonk_head(&it), Type::Var(TVarName::Flex(_)))
                    {
                        let (element, returns) = (self.fresh_type_var(), self.fresh_type_var());
                        if let Some(generator) = self.generator_type(element, returns) {
                            self.unify(iterable.span(), &it, &generator)?;
                        }
                    }
                    let each = self.fresh_type_var();
                    self.require_iterable(&it, &each, iterable.span())?;
                    let each = self.zonk_head(&each);
                    self.subsume(iterable.span(), &each, &element)?;
                    if self.dropped_yields.contains(&(span.start, span.end)) {
                        return Ok(Type::Undefined);
                    }
                    return Ok(self.yield_star_value(&it, made));
                }
                _ => {
                    for a in arguments {
                        self.infer_expr(env, a)?;
                    }
                }
            }
            Ok(Type::Undefined)
        })())
    }

    /// A call of `callee`, a function type chosen by the type of the
    /// call's first argument (`first`, already synthesised as
    /// `first_ty`): the first argument is subsumed to its parameter, the
    /// others (`rest`) checked against theirs, as an ordinary call's are.
    /// The rules that pick a signature by an argument's type (a typed
    /// array's constructor, `WebAssembly.instantiate`) synthesise it
    /// once, here, rather than again in the ordinary call.
    fn apply_with_first_typed(
        &mut self,
        env: &TypeEnv,
        callee: &Type,
        first: &Expr,
        first_ty: &Type,
        rest: &[Expr],
        span: Span,
    ) -> InferResult<Type> {
        let params: Vec<Type> = (0..=rest.len()).map(|_| self.fresh_type_var()).collect();
        let ret = self.fresh_type_var();
        let this = self.fresh_type_var();
        let expected = self.callable_row_open(Some(this), params.clone(), ret.clone());
        let callee = self.fill_optional_params(callee, params.len(), span);
        self.unify(span, &callee, &expected)?;
        let want = self.zonk_head(&params[0]);
        self.subsume(first.span(), first_ty, &want)
            .map_err(|e| self.locate_in_value(first, e))?;
        for (arg, param) in rest.iter().zip(&params[1..]) {
            self.check_expr(env, arg, param)
                .map_err(|e| self.locate_in_value(arg, e))?;
        }
        self.simplify_has_props()?;
        Ok(self.zonk_head_into(ret))
    }

    /// A call of the standard library's `WebAssembly.instantiate`, whose
    /// result depends on what it is given, which no one function type
    /// says:
    ///
    /// - `instantiate(bytes, imports?)` compiles `bytes` (its declared
    ///   type) and resolves to `{instance, module}`;
    /// - `instantiate(module, imports?)`, a compiled
    ///   `WebAssemblyModule`, resolves to the instance alone: what
    ///   `new WebAssembly.Instance(module, imports)` makes.
    ///
    /// `None` for any other call (or a `WebAssembly` the program binds
    /// itself).
    fn infer_wasm_instantiate(
        &mut self,
        env: &TypeEnv,
        callee: &Expr,
        arguments: &[Expr],
        keywords: &[(String, Expr)],
        span: Span,
    ) -> Option<InferResult<Type>> {
        let Expr::Member {
            object,
            property,
            span: member_span,
        } = callee
        else {
            return None;
        };
        let Expr::Ident {
            name,
            span: name_span,
        } = object.as_ref()
        else {
            return None;
        };
        if name != "WebAssembly"
            || property != "instantiate"
            || !keywords.is_empty()
            || !(1..=2).contains(&arguments.len())
            || arguments.iter().any(|a| matches!(a, Expr::Spread { .. }))
            || !self.ambient.contains(&self.key_of(*name_span, name))
        {
            return None;
        }
        let module = self.stdlib_aliases.get("WebAssemblyModule")?.nominal_id?;
        let member_span = *member_span;
        Some((|| {
            let wasm = self.infer_expr(env, object)?;
            let wasm = self.zonk_head(&wasm);
            let source = self.infer_expr(env, &arguments[0])?;
            let by_module = matches!(self.zonk_head(&source), Type::Named(id, _) if id == module);
            let member = if by_module { "Instance" } else { "instantiate" };
            let f = self.infer_member_on_type(&wasm, member, member_span)?;
            let made = self.apply_with_first_typed(
                env,
                &f,
                &arguments[0],
                &source,
                &arguments[1..],
                span,
            )?;
            Ok(if by_module { Type::promise(made) } else { made })
        })())
    }

    /// `new T(…)` of a standard-library typed array (`Uint8Array`, …),
    /// whose parameters depend on what its first argument is, which no
    /// one function type says:
    ///
    /// - `new T()` / `new T(length)`: a zeroed array (an argument of a
    ///   type not known yet is taken to be the length);
    /// - `new T(buffer, byteOffset?, length?)`: a view of an
    ///   `ArrayBuffer` (any call with more than one argument is one);
    /// - `new T(array)` / `new T(typedArray)`: a copy of a `Number[]` or
    ///   of another typed array (of any kind).
    ///
    /// `None` for any other `new` (or a typed array the program binds
    /// itself, or a call with a spread or more than three arguments,
    /// which the declared constructor rejects).
    fn infer_typed_array_new(
        &mut self,
        env: &TypeEnv,
        callee: &Expr,
        arguments: &[Expr],
        span: Span,
    ) -> Option<InferResult<Type>> {
        use crate::types::FuncParam;
        let Expr::Ident {
            name,
            span: name_span,
        } = callee
        else {
            return None;
        };
        let kind = crate::types::TypedArrayKind::from_name(name)?;
        if arguments.len() > 3
            || arguments.iter().any(|a| matches!(a, Expr::Spread { .. }))
            || !self.ambient.contains(&self.key_of(*name_span, name))
        {
            return None;
        }
        let buffer = crate::builtins::array_buffer_type(self)?;
        Some((|| {
            // The constructor, recorded as the ordinary `new` would.
            self.infer_expr(env, callee)?;
            let made = Type::TypedArray(kind);
            let Some((first, rest)) = arguments.split_first() else {
                return Ok(made);
            };
            let source = self.infer_expr(env, first)?;
            let head = self.zonk_head(&source);
            let is_buffer = !rest.is_empty()
                || match (&head, &buffer) {
                    (Type::Named(id, _), Type::Named(b, _)) => id == b,
                    // A record of an `ArrayBuffer`'s shape (not an
                    // array-like one).
                    (Type::Row(_), _) => {
                        self.row_field_entry(&head, "byteLength").is_some()
                            && self.row_field_entry(&head, "length").is_none()
                    }
                    _ => false,
                };
            // A value of several buffer kinds (`ArrayBuffer | Uint8Array`,
            // a typed array or a `Number[]` each): a copy or a view of
            // each, so any of them.
            if let Type::Union(members) = &head {
                if self.all_typed_array_sources(span, members, &buffer)? {
                    let ctor = Type::simple_func(vec![head.clone()], made);
                    return self.apply_with_first_typed(env, &ctor, first, &source, rest, span);
                }
            }
            // A value of a type not known yet whose `byteLength` is read
            // is a buffer or a typed array, not a length: its own reads
            // say what it must have, and it is taken as it is.
            if let Type::Var(var @ TVarName::Flex(_)) = &head {
                if rest.is_empty() && self.reads_field_of(var, "byteLength") {
                    let ctor = Type::simple_func(vec![head.clone()], made);
                    return self.apply_with_first_typed(env, &ctor, first, &source, rest, span);
                }
            }
            let ctor = if is_buffer {
                let (p1, p2) = (self.fresh_pvar(), self.fresh_pvar());
                Type::simple_func_with_params(
                    vec![
                        FuncParam::required(buffer.clone()),
                        FuncParam::optional(p1, Type::Number),
                        FuncParam::optional(p2, Type::Number),
                    ],
                    made,
                )
            } else {
                let from = match head {
                    Type::TypedArray(k) => Type::TypedArray(k),
                    Type::Array(_) | Type::Tuple(_) => Type::array(Type::Number),
                    _ => Type::Number,
                };
                Type::simple_func(vec![from], made)
            };
            self.apply_with_first_typed(env, &ctor, first, &source, rest, span)
        })())
    }

    /// Whether each of `members` (a union's) is what `new T(x)` takes as
    /// one argument besides a length: an `ArrayBuffer` (`buffer`), a typed
    /// array, or an array of numbers (whose elements are made `Number`).
    fn all_typed_array_sources(
        &mut self,
        span: Span,
        members: &[Type],
        buffer: &Type,
    ) -> InferResult<bool> {
        for m in members {
            match (self.zonk_head(m), buffer) {
                (Type::TypedArray(_), _) => {}
                (Type::Named(id, _), Type::Named(b, _)) if id == *b => {}
                (Type::Array(elem), _) => self.unify(span, &elem, &Type::Number)?,
                _ => return Ok(false),
            }
        }
        Ok(!members.is_empty())
    }

    /// Whether a pending constraint reads the field `name` of `var`
    /// (`HasProp var name _`).
    fn reads_field_of(&mut self, var: &TVarName, name: &str) -> bool {
        let reads: Vec<Type> = self
            .pending_constraints
            .iter()
            .filter_map(|c| match c.pred.as_has_prop() {
                Some((recv, field, _)) if field == name => Some(recv.clone()),
                _ => None,
            })
            .collect();
        reads
            .iter()
            .any(|recv| matches!(self.zonk_head(recv), Type::Var(v) if &v == var))
    }

    /// Whether a call left the `this` variable `var` waiting for its
    /// callee to be known (`pending_receivers`).
    fn receiver_pending(&mut self, var: &TVarName) -> bool {
        let pending: Vec<Type> = self
            .pending_receivers
            .iter()
            .map(|p| p.this.clone())
            .chain(self.calls_waiting_this.iter().cloned())
            .collect();
        pending
            .iter()
            .any(|t| matches!(self.zonk_head(t), Type::Var(w) if &w == var))
    }

    /// What a method called on `receiver` sees as `this`. A nominal brand
    /// is transparent for method-receiver binding, just as it is for
    /// field access: it unrolls to its representation row so the method
    /// body's `this`-row unifies against the instance shape. The
    /// receiver's own type stays nominal everywhere else.
    pub(crate) fn method_receiver<'a>(
        &mut self,
        receiver: &'a Type,
    ) -> crate::infer::zonk::Head<'a> {
        use crate::infer::zonk::Head;
        // Only the head decides; what is below it is resolved by the
        // unification the receiver goes to.
        let receiver = crate::infer::zonk::zonk_head_cow(&mut self.var_table, receiver);
        match &*receiver {
            // `"abc".trim()`: a literal's methods are its base type's.
            Type::Literal(lit) => Head::Owned(lit.base_type()),
            Type::Named(id, args) if self.is_nominal_type(*id) => {
                match self.unroll_named(*id, args) {
                    Some(unrolled) => Head::Owned(unrolled),
                    None => receiver,
                }
            }
            _ => receiver,
        }
    }

    /// Infer a call that has keyword arguments. Resolves each keyword to a
    /// parameter slot *by name* against the callee's named parameters,
    /// then checks every filled slot and ensures no required parameter is
    /// left unfilled. An opaque/non-function callee (a bare variable) has
    /// no names to resolve against, so its arguments are merely
    /// type-checked and the call is accepted.
    fn infer_keyword_call(
        &mut self,
        env: &TypeEnv,
        callee_type: &Type,
        obj_for_this: Option<Type>,
        arguments: &[Expr],
        keywords: &[(String, Expr)],
        span: Span,
    ) -> InferResult<Type> {
        let callee_z = self.zonk(callee_type);
        let Some((this_opt, params, ret)) = extract_callable(&callee_z) else {
            // No resolvable signature (opaque/variadic callee): check the
            // argument and keyword-value expressions so errors inside them
            // surface, and accept — impose no constraint.
            for a in arguments {
                self.infer_expr(env, a)?;
            }
            for (_, v) in keywords {
                self.infer_expr(env, v)?;
            }
            return Ok(self.fresh_type_var());
        };

        let n = params.len();
        if arguments.len() > n {
            return Err(crate::error::TypeError::ArityMismatch {
                expected: n,
                found: arguments.len() + keywords.len(),
                rest: None,
                span,
            }
            .into());
        }

        // Fill slots: positionals first, then keywords by name.
        let mut slots: Vec<Option<&Expr>> = vec![None; n];
        for (i, a) in arguments.iter().enumerate() {
            slots[i] = Some(a);
        }
        for (name, value) in keywords {
            let idx = params
                .iter()
                .position(|p| p.name.as_deref() == Some(name.as_str()));
            let Some(idx) = idx else {
                return Err(crate::error::TypeError::InvalidSyntax {
                    message: format!("unexpected keyword argument '{}'", name),
                    span,
                }
                .into());
            };
            if slots[idx].is_some() {
                return Err(crate::error::TypeError::InvalidSyntax {
                    message: format!("got multiple values for argument '{}'", name),
                    span,
                }
                .into());
            }
            slots[idx] = Some(value);
        }

        // Check each slot; an unfilled *required* parameter is an error.
        for (i, slot) in slots.iter().enumerate() {
            match slot {
                Some(e) => {
                    let expected = self.zonk(&params[i].ty);
                    self.check_expr(env, e, &expected)?;
                }
                None => {
                    if params[i].presence.is_pre() {
                        let missing = params[i].name.clone().unwrap_or_else(|| i.to_string());
                        return Err(crate::error::TypeError::InvalidSyntax {
                            message: format!("missing required argument '{}'", missing),
                            span,
                        }
                        .into());
                    }
                }
            }
        }

        // Bind `this` as the positional path does: the receiver for a
        // method call (nominal brands are transparent here), else
        // `Undefined` for a free call.
        if let Some(t) = this_opt {
            let t = self.zonk(&t);
            let obj = match obj_for_this {
                Some(o) => {
                    let o = self.zonk(&o);
                    match &o {
                        Type::Named(id, args) if self.is_nominal_type(*id) => {
                            self.unroll_named(*id, args).unwrap_or(o)
                        }
                        _ => o,
                    }
                }
                None => return self.detached_this(span, &t, None).map(|()| self.zonk(&ret)),
            };
            self.unify_this(span, &t, &obj)?;
        }

        Ok(self.zonk_head_into(ret))
    }

    /// The callee's parameters, by position: for each declared optional
    /// (`b?: T`, a presence not decided), how an error names it: `b`
    /// where the annotation names it, else `#2` (its position).
    fn optional_params(&mut self, callee: &Type) -> Vec<Option<String>> {
        use crate::types::{Presence, PropName, CALLABLE_KEY};
        let mut head = self.zonk_head(callee);
        if let Type::Row(row) = &head {
            let Some(entry) = row.props.get(&PropName(CALLABLE_KEY.to_string())) else {
                return Vec::new();
            };
            head = self.zonk_head(&entry.ty);
        }
        let Type::Func { params, .. } = &head else {
            return Vec::new();
        };
        params
            .iter()
            .enumerate()
            .map(|(i, p)| {
                let optional = matches!(
                    self.main_subst.resolve_presence(&p.presence),
                    Presence::Var(_)
                );
                optional.then(|| p.name.clone().unwrap_or_else(|| format!("#{}", i + 1)))
            })
            .collect()
    }

    /// `err` is an argument that doesn't fit the optional parameter
    /// `name` (`b?: T`): when its type would fit `T | Undefined`, the
    /// `Undefined` is why, and the note says what `?` means, as a field's
    /// does (`note_undefined_in_optional_field`). The argument's type is
    /// already inferred: only it is checked again, against the wider
    /// type, and undone, so nothing is inferred twice.
    fn note_undefined_in_optional_param(
        &mut self,
        arg: &Expr,
        name: &str,
        param: &Type,
        err: &mut crate::error::IntyError,
    ) {
        use crate::error::{ShownType, TypeError};
        if self.quiet > 0 {
            return;
        }
        let Some(TypeError::UnificationError {
            found: ShownType::Type(found),
            member: None,
            whole: None,
            span,
            ..
        }) = err.as_type_mut()
        else {
            return;
        };
        if *span != arg.span() {
            return;
        }
        let found = (**found).clone();
        // Its head: subsuming resolves the rest (written out whole, a large
        // recursive type is exponentially larger).
        let expected = self.zonk_head(param);
        let snap = self.snapshot_inference();
        let (errors, warnings) = (self.errors.len(), self.warnings.len());
        let with_undefined = Type::maybe(crate::types::Nothing::Undefined, expected.clone());
        let fits = self
            .quietly(|s| s.subsume(arg.span(), &found, &with_undefined))
            .is_ok()
            && self.errors.len() == errors;
        self.restore_snapshot(snap);
        self.errors.truncate(errors);
        self.warnings.truncate(warnings);
        if !fits {
            return;
        }
        let ty = self.display_type(&expected);
        // (Right whether or not it has a default: leaving the argument
        // out is always taken; a `| Undefined` in the declared type is
        // the type a default is checked against, so it is offered only
        // for a parameter without one.)
        let (which, declared) = if name.starts_with('#') {
            (
                format!("parameter {name}"),
                format!("`?: {ty} | Undefined`"),
            )
        } else {
            (format!("`{name}`"), format!("`{name}?: {ty} | Undefined`"))
        };
        let note = format!(
            "{which} is an optional parameter of type `{ty}`: it may be left out, but it may \
             not be passed `undefined`. Leave the argument out; or, for a parameter without a \
             default, declare it {declared} to take `undefined`"
        );
        if let Some(TypeError::UnificationError { context, .. }) = err.as_type_mut() {
            *context = Some(match context.take() {
                Some(c) => format!("{c}; {note}"),
                None => note,
            });
        }
    }

    /// Hold `literal`, passed for the parameter `slot` (not known yet),
    /// until that is known (see [`crate::types::ClassName::Literal`]).
    fn hold_literal(&mut self, env: &TypeEnv, literal: &Expr, slot: &Type) -> InferResult<()> {
        let mut parts = Vec::new();
        let expr = self.hold_parts(env, literal, &mut parts)?;
        let (kinds, types): (Vec<_>, Vec<_>) = parts.into_iter().unzip();
        // The parts flow into the slot: they are generalised with it, or
        // not at all, as they would be were it known.
        if let Type::Var(v) = self.zonk_head(slot) {
            if let Some(level) = self.var_table.level_of(v.id()) {
                for t in &types {
                    self.lower_levels(t, level);
                }
            }
        }
        let held = crate::types::HeldLiteral { expr, parts: kinds };
        self.add_constraint(TypePred::literal(slot.clone(), held, types), literal.span());
        Ok(())
    }

    /// `expr`, a value in a literal being held, with each value in it that
    /// isn't a literal typed here, and named (`HeldLiteral::part_name`).
    fn hold_parts(
        &mut self,
        env: &TypeEnv,
        expr: &Expr,
        parts: &mut Vec<(Option<LiteralFn>, Type)>,
    ) -> InferResult<Expr> {
        use crate::ast::PropDef;
        match expr {
            _ if literal_of_literals(expr) => Ok(expr.clone()),
            Expr::Object { properties, span } if holds(expr) => {
                let mut held = properties.clone();
                for p in &mut held {
                    if let PropDef::Property { value, .. } = p {
                        *value = self.hold_parts(env, value, parts)?;
                    }
                }
                Ok(Expr::Object {
                    properties: held,
                    span: *span,
                })
            }
            Expr::Array { elements, span } if holds(expr) => {
                let mut held = elements.clone();
                for e in held.iter_mut().flatten() {
                    *e = self.hold_parts(env, e, parts)?;
                }
                Ok(Expr::Array {
                    elements: held,
                    span: *span,
                })
            }
            _ => {
                let ty = self.infer_expr(env, expr)?;
                let name = crate::types::HeldLiteral::part_name(parts.len());
                parts.push((literal_fn(expr), ty));
                Ok(Expr::Ident {
                    name,
                    span: expr.span(),
                })
            }
        }
    }

    /// The pending method calls (of receivers not known yet) that pass
    /// `param`, a parameter not known yet either, as an argument: each as
    /// its place in `pending_constraints`, and the argument's position.
    pub(in crate::infer) fn passed_on(&mut self, param: &Type) -> Vec<(usize, usize)> {
        let param = self.zonk_head(param);
        if !matches!(param, Type::Var(TVarName::Flex(_))) {
            return Vec::new();
        }
        let mut found = Vec::new();
        for i in 0..self.pending_constraints.len() {
            let pred = &self.pending_constraints[i].pred;
            if pred.method_this().is_none() {
                continue;
            }
            let Some((_, _, method)) = pred.as_has_prop() else {
                continue;
            };
            let method = method.clone();
            let Some((_, args, _)) = extract_callable(&self.zonk_head(&method)) else {
                continue;
            };
            for (at, arg) in args.iter().enumerate() {
                if self.zonk_head(&arg.ty) == param {
                    found.push((i, at));
                }
            }
        }
        found
    }

    /// The variables pending method calls (of receivers not known yet)
    /// pass as arguments: those of which [`Self::passed_on`] isn't empty.
    pub(in crate::infer) fn all_passed_on(&mut self) -> crate::fxhash::HashSet<TVarName> {
        let mut found = crate::fxhash::HashSet::default();
        if !(self.pending_constraints.iter()).any(|c| c.pred.class == ClassName::Literal) {
            return found;
        }
        for i in 0..self.pending_constraints.len() {
            let pred = &self.pending_constraints[i].pred;
            let method = match (pred.method_this(), pred.as_has_prop()) {
                (Some(_), Some((_, _, method))) => method.clone(),
                _ => continue,
            };
            let method = self.zonk_head(&method);
            for arg in extract_callable(&method)
                .into_iter()
                .flat_map(|(_, args, _)| args)
            {
                if let Type::Var(v @ TVarName::Flex(_)) = self.zonk_head(&arg.ty) {
                    found.insert(v);
                }
            }
        }
        found
    }

    /// The callee of a call passing `given` arguments, as the call sees
    /// it: a parameter whose presence isn't decided (one declared
    /// optional, `b?: T`) is filled (when an argument is passed) or
    /// skipped, for this call only, rather than decided by it. The call
    /// leaves the callee's type as it was (as Garrigue's optional
    /// arguments), so one element's `addEventListener` can be called
    /// with and without its options. Each such parameter is recorded
    /// (`pending_optional_params`): if it is decided later, it must
    /// agree; if it is still undecided where it would be generalised,
    /// the call decides it as it did before.
    pub(crate) fn fill_optional_params(&mut self, callee: &Type, given: usize, span: Span) -> Type {
        use crate::types::{Presence, PropName, CALLABLE_KEY};
        let head = self.zonk_head(callee);
        let fill = |state: &mut Self, f: &Type| -> Option<Type> {
            let Type::Func {
                this_type,
                params,
                ret,
            } = f
            else {
                return None;
            };
            let mut changed = false;
            let params = params
                .iter()
                .enumerate()
                .map(|(i, p)| {
                    let presence = state.main_subst.resolve_presence(&p.presence);
                    let Presence::Var(v) = presence else {
                        return p.clone();
                    };
                    changed = true;
                    let passed = i < given;
                    state.pending_optional_params.push((
                        v,
                        passed,
                        span,
                        crate::infer::OptionalSlot::Param(i),
                    ));
                    let mut p = p.clone();
                    p.presence = if passed { Presence::Pre } else { Presence::Abs };
                    p
                })
                .collect();
            changed.then(|| Type::Func {
                this_type: this_type.clone(),
                params,
                ret: ret.clone(),
            })
        };
        match &head {
            Type::Func { .. } => fill(self, &head).unwrap_or(head),
            Type::Row(row) => {
                let key = PropName(CALLABLE_KEY.to_string());
                let Some(entry) = row.props.get(&key) else {
                    return head;
                };
                let call = self.zonk_head(&entry.ty);
                let Some(filled) = fill(self, &call) else {
                    return head;
                };
                let mut row = row.clone();
                let entry = row.props[&key].with_ty(filled);
                row.props.edit(|props| props.insert(key, entry));
                Type::Row(row)
            }
            _ => head,
        }
    }

    /// A call expected to give an array, `E[]` (`return xs.map(…)` in a
    /// function annotated `=> E[]`), whose result is an array, `U[]`:
    /// arrays are invariant, so the call checks only if `U` is `E`, and
    /// that is decided before its arguments are checked. A callback's
    /// result is then checked against `E`, as a value flowing into the
    /// new array: `xs.map((n) => ({b: n === "" ? undefined : n}))` makes
    /// a `{b: String | Null | Undefined}[]`, where synthesising the
    /// callback first made `U` the narrower `{b: String | Undefined}`,
    /// which the array then didn't fit. When `U` can't be `E`, nothing is
    /// decided, and the call is synthesised and its result compared as
    /// before (the error is the same).
    pub(in crate::infer) fn expect_array_result(
        &mut self,
        span: Span,
        ret: &Type,
        expected: &Type,
    ) {
        let (Type::Array(u), Type::Array(e)) = (self.zonk_head(ret), self.zonk_head(expected))
        else {
            return;
        };
        let snap = self.snapshot_inference();
        let (errors, warnings) = (self.errors.len(), self.warnings.len());
        if self.quietly(|s| s.unify(span, &u, &e)).is_err() || self.errors.len() != errors {
            self.restore_snapshot(snap);
            self.errors.truncate(errors);
            self.warnings.truncate(warnings);
        }
    }

    /// A call passing more arguments than `callee` takes, when its last
    /// parameter is a rest parameter's (`...parts`, lowered to
    /// [`crate::types::REST_PARAMS`] optional ones): the error names it,
    /// and says why there is a limit.
    fn rest_arity(
        &mut self,
        mut e: crate::error::IntyError,
        callee: &Type,
    ) -> crate::error::IntyError {
        let callee = self.zonk_head(callee);
        let name = extract_callable(&callee).and_then(|(_, params, _)| {
            let last = params.last()?.name.as_deref()?;
            crate::types::rest_param_of(last).map(|(_, name)| name.to_string())
        });
        // (Only too many: a call passing too few is told the fixed ones.)
        if let Some(crate::error::TypeError::ArityMismatch {
            rest,
            expected,
            found,
            ..
        }) = e.as_type_mut()
        {
            if rest.is_none() && *found > *expected {
                *rest = name;
            }
        }
        e
    }

    /// `expected` (a record, or a union with records among its arms) as
    /// an object writing the fields `written` sees it: a field of undecided
    /// presence (declared optional, `x?: T`) is present when the literal
    /// writes it and absent when it doesn't, for this literal only,
    /// recorded as [`Self::fill_optional_params`] records a parameter.
    /// The fields an object literal writes, when it writes only named
    /// ones (a spread or a computed key may write any).
    pub(in crate::infer) fn written_keys(
        properties: &[crate::ast::PropDef],
    ) -> Option<std::collections::BTreeSet<String>> {
        let written: std::collections::BTreeSet<String> = properties
            .iter()
            .filter_map(|p| match p {
                crate::ast::PropDef::Property {
                    key: crate::ast::PropKey::Ident(k) | crate::ast::PropKey::String(k),
                    ..
                } => Some(k.clone()),
                _ => None,
            })
            .collect();
        (written.len() == properties.len()).then_some(written)
    }

    /// The fields of `arg`'s type when it is a variable of a known,
    /// closed record type with every field present.
    fn closed_row_keys(
        &mut self,
        env: &TypeEnv,
        arg: &Expr,
    ) -> Option<std::collections::BTreeSet<String>> {
        let Expr::Ident { name, span } = arg else {
            return None;
        };
        let scheme = env.lookup_key(&self.key_of(*span, name))?.scheme.clone();
        if !scheme.is_mono() {
            return None;
        }
        let Type::Row(row) = self.zonk_head(scheme.ty()) else {
            return None;
        };
        let all_present = row.props.values().all(|e| {
            matches!(
                self.main_subst.resolve_presence(&e.presence),
                crate::types::Presence::Pre
            )
        });
        (row.is_closed() && all_present).then(|| row.props.keys().map(|k| k.0.clone()).collect())
    }

    pub(in crate::infer) fn fill_optional_fields(
        &mut self,
        expected: &Type,
        written: &std::collections::BTreeSet<String>,
        span: Span,
    ) -> Type {
        use crate::types::Presence;
        let fill_row = |state: &mut Self, t: &Type| -> Option<Type> {
            let t = match state.zonk_head(t) {
                Type::Named(id, args) if !state.is_nominal_type(id) => {
                    state.unroll_named(id, &args)?
                }
                t => t,
            };
            let Type::Row(mut row) = t else {
                return None;
            };
            let mut changed = false;
            let mut props = row.props.take_map();
            for (k, entry) in props.iter_mut() {
                let Presence::Var(v) = state.main_subst.resolve_presence(&entry.presence) else {
                    continue;
                };
                let present = written.contains(&k.0);
                state.pending_optional_params.push((
                    v,
                    present,
                    span,
                    crate::infer::OptionalSlot::Field(k.0.clone()),
                ));
                entry.presence = if present {
                    Presence::Pre
                } else {
                    Presence::Abs
                };
                changed = true;
            }
            row.props = props.into();
            changed.then_some(Type::Row(row))
        };
        match self.zonk_head(expected) {
            Type::Union(arms) => {
                let mut changed = false;
                let arms: Vec<Type> = arms
                    .iter()
                    .map(|a| match fill_row(self, a) {
                        Some(filled) => {
                            changed = true;
                            filled
                        }
                        None => a.clone(),
                    })
                    .collect();
                if changed {
                    Type::Union(arms)
                } else {
                    expected.clone()
                }
            }
            _ => fill_row(self, expected).unwrap_or_else(|| expected.clone()),
        }
    }

    /// What an `async` body's `return e` gives its promise, for `e` of
    /// type `ty` (see [`crate::types::ASYNC_RETURN`]): what awaiting `e`
    /// gives (`Await`), as for `then`'s callback.
    fn async_return(&mut self, ty: Type, span: Span) -> InferResult<Type> {
        let value = self.fresh_type_var();
        self.resolve_await(&ty, &value, span)?;
        Ok(self.zonk_head_into(value))
    }

    /// A call without a receiver (`f()`, not `o.f()`): the callee gets
    /// `this` = `undefined` (JavaScript's strict mode), so it must use no
    /// `this` (`ArrowThis`) or read it as `Undefined`; a method, which
    /// reads it as its object, can't be called so. One still to be known
    /// waits (`settle_detached`).
    pub(in crate::infer) fn detached_this(
        &mut self,
        span: Span,
        this: &Type,
        callee: Option<&Expr>,
    ) -> InferResult<()> {
        let callee = match callee {
            Some(Expr::Ident { name, .. }) => format!("`{name}`"),
            _ => "this function".to_string(),
        };
        match self.zonk_head(this) {
            Type::ArrowThis | Type::Undefined | Type::Error | Type::NewTarget => Ok(()),
            // Not known yet: it may turn out to use none, or to be one
            // that reads `this` as `undefined`, but not a method.
            v @ Type::Var(_) => {
                self.pending_detached.push((v, span, callee));
                Ok(())
            }
            _ => Err(crate::error::TypeError::DetachedThis { callee, span }.into()),
        }
    }

    /// An error checking the value `arg` (an argument) against what it is
    /// expected to be, at a member of the two (`member`): where the member
    /// is written, when `arg` is an object literal or a `const` bound to
    /// one, is where the value's side of the mismatch comes from.
    pub(in crate::infer) fn locate_in_value(
        &self,
        arg: &Expr,
        mut err: crate::error::IntyError,
    ) -> crate::error::IntyError {
        // Only an error at `arg` itself: one raised inside it (a call in
        // a field's value) is about another value, and says so already.
        if let Some(e) = err.as_type_mut() {
            if e.span() == arg.span() {
                self.locate_member_in_value(arg, e);
            }
        }
        err
    }

    fn locate_member_in_value(&self, arg: &Expr, err: &mut crate::error::TypeError) {
        use crate::error::{TypeError, TypeOrigin};
        let field = |path: &str| {
            self.literal_field(arg, path).map(|f| {
                let origin = TypeOrigin::Field {
                    name: f.path.clone(),
                    span: f.span,
                };
                (origin, f.reads_this)
            })
        };
        match err {
            // Subsumption's (`whole`): the value's side is `found`.
            TypeError::UnificationError {
                member: Some(m),
                whole: Some(_),
                found_origin,
                ..
            } => {
                if let Some((origin, _)) = field(m) {
                    *found_origin = Some(origin);
                }
            }
            TypeError::ThisMismatch {
                member: Some(m),
                without_origins,
                with_origins,
                ..
            } => {
                let side = match field(m) {
                    Some((origin, Some(false))) => Some((origin, without_origins)),
                    Some((origin, Some(true))) => Some((origin, with_origins)),
                    _ => None,
                };
                if let Some((origin, origins)) = side {
                    origins.push(origin);
                    crate::infer::state::tidy_origins(origins);
                }
            }
            TypeError::RequiredBy { inner, .. } => self.locate_member_in_value(arg, inner),
            _ => {}
        }
    }

    /// Infer the type of a new expression.
    pub(in crate::infer) fn infer_new(
        &mut self,
        env: &TypeEnv,
        callee: &Expr,
        arguments: &[Expr],
        span: Span,
    ) -> InferResult<Type> {
        self.infer_new_expecting(env, callee, arguments, None, span)
    }

    /// `new F(…)` where a `Promise<T>` may be expected (`return new
    /// Promise(…)` in a function declared to return one): a constructor
    /// of promises gives a `Promise<T>`, so its executor's `resolve` takes
    /// a `T`, and `resolve(1); resolve(null)` fit `Promise<Number | Null>`
    /// rather than the first deciding it.
    pub(in crate::infer) fn infer_new_expecting(
        &mut self,
        env: &TypeEnv,
        callee: &Expr,
        arguments: &[Expr],
        expected: Option<&Type>,
        span: Span,
    ) -> InferResult<Type> {
        if let Some(result) = self.infer_typed_array_new(env, callee, arguments, span) {
            return result;
        }
        let callee_type = self.infer_expr(env, callee)?;

        // `new F(…)` calls `F` with a fresh object as `this` and gives
        // back what the call returns if that is an object, else the fresh
        // object. inty types the result as what the call returns, so a
        // constructor returning a primitive is rejected below. `this` is
        // `NewTarget`, which nothing else gives a function: a function
        // that writes or reads `this` (a JavaScript constructor function)
        // isn't accepted here, and a class's factory, whose `this` is
        // `NewTarget`, can't be called without `new`.
        let result_type = self.fresh_type_var();
        let this_type = Type::NewTarget;

        // Expected constructor shape — an *open* callable row so the
        // constructor value can carry additional static fields beyond
        // the call signature (matches the unified callable-row design).
        // Its parameters are learnt from the callee first; each argument
        // is then checked against its parameter, exactly as for a call
        // (`new Array(3)` and `Array(3)` agree).
        let params: Vec<Type> = arguments.iter().map(|_| self.fresh_type_var()).collect();
        let expected_func =
            self.callable_row_open(Some(this_type), params.clone(), result_type.clone());
        self.unify(span, &callee_type, &expected_func)?;
        if let Some(expected) = expected {
            if let (Type::Promise(made), Type::Promise(wanted)) =
                (self.zonk_head(&result_type), self.zonk_head(expected))
            {
                self.unify(span, &made, &wanted)?;
                // The executor's `resolve` takes what awaits to the `T`
                // (`Await R T`); checked against a known `T`, it takes the
                // `T` itself (`Await T T`, a promise's value being no
                // promise), so that each call is checked against it rather
                // than the first deciding `R`.
                if !matches!(self.zonk_head(&wanted), Type::Var(_)) {
                    if let Some(resolved) = params.first().and_then(|executor| {
                        let executor = self.zonk_head(executor);
                        let (_, ps, _) = extract_callable(&executor)?;
                        let resolve = self.zonk_head(&ps.first()?.ty);
                        let (_, ps, _) = extract_callable(&resolve)?;
                        Some(ps.first()?.ty.clone())
                    }) {
                        if matches!(self.zonk_head(&resolved), Type::Var(TVarName::Flex(_))) {
                            self.unify(span, &resolved, &wanted)?;
                        }
                    }
                }
            }
        }

        // `...expr` (Expr::Spread) in argument position unwraps the inner
        // array to its element type and is treated as a single argument —
        // inty has no variadic call shape, so a spread can't expand into N
        // arguments. Callers that rely on variadic semantics will see an
        // arity error here; callers that want a single-arg function fed
        // from an array's element will type-check correctly.
        for (arg, param) in arguments.iter().zip(&params) {
            match arg {
                Expr::Spread {
                    argument,
                    span: spread_span,
                } => {
                    let inner = self.infer_expr(env, argument)?;
                    self.unify(*spread_span, &inner, &Type::Array(Box::new(param.clone())))?;
                }
                _ => {
                    self.check_expr(env, arg, param)
                        .map_err(|e| self.locate_in_value(arg, e))?;
                }
            }
        }

        self.require_constructed_object(&result_type, span)?;
        Ok(self.zonk_head_into(result_type))
    }

    /// What `new` gives back must be what the constructor returned, so
    /// that must be an object: a primitive result is replaced by the
    /// fresh `this` at run time. A result not known yet is constrained
    /// to an object type.
    fn require_constructed_object(&mut self, result: &Type, span: Span) -> InferResult<()> {
        let not_an_object = |shown: String| -> crate::error::IntyError {
            crate::error::TypeError::TypeMismatch {
                expected: "a constructor returning an object (`new` gives back the object \
                           it made in place of a primitive result)"
                    .to_string(),
                found: format!("a function returning `{}`", shown),
                span,
            }
            .into()
        };
        // Its head decides (and a union's members' heads): resolving it
        // whole writes out a large instance type (one holding elements)
        // as a tree.
        let result = match self.zonk_head(result) {
            Type::Union(ts) => Type::Union(ts.iter().map(|t| self.zonk_head(t)).collect()),
            head => head,
        };
        let primitive = match &result {
            Type::Number
            | Type::String
            | Type::Boolean
            | Type::Undefined
            | Type::Null
            | Type::Literal(_)
            // A sum holds its nothing.
            | Type::Maybe(..) => true,
            Type::Union(ts) => ts.iter().any(|t| {
                matches!(
                    t,
                    Type::Number
                        | Type::String
                        | Type::Boolean
                        | Type::Undefined
                        | Type::Null
                        | Type::Literal(_)
                )
            }),
            Type::Var(TVarName::Flex(_)) => {
                let rest = self.fresh_flex();
                let row = Type::Row(crate::types::RowType::open_entries(
                    std::collections::BTreeMap::new(),
                    rest,
                ));
                if self.unify(span, &result, &row).is_err() {
                    return Err(not_an_object(self.show(&result)));
                }
                return Ok(());
            }
            _ => false,
        };
        if primitive {
            return Err(not_an_object(self.show(&result)));
        }
        Ok(())
    }

    /// Infer a run of adjacent `function` declarations as a single
    /// binding group. Every name in the group is visible in every
    /// body from the start, which is what enables forward references
    /// and mutual recursion.
    /// The environment a function declaration is checked in: what is
    /// known of a binding that is written (a binding written once, see
    /// `after_sole_write`) is dropped, as the declaration is hoisted and
    /// can be called before that write runs, whatever statement it is
    /// checked after.
    fn hoisted_env(&self, env: &TypeEnv) -> TypeEnv {
        env.without_narrowings_of(|key| match key {
            crate::infer::env::Key::Local(id) => !self.resolution.is_stable(*id),
            crate::infer::env::Key::Name(_) => false,
        })
    }

    pub(in crate::infer) fn infer_function_group(
        &mut self,
        env: &TypeEnv,
        group: &[Stmt],
    ) -> InferResult<TypeEnv> {
        let env = &self.hoisted_env(env);
        // The group is inferred one level deeper than its bindings: what
        // generalising them may quantify.
        let mut hoisted = self.deeper(|this| this.infer_group_bodies(env, group))?;

        // Pass 2: every function in the group now has a fully resolved
        // monomorphic type sitting under its hoisted variable. Generalise
        // each at the group's level (that of the outer env), so all peers
        // receive the same polymorphism.
        // Every member is generalised against the same pending constraints:
        // `generalize` moves the predicates that mention a member's
        // quantified variables into its scheme, and mutually recursive
        // members share variables, so the first member would otherwise take
        // a predicate the others need too (leaving `b` in `a ↔ b` with no
        // `Indexable` predicate at all). A predicate stays pending only if no
        // member took it.
        let pending = self.pending_constraints.clone();
        let outer = hoisted.clone();
        // The variables every member is generalised over: those any
        // member's type reaches. A member's body can use one its own type
        // doesn't mention (`f` passes a local number to `g`, whose
        // parameter it is): quantified by `g` alone, it would be left in
        // `f` with nothing to decide it. So a second round generalises
        // every member over all of them, when the first didn't.
        let mut group_vars: Vec<TVarName> = Vec::new();
        // The group's classes are branded before any member is
        // generalised, so a member's type mentioning one (provisional
        // until then) is generalised with the class's parameters known
        // (`complete_class_args`). (Classes come first in a group, in the
        // order they were checked in.)
        let mut branded: HashMap<String, Type> = HashMap::default();
        for stmt in group {
            let Some((name, _, _, _, _, span)) = function_decl_parts(stmt) else {
                continue;
            };
            if !self.class_brand_names.contains(name) {
                continue;
            }
            let key = self.key_of(hoisted_key_span(stmt).expect("a hoisted function"), name);
            let hoisted_scheme = &hoisted
                .lookup_key(&key)
                .expect("function must be in env after pass 1")
                .scheme;
            if !hoisted_scheme.is_mono() {
                continue;
            }
            let ty = hoisted_scheme.ty().clone();
            let ty = self.factory_head(&ty);
            // A JavaScript class can only be called with `new`, which alone
            // gives `this` as `NewTarget`.
            if self.language == crate::ast::SourceLanguage::JavaScript {
                if let Some((Some(this), _, _)) = extract_callable(&ty) {
                    self.unify(span, &this, &Type::NewTarget)?;
                }
            }
            let ty = self.factory_head(&ty);
            // A factory lowered from a `class` gets its inferred return
            // row branded nominally, so two structurally identical classes
            // stay distinct types. Its parameters are what generalising
            // the factory would quantify: what is deeper than the group's
            // level, once what the environment fixes besides what it
            // reaches is lowered to it (found with the factory giving its
            // instance's record: its provisional type would count the
            // record's variables as those of a named type the factory
            // mentions). Nothing is written out: the record is the graph
            // its literal made.
            // What generalising it settles first (a detached call's `this`,
            // …) is settled first: it isn't one of its parameters.
            let with_record = self.with_class_record(name, &ty);
            self.lower_fixed_at_generalisation(&with_record);
            let level = self.level();
            self.settle_before_generalising(
                &with_record,
                &super::super::levels::GenFixed::new(level),
            );
            let ty = self.factory_head(&ty);
            let ty = self.brand_class_factory(name, &ty, level);
            branded.insert(name.to_string(), ty);
        }
        // Each class's body at the parameters of the group's classes it
        // made or named.
        let level = self.level();
        for name in branded.keys() {
            let Some(&id) = self.class_brand_ids.get(name) else {
                continue;
            };
            let body = self.complete_class_args(&self.named_types[&id].body);
            self.named_changed(id);
            if let Some(def) = self.named_types.get_mut(&id) {
                def.body = body.clone();
            }
            // (Its variables at its level, as any body's.)
            self.lower_named_body(id, None);
            // Its template: the parameters its factory quantifies, and the
            // bindings reaching them, are generic, and unrolling the class
            // at its arguments copies them (`unroll_named`), as
            // instantiating a scheme copies its own. (Once every class of
            // the group is branded: a body reaching a peer written without
            // its arguments reaches its parameters.)
            let params: Vec<TVarName> = self.named_types[&id]
                .params
                .iter()
                .filter(|p| !self.fixed_at(p, level))
                .cloned()
                .collect();
            if !params.is_empty() {
                self.mark_generic(&[&body], &params, &[], level);
            }
            if let Some(alias) = self.type_aliases.get_mut(name) {
                if alias.nominal_id == Some(id) {
                    alias.body = body;
                }
            }
        }
        // Each member's binding, once generalised: bound after the group
        // is (see below).
        let mut members = Vec::new();
        for round in 0..2 {
            members.clear();
            let mut left_by_all = vec![true; pending.len()];
            let mut schemes_vars: Vec<Vec<TVarName>> = Vec::new();
            for stmt in group {
                if let Some((name, _, _, _, _, span)) = function_decl_parts(stmt) {
                    self.pending_constraints = pending.clone();
                    self.constraint_removals += 1;
                    let key =
                        self.key_of(hoisted_key_span(stmt).expect("a hoisted function"), name);
                    let hoisted_scheme = hoisted
                        .lookup_key(&key)
                        .expect("function must be in env after pass 1")
                        .scheme
                        .clone();
                    // A polymorphic annotation's scheme is the function's
                    // already (`hoist_function_names`).
                    if !hoisted_scheme.is_mono() {
                        self.record_decl_scheme(
                            hoisted_name_span(stmt, name, span),
                            hoisted_scheme,
                        );
                        continue;
                    }
                    // A class's constructor, branded above; any other
                    // member's type as the substitution has it (its head
                    // resolved: a scheme's type isn't written out).
                    let ty = match branded.get(name) {
                        Some(ty) => ty.clone(),
                        None => self.zonk_head(hoisted_scheme.ty()),
                    };
                    let scheme = self.generalize_seeded(env, &ty, &group_vars);
                    schemes_vars.push(scheme.vars.clone());
                    // `generalize` keeps the predicates it doesn't take, in
                    // order: mark the ones it took.
                    let mut kept = self.pending_constraints.iter().peekable();
                    for (i, c) in pending.iter().enumerate() {
                        if kept.peek() == Some(&c) {
                            kept.next();
                        } else {
                            left_by_all[i] = false;
                        }
                    }
                    self.record_decl_scheme(hoisted_name_span(stmt, name, span), scheme.clone());
                    let key_span = hoisted_key_span(stmt).expect("a hoisted function");
                    members.push((key, key_span, name, scheme, hoisted_mutability(stmt)));
                }
            }
            self.pending_constraints = pending
                .iter()
                .zip(left_by_all)
                .filter_map(|(c, left)| left.then_some(c.clone()))
                .collect();
            let all: Vec<TVarName> = {
                let mut all: Vec<TVarName> = schemes_vars.iter().flatten().cloned().collect();
                all.sort_by_key(|v| v.id());
                all.dedup();
                all
            };
            let shared = schemes_vars
                .iter()
                .all(|vs| all.iter().all(|v| vs.contains(v)));
            if round == 1 || shared {
                break;
            }
            group_vars = all;
        }
        // Each member's scheme is its own once all are generalised (each
        // was generalised with the group's variables as the others left
        // them): instantiating one copies what it quantifies. Then the
        // members are bound (which lowers what each scheme shares with the
        // environment, not what it quantifies).
        hoisted = outer;
        for (_, _, _, scheme, _) in &members {
            self.mark_scheme_generic(scheme);
        }
        for (key, key_span, name, scheme, mutability) in members {
            hoisted = self.rebind(&hoisted, key, key_span, name, scheme, mutability)?;
        }

        Ok(hoisted)
    }

    /// Pass 1 of [`Self::infer_function_group`], one level deeper than
    /// the group's bindings: every member's body inferred with the
    /// group's names hoisted (each monomorphic, its type unified with its
    /// body's), and the constraints generalising needs simplified.
    fn infer_group_bodies(&mut self, env: &TypeEnv, group: &[Stmt]) -> InferResult<TypeEnv> {
        // Each class of the group is its class's type from the start (as
        // OCaml's recursive class definitions are): provisional, its body
        // the instance being inferred, so a peer making an instance
        // (`new View(…)` in `Pane`) has the class, not the record that
        // branding would leave behind. A generic class is monomorphic in
        // its group (its uses there are the one instance being
        // inferred), and generalised after.
        for stmt in group {
            if let Some((name, _, _, _, _, span)) = function_decl_parts(stmt) {
                if self
                    .class_instances
                    .get(&(span.start, span.end))
                    .map(String::as_str)
                    == Some(name)
                {
                    self.provisional_class_type((span.start, span.end));
                }
            }
        }
        let hoisted = self.hoist_function_names(env, group)?;
        // A class with static members has them from the start too, their
        // types unknown yet: a use of one in the group (`C.m()` in `C`'s
        // own methods) would otherwise meet a constructor without them.
        for stmt in group {
            let Some((name, _, body, _, _, span)) = function_decl_parts(stmt) else {
                continue;
            };
            let Some(members) = static_members(body) else {
                continue;
            };
            let key = self.key_of(hoisted_key_span(stmt).expect("a hoisted function"), name);
            let hoisted_scheme = &hoisted
                .lookup_key(&key)
                .expect("hoisted name must be in env")
                .scheme;
            let class = hoisted_scheme.ty().clone();
            let call = std::collections::BTreeMap::from([(
                PropName(CALLABLE_KEY.to_string()),
                FieldEntry::pre(self.fresh_type_var()),
            )]);
            let statics = self.unknown_statics(members);
            let known = self.with_statics(Type::Row(RowType::closed_entries(call)), Some(statics));
            self.unify(span, &class, &known)?;
        }

        // Pass 1: infer every body with the full hoisted env in scope, then
        // unify each function's type with its hoisted variable. Bindings
        // stay monomorphic here so peer references (still type variables at
        // this point) get filled in as their own bodies are processed.
        // Both `function f` and `export function f` participate; the
        // helper function_decl_parts unifies the two shapes.
        for stmt in group {
            if let Some((name, params, body, type_annotation, return_type_ast, span)) =
                function_decl_parts(stmt)
            {
                let key = self.key_of(hoisted_key_span(stmt).expect("a hoisted function"), name);
                let hoisted_scheme = hoisted
                    .lookup_key(&key)
                    .expect("hoisted name must be in env")
                    .scheme
                    .clone();
                // A polymorphic annotation: the body is checked against it.
                if !hoisted_scheme.is_mono() {
                    let ann_span = type_annotation
                        .as_ref()
                        .map(|a| Span::new(a.span.start, a.span.end))
                        .unwrap_or(span);
                    let ty = self.check_function_annotation(
                        &hoisted,
                        params,
                        body,
                        span,
                        &hoisted_scheme,
                        ann_span,
                    )?;
                    self.record_decl_type(hoisted_name_span(stmt, name, span), ty);
                    continue;
                }
                let func_var = hoisted_scheme.ty().clone();
                let func_type = self.infer_function(
                    &hoisted,
                    Some(name),
                    params,
                    body,
                    type_annotation,
                    return_type_ast,
                    hoisted_is_arrow(stmt),
                    span,
                )?;
                self.unify(span, &func_var, &func_type)?;
                // Key the recorded type by the *name* offset so the LSP
                // resolver (which returns the name span for go-to-def)
                // can look the type up directly. The exported form is
                // prefixed with `export `, so the keyword offset
                // accounts for that.
                self.record_decl_type(hoisted_name_span(stmt, name, span), func_type);
            }
        }
        self.simplify_has_props()?;
        Ok(hoisted)
    }

    /// For each of a class's parameters `vars`, the member of its instance
    /// row `body` whose type reaches it (fields before methods), through
    /// its bindings (a parameter may be in a member's type only through a
    /// binding: a method's receiver, bound to the instance).
    fn class_param_places(
        &mut self,
        body: &Type,
        vars: &[TVarName],
        level: crate::infer::var_table::Level,
    ) -> Vec<Option<(String, bool)>> {
        use crate::types::is_callable_key;
        let Type::Row(row) = body else {
            return vars.iter().map(|_| None).collect();
        };
        let mut members: Vec<(bool, String, Type)> = row
            .props
            .iter()
            .map(|(k, e)| {
                let method = match self.zonk_head(&e.ty) {
                    Type::Func { .. } => true,
                    Type::Row(r) => r.props.keys().any(is_callable_key),
                    _ => false,
                };
                (method, k.0.clone(), e.ty.clone())
            })
            .collect();
        members.sort_by(|a, b| (a.0, &a.1).cmp(&(b.0, &b.1)));
        let reached: Vec<Vec<TVarName>> = members
            .iter()
            .map(|(_, _, ty)| self.deep_reach(&[ty], level).vars)
            .collect();
        vars.iter()
            .map(|v| {
                let v = self.root_name(v);
                members
                    .iter()
                    .zip(&reached)
                    .find(|(_, reached)| reached.contains(&v))
                    .map(|((method, name, _), _)| (name.clone(), *method))
            })
            .collect()
    }

    /// A class's factory type `ty` with its head resolved, and its call's
    /// (a callable record's `<CALL>` member) too: what branding reads of
    /// it, without writing out what its types reach.
    fn factory_head(&mut self, ty: &Type) -> Type {
        use crate::types::{PropName, RowType, CALLABLE_KEY};
        let head = self.zonk_head(ty);
        let Type::Row(row) = &head else {
            return head;
        };
        let call_key = PropName(CALLABLE_KEY.to_string());
        let Some(entry) = row.props.get(&call_key) else {
            return head;
        };
        let call = self.zonk_head(&entry.ty);
        let mut props = row.props.clone();
        props.edit(|props| props.insert(call_key, entry.with_ty(call)));
        Type::Row(RowType {
            props,
            tail: row.tail.clone(),
        })
    }

    /// A class's factory type `ty` (resolved), giving the record its
    /// instance's literal made where it gives the class's provisional type
    /// (`provisional_class_type`).
    fn with_class_record(&mut self, name: &str, ty: &Type) -> Type {
        use crate::types::{PropName, RowType, CALLABLE_KEY};
        let Some(&id) = self.reserved_class_ids.get(name) else {
            return ty.clone();
        };
        let Some(record) = self.class_records.get(&id).cloned() else {
            return ty.clone();
        };
        let Type::Row(row) = ty else {
            return ty.clone();
        };
        let call_key = PropName(CALLABLE_KEY.to_string());
        let Some(entry) = row.props.get(&call_key) else {
            return ty.clone();
        };
        let Type::Func {
            this_type,
            params,
            ret,
        } = &entry.ty
        else {
            return ty.clone();
        };
        if !matches!(self.zonk_head(ret), Type::Named(n, _) if n == id) {
            return ty.clone();
        }
        let mut props = row.props.clone();
        props.edit(|props| {
            props.insert(
                call_key,
                entry.with_ty(Type::Func {
                    this_type: this_type.clone(),
                    params: params.clone(),
                    ret: Box::new(record),
                }),
            )
        });
        Type::Row(RowType {
            props,
            tail: row.tail.clone(),
        })
    }

    /// Wrap a class factory's inferred return row in a fresh nominal
    /// brand. `ty` is the factory's callable-row type
    /// (`{ <CALL>: (params) => Row }`); the result is the same callable
    /// row with its return type replaced by `Named(id, [vars])` after
    /// registering a nominal `TypeDef` whose representation is the
    /// original return row. Type vars of the row that would be
    /// generalised (deeper than `level`, the group's: what nothing live
    /// reaches) become the brand's parameters, so a generic class like
    /// `class Box: self.value = v` brands per instantiation
    /// (`Box(1): Box<Number>`, `Box("x"): Box<String>`). Field and
    /// method access see *through* the brand to this representation;
    /// only identity is opaque. See `docs/pyi-import-mapping.md` §8.
    fn brand_class_factory(
        &mut self,
        name: &str,
        ty: &Type,
        level: crate::infer::var_table::Level,
    ) -> Type {
        use crate::types::{PropName, RowType, TVarName, TypeDef, CALLABLE_KEY};

        // Navigate to the callable row's `<CALL>` field.
        let Type::Row(row) = ty else {
            return ty.clone();
        };
        let call_key = PropName(CALLABLE_KEY.to_string());
        let Some(call_entry) = row.props.get(&call_key) else {
            return ty.clone();
        };
        let Type::Func {
            this_type,
            params,
            ret,
        } = &call_entry.ty
        else {
            return ty.clone();
        };

        // The instance: what the factory returns, or, where that is the
        // class's provisional type (`provisional_class_type`), the record
        // its literal made.
        let own = self.reserved_class_ids.get(name).copied();
        let ret: &Type = &match self.zonk_head(ret) {
            Type::Named(id, _) if Some(id) == own && self.provisional_classes.contains(&id) => {
                match self.class_records.remove(&id) {
                    Some(record) => self.zonk_head(&record),
                    None => (**ret).clone(),
                }
            }
            _ => (**ret).clone(),
        };
        // Generalised type vars of the return row become brand params:
        // the free ones it reaches deeper than the group's level, through
        // its bindings (a method's receiver, bound to the instance, is
        // copied with the rest of what reaches them: `unroll_named`).
        let mut brand_vars: Vec<TVarName> = self.deep_reach(&[ret], level).vars;
        // A class that failed to check (an error in a method was
        // reported) has no instance type: a variable where its object
        // would be. It is unknown (`Error`) where it is named, with no
        // parameters, rather than a class generic in everything.
        let failed = matches!(self.zonk_head(ret), Type::Var(_));
        let body = if failed {
            brand_vars.clear();
            Type::Error
        } else {
            ret.clone()
        };
        // The id reserved for the class before the program's aliases
        // were parsed, so they could name it (`type C = { m: InsertIx }`).
        let id = self
            .reserved_class_ids
            .remove(name)
            .unwrap_or_else(|| self.fresh_type_id());
        self.provisional_classes.remove(&id);
        // The class's own uses of its type in the group (`new Pane()` in
        // a method of `Pane`) are its one instance there: its parameters.
        if !brand_vars.is_empty() {
            self.class_params.insert(id, brand_vars.clone());
            self.named_changed(id);
            // Where the class was written without them (its provisional
            // type), they are what it stands for: as fixed as what
            // reached it (its level, lowered by anything shallower that
            // came to hold it).
            if let Some(level) = self.var_table.named_level(id) {
                for v in &brand_vars {
                    self.lower_levels(&Type::Var(v.clone()), level);
                }
            }
        }
        let body = self.complete_class_args(&body);
        self.register_named_type(TypeDef::nominal(
            id,
            name.to_string(),
            brand_vars.clone(),
            body.clone(),
        ));
        self.class_brand_ids.insert(name.to_string(), id);
        // A JavaScript class's name is a type in annotations
        // (`/** const xs: (A | B)[] */`), unless an alias already claims
        // it: references resolve to the brand. (Python resolves class
        // names in annotations itself.)
        if self.language == crate::ast::SourceLanguage::JavaScript {
            let reserved = self
                .type_aliases
                .get(name)
                .is_none_or(|d| d.open_arity && d.nominal_id == Some(id));
            if reserved {
                let param_places = self.class_param_places(&body, &brand_vars, level);
                self.type_aliases.insert(
                    name.to_string(),
                    crate::infer::state::AliasDef {
                        params: brand_vars.iter().map(|v| v.id()).collect(),
                        body,
                        nominal_id: Some(id),
                        rec_id: None,
                        open_arity: false,
                        class: true,
                        param_places,
                        ambiguous: None,
                    },
                );
            }
        }

        let args: Vec<Type> = brand_vars.iter().map(|v| Type::var(v.clone())).collect();
        let branded_func = Type::Func {
            this_type: this_type.clone(),
            params: params.clone(),
            ret: Box::new(Type::Named(id, args)),
        };

        let mut new_props = row.props.clone();
        new_props.edit(|props| props.insert(call_key, call_entry.with_ty(branded_func)));
        Type::Row(RowType {
            props: new_props,
            tail: row.tail.clone(),
        })
    }

    /// Pre-bind every top-level `function` declaration in `stmts` to a fresh
    /// type variable so they can refer to each other before being defined.
    ///
    /// This matches JavaScript's "hoisting" behaviour: function declarations
    /// (unlike function *expressions*) are visible throughout the enclosing
    /// scope from the moment the scope is entered. The inference side-effect
    /// is that two top-level functions can now call each other mutually,
    /// and a function can call a peer that appears later in the file.
    ///
    /// Each hoisted name is stored as a monomorphic binding so the
    /// `Stmt::FunctionDecl` handler can detect it and unify the hoisted
    /// variable with the inferred function type.
    pub(in crate::infer) fn hoist_function_names(
        &mut self,
        env: &TypeEnv,
        stmts: &[Stmt],
    ) -> InferResult<TypeEnv> {
        let mut new_env = env.clone();
        for stmt in stmts {
            if let Some((name, _, body, type_annotation, return_type_ast, _)) =
                function_decl_parts(stmt)
            {
                let key_span = hoisted_key_span(stmt).expect("a hoisted function");
                // A polymorphic annotation is the function's scheme from
                // the start: its peers, and its own body, use it at any
                // instance (see `function_annotation_scheme`).
                let scheme = match self.function_annotation_scheme(
                    env,
                    name,
                    type_annotation,
                    return_type_ast,
                    key_span,
                )? {
                    Some((scheme, _)) => scheme,
                    None => TypeScheme::mono(self.fresh_type_var()),
                };
                if let (true, body) = crate::ast::pretty::generator_body(body) {
                    if let Some(id) = self.resolution.local_at(key_span, name) {
                        let returns = crate::ast::visit::own_return_value(body).is_some();
                        self.generator_functions.insert(id, returns);
                    }
                }
                let key = self.key_of(key_span, name);
                new_env = self.rebind(
                    &new_env,
                    key,
                    key_span,
                    name,
                    scheme,
                    hoisted_mutability(stmt),
                )?;
            }
        }
        Ok(new_env)
    }

    /// A function declaration's annotation with type parameters and no
    /// constraints (`/** function id<T>(x: T) => T */`) is its scheme, as a
    /// `const`'s is (`check_polymorphic_annotation`): the function gets it,
    /// and its body is checked with the type parameters rigid
    /// (`check_function_annotation`), so a body that doesn't have every
    /// instance (`return 1`, `x + x`, `if (x)`) is rejected rather than the
    /// annotation's variables being instantiated by it. `None` for any
    /// other declaration, and for one the program reassigns (whose
    /// annotation's variables stay flexible, as a reassigned `let`'s do).
    pub(in crate::infer) fn function_annotation_scheme(
        &mut self,
        env: &TypeEnv,
        name: &str,
        type_annotation: &Option<TypeAnnotation>,
        return_type_ast: Option<&crate::types::TypeAst>,
        key_span: Span,
    ) -> InferResult<Option<(TypeScheme, Span)>> {
        let Some(annotation) = type_annotation else {
            return Ok(None);
        };
        if return_type_ast.is_some() || self.resolution.written_at(key_span, name) {
            return Ok(None);
        }
        let annotation_span = Span::new(annotation.span.start, annotation.span.end);
        // Its variables are one level deeper than the function's binding,
        // as an initialiser's are (`infer_stmt_var`).
        let parsed = self.deeper(|this| {
            let parsed = parse_type_annotation_with_preds(
                &annotation.content,
                annotation_span,
                annotation.content_start,
                this.next_var_id(),
                this.next_pvar_id(),
                &this.type_aliases,
            );
            let (ann_ty, var_map, next_pvar, preds) = this.annotation_or_report(parsed)?;
            this.bump_pvar_id_to(next_pvar);
            if let Some(&max) = var_map.values().max() {
                this.bump_var_id_to(max + 1);
            }
            Some((ann_ty, var_map, preds))
        });
        let Some((ann_ty, var_map, preds)) = parsed else {
            return Ok(None);
        };
        if var_map.is_empty() || !preds.is_empty() {
            return Ok(None);
        }
        // Called detached unless it says otherwise, as for a monomorphic
        // annotation (`infer_function_expecting`).
        let ann_ty = crate::infer::lower::annotation_this(&ann_ty, &Type::ArrowThis);
        self.annotation_type_params.insert(
            annotation_span,
            var_map
                .iter()
                .map(|(name, id)| (name.clone(), TVarName::Flex(*id)))
                .collect(),
        );
        Ok(Some((self.generalize(env, &ann_ty), annotation_span)))
    }

    /// Run `check` with the type parameters of the annotation at `ann_span`
    /// (whose `scheme` was skolemized to `skolems`) in scope: inside the
    /// function's body, an annotation may name them (`/** const ys: T[] */`).
    /// Each is an alias of its skolem there.
    pub(in crate::infer) fn with_type_params<R>(
        &mut self,
        ann_span: Span,
        scheme: &TypeScheme,
        skolems: &[TVarName],
        check: impl FnOnce(&mut Self) -> R,
    ) -> R {
        let mut shadowed = Vec::new();
        let names = self.annotation_type_params.get(&ann_span).cloned();
        for (name, var) in names.unwrap_or_default() {
            let Some(skolem) = scheme
                .vars
                .iter()
                .position(|v| *v == var)
                .and_then(|i| skolems.get(i))
            else {
                continue;
            };
            let alias = crate::infer::state::AliasDef {
                params: vec![],
                body: Type::Var(skolem.clone()),
                nominal_id: None,
                rec_id: None,
                open_arity: false,
                class: false,
                param_places: vec![],
                ambiguous: None,
            };
            shadowed.push((name.clone(), self.type_aliases.insert(name, alias)));
        }
        let checked = check(self);
        for (name, previous) in shadowed.into_iter().rev() {
            match previous {
                Some(previous) => self.type_aliases.insert(name, previous),
                None => self.type_aliases.remove(&name),
            };
        }
        checked
    }

    /// Check a function declaration's body against its polymorphic
    /// annotation's `scheme` with the type variables rigid (skolems), as a
    /// `const`'s initialiser is, and with no skolem escaping. The body sees
    /// the function's own name at the scheme (the hoisted binding in
    /// `env`), so it may call itself at any instance.
    #[allow(clippy::too_many_arguments)]
    pub(in crate::infer) fn check_function_annotation(
        &mut self,
        env: &TypeEnv,
        params: &[Param],
        body: &Stmt,
        span: Span,
        scheme: &TypeScheme,
        ann_span: Span,
    ) -> InferResult<Type> {
        let env_free_before = env.free_vars();
        // Rigid, as the scheme's callers choose them: its type variables,
        // and its optional fields' presences (a caller may leave such a
        // field out, so the body can't decide it is there).
        let (skolems, rigid_ty) = self.skolemize(scheme);
        let func = Expr::Function {
            name: None,
            params: params.to_vec(),
            body: Box::new(body.clone()),
            type_annotation: None,
            arrow: false,
            span,
        };
        let checked = self.with_type_params(ann_span, scheme, &skolems, |this| {
            this.check_expr(env, &func, &rigid_ty)
        });
        checked?;
        self.simplify_has_props()?;
        self.reject_escaped_skolems(&env_free_before, skolems.clone(), ann_span)?;
        // What the body's declarations and expressions were found to be
        // (for hovers and inlay hints) is at the annotation's type
        // parameters, not at the skolems that stood for them in the check.
        let mut back = crate::types::Subst::empty();
        for (skolem, var) in skolems.iter().zip(&scheme.vars) {
            back.insert(skolem.clone(), Type::Var(var.clone()));
        }
        let inside = |at: usize| span.start <= at && at < span.end;
        let keys: Vec<usize> = self
            .decl_types
            .keys()
            .copied()
            .filter(|&k| inside(k))
            .collect();
        for k in keys {
            let ty = self.zonk(&self.decl_types[&k].clone());
            self.decl_types.insert(k, back.apply(&ty));
        }
        if let Some(mut types) = self.expr_types.take() {
            for ((start, _), ty) in types.iter_mut() {
                if inside(*start) {
                    *ty = back.apply(&self.zonk(ty));
                }
            }
            self.expr_types = Some(types);
        }
        Ok(back.apply(&rigid_ty))
    }

    /// Handle a top-level `function` declaration statement.
    #[allow(clippy::too_many_arguments)]
    pub(in crate::infer) fn infer_stmt_function_decl(
        &mut self,
        env: &TypeEnv,
        name: &str,
        params: &[Param],
        body: &Stmt,
        type_annotation: &Option<TypeAnnotation>,
        return_type_ast: Option<&crate::types::TypeAst>,
        name_span: Option<Span>,
        span: Span,
    ) -> InferResult<(Type, TypeEnv)> {
        let env = &self.hoisted_env(env);
        // Reuse the type variable hoisted by the enclosing scope if
        // this function was pre-bound there, otherwise start fresh.
        // Re-using the hoisted var is what lets mutually recursive
        // functions see each other's inferred types.
        let key = self.key_of(span, name);
        // A polymorphic annotation is the function's scheme, which its body
        // is checked against (`function_annotation_scheme`).
        if let Some((scheme, ann_span)) =
            self.function_annotation_scheme(env, name, type_annotation, return_type_ast, span)?
        {
            let pre_env = self.rebind(env, key, span, name, scheme.clone(), Mutability::Mutable)?;
            let ty = self.deeper(|this| {
                this.check_function_annotation(&pre_env, params, body, span, &scheme, ann_span)
            })?;
            let name_span = crate::ast::function_name_span(name_span, span, name);
            self.record_decl_type(name_span, ty);
            self.record_decl_scheme(name_span, scheme.clone());
            return Ok((
                Type::Undefined,
                self.bind(env, span, name, scheme, Mutability::Mutable)?,
            ));
        }
        // The function is inferred one level deeper than its binding.
        let name_span = crate::ast::function_name_span(name_span, span, name);
        let func_type = self.deeper(|this| -> InferResult<Type> {
            let func_var = match env.lookup_key(&key) {
                Some(b) if b.scheme.is_mono() => b.scheme.ty().clone(),
                _ => this.fresh_type_var(),
            };
            let pre_env = this.rebind(
                env,
                key.clone(),
                span,
                name,
                TypeScheme::mono(func_var.clone()),
                Mutability::Mutable,
            )?;

            // Infer the function type
            let func_type = this.infer_function(
                &pre_env,
                Some(name),
                params,
                body,
                type_annotation,
                return_type_ast,
                false,
                span,
            )?;

            // Unify pre-bound type with inferred type
            this.unify(span, &func_var, &func_type)?;

            // Record the type at the *name* offset (not the `function`
            // keyword) so LSP go-to-def → hover lookups line up.
            this.record_decl_type(name_span, func_type.clone());
            this.simplify_has_props()?;
            Ok(func_type)
        })?;

        // Generalize the function type. The enclosing scope may have
        // pre-bound `name` to the placeholder `func_var` (now unified with
        // the function's own type), which must not count as the
        // environment fixing the function's variables.
        let scheme = self.generalize(&env.remove_key(&key), &func_type);
        self.record_decl_scheme(name_span, scheme.clone());

        Ok((
            Type::Undefined,
            self.bind(env, span, name, scheme, Mutability::Mutable)?,
        ))
    }
}

// ---------------------------------------------------------------------------
// SCC partition of hoistable function declarations
//
// Given a slice of statements representing one lexical scope, this returns
// the strongly-connected components of the call graph between the
// hoistable `function` declarations in source order, ordered
// topologically (callees before callers). Each SCC's contents are
// further sorted by source position so the inside-SCC inference order
// matches the user's mental model.
//
// This is the foundation of dependency-driven binding inference (see
// docs/scc-inference.md). The output drives infer_function_group
// calls: each SCC is processed as one mutually-recursive group, with
// earlier (callee) SCCs already generalised in the env by the time a
// later (caller) SCC is inferred. Forward references and mutual
// recursion that cross non-function statements (the htmx IIFE
// library pattern) type-check.
// ---------------------------------------------------------------------------

/// One hoistable function decl identified during the SCC pre-pass.
struct HoistableNode {
    /// Index into the original `stmts` slice. Lets us recover the
    /// `Stmt` after the SCC analysis has reordered things.
    stmt_index: usize,
    /// Names referenced inside this function's body, scoped to the
    /// outer environment (i.e., not bound locally by params, vars,
    /// inner functions, etc.), and the names its annotations mention.
    free: crate::fxhash::HashSet<String>,
    /// Whether it is a class's factory.
    class: bool,
}

/// The object literal a class's factory returns (its instance), when
/// `body` (of a function spanning `span`) is one: the parser gives it the
/// class's span, which the factory shares.
fn class_instance(body: &Stmt, span: Span) -> Option<&[crate::ast::PropDef]> {
    let Stmt::Block { body, .. } = body else {
        return None;
    };
    match body.last() {
        Some(Stmt::Return {
            argument:
                Some(Expr::Object {
                    properties,
                    span: at,
                }),
            ..
        }) if *at == span => Some(properties),
        _ => None,
    }
}

/// The names an annotation of a function mentions (its own, and a
/// class's: its constructor's parameters', fields', methods' and
/// constructor lines'), as words.
fn annotation_names(
    annotation: &Option<TypeAnnotation>,
    params: &[Param],
    body: &Stmt,
    span: Span,
) -> crate::fxhash::HashSet<String> {
    let mut texts: Vec<&str> = annotation.iter().map(|a| a.content.as_str()).collect();
    // A class constructor's annotation's parameter types.
    texts.extend(params.iter().filter_map(|p| match &p.type_ast {
        Some(crate::types::TypeAst::Annotation { text, .. }) => Some(text.as_str()),
        _ => None,
    }));
    if let Some(properties) = class_instance(body, span) {
        for p in properties {
            match p {
                crate::ast::PropDef::Property {
                    type_annotation: Some(a),
                    ..
                }
                | crate::ast::PropDef::Method {
                    type_annotation: Some(a),
                    ..
                } => texts.push(&a.content),
                _ => {}
            }
        }
        if let Stmt::Block { body, .. } = body {
            for st in body {
                if let Stmt::Var { declarations, .. } = st {
                    texts.extend(
                        declarations
                            .iter()
                            .filter_map(|d| d.type_annotation.as_ref())
                            .map(|a| a.content.as_str()),
                    );
                }
            }
        }
    }
    let mut names = crate::fxhash::HashSet::default();
    for text in texts {
        let mut word = String::new();
        for c in text.chars().chain(std::iter::once(' ')) {
            if c.is_alphanumeric() || c == '_' || c == '$' {
                word.push(c);
            } else if !word.is_empty() {
                names.insert(std::mem::take(&mut word));
            }
        }
    }
    names
}

/// The expression of a concise arrow body (`(x) => expr`), which the
/// parser lowers to a block ending in a `return` spanning the same
/// source as the block.
/// What kind of function literal `arg` is, if one whose type is its
/// context's to say (one with no annotation of its own).
fn literal_fn(arg: &Expr) -> Option<LiteralFn> {
    match arg {
        Expr::Function {
            type_annotation: None,
            body,
            ..
        } => Some(match concise_body(body) {
            Some(_) => LiteralFn::Concise,
            None => LiteralFn::Block,
        }),
        _ => None,
    }
}

fn concise_body(body: &Stmt) -> Option<(&Expr, Span)> {
    match body {
        Stmt::Block { body, span } => match body.last() {
            Some(Stmt::Return {
                argument: Some(expr),
                span: ret_span,
            }) if ret_span == span => Some((expr, *ret_span)),
            _ => None,
        },
        _ => None,
    }
}

/// The names an SCC of hoistable functions (statement indices into
/// `stmts`) reads from the enclosing scope.
pub(in crate::infer) fn group_free_names(
    stmts: &[Stmt],
    group: &[usize],
) -> crate::fxhash::HashSet<String> {
    let mut free = crate::fxhash::HashSet::default();
    for &i in group {
        if let Some((name, params, body, _, _, _)) = function_decl_parts(&stmts[i]) {
            free.extend(free_identifiers_in_function_body(Some(name), params, body));
        }
    }
    free
}

/// Compute strongly-connected components of the hoistable-function
/// call graph in `stmts`, returned in topological order. Each inner
/// `Vec<usize>` lists statement indices, classes first, then in source
/// order.
///
/// Statements that aren't hoistable function declarations do not
/// appear in the output. The caller is responsible for interleaving
/// non-function statements with the SCC results.
pub(in crate::infer) fn compute_scc_groups(
    stmts: &[Stmt],
    const_functions: &crate::fxhash::HashSet<usize>,
) -> Vec<Vec<usize>> {
    // Pass 1: collect the hoistable function decls (and the function-
    // valued `const`s chosen by `hoistable_const_functions`) and their
    // free identifiers.
    let mut nodes: Vec<HoistableNode> = Vec::new();
    let mut name_to_node: HashMap<String, usize> = HashMap::default();
    for (i, stmt) in stmts.iter().enumerate() {
        if const_function_decl(stmt).is_some() && !const_functions.contains(&i) {
            continue;
        }
        if let Some((name, params, body, annotation, _, span)) = function_decl_parts(stmt) {
            let mut free = free_identifiers_in_function_body(Some(name), params, body);
            // A class an annotation names (`/** function f(p: Pane) */`,
            // a field's `/** this.pane: Pane */`) is inferred first: its
            // type is then defined where the annotation is read, and a
            // member of a value of it can be read.
            free.extend(annotation_names(annotation, params, body, span));
            let node_idx = nodes.len();
            nodes.push(HoistableNode {
                stmt_index: i,
                free,
                class: class_instance(body, span).is_some(),
            });
            // Duplicate function names in the same scope are
            // illegal but the parser accepts them; the last one
            // wins in the dependency map. The duplicate-name
            // diagnostic is handled elsewhere.
            name_to_node.insert(name.to_string(), node_idx);
        }
    }

    if nodes.is_empty() {
        return Vec::new();
    }

    // Pass 2: build the adjacency list. There's an edge i → j iff
    // node i's body references the name of node j.
    let n = nodes.len();
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (i, node) in nodes.iter().enumerate() {
        for free_name in &node.free {
            if let Some(&j) = name_to_node.get(free_name) {
                if !adj[i].contains(&j) {
                    adj[i].push(j);
                }
            }
        }
        // `free` is a hash set: without an order of their own, the
        // edges (and so the order Tarjan emits independent groups in,
        // which is the order they are inferred in) would change from
        // run to run.
        adj[i].sort_unstable();
    }

    // Pass 3: Tarjan's SCC algorithm. Iterative implementation to
    // avoid blowing the stack on deep call chains (unlikely in
    // practice — htmx's ~190 function decls give a depth ≤ ~190 —
    // but the iterative form has the same complexity and is robust).
    let sccs = tarjan_scc(&adj);

    // Pass 4: translate back to statement indices and sort each SCC
    // by source position. Tarjan emits in reverse topological order
    // of the condensation graph (leaf SCCs first), which is exactly
    // the order we want for inference (callees generalised before
    // callers see them).
    sccs.into_iter()
        .map(|scc| {
            // Classes first, then in source order: a function of the group
            // reading a member of a class's value finds the class's type
            // (its instance, while it is being inferred) defined.
            let mut members: Vec<(bool, usize)> = scc
                .into_iter()
                .map(|node_id| (!nodes[node_id].class, nodes[node_id].stmt_index))
                .collect();
            members.sort_unstable();
            members.into_iter().map(|(_, i)| i).collect::<Vec<usize>>()
        })
        .collect()
}

/// Extract `(this, params, ret)` from a callable type — a callable row
/// `{<CALL>: (params) => ret, …}` or a bare function. `None` when `ty`
/// isn't a function shape (e.g. an unresolved variable), so keyword
/// resolution can fall back to accepting the call.
pub(crate) fn extract_callable(
    ty: &Type,
) -> Option<(Option<Type>, Vec<crate::types::FuncParam>, Type)> {
    use crate::types::{PropName, CALLABLE_KEY};
    let func = match ty {
        Type::Row(row) => &row.props.get(&PropName(CALLABLE_KEY.to_string()))?.ty,
        Type::Func { .. } => ty,
        _ => return None,
    };
    if let Type::Func {
        this_type,
        params,
        ret,
    } = func
    {
        Some((
            this_type.as_deref().cloned(),
            params.clone(),
            (**ret).clone(),
        ))
    } else {
        None
    }
}

/// Tarjan's strongly-connected components algorithm. Iterative
/// implementation so deep call graphs don't blow the system stack.
///
/// `adj` is the adjacency list of the dependency graph (node `i`'s
/// out-edges point to other nodes it depends on). The returned
/// `Vec<Vec<usize>>` lists SCCs in reverse topological order of the
/// condensation — leaves first, roots last. That's exactly the
/// order we want for binding inference: a caller's SCC sees its
/// callees' SCCs already generalised in the environment.
pub(crate) fn tarjan_scc(adj: &[Vec<usize>]) -> Vec<Vec<usize>> {
    enum Step {
        /// First visit to `v` — assign index, push onto stack, then
        /// try to descend into successors.
        Enter(usize),
        /// Returning to `v` after its `i`'th successor `child`
        /// finished. Update lowlink, then try the next successor.
        Resume { v: usize, i: usize, child: usize },
    }

    let n = adj.len();
    let mut index: Vec<Option<usize>> = vec![None; n];
    let mut lowlink: Vec<usize> = vec![0; n];
    let mut on_stack: Vec<bool> = vec![false; n];
    let mut stack: Vec<usize> = Vec::new();
    let mut result: Vec<Vec<usize>> = Vec::new();
    let mut next_index: usize = 0;
    let mut work: Vec<Step> = Vec::new();

    // Helper closure: try to descend into the `i`'th successor of
    // `v`. If one needs to be explored, push the Resume frame for
    // `v` and an Enter frame for the successor and return without
    // closing. Otherwise close v (popping any SCC it roots).
    let descend_or_close = |mut i: usize,
                            v: usize,
                            index: &mut Vec<Option<usize>>,
                            lowlink: &mut Vec<usize>,
                            on_stack: &mut Vec<bool>,
                            stack: &mut Vec<usize>,
                            result: &mut Vec<Vec<usize>>,
                            work: &mut Vec<Step>| {
        while i < adj[v].len() {
            let w = adj[v][i];
            if index[w].is_none() {
                work.push(Step::Resume { v, i, child: w });
                work.push(Step::Enter(w));
                return;
            }
            if on_stack[w] {
                lowlink[v] = lowlink[v].min(index[w].unwrap());
            }
            i += 1;
        }
        // No more successors — close v.
        if Some(lowlink[v]) == index[v] {
            let mut scc: Vec<usize> = Vec::new();
            while let Some(w) = stack.pop() {
                on_stack[w] = false;
                scc.push(w);
                if w == v {
                    break;
                }
            }
            result.push(scc);
        }
    };

    for root in 0..n {
        if index[root].is_some() {
            continue;
        }
        work.push(Step::Enter(root));
        while let Some(step) = work.pop() {
            match step {
                Step::Enter(v) => {
                    index[v] = Some(next_index);
                    lowlink[v] = next_index;
                    next_index += 1;
                    stack.push(v);
                    on_stack[v] = true;
                    descend_or_close(
                        0,
                        v,
                        &mut index,
                        &mut lowlink,
                        &mut on_stack,
                        &mut stack,
                        &mut result,
                        &mut work,
                    );
                }
                Step::Resume { v, i, child } => {
                    lowlink[v] = lowlink[v].min(lowlink[child]);
                    descend_or_close(
                        i + 1,
                        v,
                        &mut index,
                        &mut lowlink,
                        &mut on_stack,
                        &mut stack,
                        &mut result,
                        &mut work,
                    );
                }
            }
        }
    }
    result
}

/// Whether a loop's test is the literal `true`.
fn is_true(test: &Expr) -> bool {
    matches!(
        test,
        Expr::Lit {
            value: Literal::Boolean(true),
            ..
        }
    )
}

/// Conservative "does control definitely leave via `return`/`throw`
/// rather than fall off the end" analysis, used to decide whether a
/// function's inferred return type must also include `Undefined` (the
/// implicit `None`/`undefined` of a fall-through). Erring toward `false`
/// is sound: it only adds `Undefined`, matching the runtime fall-through.
fn definitely_returns(stmt: &Stmt, exhaustive: &crate::fxhash::HashSet<crate::span::Span>) -> bool {
    let returns = |s: &Stmt| definitely_returns(s, exhaustive);
    match stmt {
        Stmt::Return { .. } | Stmt::Throw { .. } => true,
        Stmt::Block { body, .. } => body.last().is_some_and(returns),
        Stmt::Labeled { body, .. } => returns(body),
        // Both arms must return for the `if` to be exhaustive; a missing
        // `else` can fall through.
        Stmt::If {
            consequent,
            alternate: Some(alt),
            ..
        } => returns(consequent) && returns(alt),
        // `try` completes abnormally only if every path that can reach the
        // end returns: the body, and the handler if there is one (without
        // one, an exception leaves the `try` abruptly). A `finally` that
        // returns dominates everything.
        Stmt::Try {
            block,
            handler,
            finalizer,
            ..
        } => {
            if let Some(fin) = finalizer {
                if returns(fin) {
                    return true;
                }
            }
            returns(block) && handler.as_ref().is_none_or(|h| returns(&h.body))
        }
        // A loop whose test is `true` (`while (true)`, `while True:`,
        // `do … while (true)`) or missing (`for (;;)`) never falls
        // through, unless a `break` leaves it.
        Stmt::While { test, body, .. } | Stmt::DoWhile { test, body, .. } => {
            is_true(test) && !super::control::breaks_out(body)
        }
        Stmt::For { test, body, .. } => {
            test.as_ref().is_none_or(is_true) && !super::control::breaks_out(body)
        }
        // A switch that always takes some case, none of which breaks out
        // of it, runs on to its last case (falling through the others):
        // it returns if that one does.
        Stmt::Switch { cases, span, .. } => {
            exhaustive.contains(span)
                && !cases
                    .iter()
                    .any(|c| c.consequent.iter().any(super::control::breaks_out))
                && cases
                    .last()
                    .is_some_and(|c| c.consequent.last().is_some_and(returns))
        }
        _ => false,
    }
}

/// Whether an object or array literal can be held until what it is checked
/// against is known (`hold_literal`): one of plain fields or elements. (A
/// `function` in one may read the object as `this`, and a spread or a
/// computed key says which fields it has only by its type.)
fn holds(e: &Expr) -> bool {
    use crate::ast::{PropDef, PropKey};
    match e {
        Expr::Array { elements, .. } => (elements.iter())
            .all(|e| (e.as_ref()).is_some_and(|e| !matches!(e, Expr::Spread { .. }))),
        Expr::Object { properties, .. } => properties.iter().all(|p| match p {
            PropDef::Property {
                key: PropKey::Ident(_) | PropKey::String(_),
                value,
                type_annotation: None,
                type_ast: None,
                ..
            } => !matches!(value, Expr::Function { arrow: false, .. }),
            _ => false,
        }),
        _ => false,
    }
}

/// A value written of literals alone: a literal (or a negated one), or an
/// object or a non-empty array of such values (`{}`, `{n: -1, s: "a"}`).
/// Inferring one makes no type variable (an empty array's element would
/// be one; a variable's read, an instance of its scheme, may have some).
fn literal_of_literals(e: &Expr) -> bool {
    use crate::ast::{PropDef, PropKey};
    match e {
        Expr::Lit { .. } => true,
        Expr::Unary { argument, .. } => matches!(argument.as_ref(), Expr::Lit { .. }),
        Expr::Array { elements, .. } => {
            !elements.is_empty()
                && elements.iter().all(|e| {
                    e.as_ref().is_some_and(|e| {
                        !matches!(e, Expr::Spread { .. }) && literal_of_literals(e)
                    })
                })
        }
        Expr::Object { properties, .. } => properties.iter().all(|p| match p {
            PropDef::Property {
                key: PropKey::Ident(_) | PropKey::String(_),
                value,
                type_annotation: None,
                type_ast: None,
                ..
            } => literal_of_literals(value),
            _ => false,
        }),
        _ => false,
    }
}

#[cfg(test)]
mod scc_tests {
    use super::*;

    #[test]
    fn singleton_no_edges() {
        // a()  — no calls; one trivial SCC.
        let sccs = tarjan_scc(&[Vec::new()]);
        assert_eq!(sccs, vec![vec![0]]);
    }

    #[test]
    fn linear_chain_produces_singleton_sccs_in_topo_order() {
        // a → b → c (a calls b calls c).
        // Expected output: [c], [b], [a] (callees first, then callers).
        let adj = vec![vec![1], vec![2], vec![]];
        let sccs = tarjan_scc(&adj);
        assert_eq!(sccs, vec![vec![2], vec![1], vec![0]]);
    }

    #[test]
    fn mutual_recursion_collapses_to_one_scc() {
        // a ↔ b (mutual recursion). Both end up in the same SCC.
        let adj = vec![vec![1], vec![0]];
        let sccs = tarjan_scc(&adj);
        assert_eq!(sccs.len(), 1);
        let mut got = sccs[0].clone();
        got.sort();
        assert_eq!(got, vec![0, 1]);
    }

    #[test]
    fn independent_and_recursive_split_correctly() {
        // a (independent), b ↔ c (mutually recursive).
        let adj = vec![vec![], vec![2], vec![1]];
        let sccs = tarjan_scc(&adj);
        assert_eq!(sccs.len(), 2);
        // One singleton SCC {0}, one paired SCC {1, 2}.
        let mut sizes: Vec<usize> = sccs.iter().map(|s| s.len()).collect();
        sizes.sort();
        assert_eq!(sizes, vec![1, 2]);
    }

    #[test]
    fn self_loop_is_its_own_scc() {
        // a → a.
        let adj = vec![vec![0]];
        let sccs = tarjan_scc(&adj);
        assert_eq!(sccs, vec![vec![0]]);
    }

    #[test]
    fn topo_order_caller_after_callee() {
        // c is leaf, b calls c, a calls b. Expected order: c first, then b, then a.
        let adj = vec![vec![1], vec![2], vec![]];
        let sccs = tarjan_scc(&adj);
        // c, b, a
        assert_eq!(sccs[0], vec![2]);
        assert_eq!(sccs[1], vec![1]);
        assert_eq!(sccs[2], vec![0]);
    }
}
