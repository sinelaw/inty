//! Conditional/sequence expressions and control-flow statements.

use crate::ast::{
    BinOp, CatchClause, Expr, ForInLhs, ForInit, Literal, SourceLanguage, Stmt, SwitchCase,
    VarDeclarator,
};
use crate::span::Span;
use crate::types::{LitValue, Type, TypeScheme};

use super::super::env::{Mutability, TypeEnv};
use super::super::narrow::{
    apply_narrowing, is_singleton, narrow_from_declared, narrowing_is_dead, path_from_expr,
    test_facts, typeof_fact, value_narrowing, Facts, Narrowing, Path,
};
use super::super::state::InferState;
use super::super::InferResult;

/// If `ty` is a closed union whose every member is a literal type
/// (or just a single literal type), return the set of literal values.
/// Otherwise None.
fn literal_set_of_type(ty: &Type) -> Option<Vec<crate::types::LitValue>> {
    match ty {
        Type::Literal(l) => Some(vec![l.clone()]),
        Type::Union(members) => {
            let mut out = Vec::with_capacity(members.len());
            for m in members {
                if let Type::Literal(l) = m {
                    out.push(l.clone());
                } else {
                    return None;
                }
            }
            Some(out)
        }
        _ => None,
    }
}

/// Format a literal value for human-readable warning messages.
fn format_literal(l: &crate::types::LitValue) -> String {
    match l {
        crate::types::LitValue::String(s) => format!("\"{}\"", s),
        crate::types::LitValue::Number(n) => n.to_string(),
        crate::types::LitValue::Bool(b) => b.to_string(),
    }
}

/// Apply each of `facts` to `env` in turn. With `dead_warning`, a fact
/// that leaves its variable no possible type makes the branch dead, and
/// the test at `test_span` is reported as constant.
fn apply_facts(
    state: &mut InferState,
    env: &TypeEnv,
    facts: &[(Path, Narrowing)],
    dead_warning: Option<(&str, Span)>,
) -> TypeEnv {
    let mut out = env.clone();
    for (path, narrowing) in facts {
        if let Some((message, span)) = dead_warning {
            // A `typeof` test of a member (`typeof o.m !== "function"`)
            // is feature detection: an object may lack what its type
            // declares (an older browser's), so it isn't reported.
            let member_typeof = matches!(path, Path::Member(..))
                && matches!(
                    narrowing,
                    Narrowing::IsTypeof(_) | Narrowing::IsNotTypeof(_)
                );
            if narrowing.warns_when_dead()
                && !member_typeof
                && narrowing_is_dead(state, &out, path, narrowing)
            {
                state.warn(span, message);
            }
        }
        out = apply_narrowing(state, &out, path, narrowing);
    }
    out
}

/// What `test` names a case of, when it is an equality comparison
/// (`===`, `==`) of a name or a member path with a literal
/// (`news.kind === "b"`, `x == null`): the path, by its names.
fn case_operand(test: &Expr) -> Option<Vec<String>> {
    let Expr::Binary {
        op: BinOp::EqEqEq | BinOp::EqEq,
        left,
        right,
        ..
    } = test
    else {
        return None;
    };
    let literal = |e: &Expr| {
        matches!(e, Expr::Lit { .. })
            || matches!(e, Expr::Ident { name, .. } if name == "undefined")
    };
    let operand = match (literal(left), literal(right)) {
        (false, true) => left,
        (true, false) => right,
        _ => return None,
    };
    fn names(path: &Path, out: &mut Vec<String>) {
        match path {
            Path::Ident(name, _) => out.push(name.clone()),
            Path::Member(parent, prop) => {
                names(parent, out);
                out.push(prop.0.clone());
            }
        }
    }
    let path = path_from_expr(operand)?;
    let mut out = Vec::new();
    names(&path, &mut out);
    Some(out)
}

/// Whether `body` (a loop's) contains a `break` that can leave the loop:
/// an unlabeled one outside any nested loop or `switch`, or any labeled
/// one (conservatively). Nested functions are not searched.
pub(in crate::infer) fn breaks_out(body: &Stmt) -> bool {
    fn walk(s: &Stmt, nested: bool) -> bool {
        match s {
            Stmt::Break { label, .. } => label.is_some() || !nested,
            Stmt::Block { body, .. } => body.iter().any(|s| walk(s, nested)),
            Stmt::If {
                consequent,
                alternate,
                ..
            } => walk(consequent, nested) || alternate.as_deref().is_some_and(|a| walk(a, nested)),
            Stmt::While { body, .. }
            | Stmt::DoWhile { body, .. }
            | Stmt::For { body, .. }
            | Stmt::ForIn { body, .. }
            | Stmt::ForOf { body, .. } => walk(body, true),
            Stmt::Switch { cases, .. } => cases
                .iter()
                .any(|c| c.consequent.iter().any(|s| walk(s, true))),
            Stmt::Try {
                block,
                handler,
                finalizer,
                ..
            } => {
                walk(block, nested)
                    || handler.as_ref().is_some_and(|h| walk(&h.body, nested))
                    || finalizer.as_deref().is_some_and(|f| walk(f, nested))
            }
            Stmt::Labeled { body, .. } => walk(body, nested),
            _ => false,
        }
    }
    walk(body, false)
}

/// Whether `body` contains a `break label` (outside nested functions).
pub(in crate::infer) fn breaks_to(body: &Stmt, label: &str) -> bool {
    match body {
        Stmt::Break { label: Some(l), .. } => l == label,
        Stmt::Block { body, .. } => body.iter().any(|s| breaks_to(s, label)),
        Stmt::If {
            consequent,
            alternate,
            ..
        } => {
            breaks_to(consequent, label)
                || alternate.as_deref().is_some_and(|a| breaks_to(a, label))
        }
        Stmt::While { body, .. }
        | Stmt::DoWhile { body, .. }
        | Stmt::For { body, .. }
        | Stmt::ForIn { body, .. }
        | Stmt::ForOf { body, .. }
        | Stmt::Labeled { body, .. } => breaks_to(body, label),
        Stmt::Switch { cases, .. } => cases
            .iter()
            .any(|c| c.consequent.iter().any(|s| breaks_to(s, label))),
        Stmt::Try {
            block,
            handler,
            finalizer,
            ..
        } => {
            breaks_to(block, label)
                || handler.as_ref().is_some_and(|h| breaks_to(&h.body, label))
                || finalizer.as_deref().is_some_and(|f| breaks_to(f, label))
        }
        _ => false,
    }
}

/// Whether control never leaves `stmt` normally: it always returns,
/// throws, breaks or continues. Code after such a statement in the same
/// list runs only if control didn't get this far. Erring toward `false`
/// only gives up narrowing.
pub(in crate::infer) fn always_exits(stmt: &Stmt) -> bool {
    match stmt {
        Stmt::Return { .. } | Stmt::Throw { .. } | Stmt::Break { .. } | Stmt::Continue { .. } => {
            true
        }
        Stmt::Block { body, .. } => body.iter().any(always_exits),
        Stmt::If {
            consequent,
            alternate: Some(alt),
            ..
        } => always_exits(consequent) && always_exits(alt),
        Stmt::Try {
            block,
            handler,
            finalizer,
            ..
        } => {
            finalizer.as_deref().is_some_and(always_exits)
                || (always_exits(block) && handler.as_ref().is_none_or(|h| always_exits(&h.body)))
        }
        // A labeled statement can be left by a `break` to its own label.
        _ => false,
    }
}

/// Recognise `Array.isArray(<path>)`: the value is an array (see
/// [`Narrowing::IsArray`]).
fn extract_is_array(test: &Expr) -> Option<(Path, Narrowing)> {
    let Expr::Call {
        callee, arguments, ..
    } = test
    else {
        return None;
    };
    let Expr::Member {
        object, property, ..
    } = callee.as_ref()
    else {
        return None;
    };
    if property != "isArray"
        || !matches!(object.as_ref(), Expr::Ident { name, .. } if name == "Array")
    {
        return None;
    }
    let [arg] = arguments.as_slice() else {
        return None;
    };
    Some((path_from_expr(arg)?, Narrowing::IsArray))
}

impl InferState {
    /// Recognise `isinstance(<path>, ClassName)` as a brand narrowing.
    /// The class name is mapped to its nominal brand id via
    /// `class_brand_ids` (populated when classes are branded); an unknown
    /// class, a non-identifier class argument, or the wrong arity yields
    /// `None`, so the test falls back to a no-op narrowing.
    fn extract_isinstance(&self, test: &Expr) -> Option<(Path, Narrowing)> {
        // (In another language, a function of the program's own.)
        if !self.language.has_isinstance() {
            return None;
        }
        let Expr::Call {
            callee, arguments, ..
        } = test
        else {
            return None;
        };
        let Expr::Ident { name, .. } = callee.as_ref() else {
            return None;
        };
        if name != "isinstance" || arguments.len() != 2 {
            return None;
        }
        let path = path_from_expr(&arguments[0])?;
        let Expr::Ident {
            name: class_name, ..
        } = &arguments[1]
        else {
            return None;
        };
        let id = *self.class_brand_ids.get(class_name)?;
        Some((path, Narrowing::IsInstance(id)))
    }

    /// Recognise `<path> instanceof Error` (or one of the standard
    /// library's other error constructors, `TypeError`, `RangeError`, …)
    /// as narrowing the value to the library's `Error`. Only when the
    /// name is the library's (not a binding of the program's own) and the
    /// library declares `Error`.
    fn extract_instanceof_error(&self, env: &TypeEnv, test: &Expr) -> Option<(Path, Narrowing)> {
        let Expr::Binary {
            op: BinOp::Instanceof,
            left,
            right,
            ..
        } = test
        else {
            return None;
        };
        let Expr::Ident { name, span } = right.as_ref() else {
            return None;
        };
        if !matches!(
            name.as_str(),
            "Error"
                | "TypeError"
                | "RangeError"
                | "SyntaxError"
                | "ReferenceError"
                | "EvalError"
                | "URIError"
        ) {
            return None;
        }
        // The library's own binding: a global, not shadowed (by an import
        // either).
        if !self.ambient.contains(&self.key_of(*span, name)) {
            return None;
        }
        env.lookup_key(&self.key_of(*span, name))?;
        let error = self.stdlib_aliases.get("Error")?;
        if !error.params.is_empty() || error.nominal_id.is_some() {
            return None;
        }
        let path = path_from_expr(left)?;
        Some((path, Narrowing::IsError(Box::new(error.body.clone()))))
    }

    /// The narrowing one comparison establishes, if any: `typeof`,
    /// `isinstance`, or `<path> OP e` read by the type of `e` (see
    /// [`Narrowing`]). Both operand orders are recognised.
    fn fact_of(&self, env: &TypeEnv, test: &Expr) -> Option<(Path, Narrowing)> {
        if let Some(fact) = typeof_fact(test)
            .or_else(|| self.extract_isinstance(test))
            .or_else(|| self.extract_instanceof_error(env, test))
            .or_else(|| extract_is_array(test))
        {
            return Some(fact);
        }
        let Expr::Binary {
            op, left, right, ..
        } = test
        else {
            return None;
        };
        let (strict, neg) = match op {
            BinOp::EqEqEq => (true, false),
            BinOp::NotEqEq => (true, true),
            BinOp::EqEq => (false, false),
            BinOp::NotEq => (false, true),
            _ => return None,
        };
        for (a, b) in [(left, right), (right, left)] {
            let Some(path) = path_from_expr(a) else {
                continue;
            };
            let Some(single) = self.singleton_operand(env, b) else {
                continue;
            };
            let narrowing = match (strict, self.language) {
                (true, _) => Narrowing::Is(single),
                (false, lang) if lang.is_python_like() => Narrowing::PyEq(single),
                (false, _) if matches!(single, Type::Null | Type::Undefined) => Narrowing::Nullish,
                (false, _) => continue,
            };
            return Some((path, if neg { narrowing.negate() } else { narrowing }));
        }
        None
    }

    /// The type of a comparison operand when it has exactly one value: a
    /// literal, or a variable of a singleton type (`undefined`).
    fn singleton_operand(&self, env: &TypeEnv, e: &Expr) -> Option<Type> {
        let ty = match e {
            Expr::Lit { value, .. } => match value {
                Literal::Null => Type::Null,
                Literal::Undefined => Type::Undefined,
                Literal::String(s) => Type::Literal(LitValue::String(s.clone())),
                Literal::Number(n) => Type::Literal(LitValue::Number(*n)),
                Literal::Boolean(b) => Type::Literal(LitValue::Bool(*b)),
                Literal::Regex { .. } => return None,
            },
            Expr::Ident { name, span } => {
                let scheme = &env.lookup_key(&self.key_of(*span, name))?.scheme;
                if !scheme.is_mono() {
                    return None;
                }
                // Only the head says whether it is a singleton.
                super::super::narrow::resolve_for_narrowing(self, scheme.ty(), &[])
            }
            _ => return None,
        };
        is_singleton(&ty).then_some(ty)
    }

    /// Type-check the test of an `if`/conditional and produce the
    /// (consequent, alternate) environments after flow-sensitive
    /// narrowing: the facts the test establishes when true, and when
    /// false (see `narrow::test_facts`). Also fires the
    /// unreachable-branch warning when a fact collapses its variable's
    /// type to `never`.
    pub(in crate::infer) fn infer_branching_test(
        &mut self,
        env: &TypeEnv,
        test: &Expr,
    ) -> InferResult<(TypeEnv, TypeEnv)> {
        let (cons_env, alt_env, _) = self.infer_branching_test_facts(env, test)?;
        Ok((cons_env, alt_env))
    }

    /// [`Self::infer_branching_test`], and the facts the test gives (for
    /// every binding, stable or not).
    pub(in crate::infer) fn infer_branching_test_facts(
        &mut self,
        env: &TypeEnv,
        test: &Expr,
    ) -> InferResult<(TypeEnv, TypeEnv, Facts)> {
        let test_type = self.infer_expr(env, test)?;
        self.require_testable(&test_type, test.span())?;
        let facts = test_facts(test, &|e| self.fact_of(env, e));
        let span = test.span();
        let cons_env = apply_facts(
            self,
            env,
            &facts.when_true,
            Some((
                "this comparison is always false: the type of the operand cannot satisfy it",
                span,
            )),
        );
        // The last arm of an `else if` chain naming the one case left
        // (`else if (news.kind === "b")`, the others handled above) says
        // which case it is, and keeps saying so when a case is added: it
        // isn't reported as always true (see `infer_stmt_if`). One always
        // false still is: that arm can't run.
        let named_last_case = self.last_else_if_test == Some(span);
        let warned = self.warnings.len();
        let alt_env = apply_facts(
            self,
            env,
            &facts.when_false,
            (!named_last_case).then_some((
                "this comparison is always true: the type of the operand cannot violate it",
                span,
            )),
        );
        self.last_test_always_true = self.warnings.len() > warned;
        Ok((cons_env, alt_env, facts))
    }

    /// The binding `x` and where its identifier is, when `stmt` is
    /// `x = e;` and that is the one write of `x` after its initialiser
    /// (`resolve::Resolution::sole_write_at`).
    fn sole_write_stmt<'s>(&self, stmt: &'s Stmt) -> Option<(&'s str, Span)> {
        let Stmt::Expr {
            expression:
                Expr::Assign {
                    op: crate::ast::AssignOp::Assign,
                    left,
                    ..
                },
            ..
        } = stmt
        else {
            return None;
        };
        let Expr::Ident { name, span } = left.as_ref() else {
            return None;
        };
        (self.language == SourceLanguage::JavaScript
            && self.resolution.sole_write_at(*span, name) == Some((span.start, span.end)))
        .then_some((name.as_str(), *span))
    }

    /// What is known of a binding after its one write (`x = e;`, see
    /// [`Self::sole_write_stmt`]): what is known of every value of `e`'s
    /// type. It holds from here on, on every path and in every closure:
    /// the binding is written nowhere else, so whenever it changes again
    /// it is to another value of `e`. (A test on it from before the write
    /// no longer holds.)
    pub(in crate::infer) fn after_sole_write(&mut self, env: &TypeEnv, stmt: &Stmt) -> TypeEnv {
        let Some((name, span)) = self.sole_write_stmt(stmt) else {
            return env.clone();
        };
        let key = self.key_of(span, name);
        match self.sole_write_narrowing(span) {
            Some(n) => narrow_from_declared(self, env, name, span, &n),
            None => env.unnarrowed(&key),
        }
    }

    /// What every value the write at `span` assigns is known to be.
    fn sole_write_narrowing(&mut self, span: Span) -> Option<Narrowing> {
        let value = self.assigned_values.get(&(span.start, span.end))?.clone();
        let value = super::super::narrow::resolve_for_narrowing(self, &value, &[]);
        value_narrowing(self, &value, self.language)
    }

    /// Whether `expr` is the one write of the binding `name` at `span`:
    /// `name = e`, written nowhere else.
    fn is_sole_write(&self, expr: &Expr, name: &str, span: Span) -> bool {
        let Expr::Assign {
            op: crate::ast::AssignOp::Assign,
            left,
            ..
        } = expr
        else {
            return false;
        };
        let Expr::Ident {
            name: written,
            span: at,
        } = left.as_ref()
        else {
            return false;
        };
        self.language == SourceLanguage::JavaScript
            && written == name
            && self.resolution.sole_write_at(span, name) == Some((at.start, at.end))
    }

    /// The one write (see [`Self::sole_write_stmt`]) of the binding `name`
    /// at `span` when it is one of `body`'s own statements (not nested in
    /// another), and its index there.
    fn sole_write_in(&self, body: &Stmt, name: &str, span: Span) -> Option<(usize, Span)> {
        let write = self.resolution.sole_write_at(span, name)?;
        let stmts = match body {
            Stmt::Block { body, .. } => body.as_slice(),
            s => std::slice::from_ref(s),
        };
        stmts.iter().enumerate().find_map(|(i, s)| {
            let (n, at) = self.sole_write_stmt(s)?;
            (n == name && (at.start, at.end) == write).then_some((i, at))
        })
    }

    /// The environment for code that runs only if `test` came out
    /// `outcome`: the right operand of `&&` (`true`) or `||` (`false`).
    pub(in crate::infer) fn env_given(
        &mut self,
        env: &TypeEnv,
        test: &Expr,
        outcome: bool,
    ) -> TypeEnv {
        let facts = test_facts(test, &|e| self.fact_of(env, e));
        let facts = if outcome {
            &facts.when_true
        } else {
            &facts.when_false
        };
        apply_facts(self, env, facts, None)
    }

    /// Infer the type of a conditional expression.
    pub(in crate::infer) fn infer_conditional(
        &mut self,
        env: &TypeEnv,
        test: &Expr,
        consequent: &Expr,
        alternate: &Expr,
        span: Span,
    ) -> InferResult<Type> {
        let (cons_env, alt_env) = self.infer_branching_test(env, test)?;

        // A branch that is an object literal of the shape of the record
        // the other branch is, fitting it: that record is the result
        // (`c ? s : {sel: 0, from: null}`, see `check_record_literal`).
        let literal = |e: &Expr| matches!(e, Expr::Object { .. });
        if literal(alternate) && !literal(consequent) {
            let cons_type = self.infer_expr(&cons_env, consequent)?;
            if let Some(ty) = self.check_record_literal(&alt_env, alternate, &cons_type) {
                return Ok(ty);
            }
            let alt_type = self.infer_expr(&alt_env, alternate)?;
            return self
                .join_conditional_branches(consequent, alternate, cons_type, alt_type, span);
        }
        if literal(consequent) && !literal(alternate) {
            let alt_type = self.infer_expr(&alt_env, alternate)?;
            if let Some(ty) = self.check_record_literal(&cons_env, consequent, &alt_type) {
                return Ok(ty);
            }
            let cons_type = self.infer_expr(&cons_env, consequent)?;
            return self
                .join_conditional_branches(consequent, alternate, cons_type, alt_type, span);
        }
        let cons_type = self.infer_expr(&cons_env, consequent)?;
        let alt_type = self.infer_expr(&alt_env, alternate)?;
        self.join_conditional_branches(consequent, alternate, cons_type, alt_type, span)
    }

    /// The type of a conditional whose branches have these types.
    fn join_conditional_branches(
        &mut self,
        consequent: &Expr,
        alternate: &Expr,
        cons_type: Type,
        alt_type: Type,
        span: Span,
    ) -> InferResult<Type> {
        // A branch that is exactly `undefined` (`null`) makes an optional
        // (`T | Undefined`, `T | Null`) of the other branch's `T`, as an
        // annotation would: `c ? x : undefined`. Each branch is injected
        // into it; one still unknown waits (`Inject`).
        let nothing = |e: &Expr| match e {
            Expr::Lit {
                value: crate::ast::Literal::Undefined,
                ..
            } => Some(crate::types::Nothing::Undefined),
            Expr::Ident { name, .. } if name == "undefined" => {
                Some(crate::types::Nothing::Undefined)
            }
            Expr::Lit {
                value: crate::ast::Literal::Null,
                ..
            } => Some(crate::types::Nothing::Null),
            _ => None,
        };
        let optional = match (nothing(consequent), nothing(alternate)) {
            (None, Some(z)) => Some((z, &cons_type)),
            (Some(z), None) => Some((z, &alt_type)),
            _ => None,
        };
        if let Some((z, value)) = optional {
            let value = self.widen(span, value);
            // (Two nothings are one: `c ? null : f()` with `f()` null.)
            if self.zonk_head(&value) != z.ty() {
                let sum = Type::Maybe(z, Box::new(self.fresh_type_var()));
                self.subsume(span, &value, &sum)?;
                return Ok(self.zonk_head_into(sum));
            }
        }

        // Branches that disagree in type are merged into a union rather
        // than rejected — see InferState::join for details. The
        // joined result is then widened: `true ? 3 : 4` is `Number`,
        // not `3 | 4`. (TS does the same: branch joins are
        // synthesis-mode widening points unless the conditional is
        // contextually typed.)
        let joined = self.join(span, &cons_type, &alt_type)?;
        Ok(self.widen(span, &joined))
    }

    /// An expression statement whose value is dropped (any but the
    /// program's last, its completion value), as the Lean model checks it
    /// against `unknown` (`HasTypeS.drop`): the branches of a conditional
    /// or of `??` aren't joined, each is dropped in turn. The type says only
    /// whether it completes: `never` when no branch does.
    pub(in crate::infer) fn infer_discarded(
        &mut self,
        env: &TypeEnv,
        expr: &Expr,
    ) -> InferResult<Type> {
        let is_never = |t: &Type| matches!(t, Type::Union(m) if m.is_empty());
        let ty = match expr {
            Expr::Conditional {
                test,
                consequent,
                alternate,
                ..
            } => {
                let (cons_env, alt_env) = self.infer_branching_test(env, test)?;
                let cons = self.infer_discarded(&cons_env, consequent)?;
                let alt = self.infer_discarded(&alt_env, alternate)?;
                if is_never(&self.zonk_head(&cons)) && is_never(&self.zonk_head(&alt)) {
                    Ok(Type::never())
                } else {
                    Ok(Type::Undefined)
                }
            }
            Expr::NullishCoalesce { left, right, .. } => {
                let left_ty = self.infer_expr(env, left)?;
                self.strip_sum(left.span(), &left_ty)?;
                self.infer_discarded(env, right)?;
                Ok(Type::Undefined)
            }
            Expr::Sequence { expressions, .. } => {
                let mut ty = Type::Undefined;
                for e in expressions {
                    ty = self.infer_discarded(env, e)?;
                }
                Ok(ty)
            }
            _ => return self.infer_expr(env, expr),
        };
        if let Some(types) = self.expr_types.as_mut() {
            let span = expr.span();
            types.insert((span.start, span.end), Type::Undefined);
        }
        ty
    }

    /// Infer the type of a sequence expression.
    pub(in crate::infer) fn infer_sequence(
        &mut self,
        env: &TypeEnv,
        expressions: &[Expr],
        _span: Span,
    ) -> InferResult<Type> {
        let mut result = Type::Undefined;
        for expr in expressions {
            result = self.infer_expr(env, expr)?;
        }
        Ok(result)
    }

    /// If the discriminant of a switch has a finite, closed type (a
    /// union of literal types, or a single literal type), return the
    /// covered literals; used by switch-exhaustiveness analysis.
    ///
    /// We rely on phase-3 union elimination having already pushed
    /// member access through unions, so `shape.kind` on a discriminated
    /// union resolves to a literal union directly.
    fn resolve_finite_literal_set(
        &self,
        _discriminant: &Expr,
        disc_type: &Type,
    ) -> Option<Vec<crate::types::LitValue>> {
        let disc = super::super::narrow::resolve_for_narrowing(self, disc_type, &[]);
        literal_set_of_type(&disc)
    }

    /// Bind a list of `for`-init declarators into the loop env.
    fn bind_for_init_decls(
        &mut self,
        env: &TypeEnv,
        decls: &[VarDeclarator],
    ) -> InferResult<TypeEnv> {
        let mut new_env = env.clone();
        for decl in decls {
            // Widen like an ordinary `let`: the header variable is
            // mutable, so `let i = 0` must be `Number`, not the
            // singleton `0` (which `i++` or `a(i)` would then contradict).
            let var_type = if let Some(init_expr) = &decl.init {
                let init_type = self.infer_expr(&new_env, init_expr)?;
                self.widen(init_expr.span(), &init_type)
            } else {
                self.fresh_type_var()
            };
            // Record the type for this declaration
            self.record_decl_type(decl.span, var_type.clone());
            new_env = self.bind(
                &new_env,
                decl.span,
                &decl.name,
                TypeScheme::mono(var_type),
                Mutability::Mutable,
            )?;
        }
        Ok(new_env)
    }

    /// Handle an `if` statement.
    pub(in crate::infer) fn infer_stmt_if(
        &mut self,
        env: &TypeEnv,
        test: &Expr,
        consequent: &Stmt,
        alternate: &Option<Box<Stmt>>,
        span: Span,
    ) -> InferResult<(Type, TypeEnv)> {
        let (cons_env, alt_env, facts) = self.infer_branching_test_facts(env, test)?;
        let test_always_true = self.last_test_always_true;

        let (cons_type, _) = self.infer_stmt(&cons_env, consequent)?;

        // The alternate is the last arm of the chain, `else if (t) …` with
        // no `else` after it, naming a case of what this test compares
        // (see `infer_branching_test_facts`). Not if this test was always
        // true: then that arm can't run.
        let last_arm_test = match alternate.as_deref() {
            Some(Stmt::If {
                test: last,
                alternate: None,
                ..
            }) if !test_always_true
                && case_operand(last).is_some()
                && case_operand(last) == case_operand(test) =>
            {
                Some(last.span())
            }
            _ => None,
        };
        let outer_last_arm = std::mem::replace(&mut self.last_else_if_test, last_arm_test);
        let alt_result = alternate
            .as_deref()
            .map(|alt| self.infer_stmt(&alt_env, alt))
            .transpose();
        self.last_else_if_test = outer_last_arm;
        let alt_type = alt_result?.map(|(t, _)| t);

        // A statement's value isn't joined: only whether it completes
        // matters (`never` when neither branch does).
        let _ = span;
        let is_never = |t: &Type| matches!(t, Type::Union(m) if m.is_empty());
        let result = if let Some(alt_type) = alt_type {
            if is_never(&self.zonk_head(&cons_type)) && is_never(&self.zonk_head(&alt_type)) {
                Type::never()
            } else {
                Type::Undefined
            }
        } else {
            Type::Undefined
        };

        // When one branch always exits, what follows runs only after the
        // other, so that branch's facts still hold there (less those of
        // variables the test or that branch assigns):
        //
        //     if (node === null) return 0;
        //     return node.value;            // node is not null here
        let cons_exits = always_exits(consequent);
        let alt_exits = alternate.as_deref().is_some_and(always_exits);
        let mut after = match (cons_exits, alt_exits) {
            (true, false) => alt_env,
            (false, true) => cons_env,
            _ => env.clone(),
        };

        // Filling in a binding written once: `if (!x) { x = []; … }`.
        // After it, either the test was false (and `x` not written since)
        // or the branch ran to its end, past its write of `x` (the one
        // write: nothing writes `x` again but another run of it). So `x`
        // is what the test's false facts say, or what `e` always is,
        // from here on (see `after_sole_write`):
        //
        //     let x = m.get(k);           // Number[] | Undefined
        //     if (!x) { x = []; m.set(k, x); }
        //     x.push(1);                  // x: Number[]
        if alternate.is_none() && !cons_exits {
            for (path, fact) in &facts.when_false {
                let Path::Ident(name, at) = path else {
                    continue;
                };
                let Some((_, write)) = self.sole_write_in(consequent, name, *at) else {
                    continue;
                };
                let Some(written) = self.sole_write_narrowing(write) else {
                    continue;
                };
                let either = Narrowing::AnyOf(vec![fact.clone(), written]);
                after = narrow_from_declared(self, &after, name, *at, &either);
            }
        }

        Ok((result, after))
    }

    /// Handle a `while` statement.
    pub(in crate::infer) fn infer_stmt_while(
        &mut self,
        env: &TypeEnv,
        test: &Expr,
        body: &Stmt,
    ) -> InferResult<(Type, TypeEnv)> {
        // The body runs while the test holds, and without a `break` the
        // loop is left only when it doesn't. (Narrowed bindings are never
        // written, so a test that held stays true for the iteration.)
        let (mut body_env, exit_env, facts) = self.infer_branching_test_facts(env, test)?;
        // A binding written once, at the end of each iteration: `while
        // (m) { …m[1]…; m = re.exec(s); }`. Up to its write the body sees
        // what the test said: nothing writes it between the test and
        // there. Not in a closure (one made there could run after the
        // write), so only for a binding no closure mentions.
        for (path, fact) in &facts.when_true {
            let Path::Ident(name, at) = path else {
                continue;
            };
            if self.resolution.captured_at(*at, name)
                || self.sole_write_in(body, name, *at).is_none()
            {
                continue;
            }
            body_env = narrow_from_declared(self, &body_env, name, *at, fact);
        }
        self.infer_stmt(&body_env, body)?;
        let after = if breaks_out(body) {
            env.clone()
        } else {
            exit_env
        };
        Ok((Type::Undefined, after))
    }

    /// Handle a `do { } while` statement.
    pub(in crate::infer) fn infer_stmt_do_while(
        &mut self,
        env: &TypeEnv,
        body: &Stmt,
        test: &Expr,
    ) -> InferResult<(Type, TypeEnv)> {
        self.infer_stmt(env, body)?;
        let (_, exit_env) = self.infer_branching_test(env, test)?;
        let after = if breaks_out(body) {
            env.clone()
        } else {
            exit_env
        };
        Ok((Type::Undefined, after))
    }

    /// Handle a C-style `for` statement.
    pub(in crate::infer) fn infer_stmt_for(
        &mut self,
        env: &TypeEnv,
        init: &Option<ForInit>,
        test: &Option<Expr>,
        update: &Option<Expr>,
        body: &Stmt,
    ) -> InferResult<(Type, TypeEnv)> {
        let loop_env = if let Some(init) = init {
            match init {
                ForInit::VarDecl(decls) => self.bind_for_init_decls(env, decls)?,
                ForInit::Expr(expr) => {
                    self.infer_expr(env, expr)?;
                    env.clone()
                }
            }
        } else {
            env.clone()
        };
        // The body, and the update after it, run while the test holds,
        // as in the loop's `while` form.
        let (body_env, exit_env) = match test {
            Some(test) => {
                let (body_env, exit_env, facts) =
                    self.infer_branching_test_facts(&loop_env, test)?;
                // A binding written only by the update, `x = e` (`for (let
                // o = first(); o !== null; o = next(o))`): nothing writes it
                // between the test and the end of the body, and `e` is read
                // before the update writes it, so both see what the test
                // said. Not for a binding a closure mentions (one made in
                // the body could run after the write).
                let mut body_env = body_env;
                if let Some(update) = update {
                    for (path, fact) in &facts.when_true {
                        let Path::Ident(name, at) = path else {
                            continue;
                        };
                        if !self.resolution.captured_at(*at, name)
                            && self.is_sole_write(update, name, *at)
                        {
                            body_env = narrow_from_declared(self, &body_env, name, *at, fact);
                        }
                    }
                }
                (body_env, exit_env)
            }
            None => (loop_env.clone(), loop_env.clone()),
        };
        if let Some(update) = update {
            self.infer_expr(&body_env, update)?;
        }

        self.infer_stmt(&body_env, body)?;
        // After the loop, the test's false facts hold, unless the loop
        // can `break`. (A fact about the loop's own `let` stays with that
        // binding: the environment is keyed by declaration.)
        let after = if test.is_some() && !breaks_out(body) {
            exit_env.with_names_of(env)
        } else {
            env.clone()
        };
        Ok((Type::Undefined, after))
    }

    /// Handle a `for-in` statement.
    pub(in crate::infer) fn infer_stmt_for_in(
        &mut self,
        env: &TypeEnv,
        left: &ForInLhs,
        right: &Expr,
        body: &Stmt,
        span: Span,
    ) -> InferResult<(Type, TypeEnv)> {
        let _right_type = self.infer_expr(env, right)?;

        let loop_env = match left {
            ForInLhs::VarDecl(name, _, decl_span, _) => {
                // for-in iterates over string keys
                let var_type = Type::String;
                self.record_decl_type(*decl_span, var_type.clone());
                self.bind(
                    env,
                    *decl_span,
                    name,
                    TypeScheme::mono(var_type),
                    Mutability::Mutable,
                )?
            }
            ForInLhs::Expr(expr) => {
                let lhs_type = self.infer_expr(env, expr)?;
                self.subsume(span, &lhs_type, &Type::String)?;
                env.clone()
            }
        };

        self.infer_stmt(&loop_env, body)?;
        Ok((Type::Undefined, env.clone()))
    }

    /// Handle a `for-of` statement.
    pub(in crate::infer) fn infer_stmt_for_of(
        &mut self,
        env: &TypeEnv,
        left: &ForInLhs,
        right: &Expr,
        body: &Stmt,
        span: Span,
    ) -> InferResult<(Type, TypeEnv)> {
        let right_type = self.infer_expr(env, right)?;

        // The right side is iterated: an array, a string, a `Set`, …
        let elem_type = self.fresh_type_var();
        self.require_iterable(&right_type, &elem_type, right.span())?;

        let loop_env = match left {
            ForInLhs::VarDecl(name, _, decl_span, _) => {
                let var_type = self.zonk_head(&elem_type);
                self.record_decl_type(*decl_span, var_type.clone());
                self.bind(
                    env,
                    *decl_span,
                    name,
                    TypeScheme::mono(var_type),
                    Mutability::Mutable,
                )?
            }
            ForInLhs::Expr(expr) => {
                let lhs_type = self.infer_expr(env, expr)?;
                self.subsume(span, &lhs_type, &elem_type)?;
                env.clone()
            }
        };

        self.infer_stmt(&loop_env, body)?;
        Ok((Type::Undefined, env.clone()))
    }

    /// Handle a `try / catch / finally` statement.
    pub(in crate::infer) fn infer_stmt_try(
        &mut self,
        env: &TypeEnv,
        block: &Stmt,
        handler: &Option<CatchClause>,
        finalizer: &Option<Box<Stmt>>,
    ) -> InferResult<(Type, TypeEnv)> {
        // Names bound in the try-body stay in scope for the handler and for
        // code after the `try` — `var`/Python function-scoping, where a
        // partially-run body may have already bound them. Inferring the
        // body's statement list directly (rather than as a fresh-scope
        // `Block`) is what threads those bindings forward.
        let (try_type, body_env) = match block {
            Stmt::Block { body, .. } => self.infer_stmt_list(env, body)?,
            other => self.infer_stmt(env, other)?,
        };

        // The handler and the `finally` block can start anywhere in the
        // body, before any of its tests ran: they get the narrowings in
        // force before the `try`, which still hold (narrowed bindings are
        // never written).
        let unsure_env = body_env.with_narrowings_of(env);

        if let Some(catch) = handler {
            // Anything can be thrown: the caught value's type is rigid
            // (see `thrown_type`). The handler runs against the try-body's
            // environment.
            let param_type = self.thrown_type();
            let catch_env = self.bind(
                &unsure_env,
                catch.span,
                &catch.param,
                TypeScheme::mono(param_type),
                Mutability::Mutable,
            )?;
            self.infer_stmt(&catch_env, &catch.body)?;
        }

        if let Some(finally) = finalizer {
            self.infer_stmt(&unsure_env, finally)?;
        }

        // After a handler, what follows may have come through it. (A
        // `finally` alone runs after the body completed, so the body's
        // narrowings still hold.)
        let after = if handler.is_some() {
            unsure_env
        } else {
            body_env
        };
        Ok((try_type, after))
    }

    /// Handle a `switch` statement.
    pub(in crate::infer) fn infer_stmt_switch(
        &mut self,
        env: &TypeEnv,
        discriminant: &Expr,
        cases: &[SwitchCase],
        span: Span,
    ) -> InferResult<(Type, TypeEnv)> {
        let disc_type = self.infer_expr(env, discriminant)?;

        // The path the switch is dispatching on (if it's an
        // identifier or member chain). Used to narrow each case
        // body's env. Falls back to no narrowing for switches on
        // arbitrary expressions.
        let disc_path = super::super::narrow::path_from_expr(discriminant);

        let mut covered_literals: Vec<crate::types::LitValue> = Vec::new();
        let mut has_default = false;

        // `default:` is taken when no case's value is the discriminant's
        // (every case test is evaluated first, wherever `default` stands):
        // each case of a singleton type is ruled out there.
        let default_facts: Vec<Narrowing> = cases
            .iter()
            .filter_map(|c| c.test.as_ref())
            .filter_map(|t| self.singleton_operand(env, t).map(Narrowing::IsNot))
            .collect();

        for (i, case) in cases.iter().enumerate() {
            let mut narrowing = None;
            if let Some(test) = &case.test {
                let test_type = self.infer_expr(env, test)?;
                // Symmetric "comparable" check, like `===`: the case
                // test value is matched against the discriminator at
                // runtime, so either may subsume the other. A number
                // literal case on a `Number` discriminant compares as a
                // number, as with `<`.
                if self.is_numeric(&disc_type) || self.is_numeric(&test_type) {
                    self.require_num(span, &disc_type)?;
                    self.require_num(span, &test_type)?;
                } else {
                    self.subsume_either(span, &disc_type, &test_type)?;
                }
                if let Some(lit) = super::super::narrow::literal_value_of(test) {
                    covered_literals.push(lit);
                }
                // `case e:` matches by `===`: a case of a singleton type
                // narrows the discriminant's path.
                narrowing = self.singleton_operand(env, test).map(Narrowing::Is);
            } else {
                has_default = true;
            }
            // A case reached by falling through from the one before gets
            // none of its own facts.
            let falls_into = i > 0 && !cases[i - 1].consequent.iter().any(always_exits);
            let case_env = match (falls_into, disc_path.as_ref(), narrowing) {
                (false, Some(path), Some(n)) => apply_narrowing(self, env, path, &n),
                (false, Some(path), None) if case.test.is_none() => default_facts
                    .iter()
                    .fold(env.clone(), |e, n| apply_narrowing(self, &e, path, n)),
                _ => env.clone(),
            };

            let mut stmt_env = case_env;
            for stmt in &case.consequent {
                stmt_env = self.infer_stmt(&stmt_env, stmt)?.1;
            }
        }

        // Phase 6 — exhaustiveness: if the discriminant resolves
        // to a closed union of literal types (after narrowing
        // through subst, which also walks through the path), and
        // the switch has no default, every literal in the union
        // must be covered by some case test. Otherwise we warn.
        // Suppressed when `config.exhaustiveness_warnings` is off.
        // A switch with a `default`, or whose cases cover every value of a
        // finite discriminant, always takes some case; whether it then
        // completes is up to the cases (`definitely_returns`).
        let missing: Option<Vec<crate::types::LitValue>> = if has_default {
            Some(Vec::new())
        } else {
            self.resolve_finite_literal_set(discriminant, &disc_type)
                .map(|domain| {
                    domain
                        .into_iter()
                        .filter(|d| !covered_literals.contains(d))
                        .collect()
                })
        };
        if missing.as_ref().is_some_and(|m| m.is_empty()) {
            self.exhaustive_switches.insert(span);
        }
        if !has_default && self.config.exhaustiveness_warnings {
            if let Some(missing) = &missing {
                if !missing.is_empty() {
                    let names: Vec<String> = missing.iter().map(format_literal).collect();
                    self.warn(
                        span,
                        format!(
                            "non-exhaustive switch: missing case(s) for {}",
                            names.join(", ")
                        ),
                    );
                }
            }
        }

        Ok((Type::Undefined, env.clone()))
    }
}
