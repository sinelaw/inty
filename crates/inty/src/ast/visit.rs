//! A walk over every expression of a program.
//!
//! Every variant is matched by name, with no catch-all, so a node added to
//! the AST doesn't compile until the walk visits what it holds.

use super::{
    ChainSegment, ExportDecl, Expr, ForInLhs, ForInit, Param, PropDef, Stmt, VarDeclarator, VarKind,
};

/// Call `f` on every expression in `stmts`, outer before inner, in
/// source order.
pub fn each_expr<'a>(stmts: &'a [Stmt], f: &mut impl FnMut(&'a Expr)) {
    for stmt in stmts {
        stmt_exprs(stmt, f);
    }
}

fn stmt_exprs<'a>(stmt: &'a Stmt, f: &mut impl FnMut(&'a Expr)) {
    match stmt {
        Stmt::Block { body, .. } => each_expr(body, f),
        Stmt::Expr { expression, .. } => expr(expression, f),
        Stmt::Var { declarations, .. } => declarators(declarations, f),
        Stmt::Export { declaration, .. } => match declaration {
            ExportDecl::Var { declarations, .. } => declarators(declarations, f),
            ExportDecl::Function { params, body, .. } => function(params, body, f),
            ExportDecl::Default { value, .. } => expr(value, f),
            ExportDecl::List { .. } | ExportDecl::From { .. } => {}
        },
        Stmt::If {
            test,
            consequent,
            alternate,
            ..
        } => {
            expr(test, f);
            stmt_exprs(consequent, f);
            if let Some(alternate) = alternate {
                stmt_exprs(alternate, f);
            }
        }
        Stmt::While { test, body, .. } => {
            expr(test, f);
            stmt_exprs(body, f);
        }
        Stmt::DoWhile { body, test, .. } => {
            stmt_exprs(body, f);
            expr(test, f);
        }
        Stmt::For {
            init,
            test,
            update,
            body,
            ..
        } => {
            match init {
                Some(ForInit::VarDecl(decls)) => declarators(decls, f),
                Some(ForInit::Expr(e)) => expr(e, f),
                None => {}
            }
            test.iter().chain(update).for_each(|e| expr(e, f));
            stmt_exprs(body, f);
        }
        Stmt::ForIn {
            left, right, body, ..
        }
        | Stmt::ForOf {
            left, right, body, ..
        } => {
            match left {
                ForInLhs::Expr(e) => expr(e, f),
                ForInLhs::VarDecl(..) => {}
            }
            expr(right, f);
            stmt_exprs(body, f);
        }
        Stmt::Return { argument, .. } => argument.iter().for_each(|e| expr(e, f)),
        Stmt::Throw { argument, .. } => expr(argument, f),
        Stmt::Try {
            block,
            handler,
            finalizer,
            ..
        } => {
            stmt_exprs(block, f);
            if let Some(handler) = handler {
                stmt_exprs(&handler.body, f);
            }
            if let Some(finalizer) = finalizer {
                stmt_exprs(finalizer, f);
            }
        }
        Stmt::Switch {
            discriminant,
            cases,
            ..
        } => {
            expr(discriminant, f);
            for case in cases {
                case.test.iter().for_each(|e| expr(e, f));
                each_expr(&case.consequent, f);
            }
        }
        Stmt::Labeled { body, .. } => stmt_exprs(body, f),
        Stmt::FunctionDecl { params, body, .. } => function(params, body, f),
        Stmt::Import { .. } | Stmt::Empty { .. } | Stmt::Break { .. } | Stmt::Continue { .. } => {}
    }
}

fn declarators<'a>(decls: &'a [VarDeclarator], f: &mut impl FnMut(&'a Expr)) {
    for d in decls {
        d.init.iter().for_each(|e| expr(e, f));
    }
}

fn function<'a>(params: &'a [Param], body: &'a Stmt, f: &mut impl FnMut(&'a Expr)) {
    for p in params {
        p.default.iter().for_each(|e| expr(e, f));
    }
    stmt_exprs(body, f);
}

fn expr<'a>(e: &'a Expr, f: &mut impl FnMut(&'a Expr)) {
    f(e);
    match e {
        Expr::Lit { .. } | Expr::Ident { .. } | Expr::This { .. } | Expr::NewTarget { .. } => {}
        Expr::Array { elements, .. } => elements.iter().flatten().for_each(|e| expr(e, f)),
        Expr::Tuple { elements, .. } => elements.iter().for_each(|e| expr(e, f)),
        Expr::Object { properties, .. } => {
            for p in properties {
                match p {
                    PropDef::Property { value, .. } => expr(value, f),
                    PropDef::Getter { body, .. } | PropDef::Setter { body, .. } => {
                        stmt_exprs(body, f)
                    }
                    PropDef::Method { params, body, .. } => function(params, body, f),
                    PropDef::Spread { argument, .. } => expr(argument, f),
                }
            }
        }
        Expr::Function { params, body, .. } => function(params, body, f),
        Expr::Member { object, .. } => expr(object, f),
        Expr::ComputedMember {
            object, property, ..
        } => {
            expr(object, f);
            expr(property, f);
        }
        Expr::Call {
            callee,
            arguments,
            keywords,
            ..
        } => {
            expr(callee, f);
            arguments.iter().for_each(|e| expr(e, f));
            keywords.iter().for_each(|(_, e)| expr(e, f));
        }
        Expr::New {
            callee, arguments, ..
        } => {
            expr(callee, f);
            arguments.iter().for_each(|e| expr(e, f));
        }
        Expr::Unary { argument, .. }
        | Expr::Spread { argument, .. }
        | Expr::RestArray {
            source: argument, ..
        }
        | Expr::RestRow {
            source: argument, ..
        } => expr(argument, f),
        Expr::Binary { left, right, .. }
        | Expr::Assign { left, right, .. }
        | Expr::NullishCoalesce { left, right, .. } => {
            expr(left, f);
            expr(right, f);
        }
        Expr::Conditional {
            test,
            consequent,
            alternate,
            ..
        } => {
            expr(test, f);
            expr(consequent, f);
            expr(alternate, f);
        }
        Expr::OptionalChain { head, segments, .. } => {
            expr(head, f);
            for segment in segments {
                match segment {
                    ChainSegment::Computed { property, .. } => expr(property, f),
                    ChainSegment::Call { arguments, .. } => {
                        arguments.iter().for_each(|e| expr(e, f))
                    }
                    ChainSegment::Member { .. } => {}
                }
            }
        }
        Expr::Sequence { expressions, .. } | Expr::TemplateLiteral { expressions, .. } => {
            expressions.iter().for_each(|e| expr(e, f))
        }
    }
}

/// Whether a class in `stmts` has a constructor whose arrow functions read
/// a field before the instance is complete (see
/// [`crate::types::SHARED_FIELD`]).
pub fn shares_field(stmts: &[Stmt]) -> Option<crate::span::Span> {
    let mut found = None;
    each_expr(stmts, &mut |e| {
        if let Expr::Ident { name, span } = e {
            if name.starts_with(crate::types::SHARED_FIELD) {
                found.get_or_insert(*span);
            }
        }
    });
    found
}

/// Call `f` on every `this` in `stmt` that is the enclosing function's:
/// those of nested arrow functions too, not of another function, a method
/// or a class, which have their own.
pub fn own_this(stmt: &mut Stmt, f: &mut impl FnMut(&mut Expr)) {
    match stmt {
        Stmt::Block { body, .. } => body.iter_mut().for_each(|s| own_this(s, f)),
        Stmt::Expr { expression, .. } => own_this_in_expr(expression, f),
        Stmt::Var { declarations, .. } => own_this_in_decls(declarations, f),
        Stmt::If {
            test,
            consequent,
            alternate,
            ..
        } => {
            own_this_in_expr(test, f);
            own_this(consequent, f);
            if let Some(alternate) = alternate {
                own_this(alternate, f);
            }
        }
        Stmt::While { test, body, .. } => {
            own_this_in_expr(test, f);
            own_this(body, f);
        }
        Stmt::DoWhile { body, test, .. } => {
            own_this(body, f);
            own_this_in_expr(test, f);
        }
        Stmt::For {
            init,
            test,
            update,
            body,
            ..
        } => {
            match init {
                Some(ForInit::VarDecl(decls)) => own_this_in_decls(decls, f),
                Some(ForInit::Expr(e)) => own_this_in_expr(e, f),
                None => {}
            }
            for e in test.iter_mut().chain(update) {
                own_this_in_expr(e, f);
            }
            own_this(body, f);
        }
        Stmt::ForIn {
            left, right, body, ..
        }
        | Stmt::ForOf {
            left, right, body, ..
        } => {
            match left {
                ForInLhs::Expr(e) => own_this_in_expr(e, f),
                ForInLhs::VarDecl(..) => {}
            }
            own_this_in_expr(right, f);
            own_this(body, f);
        }
        Stmt::Return { argument, .. } => {
            if let Some(e) = argument {
                own_this_in_expr(e, f);
            }
        }
        Stmt::Throw { argument, .. } => own_this_in_expr(argument, f),
        Stmt::Try {
            block,
            handler,
            finalizer,
            ..
        } => {
            own_this(block, f);
            if let Some(handler) = handler {
                own_this(&mut handler.body, f);
            }
            if let Some(finalizer) = finalizer {
                own_this(finalizer, f);
            }
        }
        Stmt::Switch {
            discriminant,
            cases,
            ..
        } => {
            own_this_in_expr(discriminant, f);
            for case in cases {
                if let Some(e) = &mut case.test {
                    own_this_in_expr(e, f);
                }
                case.consequent.iter_mut().for_each(|s| own_this(s, f));
            }
        }
        Stmt::Labeled { body, .. } => own_this(body, f),
        // A function's (and a class's) `this` is its own; an import or an
        // export is at the top level, outside any function.
        Stmt::FunctionDecl { .. }
        | Stmt::Export { .. }
        | Stmt::Import { .. }
        | Stmt::Empty { .. }
        | Stmt::Break { .. }
        | Stmt::Continue { .. } => {}
    }
}

fn own_this_in_decls(decls: &mut [VarDeclarator], f: &mut impl FnMut(&mut Expr)) {
    for d in decls {
        if let Some(e) = &mut d.init {
            own_this_in_expr(e, f);
        }
    }
}

/// [`own_this`], for an expression.
pub fn own_this_in_expr(e: &mut Expr, f: &mut impl FnMut(&mut Expr)) {
    match e {
        Expr::This { .. } => f(e),
        Expr::Lit { .. } | Expr::Ident { .. } | Expr::NewTarget { .. } => {}
        Expr::Array { elements, .. } => {
            for e in elements.iter_mut().flatten() {
                own_this_in_expr(e, f);
            }
        }
        Expr::Tuple { elements, .. } => elements.iter_mut().for_each(|e| own_this_in_expr(e, f)),
        Expr::Object { properties, .. } => {
            for p in properties {
                match p {
                    PropDef::Property { value, .. } => own_this_in_expr(value, f),
                    PropDef::Spread { argument, .. } => own_this_in_expr(argument, f),
                    PropDef::Method { .. } | PropDef::Getter { .. } | PropDef::Setter { .. } => {}
                }
            }
        }
        Expr::Function {
            arrow,
            params,
            body,
            ..
        } => {
            if *arrow {
                for e in params.iter_mut().filter_map(|p| p.default.as_mut()) {
                    own_this_in_expr(e, f);
                }
                own_this(body, f);
            }
        }
        Expr::Member { object, .. } => own_this_in_expr(object, f),
        Expr::ComputedMember {
            object, property, ..
        } => {
            own_this_in_expr(object, f);
            own_this_in_expr(property, f);
        }
        Expr::Call {
            callee,
            arguments,
            keywords,
            ..
        } => {
            own_this_in_expr(callee, f);
            arguments.iter_mut().for_each(|e| own_this_in_expr(e, f));
            for (_, e) in keywords {
                own_this_in_expr(e, f);
            }
        }
        Expr::New {
            callee, arguments, ..
        } => {
            own_this_in_expr(callee, f);
            arguments.iter_mut().for_each(|e| own_this_in_expr(e, f));
        }
        Expr::Unary { argument, .. }
        | Expr::Spread { argument, .. }
        | Expr::RestArray {
            source: argument, ..
        }
        | Expr::RestRow {
            source: argument, ..
        } => own_this_in_expr(argument, f),
        Expr::Binary { left, right, .. }
        | Expr::Assign { left, right, .. }
        | Expr::NullishCoalesce { left, right, .. } => {
            own_this_in_expr(left, f);
            own_this_in_expr(right, f);
        }
        Expr::Conditional {
            test,
            consequent,
            alternate,
            ..
        } => {
            own_this_in_expr(test, f);
            own_this_in_expr(consequent, f);
            own_this_in_expr(alternate, f);
        }
        Expr::OptionalChain { head, segments, .. } => {
            own_this_in_expr(head, f);
            for segment in segments {
                match segment {
                    ChainSegment::Computed { property, .. } => own_this_in_expr(property, f),
                    ChainSegment::Call { arguments, .. } => {
                        arguments.iter_mut().for_each(|e| own_this_in_expr(e, f))
                    }
                    ChainSegment::Member { .. } => {}
                }
            }
        }
        Expr::Sequence { expressions, .. } | Expr::TemplateLiteral { expressions, .. } => {
            expressions.iter_mut().for_each(|e| own_this_in_expr(e, f))
        }
    }
}

/// Whether a function of `params` and `body` uses its own `this`.
pub fn has_own_this(params: &[Param], body: &Stmt) -> bool {
    let mut found = false;
    let mut find = |_: &mut Expr| found = true;
    for d in params.iter().filter_map(|p| p.default.as_ref()) {
        own_this_in_expr(&mut d.clone(), &mut find);
    }
    own_this(&mut body.clone(), &mut find);
    found
}

/// The first `return` in `stmt` that is the enclosing function's (not one
/// of a function nested in it).
pub fn own_return(stmt: &Stmt) -> Option<&Stmt> {
    find_return(stmt, &|_| true)
}

/// What the first `return e;` in `stmt` of the enclosing function's gives,
/// if one gives a value.
pub fn own_return_value(stmt: &Stmt) -> Option<&Expr> {
    match find_return(stmt, &|argument| argument.is_some())? {
        Stmt::Return { argument, .. } => argument.as_ref(),
        _ => None,
    }
}

fn find_return<'a>(stmt: &'a Stmt, want: &impl Fn(&Option<Expr>) -> bool) -> Option<&'a Stmt> {
    let own_return = |s: &'a Stmt| find_return(s, want);
    match stmt {
        Stmt::Return { argument, .. } => want(argument).then_some(stmt),
        Stmt::Block { body, .. } => body.iter().find_map(own_return),
        Stmt::If {
            consequent,
            alternate,
            ..
        } => own_return(consequent).or_else(|| alternate.as_deref().and_then(own_return)),
        Stmt::While { body, .. }
        | Stmt::DoWhile { body, .. }
        | Stmt::For { body, .. }
        | Stmt::ForIn { body, .. }
        | Stmt::ForOf { body, .. }
        | Stmt::Labeled { body, .. } => own_return(body),
        Stmt::Try {
            block,
            handler,
            finalizer,
            ..
        } => own_return(block)
            .or_else(|| handler.as_ref().and_then(|h| own_return(&h.body)))
            .or_else(|| finalizer.as_deref().and_then(own_return)),
        Stmt::Switch { cases, .. } => cases
            .iter()
            .flat_map(|c| &c.consequent)
            .find_map(own_return),
        Stmt::Expr { .. }
        | Stmt::Var { .. }
        | Stmt::Throw { .. }
        | Stmt::FunctionDecl { .. }
        | Stmt::Export { .. }
        | Stmt::Import { .. }
        | Stmt::Empty { .. }
        | Stmt::Break { .. }
        | Stmt::Continue { .. } => None,
    }
}

/// Add to `names` those the `var`s in `stmt` declare in the enclosing
/// function: `stmt`'s own, and those of the blocks, branches and loops in
/// it, not of a function nested in it.
pub fn nested_vars(stmt: &Stmt, names: &mut Vec<String>) {
    let declared = |decls: &[VarDeclarator], names: &mut Vec<String>| {
        let vars = decls.iter().filter(|d| matches!(d.kind, VarKind::Var));
        names.extend(vars.map(|d| d.name.clone()));
    };
    match stmt {
        Stmt::Var { declarations, .. } => declared(declarations, names),
        Stmt::Block { body, .. } => body.iter().for_each(|s| nested_vars(s, names)),
        Stmt::If {
            consequent,
            alternate,
            ..
        } => {
            nested_vars(consequent, names);
            if let Some(alternate) = alternate {
                nested_vars(alternate, names);
            }
        }
        Stmt::While { body, .. } | Stmt::DoWhile { body, .. } | Stmt::Labeled { body, .. } => {
            nested_vars(body, names)
        }
        Stmt::For { init, body, .. } => {
            if let Some(ForInit::VarDecl(decls)) = init {
                declared(decls, names);
            }
            nested_vars(body, names);
        }
        Stmt::ForIn { left, body, .. } | Stmt::ForOf { left, body, .. } => {
            if let ForInLhs::VarDecl(name, _, _, VarKind::Var) = left {
                names.push(name.clone());
            }
            nested_vars(body, names);
        }
        Stmt::Try {
            block,
            handler,
            finalizer,
            ..
        } => {
            nested_vars(block, names);
            if let Some(handler) = handler {
                nested_vars(&handler.body, names);
            }
            if let Some(finalizer) = finalizer {
                nested_vars(finalizer, names);
            }
        }
        Stmt::Switch { cases, .. } => cases
            .iter()
            .flat_map(|c| &c.consequent)
            .for_each(|s| nested_vars(s, names)),
        Stmt::Expr { .. }
        | Stmt::Return { .. }
        | Stmt::Throw { .. }
        | Stmt::FunctionDecl { .. }
        | Stmt::Export { .. }
        | Stmt::Import { .. }
        | Stmt::Empty { .. }
        | Stmt::Break { .. }
        | Stmt::Continue { .. } => {}
    }
}
