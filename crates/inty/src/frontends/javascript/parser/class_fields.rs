//! `this` in a class's field initialisers and constructor.
//!
//! A class lowers to a factory returning an object literal, so its fields
//! are set before the instance exists. JavaScript sets them one by one on
//! the instance, and an initialiser can see the instance through `this`:
//! a field set later still reads `undefined`, and a method called there
//! may read such a field. So inty takes `this` in an initialiser (or in
//! the value of a constructor's `this.f = …`) only as `this.f`, a read of
//! a field set before it, and reads the value that field was set to,
//! which the lowering keeps in a local. An initialiser that is a whole
//! arrow function (`f = () => this.n`) runs later, on the finished
//! instance, so it is lowered to a method whose `this` is the instance.
//! Any other arrow function may run at once (`xs.map(i => this.n * i)`) or
//! after the instance is complete, when the field may have been stored to.
//! So it too may only read a field, and one that no later line sets (to
//! another type, maybe): it reads a property of an object the lowering
//! makes of the field's value, whose type is the instance's own field's
//! (see [`Scope`]).
//! So do the constructor's statements after its last `this.f = …` line:
//! every field is set by then, so there `this` is any object
//! ([`on_instance`]).

use std::cell::RefCell;

use crate::fxhash::HashMap;

use crate::ast::*;
use crate::error::{ParseError, Result};
use crate::span::Span;

/// The key, in the fields set so far, that says the class extends a base
/// whose instance holds the fields it hasn't set (see [`rewrite`]).
pub(super) const BASE_FIELDS: &str = "\x04base\x04";

/// What `this` may be read for where a field initialiser or a statement of
/// the constructor stands.
#[derive(Default)]
pub(super) struct Scope {
    /// The fields set so far (and a derived class's members).
    pub set: HashMap<String, SetField>,
    /// The number of field settings that ran before.
    pub at: usize,
    /// The last setting of each field.
    pub last_set: HashMap<String, usize>,
    /// Whether an arrow function here may read a field (see
    /// [`crate::types::SHARED_FIELD`]).
    pub closures: bool,
    /// The fields arrow functions read, to be shared (in order).
    pub shared: RefCell<Vec<String>>,
}

/// A field already set while a class's fields are set.
pub(super) enum SetField {
    /// Set to a value, kept in this local.
    Value(String),
    /// Set to an arrow function (a method of the instance). Reading it
    /// would be calling it with the instance as `this` or passing it on
    /// before the instance is complete, so it isn't read.
    Arrow,
    /// A method or getter of a derived class (one of a class that doesn't
    /// extend is never set). It would run on the incomplete instance.
    Member,
}

fn unsupported(class: &str, what: &str, span: Span) -> crate::error::IntyError {
    ParseError::Unsupported {
        feature: format!(
            "{} in a field initialiser or constructor of class `{}` (there `this` may \
             only read a field set before, as `this.field`; JavaScript would run it on \
             an instance whose later fields aren't set yet)",
            what, class
        ),
        span,
    }
    .into()
}

/// The local holding field `field` for the arrow functions that read it.
pub(super) fn shared_local(field: &str) -> String {
    format!("{}{field}", crate::types::SHARED_FIELD)
}

/// A read of `field` as the arrow functions read it.
pub(super) fn shared_field(field: &str, span: Span) -> Expr {
    Expr::Member {
        object: Box::new(Expr::Ident {
            name: shared_local(field),
            // Zero-width: no position in the source is it.
            span: Span::new(span.end, span.end),
        }),
        property: field.to_string(),
        span,
    }
}

fn is_this(e: &Expr) -> bool {
    matches!(e, Expr::This { .. })
}

/// Whether `e` stores to or deletes a property of `this` (`this.f = …`,
/// `this.f++`, `delete this[k]`).
fn is_this_place(e: &Expr) -> bool {
    match e {
        Expr::Member { object, .. } | Expr::ComputedMember { object, .. } => is_this(object),
        _ => false,
    }
}

/// Rewrite every `this.f` in `expr` to the local holding `f`'s value,
/// rejecting any other use of `this`.
pub(super) fn rewrite(expr: &mut Expr, fields: &Scope, class: &str) -> Result<()> {
    rewrite_in(expr, fields, class, false)
}

/// [`rewrite`], `closure`: inside an arrow function.
fn rewrite_in(expr: &mut Expr, fields: &Scope, class: &str, closure: bool) -> Result<()> {
    let span = expr.span();
    let rewrite = |e: &mut Expr, fields: &Scope, class: &str| rewrite_in(e, fields, class, closure);
    match expr {
        Expr::This { span } => Err(unsupported(class, "`this` other than `this.field`", *span)),
        Expr::Member {
            object, property, ..
        } if is_this(object) => match fields.set.get(property.as_str()) {
            Some(SetField::Value(_)) if closure => {
                if fields.last_set.get(property.as_str()) >= Some(&fields.at) {
                    return Err(unsupported(
                        class,
                        &format!(
                            "a function reading `this.{property}`, which a later line sets again,"
                        ),
                        span,
                    ));
                }
                let mut shared = fields.shared.borrow_mut();
                if !shared.contains(property) {
                    shared.push(property.clone());
                }
                *expr = shared_field(property, span);
                Ok(())
            }
            Some(SetField::Value(local)) => {
                *expr = Expr::Ident {
                    name: local.clone(),
                    span,
                };
                Ok(())
            }
            Some(SetField::Arrow) => Err(unsupported(
                class,
                &format!("reading the arrow-function field `this.{}`", property),
                span,
            )),
            Some(SetField::Member) => Err(unsupported(
                class,
                &format!(
                    "reading `this.{}`, a method or getter of the class",
                    property
                ),
                span,
            )),
            // A derived class (see `crate::types::EXTEND_BASE`): a field
            // it hasn't set is read off the base's instance, which `super(…)`
            // made (the same object at run time). One the base hasn't is
            // reported by inference.
            None if fields.set.contains_key(BASE_FIELDS) => {
                let property = property.clone();
                *expr = Expr::Member {
                    object: Box::new(Expr::Ident {
                        name: crate::types::SUPER_LOCAL.to_string(),
                        // Zero-width: no position in the source is it.
                        span: Span::new(span.end, span.end),
                    }),
                    property,
                    span,
                };
                Ok(())
            }
            None => Err(unsupported(
                class,
                &format!(
                    "reading `this.{}`, which isn't a field set before (a later field, a \
                     method or a getter)",
                    property
                ),
                span,
            )),
        },
        Expr::Lit { .. } | Expr::Ident { .. } | Expr::NewTarget { .. } => Ok(()),
        Expr::Array { elements, .. } => {
            for e in elements.iter_mut().flatten() {
                rewrite(e, fields, class)?;
            }
            Ok(())
        }
        Expr::Tuple { elements, .. }
        | Expr::Sequence {
            expressions: elements,
            ..
        }
        | Expr::TemplateLiteral {
            expressions: elements,
            ..
        } => {
            for e in elements {
                rewrite(e, fields, class)?;
            }
            Ok(())
        }
        Expr::Object { properties, .. } => {
            for p in properties {
                match p {
                    PropDef::Property { value, .. } => rewrite(value, fields, class)?,
                    PropDef::Spread { argument, .. } => rewrite(argument, fields, class)?,
                    // An object literal's method or accessor has the
                    // literal as its `this`.
                    PropDef::Method { .. } | PropDef::Getter { .. } | PropDef::Setter { .. } => {}
                }
            }
            Ok(())
        }
        Expr::Function { .. } if !crate::ast::free_idents::mentions_this(expr) => Ok(()),
        // An arrow function's `this` is the instance.
        Expr::Function {
            arrow: true,
            params,
            body,
            ..
        } if fields.closures => {
            for d in params.iter_mut().filter_map(|p| p.default.as_mut()) {
                rewrite_in(d, fields, class, true)?;
            }
            rewrite_stmt_in(body, fields, class, true)
        }
        Expr::Function { .. } => Err(unsupported(class, "`this` inside a function", span)),
        Expr::Member { object, .. } => rewrite(object, fields, class),
        Expr::ComputedMember {
            object, property, ..
        } => {
            if is_this(object) {
                return Err(unsupported(class, "`this[…]`", span));
            }
            rewrite(object, fields, class)?;
            rewrite(property, fields, class)
        }
        Expr::Call {
            callee,
            arguments,
            keywords,
            ..
        } => {
            if is_this_place(callee) {
                return Err(unsupported(class, "calling a method of `this`", span));
            }
            rewrite(callee, fields, class)?;
            for a in arguments {
                rewrite(a, fields, class)?;
            }
            for (_, a) in keywords {
                rewrite(a, fields, class)?;
            }
            Ok(())
        }
        Expr::New {
            callee, arguments, ..
        } => {
            rewrite(callee, fields, class)?;
            for a in arguments {
                rewrite(a, fields, class)?;
            }
            Ok(())
        }
        Expr::Unary { op, argument, .. } => {
            let writes = matches!(
                op,
                UnaryOp::PreInc
                    | UnaryOp::PreDec
                    | UnaryOp::PostInc
                    | UnaryOp::PostDec
                    | UnaryOp::Delete
            );
            if writes && is_this_place(argument) {
                return Err(unsupported(class, "changing a field of `this`", span));
            }
            rewrite(argument, fields, class)
        }
        Expr::Assign { left, right, .. } => {
            if is_this_place(left) || is_this_pattern(left) {
                return Err(unsupported(
                    class,
                    "storing to a field of `this` inside an expression",
                    span,
                ));
            }
            rewrite(left, fields, class)?;
            rewrite(right, fields, class)
        }
        Expr::Binary { left, right, .. } | Expr::NullishCoalesce { left, right, .. } => {
            rewrite(left, fields, class)?;
            rewrite(right, fields, class)
        }
        Expr::Conditional {
            test,
            consequent,
            alternate,
            ..
        } => {
            rewrite(test, fields, class)?;
            rewrite(consequent, fields, class)?;
            rewrite(alternate, fields, class)
        }
        Expr::OptionalChain { head, segments, .. } => {
            if is_this_place(head) && matches!(segments.first(), Some(ChainSegment::Call { .. })) {
                return Err(unsupported(class, "calling a method of `this`", span));
            }
            rewrite(head, fields, class)?;
            for seg in segments {
                match seg {
                    ChainSegment::Member { .. } => {}
                    ChainSegment::Computed { property, .. } => rewrite(property, fields, class)?,
                    ChainSegment::Call { arguments, .. } => {
                        for a in arguments {
                            rewrite(a, fields, class)?;
                        }
                    }
                }
            }
            Ok(())
        }
        Expr::Spread { argument, .. } => rewrite(argument, fields, class),
        Expr::RestArray { source, .. } | Expr::RestRow { source, .. } => {
            rewrite(source, fields, class)
        }
    }
}

/// Rewrite every `this.f` in a constructor statement, as [`rewrite`] does
/// for an expression. The statement runs between the fields set before it
/// and those set after: it may read the first (as `this.f`) but not set a
/// field itself (only a `this.f = …` line of its own does), and it may
/// not `return`, which would leave the instance unbuilt.
pub(super) fn rewrite_stmt(stmt: &mut Stmt, fields: &Scope, class: &str) -> Result<()> {
    rewrite_stmt_in(stmt, fields, class, false)
}

/// [`rewrite_stmt`], `closure`: inside an arrow function, which may
/// `return`.
fn rewrite_stmt_in(stmt: &mut Stmt, fields: &Scope, class: &str, closure: bool) -> Result<()> {
    let rewrite = |e: &mut Expr, fields: &Scope, class: &str| rewrite_in(e, fields, class, closure);
    let rewrite_stmt =
        |s: &mut Stmt, fields: &Scope, class: &str| rewrite_stmt_in(s, fields, class, closure);
    let each = |stmts: &mut [Stmt]| -> Result<()> {
        for s in stmts {
            rewrite_stmt(s, fields, class)?;
        }
        Ok(())
    };
    match stmt {
        Stmt::Block { body, .. } => each(body),
        Stmt::Empty { .. } | Stmt::Break { .. } | Stmt::Continue { .. } => Ok(()),
        Stmt::Expr { expression, .. }
        | Stmt::Throw {
            argument: expression,
            ..
        } => rewrite(expression, fields, class),
        Stmt::Var { declarations, .. } => {
            for d in declarations {
                if let Some(init) = &mut d.init {
                    rewrite(init, fields, class)?;
                }
            }
            Ok(())
        }
        Stmt::If {
            test,
            consequent,
            alternate,
            ..
        } => {
            rewrite(test, fields, class)?;
            rewrite_stmt(consequent, fields, class)?;
            match alternate {
                Some(a) => rewrite_stmt(a, fields, class),
                None => Ok(()),
            }
        }
        Stmt::While { test, body, .. } | Stmt::DoWhile { body, test, .. } => {
            rewrite(test, fields, class)?;
            rewrite_stmt(body, fields, class)
        }
        Stmt::For {
            init,
            test,
            update,
            body,
            ..
        } => {
            match init {
                Some(ForInit::VarDecl(decls)) => {
                    for d in decls {
                        if let Some(init) = &mut d.init {
                            rewrite(init, fields, class)?;
                        }
                    }
                }
                Some(ForInit::Expr(e)) => rewrite(e, fields, class)?,
                None => {}
            }
            for e in [test, update].into_iter().flatten() {
                rewrite(e, fields, class)?;
            }
            rewrite_stmt(body, fields, class)
        }
        Stmt::ForIn {
            left, right, body, ..
        }
        | Stmt::ForOf {
            left, right, body, ..
        } => {
            if let ForInLhs::Expr(e) = left {
                if is_this_place(e) || is_this_pattern(e) {
                    return Err(unsupported(class, "storing to a field of `this`", e.span()));
                }
                rewrite(e, fields, class)?;
            }
            rewrite(right, fields, class)?;
            rewrite_stmt(body, fields, class)
        }
        Stmt::Try {
            block,
            handler,
            finalizer,
            ..
        } => {
            rewrite_stmt(block, fields, class)?;
            if let Some(h) = handler {
                rewrite_stmt(&mut h.body, fields, class)?;
            }
            match finalizer {
                Some(f) => rewrite_stmt(f, fields, class),
                None => Ok(()),
            }
        }
        Stmt::Switch {
            discriminant,
            cases,
            ..
        } => {
            rewrite(discriminant, fields, class)?;
            for c in cases {
                if let Some(t) = &mut c.test {
                    rewrite(t, fields, class)?;
                }
                each(&mut c.consequent)?;
            }
            Ok(())
        }
        Stmt::Labeled { body, .. } => rewrite_stmt(body, fields, class),
        Stmt::FunctionDecl { .. } => {
            if crate::ast::free_idents::mentions_this_in_stmt(stmt) {
                Err(unsupported(class, "`this` inside a function", stmt.span()))
            } else {
                Ok(())
            }
        }
        Stmt::Return { argument, .. } if closure => match argument {
            Some(e) => rewrite(e, fields, class),
            None => Ok(()),
        },
        Stmt::Return { span, .. } => Err(returns(class, *span)),
        Stmt::Import { span, .. } | Stmt::Export { span, .. } => {
            Err(unsupported(class, "an import or export", *span))
        }
    }
}

/// Take a constructor's statement that sets fields inside an expression
/// apart, into `this.f = …;` lines of their own: `this.a = this.b = e;` is
/// `this.b = e; this.a = this.b;`, and `const x = this.a = e, y = f;` is
/// `this.a = e; const x = this.a; const y = f;`; `this.a = e, this.b = f;`
/// is two lines. Any other statement is
/// given back as it is.
pub(super) fn split_this_sets(stmt: Stmt) -> Vec<Stmt> {
    match stmt {
        Stmt::Expr {
            expression:
                Expr::Assign {
                    op: AssignOp::Assign,
                    left,
                    right,
                    span: at,
                },
            span,
        } if is_this_field(&left) && is_this_set(&right) => {
            let mut out = Vec::new();
            let right = split_value(*right, &mut out);
            out.push(Stmt::Expr {
                expression: Expr::Assign {
                    op: AssignOp::Assign,
                    left,
                    right: Box::new(right),
                    span: at,
                },
                span,
            });
            out
        }
        Stmt::Var {
            kind, declarations, ..
        } if declarations
            .iter()
            .any(|d| d.init.as_ref().is_some_and(is_this_set)) =>
        {
            let mut out = Vec::new();
            for mut d in declarations {
                d.init = d.init.map(|init| split_value(init, &mut out));
                let span = d.span;
                out.push(Stmt::Var {
                    kind,
                    declarations: vec![d],
                    span,
                });
            }
            out
        }
        Stmt::Expr {
            expression: Expr::Sequence { expressions, .. },
            ..
        } if expressions.iter().any(is_this_set) => expressions
            .into_iter()
            .flat_map(|expression| {
                let span = expression.span();
                split_this_sets(Stmt::Expr { expression, span })
            })
            .collect(),
        other => vec![other],
    }
}

/// Whether the pattern `e` stores to a property of `this`.
fn is_this_pattern(e: &Expr) -> bool {
    let place = |e: &Expr| is_this_place(e) || is_this_pattern(e);
    match e {
        Expr::Array { elements, .. } => elements.iter().flatten().any(place),
        Expr::Object { properties, .. } => properties
            .iter()
            .any(|p| matches!(p, PropDef::Property { value, .. } if place(value))),
        Expr::Assign { left, .. } => place(left),
        Expr::Spread { argument, .. } => place(argument),
        _ => false,
    }
}

fn is_this_field(e: &Expr) -> bool {
    matches!(e, Expr::Member { object, .. } if is_this(object))
}

fn is_this_set(e: &Expr) -> bool {
    matches!(e, Expr::Assign { op: AssignOp::Assign, left, .. } if is_this_field(left))
}

/// `this.f = e` as a value: its line is added to `out`, and the value is a
/// read of the field. Any other expression is itself.
fn split_value(e: Expr, out: &mut Vec<Stmt>) -> Expr {
    if !is_this_set(&e) {
        return e;
    }
    let Expr::Assign {
        op,
        left,
        right,
        span,
    } = e
    else {
        unreachable!("an assignment");
    };
    let right = Box::new(split_value(*right, out));
    let read = (*left).clone();
    out.push(Stmt::Expr {
        expression: Expr::Assign {
            op,
            left,
            right,
            span,
        },
        span,
    });
    read
}

/// A constructor statement that runs once every field is set: its `this`
/// is the instance, complete, in `local`. It may
/// not `return`, as [`rewrite_stmt`] says.
pub(super) fn on_instance(stmt: &mut Stmt, class: &str, local: &str) -> Result<()> {
    if let Some(ret) = crate::ast::visit::own_return(stmt) {
        return Err(returns(class, ret.span()));
    }
    crate::ast::visit::own_this(stmt, &mut |e| {
        *e = Expr::Ident {
            name: local.to_string(),
            span: e.span(),
        };
    });
    Ok(())
}

/// The first store in `stmts` ([`on_instance`]'s) to a field of the
/// instance that it doesn't have, by `has`.
pub(super) fn instance_store<'a>(
    stmts: &'a [Stmt],
    local: &str,
    has: &impl Fn(&str) -> bool,
) -> Option<(&'a str, Span)> {
    let mut found = None;
    crate::ast::visit::each_expr(stmts, &mut |e| {
        let Expr::Assign { left, span, .. } = e else {
            return;
        };
        let Expr::Member {
            object, property, ..
        } = left.as_ref()
        else {
            return;
        };
        let on_instance = matches!(object.as_ref(), Expr::Ident { name, .. } if name == local);
        if on_instance && !has(property) && found.is_none() {
            found = Some((property.as_str(), *span));
        }
    });
    found
}

fn returns(class: &str, span: Span) -> crate::error::IntyError {
    ParseError::Unsupported {
        feature: format!(
            "`return` in the constructor of class `{}` (the instance is built from \
             the fields its constructor sets, so it has to run to its end)",
            class
        ),
        span,
    }
    .into()
}

/// The names a constructor statement declares in the constructor's own
/// scope (its `var`/`let`/`const` and `function` declarations, and the
/// `var`s of the blocks and loops in it).
pub(super) fn declared_names(stmt: &Stmt) -> Vec<String> {
    match stmt {
        Stmt::Var { declarations, .. } => declarations.iter().map(|d| d.name.clone()).collect(),
        Stmt::FunctionDecl { name, .. } => vec![name.clone()],
        _ => {
            let mut names = Vec::new();
            crate::ast::visit::nested_vars(stmt, &mut names);
            names
        }
    }
}
