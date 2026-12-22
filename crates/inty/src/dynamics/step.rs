//! One-step (and recursive) evaluation for the typed subset.
//!
//! This is *not* a JS engine. It implements just enough operational
//! behaviour to give the typing rules something to be consistent with:
//! literals, lambdas/application, let/const/var, control flow, binops,
//! unops, object & array literals + indexing, sequences, template
//! literals, throw/try, simple loops.
//!
//! Reduction is structured as recursive `eval_expr` / `eval_stmt`
//! functions over the parser AST. A single `step` consumes one
//! statement of a program; `run_to_end` drives `step` to completion.
//! Fuel is decremented on every loop iteration and every recursion
//! into a `Block`-like form so non-terminating typed programs raise
//! `Stuck::FuelExhausted` cleanly.

use crate::ast::{
    AssignOp, BinOp, Expr, ForInLhs, ForInit, Literal, PropDef, PropKey, Stmt, UnaryOp,
};
use crate::types::PropName;

use super::env::RuntimeEnv;
use super::heap::{Cell, Heap, Loc, Props};
use super::value::{Closure, Value};

/// Reasons reduction is stuck. A stuck typed term is a soundness
/// violation; phase 5 turns these into useful failure reports.
#[derive(Clone, Debug)]
pub enum Stuck {
    UndefinedVariable(String),
    NotCallable(&'static str),
    /// `new` on what isn't a constructor (an arrow function, a method),
    /// which throws a `TypeError`.
    NotConstructor,
    NotIndexable(&'static str),
    PropertyNotFound {
        kind: &'static str,
        property: String,
    },
    TypeMismatch {
        op: &'static str,
        expected: &'static str,
        got: &'static str,
    },
    ArityMismatch {
        expected: usize,
        got: usize,
    },
    BadAssignmentTarget,
    /// A store to a getter, which throws a `TypeError` in strict code.
    ReadOnly,
    NotImplemented(&'static str),
    /// An uncaught `throw`. The payload is the thrown value.
    UncaughtThrow(Value),
    FuelExhausted,
    /// Reading an array's or a string's element at an index it hasn't (or
    /// at one that isn't a non-negative integer), or storing an array's
    /// past its end. JavaScript reads `undefined` and makes a hole; inty
    /// types an element read as the element type, so this is a fault the program stops at (the Go backend panics), not
    /// a soundness violation.
    OutOfBounds {
        index: f64,
        len: usize,
    },
    /// A `let` or a `const` read or assigned before its declaration has
    /// run, which throws a `ReferenceError`: a fault the program stops at,
    /// not a soundness violation (`ast::tdz` warns of one that may happen,
    /// and rejects one that surely does).
    DeadZone(String),
}

impl std::fmt::Display for Stuck {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Stuck::UndefinedVariable(n) => write!(f, "undefined variable `{}`", n),
            Stuck::NotCallable(k) => write!(f, "not callable: {}", k),
            Stuck::NotConstructor => write!(f, "not a constructor"),
            Stuck::NotIndexable(k) => write!(f, "not indexable: {}", k),
            Stuck::PropertyNotFound { kind, property } => {
                write!(f, "property `{}` not found on {}", property, kind)
            }
            Stuck::TypeMismatch { op, expected, got } => {
                write!(f, "{}: expected {}, got {}", op, expected, got)
            }
            Stuck::ArityMismatch { expected, got } => {
                write!(f, "arity mismatch: expected {}, got {}", expected, got)
            }
            Stuck::BadAssignmentTarget => write!(f, "bad assignment target"),
            Stuck::ReadOnly => write!(f, "store to a getter"),
            Stuck::NotImplemented(s) => write!(f, "not implemented in dynamics: {}", s),
            Stuck::UncaughtThrow(v) => write!(f, "uncaught throw: {}", v),
            Stuck::FuelExhausted => write!(f, "fuel exhausted"),
            Stuck::DeadZone(n) => write!(f, "`{}` used before its declaration has run", n),
            Stuck::OutOfBounds { index, len } => {
                write!(
                    f,
                    "index {} out of bounds (length {})",
                    Value::Number(*index),
                    len
                )
            }
        }
    }
}

/// Mutable interpreter state threaded through every eval call.
#[derive(Debug)]
pub struct State {
    pub heap: Heap,
    pub fuel: usize,
    /// The spans of the reads inty types `T | Undefined`, of a field that
    /// may be left out (`InferState::optional_reads`): on an object without
    /// the property they give `undefined`, as JavaScript does, where any
    /// other read of a missing property is stuck, a type error.
    pub optional_reads: crate::fxhash::HashSet<(usize, usize)>,
}

impl State {
    pub fn new(fuel: usize) -> Self {
        State {
            heap: Heap::new(),
            fuel,
            optional_reads: Default::default(),
        }
    }

    pub fn alloc_var(&mut self, value: Value) -> Loc {
        self.heap.alloc(Cell::Var(value))
    }

    fn tick(&mut self) -> Result<(), Stuck> {
        if self.fuel == 0 {
            return Err(Stuck::FuelExhausted);
        }
        self.fuel -= 1;
        Ok(())
    }
}

/// What a statement produces in addition to a possibly-extended env.
#[derive(Clone, Debug)]
pub enum StmtOutcome {
    Normal(Value),
    Return(Value),
    Break(Option<String>),
    Continue(Option<String>),
    Throw(Value),
}

impl StmtOutcome {
    pub fn is_terminating(&self) -> bool {
        !matches!(self, StmtOutcome::Normal(_))
    }
}

// ---------------------------------------------------------------------
// Expression evaluation.
// ---------------------------------------------------------------------

pub fn eval_expr(state: &mut State, env: &RuntimeEnv, expr: &Expr) -> Result<Value, Stuck> {
    state.tick()?;
    match expr {
        Expr::Lit { value, .. } => eval_literal(value),

        Expr::Ident { name, .. } => match env.lookup(name) {
            Some(loc) if matches!(state.heap.get(loc), Some(Cell::DeadZone)) => {
                Err(Stuck::DeadZone(name.clone()))
            }
            Some(loc) => deref_var(&state.heap, loc),
            // The global `undefined`, unless a binding shadows it.
            None if name == "undefined" => Ok(Value::Undefined),
            // The globals `Boolean` and `Math` (whose functions the
            // semantics models are read off it).
            None if name == "Boolean" => Ok(Value::Builtin("Boolean")),
            None if name == "Math" => Ok(Value::Builtin("Math")),
            None => Err(Stuck::UndefinedVariable(name.clone())),
        },

        Expr::This { .. } => match env.lookup("this") {
            Some(loc) => deref_var(&state.heap, loc),
            None => Ok(Value::Undefined),
        },

        Expr::Array { elements, .. } => {
            let mut vs = Vec::with_capacity(elements.len());
            for e in elements {
                match e {
                    Some(Expr::Spread { argument, .. }) => {
                        let v = eval_expr(state, env, argument)?;
                        match v {
                            Value::Array(loc) => match state.heap.get(loc) {
                                Some(Cell::Array(items)) => {
                                    for item in items.clone() {
                                        vs.push(item);
                                    }
                                }
                                _ => {
                                    return Err(Stuck::NotImplemented("spread of non-array cell"));
                                }
                            },
                            // A string spreads its characters (code points).
                            Value::String(s) => {
                                vs.extend(s.chars().map(|c| Value::String(c.to_string())));
                            }
                            _ => {
                                return Err(Stuck::NotImplemented(
                                    "spread argument is not an array value",
                                ));
                            }
                        }
                    }
                    Some(e) => {
                        let v = eval_expr(state, env, e)?;
                        vs.push(v);
                    }
                    None => vs.push(Value::Undefined),
                };
            }
            let loc = state.heap.alloc(Cell::Array(vs));
            Ok(Value::Array(loc))
        }

        Expr::Tuple { elements, .. } => {
            // A tuple is array-like at runtime; evaluate components and
            // store them in an array cell (indexing reads them back).
            let mut vs = Vec::with_capacity(elements.len());
            for e in elements {
                vs.push(eval_expr(state, env, e)?);
            }
            let loc = state.heap.alloc(Cell::Array(vs));
            Ok(Value::Array(loc))
        }

        Expr::Object { properties, .. } => {
            let mut props = Props::new();
            for prop in properties {
                match prop {
                    PropDef::Property { key, value, .. } => {
                        let name = prop_key_to_name(key);
                        let v = eval_expr(state, env, value)?;
                        props.insert(name, v);
                    }
                    PropDef::Method {
                        key, params, body, ..
                    } => {
                        let name = prop_key_to_name(key);
                        let closure = Value::Closure(Closure {
                            name: None,
                            params: params.iter().map(|p| p.name.clone()).collect(),
                            optional: optional_params(params),
                            body: body.clone(),
                            env: env.clone(),
                            arrow: false,
                            constructor: false,
                        });
                        props.insert(name, closure);
                    }
                    PropDef::Getter { key, body, .. } => {
                        let name = prop_key_to_name(key);
                        let getter = Value::Getter(Closure {
                            name: None,
                            params: Vec::new(),
                            optional: Vec::new(),
                            body: body.clone(),
                            env: env.clone(),
                            arrow: false,
                            constructor: false,
                        });
                        props.insert(name, getter);
                    }
                    PropDef::Setter { .. } => {
                        return Err(Stuck::NotImplemented("setters"));
                    }
                    PropDef::Spread { argument, .. } => {
                        let v = eval_expr(state, env, argument)?;
                        match &v {
                            Value::Object(loc) => match state.heap.get(*loc) {
                                Some(Cell::Object(other)) => {
                                    // Right-bias: this spread's keys
                                    // overwrite earlier ones (in their
                                    // place); later entries in source
                                    // order will in turn overwrite these.
                                    // Each is read when it is reached, as
                                    // a getter run before it may have
                                    // stored to it; a getter is run, and
                                    // its result copied.
                                    let keys: Vec<PropName> = other.keys().cloned().collect();
                                    for k in keys {
                                        let item = match state.heap.get(*loc) {
                                            Some(Cell::Object(other)) => other.get(&k).cloned(),
                                            _ => None,
                                        };
                                        let Some(item) = item else {
                                            continue;
                                        };
                                        let item = match item {
                                            Value::Getter(c) => apply(
                                                state,
                                                Value::Closure(c),
                                                Some(v.clone()),
                                                Vec::new(),
                                            )?,
                                            item => item,
                                        };
                                        props.insert(k, item);
                                    }
                                }
                                _ => {
                                    return Err(Stuck::NotImplemented("spread of non-object cell"));
                                }
                            },
                            _ => {
                                return Err(Stuck::NotImplemented(
                                    "spread argument is not an object value",
                                ));
                            }
                        }
                    }
                }
            }
            let loc = state.heap.alloc(Cell::Object(props));
            Ok(Value::Object(loc))
        }

        Expr::Function {
            name,
            params,
            body,
            arrow,
            ..
        } => Ok(Value::Closure(Closure {
            name: name.clone(),
            params: params.iter().map(|p| p.name.clone()).collect(),
            optional: optional_params(params),
            body: body.clone(),
            env: env.clone(),
            arrow: *arrow,
            constructor: !*arrow,
        })),

        Expr::Member {
            object,
            property,
            span,
        } => {
            let obj = eval_expr(state, env, object)?;
            match get_member(state, &obj, property) {
                // A read of a field that may be left out, which an object
                // hasn't: `undefined`.
                Err(Stuck::PropertyNotFound { kind: "object", .. })
                    if state.optional_reads.contains(&(span.start, span.end)) =>
                {
                    Ok(Value::Undefined)
                }
                r => r,
            }
        }

        Expr::ComputedMember {
            object, property, ..
        } => {
            let obj = eval_expr(state, env, object)?;
            let idx = eval_expr(state, env, property)?;
            get_index(state, &obj, &idx)
        }

        Expr::Call {
            callee, arguments, ..
        } => {
            // Method call: `obj.m(args)` binds `this` to obj.
            let (callee_val, this_val) = match callee.as_ref() {
                Expr::Member {
                    object, property, ..
                } => {
                    let obj = eval_expr(state, env, object)?;
                    let m = get_member(state, &obj, property)?;
                    (m, Some(obj))
                }
                Expr::ComputedMember {
                    object, property, ..
                } => {
                    let obj = eval_expr(state, env, object)?;
                    let idx = eval_expr(state, env, property)?;
                    let m = get_index(state, &obj, &idx)?;
                    (m, Some(obj))
                }
                _ => (eval_expr(state, env, callee)?, None),
            };
            let mut args = Vec::with_capacity(arguments.len());
            for a in arguments {
                args.push(eval_expr(state, env, a)?);
            }
            apply(state, callee_val, this_val, args)
        }

        Expr::New {
            callee, arguments, ..
        } => {
            let callee_val = eval_expr(state, env, callee)?;
            let mut args = Vec::with_capacity(arguments.len());
            for a in arguments {
                args.push(eval_expr(state, env, a)?);
            }
            if matches!(&callee_val, Value::Closure(c) if !c.constructor) {
                return Err(Stuck::NotConstructor);
            }
            // Bind `this` to a fresh empty object, and give back what the
            // constructor returns if that is an object, else `this`.
            let this_loc = state.heap.alloc(Cell::Object(Props::new()));
            let this = Value::Object(this_loc);
            let result = apply(state, callee_val, Some(this.clone()), args)?;
            Ok(match result {
                Value::Object(_) | Value::Array(_) | Value::Closure(_) | Value::Promise(_) => {
                    result
                }
                _ => this,
            })
        }

        Expr::NewTarget { .. } => Ok(Value::Undefined),

        // `++x`, `o.p--`: the target is evaluated once, read, then written.
        Expr::Unary { op, argument, .. }
            if matches!(
                op,
                UnaryOp::PreInc | UnaryOp::PreDec | UnaryOp::PostInc | UnaryOp::PostDec
            ) =>
        {
            let place = eval_place(state, env, argument)?;
            let cur = match read_place(state, env, &place)? {
                Value::Number(n) => n,
                other => {
                    return Err(Stuck::TypeMismatch {
                        op: "++/--",
                        expected: "number",
                        got: other.type_string(),
                    })
                }
            };
            let delta = if matches!(op, UnaryOp::PreInc | UnaryOp::PostInc) {
                1.0
            } else {
                -1.0
            };
            let new_val = Value::Number(cur + delta);
            write_place(state, env, &place, new_val.clone())?;
            if matches!(op, UnaryOp::PreInc | UnaryOp::PreDec) {
                Ok(new_val)
            } else {
                Ok(Value::Number(cur))
            }
        }

        Expr::Unary { op, argument, .. } => {
            // `delete` and `typeof` need to inspect the syntactic form
            // before evaluating; both are ok with eager evaluation in
            // this minimal model.
            let v = eval_expr(state, env, argument)?;
            apply_unary(*op, v)
        }

        Expr::Binary {
            op, left, right, ..
        } => {
            // `&&` and `||` short-circuit on the left operand.
            if matches!(op, BinOp::And | BinOp::Or) {
                let l = eval_expr(state, env, left)?;
                let want_truthy = matches!(op, BinOp::And);
                if l.truthy() == want_truthy {
                    return eval_expr(state, env, right);
                }
                return Ok(l);
            }
            let l = eval_expr(state, env, left)?;
            let r = eval_expr(state, env, right)?;
            apply_binary(*op, &l, &r)
        }

        Expr::Assign {
            op, left, right, ..
        } => {
            // Short-circuit assignment (`??=`, `||=`, `&&=`): evaluate
            // LHS first, decide whether to fire, then evaluate RHS
            // only when needed. RHS evaluation must be conditional —
            // `a ??= expensive()` is observable when `expensive` has
            // side effects.
            // The target's object (and index) are evaluated once, first,
            // as JavaScript evaluates the reference before the right side;
            // a compound assignment reads the target before the right side
            // too.
            let place = eval_place(state, env, left)?;
            if matches!(
                op,
                AssignOp::NullishAssign | AssignOp::LogicalAndAssign | AssignOp::LogicalOrAssign
            ) {
                let cur = read_place(state, env, &place)?;
                let should_assign = match op {
                    AssignOp::NullishAssign => matches!(cur, Value::Null | Value::Undefined),
                    AssignOp::LogicalAndAssign => cur.truthy(),
                    AssignOp::LogicalOrAssign => !cur.truthy(),
                    _ => unreachable!(),
                };
                if should_assign {
                    let rhs = eval_expr(state, env, right)?;
                    write_place(state, env, &place, rhs.clone())?;
                    return Ok(rhs);
                }
                return Ok(cur);
            }

            let new_value = match op {
                AssignOp::Assign => eval_expr(state, env, right)?,
                _ => {
                    let cur = read_place(state, env, &place)?;
                    let rhs = eval_expr(state, env, right)?;
                    let bin = compound_to_binop(*op);
                    apply_binary(bin, &cur, &rhs)?
                }
            };
            write_place(state, env, &place, new_value.clone())?;
            Ok(new_value)
        }

        Expr::Conditional {
            test,
            consequent,
            alternate,
            ..
        } => {
            let t = eval_expr(state, env, test)?;
            if t.truthy() {
                eval_expr(state, env, consequent)
            } else {
                eval_expr(state, env, alternate)
            }
        }

        Expr::NullishCoalesce { left, right, .. } => {
            let lv = eval_expr(state, env, left)?;
            if matches!(lv, Value::Null | Value::Undefined) {
                eval_expr(state, env, right)
            } else {
                Ok(lv)
            }
        }

        Expr::OptionalChain { .. } => {
            // Optional chains are evaluated by the corresponding
            // helper in the inference path; the dynamics doesn't
            // walk them today because the meta-tests don't
            // exercise nullish receivers. Soundness for `?.`
            // follows from the typing rule re-adding `Undefined`
            // to the result; reduction reaches here only on
            // already-typechecked programs whose optional chains
            // never receive a nullish receiver in practice.
            Err(Stuck::NotImplemented("OptionalChain (dynamics)"))
        }

        Expr::Spread { .. } => {
            // A bare `Expr::Spread` is rejected at type-check time
            // (only valid inside an array element or call argument
            // position, where the array/call evaluator handles it
            // inline). Reaching here means a type-check escape; that
            // is a soundness violation at the type level, but the
            // operational semantics still has nothing to step.
            Err(Stuck::NotImplemented("bare Expr::Spread"))
        }

        Expr::RestArray { source, skip, .. } => {
            // Synthetic node from destructuring; produces a fresh
            // array containing the source's elements from `skip`
            // onwards. The source must already evaluate to an array.
            let v = eval_expr(state, env, source)?;
            match v {
                Value::Array(loc) => match state.heap.get(loc) {
                    Some(Cell::Array(items)) => {
                        let tail: Vec<Value> = items.iter().skip(*skip).cloned().collect();
                        let new_loc = state.heap.alloc(Cell::Array(tail));
                        Ok(Value::Array(new_loc))
                    }
                    _ => Err(Stuck::NotImplemented("RestArray of non-array cell")),
                },
                _ => Err(Stuck::NotImplemented("RestArray source not an array")),
            }
        }

        Expr::RestRow {
            source, excluded, ..
        } => {
            // Copy all properties from the source object except those
            // listed in `excluded`, in their order.
            let v = eval_expr(state, env, source)?;
            match v {
                Value::Object(loc) => match state.heap.get(loc) {
                    Some(Cell::Object(props)) => {
                        let mut out = Props::new();
                        for (k, v) in props.clone() {
                            if !excluded.iter().any(|e| e == &k.0) {
                                out.insert(k, v);
                            }
                        }
                        let new_loc = state.heap.alloc(Cell::Object(out));
                        Ok(Value::Object(new_loc))
                    }
                    _ => Err(Stuck::NotImplemented("RestRow of non-object cell")),
                },
                _ => Err(Stuck::NotImplemented("RestRow source not an object")),
            }
        }

        Expr::Sequence { expressions, .. } => {
            let mut last = Value::Undefined;
            for e in expressions {
                last = eval_expr(state, env, e)?;
            }
            Ok(last)
        }

        Expr::TemplateLiteral {
            quasis,
            expressions,
            ..
        } => {
            let mut out = String::new();
            for (i, q) in quasis.iter().enumerate() {
                out.push_str(q);
                if let Some(e) = expressions.get(i) {
                    let v = eval_expr(state, env, e)?;
                    out.push_str(&to_js_string(state, &v, &mut Vec::new())?);
                }
            }
            Ok(Value::String(out))
        }
    }
}

fn eval_literal(lit: &Literal) -> Result<Value, Stuck> {
    Ok(match lit {
        Literal::Null => Value::Null,
        Literal::Undefined => Value::Undefined,
        Literal::Boolean(b) => Value::Boolean(*b),
        Literal::Number(n) => Value::Number(*n),
        Literal::String(s) => Value::String(s.clone()),
        Literal::Regex { .. } => return Err(Stuck::NotImplemented("regex literal")),
    })
}

fn prop_key_to_name(key: &PropKey) -> PropName {
    match key {
        PropKey::Ident(s) | PropKey::String(s) => PropName(s.clone()),
        PropKey::Number(n) => PropName(n.to_string()),
    }
}

fn deref_var(heap: &Heap, loc: Loc) -> Result<Value, Stuck> {
    match heap.get(loc) {
        Some(Cell::Var(v)) => Ok(v.clone()),
        Some(_) => Err(Stuck::NotImplemented("non-Var cell as binding")),
        None => Err(Stuck::NotImplemented("dangling loc")),
    }
}

/// Read `obj.property`, running a getter.
fn get_member(state: &mut State, obj: &Value, property: &str) -> Result<Value, Stuck> {
    let v = read_member(&state.heap, obj, property)?;
    run_getter(state, obj, v)
}

/// Read `obj[index]`, running a getter.
fn get_index(state: &mut State, obj: &Value, index: &Value) -> Result<Value, Stuck> {
    let v = read_index(&state.heap, obj, index)?;
    run_getter(state, obj, v)
}

fn run_getter(state: &mut State, obj: &Value, v: Value) -> Result<Value, Stuck> {
    match v {
        Value::Getter(c) => apply(state, Value::Closure(c), Some(obj.clone()), Vec::new()),
        v => Ok(v),
    }
}

/// Whether `obj`'s property `name` is a getter: a store to it throws.
fn is_getter(heap: &Heap, obj: &Value, name: &str) -> bool {
    match obj {
        Value::Object(loc) => matches!(
            heap.get(*loc),
            Some(Cell::Object(props))
                if matches!(props.get(&PropName(name.to_string())), Some(Value::Getter(_)))
        ),
        _ => false,
    }
}

fn read_member(heap: &Heap, obj: &Value, property: &str) -> Result<Value, Stuck> {
    match obj {
        Value::Object(loc) => match heap.get(*loc) {
            Some(Cell::Object(props)) => props
                .get(&PropName(property.to_string()))
                .cloned()
                .ok_or_else(|| Stuck::PropertyNotFound {
                    kind: "object",
                    property: property.to_string(),
                }),
            _ => Err(Stuck::NotImplemented("object loc not an Object cell")),
        },
        Value::Array(loc) => {
            if property == "length" {
                let len = match heap.get(*loc) {
                    Some(Cell::Array(v)) => v.len(),
                    _ => return Err(Stuck::NotImplemented("array loc not Array cell")),
                };
                Ok(Value::Number(len as f64))
            } else if let Some(m) = builtin_method("array", property) {
                Ok(Value::Builtin(m))
            } else {
                Err(Stuck::PropertyNotFound {
                    kind: "array",
                    property: property.to_string(),
                })
            }
        }
        Value::Builtin("Math") => match property {
            "PI" => Ok(Value::Number(std::f64::consts::PI)),
            _ => MATH_FUNCTIONS
                .iter()
                .find(|(m, _)| *m == property)
                .map(|(_, b)| Value::Builtin(b))
                .ok_or(Stuck::NotImplemented("a `Math` member the semantics lacks")),
        },
        // Any other member of a number is stuck as before numbers had
        // methods, as in the Lean model (`notIndexable`).
        Value::Number(_) => builtin_method("number", property)
            .map(Value::Builtin)
            .ok_or_else(|| Stuck::NotIndexable(obj.type_string())),
        Value::String(s) => {
            if property == "length" {
                Ok(Value::Number(s.chars().count() as f64))
            } else if let Some(m) = builtin_method("string", property) {
                Ok(Value::Builtin(m))
            } else {
                Err(Stuck::PropertyNotFound {
                    kind: "string",
                    property: property.to_string(),
                })
            }
        }
        _ => Err(Stuck::NotIndexable(obj.type_string())),
    }
}

/// `Math`'s functions the semantics models (those whose results JavaScript
/// fixes; not `sin` and the others whose precision it leaves to the
/// engine, nor `pow`).
const MATH_FUNCTIONS: &[(&str, &str)] = &[
    ("abs", "Math.abs"),
    ("floor", "Math.floor"),
    ("ceil", "Math.ceil"),
    ("round", "Math.round"),
    ("trunc", "Math.trunc"),
    ("sign", "Math.sign"),
    ("sqrt", "Math.sqrt"),
    ("max", "Math.max"),
    ("min", "Math.min"),
];

/// `Math.round`: the integer closest to `x`, a tie towards +∞, keeping the
/// sign of a zero reached from below (`-0.4` is `-0`).
fn js_round(x: f64) -> f64 {
    let r = x.floor();
    let y = if x - r >= 0.5 { r + 1.0 } else { r };
    if y == 0.0 && x < 0.0 {
        -0.0
    } else {
        y
    }
}

/// `Math.max` (`max`) or `Math.min` of two: a `NaN` gives `NaN`, and `+0`
/// is above `-0`.
fn js_max_min(max: bool, a: f64, b: f64) -> f64 {
    if a.is_nan() || b.is_nan() {
        return f64::NAN;
    }
    if a == b {
        // Equal, so both zero or the same number: of `+0` and `-0`, the
        // max is `+0`, the min `-0`.
        return if (a.is_sign_negative() && max) || (!a.is_sign_negative() && !max) {
            b
        } else {
            a
        };
    }
    if (a > b) == max {
        a
    } else {
        b
    }
}

/// The built-in methods the semantics models, by receiver kind.
const BUILTIN_METHODS: &[(&str, &str)] = &[
    ("string", "slice"),
    ("string", "toUpperCase"),
    ("string", "charCodeAt"),
    ("string", "indexOf"),
    ("array", "slice"),
    ("array", "indexOf"),
    ("array", "map"),
    ("array", "filter"),
    ("array", "find"),
    ("array", "some"),
    ("array", "every"),
    ("array", "forEach"),
    ("number", "toFixed"),
    ("number", "toString"),
];

fn builtin_method(kind: &str, property: &str) -> Option<&'static str> {
    BUILTIN_METHODS
        .iter()
        .find(|(k, m)| *k == kind && *m == property)
        .map(|(_, m)| *m)
}

/// `start`/`end` of `slice`: truncated toward zero (`NaN` as `0`), and a
/// negative index counts from the end.
fn slice_bounds(args: &[Value], len: usize) -> Result<(usize, usize), Stuck> {
    let at = |i: usize, default: f64| -> Result<usize, Stuck> {
        let n = match args.get(i) {
            None | Some(Value::Undefined) => default,
            Some(Value::Number(n)) if n.is_nan() => 0.0,
            Some(Value::Number(n)) => n.trunc(),
            Some(_) => return Err(Stuck::NotImplemented("slice with a non-number index")),
        };
        let n = if n < 0.0 {
            (len as f64 + n).max(0.0)
        } else {
            n.min(len as f64)
        };
        Ok(n as usize)
    };
    let (a, b) = (at(0, 0.0)?, at(1, len as f64)?);
    Ok((a, b.max(a)))
}

fn apply_builtin(
    state: &mut State,
    method: &'static str,
    this: Option<Value>,
    args: Vec<Value>,
) -> Result<Value, Stuck> {
    let arity = |lo: usize, hi: usize| -> Result<(), Stuck> {
        if args.len() < lo || args.len() > hi {
            return Err(Stuck::ArityMismatch {
                expected: hi,
                got: args.len(),
            });
        }
        Ok(())
    };
    // `Math`'s functions take numbers (the semantics doesn't model the
    // coercion of anything else).
    let numbers = || -> Result<Vec<f64>, Stuck> {
        args.iter()
            .map(|a| match a {
                Value::Number(n) => Ok(*n),
                other => Err(Stuck::TypeMismatch {
                    op: "Math",
                    expected: "number",
                    got: other.type_string(),
                }),
            })
            .collect()
    };
    match (this, method) {
        (_, "Boolean") => Ok(Value::Boolean(args.first().is_some_and(|v| v.truthy()))),
        (_, "Math.max") => Ok(Value::Number(
            numbers()?
                .into_iter()
                .fold(f64::NEG_INFINITY, |a, b| js_max_min(true, a, b)),
        )),
        (_, "Math.min") => Ok(Value::Number(
            numbers()?
                .into_iter()
                .fold(f64::INFINITY, |a, b| js_max_min(false, a, b)),
        )),
        (_, m) if m.starts_with("Math.") => {
            let x = numbers()?.first().copied().unwrap_or(f64::NAN);
            Ok(Value::Number(match m {
                "Math.abs" => x.abs(),
                "Math.floor" => x.floor(),
                "Math.ceil" => x.ceil(),
                "Math.round" => js_round(x),
                "Math.trunc" => x.trunc(),
                "Math.sign" => {
                    if x > 0.0 {
                        1.0
                    } else if x < 0.0 {
                        -1.0
                    } else {
                        x
                    }
                }
                "Math.sqrt" => x.sqrt(),
                _ => unreachable!("one of `MATH_FUNCTIONS`"),
            }))
        }
        (Some(Value::String(s)), "slice") => {
            arity(0, 2)?;
            let chars: Vec<char> = s.chars().collect();
            let (a, b) = slice_bounds(&args, chars.len())?;
            Ok(Value::String(chars[a..b].iter().collect()))
        }
        (Some(Value::String(s)), "toUpperCase") => {
            arity(0, 0)?;
            Ok(Value::String(s.to_uppercase()))
        }
        (Some(Value::String(s)), "charCodeAt") => {
            arity(1, 1)?;
            let Value::Number(i) = args[0] else {
                return Err(Stuck::NotImplemented("charCodeAt with a non-number index"));
            };
            // Truncated toward zero (`NaN` as `0`); `NaN` outside the
            // string. Like `length`, `slice` and `indexOf`, by characters,
            // where JavaScript counts UTF-16 code units.
            let i = if i.is_nan() { 0.0 } else { i.trunc() };
            let chars: Vec<char> = s.chars().collect();
            Ok(Value::Number(if i < 0.0 || i >= chars.len() as f64 {
                f64::NAN
            } else {
                chars[i as usize] as u32 as f64
            }))
        }
        (Some(Value::String(s)), "indexOf") => {
            arity(1, 1)?;
            let Value::String(needle) = &args[0] else {
                return Err(Stuck::NotImplemented("indexOf with a non-string argument"));
            };
            Ok(Value::Number(
                s.find(needle.as_str())
                    .map_or(-1.0, |b| s[..b].chars().count() as f64),
            ))
        }
        (Some(Value::Array(loc)), "slice") => {
            arity(0, 2)?;
            let items = match state.heap.get(loc) {
                Some(Cell::Array(v)) => v.clone(),
                _ => return Err(Stuck::NotImplemented("array loc not Array cell")),
            };
            let (a, b) = slice_bounds(&args, items.len())?;
            let loc = state.heap.alloc(Cell::Array(items[a..b].to_vec()));
            Ok(Value::Array(loc))
        }
        // An iteration: the callback on each element in order, outside any
        // receiver, with the index and the array, as JavaScript passes them.
        // `map` gives a new array of its results and `filter` one of the
        // elements it holds truthy; `find` the first such element, or
        // `undefined`; `some` whether there is one and `every` whether
        // every result is truthy, each stopping at the first that decides;
        // `forEach` `undefined`. A throw in the callback leaves the method.
        (
            Some(Value::Array(loc)),
            m @ ("map" | "filter" | "find" | "some" | "every" | "forEach"),
        ) => {
            arity(1, 1)?;
            let items = match state.heap.get(loc) {
                Some(Cell::Array(v)) => v.clone(),
                _ => return Err(Stuck::NotImplemented("array loc not Array cell")),
            };
            let f = args[0].clone();
            let mut out = Vec::new();
            for (i, item) in items.into_iter().enumerate() {
                let w = apply(
                    state,
                    f.clone(),
                    None,
                    vec![item.clone(), Value::Number(i as f64), Value::Array(loc)],
                )?;
                match m {
                    "map" => out.push(w),
                    "filter" if w.truthy() => out.push(item),
                    "find" if w.truthy() => return Ok(item),
                    "some" if w.truthy() => return Ok(Value::Boolean(true)),
                    "every" if !w.truthy() => return Ok(Value::Boolean(false)),
                    _ => {}
                }
            }
            Ok(match m {
                "map" | "filter" => Value::Array(state.heap.alloc(Cell::Array(out))),
                "some" => Value::Boolean(false),
                "every" => Value::Boolean(true),
                _ => Value::Undefined,
            })
        }
        (Some(Value::Array(loc)), "indexOf") => {
            arity(1, 1)?;
            let items = match state.heap.get(loc) {
                Some(Cell::Array(v)) => v.clone(),
                _ => return Err(Stuck::NotImplemented("array loc not Array cell")),
            };
            // By `===`: an object or an array by its identity.
            let found = items.iter().position(|v| strict_equal(v, &args[0]));
            Ok(Value::Number(found.map_or(-1.0, |i| i as f64)))
        }
        (Some(Value::Number(n)), "toFixed") => {
            arity(0, 1)?;
            let digits = match args.first() {
                None | Some(Value::Undefined) => 0.0,
                Some(Value::Number(d)) if (0.0..=100.0).contains(&d.trunc()) => d.trunc(),
                // A RangeError in JavaScript.
                Some(_) => return Err(Stuck::NotImplemented("toFixed outside 0..=100 digits")),
            };
            // Beyond 1e21 JavaScript switches to exponent notation.
            if !n.is_finite() || n.abs() >= 1e21 {
                return Err(Stuck::NotImplemented(
                    "toFixed of a non-finite or huge number",
                ));
            }
            // Rust rounds a tie to even, JavaScript away from zero; the
            // exact expansion tells a tie apart.
            let exact = format!("{:.1100}", n.abs());
            let frac = &exact[exact.find('.').map_or(exact.len(), |i| i + 1)..];
            let rest = frac.get(digits as usize..).unwrap_or("");
            if rest.starts_with('5') && rest[1..].bytes().all(|b| b == b'0') {
                return Err(Stuck::NotImplemented("toFixed of a tie"));
            }
            Ok(Value::String(format!("{:.*}", digits as usize, n)))
        }
        (Some(Value::Number(n)), "toString") => {
            arity(0, 1)?;
            match args.first() {
                None | Some(Value::Undefined) => {
                    Ok(Value::String(value_to_string(&Value::Number(n))))
                }
                Some(Value::Number(r)) if *r == 10.0 => {
                    Ok(Value::String(value_to_string(&Value::Number(n))))
                }
                Some(Value::Number(r))
                    if (2.0..=36.0).contains(r)
                        && r.fract() == 0.0
                        && n.fract() == 0.0
                        && n.abs() < 9e15 =>
                {
                    let radix = *r as u32;
                    let mut m = n.abs() as u64;
                    let mut digits = Vec::new();
                    loop {
                        digits
                            .push(std::char::from_digit((m % radix as u64) as u32, radix).unwrap());
                        m /= radix as u64;
                        if m == 0 {
                            break;
                        }
                    }
                    if n < 0.0 {
                        digits.push('-');
                    }
                    Ok(Value::String(digits.iter().rev().collect()))
                }
                Some(_) => Err(Stuck::NotImplemented("toString with this radix")),
            }
        }
        // A method detached from its receiver (`const f = s.slice; f()`):
        // a TypeError in JavaScript, so a real stuck state.
        (_, m) => Err(Stuck::TypeMismatch {
            op: m,
            expected: "its string or array receiver",
            got: "another receiver",
        }),
    }
}

/// `n` as an index: a non-negative integer.
fn array_index(n: f64) -> Option<usize> {
    let idx = n as usize;
    (idx as f64 == n).then_some(idx)
}

fn read_index(heap: &Heap, obj: &Value, index: &Value) -> Result<Value, Stuck> {
    match (obj, index) {
        (Value::Array(loc), Value::Number(n)) => match heap.get(*loc) {
            Some(Cell::Array(v)) => {
                array_index(*n)
                    .and_then(|idx| v.get(idx).cloned())
                    .ok_or(Stuck::OutOfBounds {
                        index: *n,
                        len: v.len(),
                    })
            }
            _ => Err(Stuck::NotImplemented("array loc not Array cell")),
        },
        (Value::String(s), Value::Number(n)) => array_index(*n)
            .and_then(|idx| s.chars().nth(idx))
            .map(|c| Value::String(c.to_string()))
            .ok_or(Stuck::OutOfBounds {
                index: *n,
                len: s.chars().count(),
            }),
        (Value::Object(loc), Value::String(prop)) => match heap.get(*loc) {
            Some(Cell::Object(props)) => Ok(props
                .get(&PropName(prop.clone()))
                .cloned()
                .unwrap_or(Value::Undefined)),
            _ => Err(Stuck::NotImplemented("object loc not an Object cell")),
        },
        (Value::Object(loc), Value::Number(n)) => match heap.get(*loc) {
            Some(Cell::Object(props)) => Ok(props
                .get(&PropName(n.to_string()))
                .cloned()
                .unwrap_or(Value::Undefined)),
            _ => Err(Stuck::NotImplemented("object loc not an Object cell")),
        },
        _ => Err(Stuck::NotIndexable(obj.type_string())),
    }
}

fn apply(
    state: &mut State,
    callee: Value,
    this: Option<Value>,
    args: Vec<Value>,
) -> Result<Value, Stuck> {
    let closure = match callee {
        Value::Closure(c) => c,
        Value::Builtin(m) => return apply_builtin(state, m, this, args),
        other => return Err(Stuck::NotCallable(other.type_string())),
    };
    // Extra arguments are ignored, as in JavaScript: inty's typing lets a
    // function literal with fewer parameters stand for a function type
    // with more (`check_function_literal`). Missing ones are an error, but
    // to a function with optional parameters (defaults), whose missing
    // ones get `undefined`, as in JavaScript and the Lean model's `appOpt`.
    if closure.optional.is_empty() && args.len() < closure.params.len() {
        return Err(Stuck::ArityMismatch {
            expected: closure.params.len(),
            got: args.len(),
        });
    }
    let mut call_env = closure.env.clone();
    // An arrow function's `this` is the one it closed over.
    if !closure.arrow {
        let this_value = this.unwrap_or(Value::Undefined);
        let this_loc = state.alloc_var(this_value);
        call_env = call_env.extend("this".to_string(), this_loc);
    }
    if let Some(name) = &closure.name {
        // Self-reference for named function expressions.
        let self_loc = state.alloc_var(Value::Closure(closure.clone()));
        call_env = call_env.extend(name.clone(), self_loc);
    }
    let mut args = args.into_iter();
    for param in &closure.params {
        let loc = state.alloc_var(args.next().unwrap_or(Value::Undefined));
        call_env = call_env.extend(param.clone(), loc);
    }
    apply_defaults(state, &call_env, &closure)?;
    match eval_stmt(state, &call_env, &closure.body)? {
        (StmtOutcome::Return(v), _) => Ok(v),
        (StmtOutcome::Throw(v), _) => Err(Stuck::UncaughtThrow(v)),
        (_, _) => Ok(Value::Undefined),
    }
}

/// A function's optional parameters: those with a default (JavaScript's
/// `b = d`), not a rest parameter's slots.
fn optional_params(params: &[crate::ast::Param]) -> Vec<String> {
    params
        .iter()
        .filter(|p| p.optional && crate::types::rest_param_of(&p.name).is_none())
        .map(|p| p.name.clone())
        .collect()
}

/// Each optional parameter's default, where the call left it `undefined`,
/// as JavaScript does: the parser writes `b = d` as a dead `if (false) { b =
/// d; }` at the start of the body (which only types `b`), so the default
/// assignment it holds runs here, in order, each seeing the parameters
/// before it.
fn apply_defaults(state: &mut State, env: &RuntimeEnv, closure: &Closure) -> Result<(), Stuck> {
    if closure.optional.is_empty() {
        return Ok(());
    }
    let Stmt::Block { body, .. } = &*closure.body else {
        return Ok(());
    };
    for s in body {
        let Stmt::If {
            test:
                Expr::Lit {
                    value: crate::ast::Literal::Boolean(false),
                    ..
                },
            consequent,
            alternate: None,
            ..
        } = s
        else {
            break;
        };
        let Stmt::Block { body: inner, .. } = &**consequent else {
            break;
        };
        let [Stmt::Expr {
            expression:
                assign @ Expr::Assign {
                    op: AssignOp::Assign,
                    left,
                    ..
                },
            ..
        }] = inner.as_slice()
        else {
            break;
        };
        let Expr::Ident { name, .. } = &**left else {
            break;
        };
        if !closure.optional.contains(name) {
            break;
        }
        if matches!(eval_expr(state, env, left)?, Value::Undefined) {
            eval_expr(state, env, assign)?;
        }
    }
    Ok(())
}

/// The operator a compound assignment applies.
fn compound_to_binop(op: AssignOp) -> BinOp {
    match op {
        AssignOp::Assign => unreachable!("Assign handled separately"),
        AssignOp::NullishAssign | AssignOp::LogicalAndAssign | AssignOp::LogicalOrAssign => {
            unreachable!("short-circuit assignment handled separately")
        }
        AssignOp::AddAssign => BinOp::Add,
        AssignOp::SubAssign => BinOp::Sub,
        AssignOp::MulAssign => BinOp::Mul,
        AssignOp::DivAssign => BinOp::Div,
        AssignOp::ModAssign => BinOp::Mod,
        AssignOp::PowAssign => BinOp::Pow,
        AssignOp::LShiftAssign => BinOp::LShift,
        AssignOp::RShiftAssign => BinOp::RShift,
        AssignOp::URShiftAssign => BinOp::URShift,
        AssignOp::BitAndAssign => BinOp::BitAnd,
        AssignOp::BitOrAssign => BinOp::BitOr,
        AssignOp::BitXorAssign => BinOp::BitXor,
    }
}

/// What an assignment target evaluates to: the storage it names, with its
/// object and index already evaluated, once, as JavaScript evaluates a
/// reference before the value stored in it.
enum Place<'a> {
    /// A variable; reading or writing it has no effect of its own.
    Var(&'a Expr),
    Member(Value, &'a str),
    Index(Value, Value),
    Invalid,
}

fn eval_place<'a>(
    state: &mut State,
    env: &RuntimeEnv,
    target: &'a Expr,
) -> Result<Place<'a>, Stuck> {
    Ok(match target {
        Expr::Ident { .. } => Place::Var(target),
        Expr::Member {
            object, property, ..
        } => Place::Member(eval_expr(state, env, object)?, property),
        Expr::ComputedMember {
            object, property, ..
        } => {
            let obj = eval_expr(state, env, object)?;
            let idx = eval_expr(state, env, property)?;
            Place::Index(obj, idx)
        }
        _ => Place::Invalid,
    })
}

fn read_place(state: &mut State, env: &RuntimeEnv, place: &Place) -> Result<Value, Stuck> {
    match place {
        Place::Var(e) => eval_expr(state, env, e),
        Place::Member(obj, property) => get_member(state, obj, property),
        Place::Index(obj, idx) => get_index(state, obj, idx),
        Place::Invalid => Err(Stuck::BadAssignmentTarget),
    }
}

fn write_place(
    state: &mut State,
    env: &RuntimeEnv,
    place: &Place,
    value: Value,
) -> Result<(), Stuck> {
    // A store to a getter throws (in strict code), which the checker
    // rules out.
    let getter = match place {
        Place::Member(obj, property) => is_getter(&state.heap, obj, property),
        Place::Index(obj, Value::String(prop)) => is_getter(&state.heap, obj, prop),
        _ => false,
    };
    if getter {
        return Err(Stuck::ReadOnly);
    }
    match place {
        Place::Var(Expr::Ident { name, .. }) => {
            let loc = env
                .lookup(name)
                .ok_or_else(|| Stuck::UndefinedVariable(name.clone()))?;
            match state.heap.get_mut(loc) {
                Some(Cell::Var(slot)) => {
                    *slot = value;
                    Ok(())
                }
                Some(Cell::DeadZone) => Err(Stuck::DeadZone(name.clone())),
                _ => Err(Stuck::BadAssignmentTarget),
            }
        }
        Place::Member(obj, property) => match obj {
            Value::Object(loc) => match state.heap.get_mut(*loc) {
                Some(Cell::Object(props)) => {
                    props.insert(PropName(property.to_string()), value);
                    Ok(())
                }
                _ => Err(Stuck::BadAssignmentTarget),
            },
            // `xs.length = n` truncates the array (a longer one would have
            // holes, which these arrays don't).
            Value::Array(loc) if *property == "length" => match (state.heap.get_mut(*loc), value) {
                (Some(Cell::Array(v)), Value::Number(n)) => match array_index(n) {
                    Some(len) if len <= v.len() => {
                        v.truncate(len);
                        Ok(())
                    }
                    _ => Err(Stuck::OutOfBounds {
                        index: n,
                        len: v.len(),
                    }),
                },
                _ => Err(Stuck::BadAssignmentTarget),
            },
            _ => Err(Stuck::BadAssignmentTarget),
        },
        Place::Index(obj, idx) => match (obj, idx) {
            // In bounds, or just past the end (a push); further would make
            // a hole.
            (Value::Array(loc), Value::Number(n)) => match state.heap.get_mut(*loc) {
                Some(Cell::Array(v)) => match array_index(*n) {
                    Some(idx) if idx < v.len() => {
                        v[idx] = value;
                        Ok(())
                    }
                    Some(idx) if idx == v.len() => {
                        v.push(value);
                        Ok(())
                    }
                    _ => Err(Stuck::OutOfBounds {
                        index: *n,
                        len: v.len(),
                    }),
                },
                _ => Err(Stuck::BadAssignmentTarget),
            },
            (Value::Object(loc), Value::String(prop)) => match state.heap.get_mut(*loc) {
                Some(Cell::Object(props)) => {
                    props.insert(PropName(prop.clone()), value);
                    Ok(())
                }
                _ => Err(Stuck::BadAssignmentTarget),
            },
            _ => Err(Stuck::BadAssignmentTarget),
        },
        Place::Var(_) | Place::Invalid => Err(Stuck::BadAssignmentTarget),
    }
}

fn assign_to(
    state: &mut State,
    env: &RuntimeEnv,
    target: &Expr,
    value: Value,
) -> Result<(), Stuck> {
    let place = eval_place(state, env, target)?;
    write_place(state, env, &place, value)
}

// ---------------------------------------------------------------------
// Operator semantics.
// ---------------------------------------------------------------------

fn apply_unary(op: UnaryOp, v: Value) -> Result<Value, Stuck> {
    match op {
        UnaryOp::Neg => match v {
            Value::Number(n) => Ok(Value::Number(-n)),
            other => Err(Stuck::TypeMismatch {
                op: "unary -",
                expected: "number",
                got: other.type_string(),
            }),
        },
        UnaryOp::Pos => match v {
            Value::Number(n) => Ok(Value::Number(n)),
            other => Err(Stuck::TypeMismatch {
                op: "unary +",
                expected: "number",
                got: other.type_string(),
            }),
        },
        UnaryOp::Not => Ok(Value::Boolean(!v.truthy())),
        UnaryOp::BitNot => match v {
            Value::Number(n) => Ok(Value::Number(!(n as i32) as f64)),
            other => Err(Stuck::TypeMismatch {
                op: "~",
                expected: "number",
                got: other.type_string(),
            }),
        },
        UnaryOp::Typeof => Ok(Value::String(v.type_string().to_string())),
        UnaryOp::Void => Ok(Value::Undefined),
        UnaryOp::Delete => Ok(Value::Boolean(true)),
        UnaryOp::Await => match v {
            Value::Promise(inner) => Ok(*inner),
            other => Ok(other),
        },
        UnaryOp::PreInc | UnaryOp::PreDec | UnaryOp::PostInc | UnaryOp::PostDec => {
            unreachable!("updates are evaluated through their place")
        }
    }
}

fn apply_binary(op: BinOp, l: &Value, r: &Value) -> Result<Value, Stuck> {
    use BinOp::*;
    match op {
        Add => match (l, r) {
            (Value::Number(a), Value::Number(b)) => Ok(Value::Number(a + b)),
            (Value::String(a), Value::String(b)) => Ok(Value::String(format!("{}{}", a, b))),
            _ => Err(Stuck::TypeMismatch {
                op: "+",
                expected: "Number+Number or String+String",
                got: l.type_string(),
            }),
        },
        Sub => num_op(l, r, "-", |a, b| a - b),
        Mul => num_op(l, r, "*", |a, b| a * b),
        Div => num_op(l, r, "/", |a, b| a / b),
        Mod => num_op(l, r, "%", |a, b| a % b),
        FloorDiv => num_op(l, r, "//", |a, b| (a / b).floor()),
        Pow => num_op(l, r, "**", |a, b| a.powf(b)),
        BitAnd => bit_op(l, r, "&", |a, b| a & b),
        BitOr => bit_op(l, r, "|", |a, b| a | b),
        BitXor => bit_op(l, r, "^", |a, b| a ^ b),
        LShift => bit_op(l, r, "<<", |a, b| a << (b & 31)),
        RShift => bit_op(l, r, ">>", |a, b| a >> (b & 31)),
        URShift => match (l, r) {
            (Value::Number(a), Value::Number(b)) => {
                let av = *a as u32;
                let bv = (*b as u32) & 31;
                Ok(Value::Number((av >> bv) as f64))
            }
            _ => Err(Stuck::TypeMismatch {
                op: ">>>",
                expected: "number",
                got: l.type_string(),
            }),
        },
        Lt => cmp_op(l, r, "<", |o| o == std::cmp::Ordering::Less),
        Gt => cmp_op(l, r, ">", |o| o == std::cmp::Ordering::Greater),
        LtEq => cmp_op(l, r, "<=", |o| o != std::cmp::Ordering::Greater),
        GtEq => cmp_op(l, r, ">=", |o| o != std::cmp::Ordering::Less),
        EqEqEq => Ok(Value::Boolean(strict_equal(l, r))),
        NotEqEq => Ok(Value::Boolean(!strict_equal(l, r))),
        EqEq => Ok(Value::Boolean(loose_equal(l, r))),
        NotEq => Ok(Value::Boolean(!loose_equal(l, r))),
        And | Or => unreachable!("short-circuit handled in eval_expr"),
        In | Instanceof => Err(Stuck::NotImplemented("in / instanceof")),
    }
}

fn num_op(
    l: &Value,
    r: &Value,
    name: &'static str,
    f: fn(f64, f64) -> f64,
) -> Result<Value, Stuck> {
    match (l, r) {
        (Value::Number(a), Value::Number(b)) => Ok(Value::Number(f(*a, *b))),
        _ => Err(Stuck::TypeMismatch {
            op: name,
            expected: "number",
            got: l.type_string(),
        }),
    }
}

fn bit_op(
    l: &Value,
    r: &Value,
    name: &'static str,
    f: fn(i32, i32) -> i32,
) -> Result<Value, Stuck> {
    match (l, r) {
        (Value::Number(a), Value::Number(b)) => Ok(Value::Number(f(*a as i32, *b as i32) as f64)),
        _ => Err(Stuck::TypeMismatch {
            op: name,
            expected: "number",
            got: l.type_string(),
        }),
    }
}

fn cmp_op(
    l: &Value,
    r: &Value,
    name: &'static str,
    pred: fn(std::cmp::Ordering) -> bool,
) -> Result<Value, Stuck> {
    match (l, r) {
        (Value::Number(a), Value::Number(b)) => match a.partial_cmp(b) {
            Some(o) => Ok(Value::Boolean(pred(o))),
            None => Ok(Value::Boolean(false)),
        },
        // By UTF-16 code units, as JavaScript compares strings (not by
        // code points: U+FF61 is after U+1F600's first unit).
        (Value::String(a), Value::String(b)) => {
            Ok(Value::Boolean(pred(a.encode_utf16().cmp(b.encode_utf16()))))
        }
        _ => Err(Stuck::TypeMismatch {
            op: name,
            expected: "number or string",
            got: l.type_string(),
        }),
    }
}

fn strict_equal(l: &Value, r: &Value) -> bool {
    match (l, r) {
        (Value::Number(a), Value::Number(b)) => a == b,
        (Value::String(a), Value::String(b)) => a == b,
        (Value::Boolean(a), Value::Boolean(b)) => a == b,
        (Value::Null, Value::Null) | (Value::Undefined, Value::Undefined) => true,
        (Value::Array(a), Value::Array(b)) => a == b,
        (Value::Object(a), Value::Object(b)) => a == b,
        _ => false,
    }
}

/// `==`: as `===`, except that `null` and `undefined` are equal to each
/// other (`x != null` tests for both). Its coercions between other types
/// aren't modelled.
fn loose_equal(l: &Value, r: &Value) -> bool {
    let nothing = |v: &Value| matches!(v, Value::Null | Value::Undefined);
    strict_equal(l, r) || (nothing(l) && nothing(r))
}

/// A number as JavaScript writes it (`Number::toString`): the shortest
/// digits that read back as the number, written out in full from 1e-6 up
/// to 1e21 and in exponent form outside, `-0` as `0`, and `NaN`,
/// `Infinity`, `-Infinity` by name.
pub fn js_number_to_string(n: f64) -> String {
    if n.is_nan() {
        return "NaN".into();
    }
    if n == 0.0 {
        return "0".into();
    }
    if n.is_infinite() {
        return if n > 0.0 { "Infinity" } else { "-Infinity" }.into();
    }
    if n < 0.0 {
        return format!("-{}", js_number_to_string(-n));
    }
    // Rust's `{:e}` writes the shortest digits that read back as `n`,
    // `d.ddde±x`; of two as short and as close, JavaScript takes the even
    // one, as formatting with that many digits does (it rounds exactly, a
    // tie to even).
    let shortest = format!("{n:e}");
    let k = shortest
        .split_once('e')
        .expect("an exponent")
        .0
        .chars()
        .filter(|c| c.is_ascii_digit())
        .count();
    let s = format!("{:.*e}", k - 1, n);
    let (mantissa, exp) = s.split_once('e').expect("an exponent");
    let digits: String = mantissa.chars().filter(|c| *c != '.').collect();
    let k = digits.len() as i64;
    let e: i64 = exp.parse().expect("an integer exponent");
    // The value is 0.digits × 10^p.
    let p = e + 1;
    if k <= p && p <= 21 {
        format!("{digits}{}", "0".repeat((p - k) as usize))
    } else if 0 < p && p <= 21 {
        format!("{}.{}", &digits[..p as usize], &digits[p as usize..])
    } else if -6 < p && p <= 0 {
        format!("0.{}{digits}", "0".repeat((-p) as usize))
    } else {
        let sign = if p >= 1 { "+" } else { "-" };
        let x = (p - 1).abs();
        if k == 1 {
            format!("{digits}e{sign}{x}")
        } else {
            format!("{}.{}e{sign}{x}", &digits[..1], &digits[1..])
        }
    }
}

/// JavaScript's ToString of `v`, as a template literal's `${v}` runs it:
/// a primitive as it is written; an array its elements', joined by `,`
/// (`null` and `undefined` as nothing, an array met again inside itself as
/// nothing); an object through its own `toString`, if it has one that is a
/// function giving a primitive, and then its own `valueOf`, a `TypeError`
/// (stuck) if neither gives one, and `[object Object]` if it has no
/// `toString` (`Object.prototype`'s). A function's source text isn't kept.
fn to_js_string(state: &mut State, v: &Value, seen: &mut Vec<Loc>) -> Result<String, Stuck> {
    match v {
        Value::Array(loc) => {
            if seen.contains(loc) {
                return Ok(String::new());
            }
            let items = match state.heap.get(*loc) {
                Some(Cell::Array(items)) => items.clone(),
                _ => return Err(Stuck::NotImplemented("array loc not Array cell")),
            };
            seen.push(*loc);
            let mut parts = Vec::with_capacity(items.len());
            for x in &items {
                parts.push(match x {
                    Value::Null | Value::Undefined => String::new(),
                    x => to_js_string(state, x, seen)?,
                });
            }
            seen.pop();
            Ok(parts.join(","))
        }
        Value::Object(_) => {
            for (i, name) in ["toString", "valueOf"].into_iter().enumerate() {
                let Ok(m) = read_member(&state.heap, v, name) else {
                    if i == 0 {
                        return Ok("[object Object]".to_string());
                    }
                    break;
                };
                let m = run_getter(state, v, m)?;
                if !matches!(m, Value::Closure(_) | Value::Builtin(_)) {
                    continue;
                }
                let r = apply(state, m, Some(v.clone()), Vec::new())?;
                if !matches!(
                    r,
                    Value::Array(_)
                        | Value::Object(_)
                        | Value::Closure(_)
                        | Value::Builtin(_)
                        | Value::Promise(_)
                        | Value::Getter(_)
                ) {
                    return Ok(value_to_string(&r));
                }
            }
            Err(Stuck::TypeMismatch {
                op: "a conversion to a string",
                expected: "an object that converts to a primitive",
                got: "object",
            })
        }
        Value::Closure(_) | Value::Builtin(_) | Value::Getter(_) => {
            Err(Stuck::NotImplemented("a function's source text"))
        }
        Value::Promise(_) => Ok("[object Promise]".to_string()),
        _ => Ok(value_to_string(v)),
    }
}

fn value_to_string(v: &Value) -> String {
    match v {
        Value::Number(n) => js_number_to_string(*n),
        Value::String(s) => s.clone(),
        Value::Boolean(b) => b.to_string(),
        Value::Null => "null".to_string(),
        Value::Undefined => "undefined".to_string(),
        _ => format!("{}", v),
    }
}

// ---------------------------------------------------------------------
// Statement evaluation.
// ---------------------------------------------------------------------

pub fn eval_stmt(
    state: &mut State,
    env: &RuntimeEnv,
    stmt: &Stmt,
) -> Result<(StmtOutcome, RuntimeEnv), Stuck> {
    state.tick()?;
    match stmt {
        Stmt::Empty { .. } => Ok((StmtOutcome::Normal(Value::Undefined), env.clone())),

        Stmt::Block { body, .. } => {
            let (outcome, _) = eval_block(state, env, body)?;
            Ok((outcome, env.clone()))
        }

        Stmt::Expr { expression, .. } => {
            let v = eval_expr(state, env, expression)?;
            Ok((StmtOutcome::Normal(v), env.clone()))
        }

        Stmt::Var {
            kind: _,
            declarations,
            ..
        } => {
            let mut new_env = env.clone();
            for decl in declarations {
                let v = match &decl.init {
                    Some(e) => eval_expr(state, &new_env, e)?,
                    None => Value::Undefined,
                };
                let loc = state.alloc_var(v);
                new_env = new_env.extend(decl.name.clone(), loc);
            }
            Ok((StmtOutcome::Normal(Value::Undefined), new_env))
        }

        Stmt::FunctionDecl {
            name, params, body, ..
        } => {
            let closure = Value::Closure(Closure {
                name: Some(name.clone()),
                params: params.iter().map(|p| p.name.clone()).collect(),
                optional: optional_params(params),
                body: body.clone(),
                env: env.clone(),
                arrow: false,
                constructor: true,
            });
            let loc = state.alloc_var(closure);
            let new_env = env.extend(name.clone(), loc);
            Ok((StmtOutcome::Normal(Value::Undefined), new_env))
        }

        Stmt::Return { argument, .. } => {
            let v = match argument {
                Some(e) => eval_expr(state, env, e)?,
                None => Value::Undefined,
            };
            Ok((StmtOutcome::Return(v), env.clone()))
        }

        Stmt::Throw { argument, .. } => {
            let v = eval_expr(state, env, argument)?;
            Ok((StmtOutcome::Throw(v), env.clone()))
        }

        Stmt::Break { label, .. } => Ok((StmtOutcome::Break(label.clone()), env.clone())),
        Stmt::Continue { label, .. } => Ok((StmtOutcome::Continue(label.clone()), env.clone())),

        Stmt::If {
            test,
            consequent,
            alternate,
            ..
        } => {
            let t = eval_expr(state, env, test)?;
            let outcome = if t.truthy() {
                eval_stmt(state, env, consequent)?.0
            } else if let Some(alt) = alternate {
                eval_stmt(state, env, alt)?.0
            } else {
                StmtOutcome::Normal(Value::Undefined)
            };
            Ok((outcome, env.clone()))
        }

        Stmt::While { test, body, .. } => {
            loop {
                state.tick()?;
                let t = eval_expr(state, env, test)?;
                if !t.truthy() {
                    break;
                }
                match eval_stmt(state, env, body)?.0 {
                    StmtOutcome::Normal(_) | StmtOutcome::Continue(None) => continue,
                    StmtOutcome::Break(None) => break,
                    other => return Ok((other, env.clone())),
                }
            }
            Ok((StmtOutcome::Normal(Value::Undefined), env.clone()))
        }

        Stmt::DoWhile { body, test, .. } => {
            loop {
                state.tick()?;
                match eval_stmt(state, env, body)?.0 {
                    StmtOutcome::Normal(_) | StmtOutcome::Continue(None) => {}
                    StmtOutcome::Break(None) => {
                        return Ok((StmtOutcome::Normal(Value::Undefined), env.clone()))
                    }
                    other => return Ok((other, env.clone())),
                }
                let t = eval_expr(state, env, test)?;
                if !t.truthy() {
                    break;
                }
            }
            Ok((StmtOutcome::Normal(Value::Undefined), env.clone()))
        }

        Stmt::For {
            init,
            test,
            update,
            body,
            ..
        } => {
            let mut loop_env = env.clone();
            if let Some(init) = init {
                match init {
                    ForInit::VarDecl(decls) => {
                        for decl in decls {
                            let v = match &decl.init {
                                Some(e) => eval_expr(state, &loop_env, e)?,
                                None => Value::Undefined,
                            };
                            let loc = state.alloc_var(v);
                            loop_env = loop_env.extend(decl.name.clone(), loc);
                        }
                    }
                    ForInit::Expr(e) => {
                        eval_expr(state, &loop_env, e)?;
                    }
                }
            }
            loop {
                state.tick()?;
                if let Some(test) = test {
                    let t = eval_expr(state, &loop_env, test)?;
                    if !t.truthy() {
                        break;
                    }
                }
                match eval_stmt(state, &loop_env, body)?.0 {
                    StmtOutcome::Normal(_) | StmtOutcome::Continue(None) => {}
                    StmtOutcome::Break(None) => break,
                    other => return Ok((other, env.clone())),
                }
                if let Some(update) = update {
                    eval_expr(state, &loop_env, update)?;
                }
            }
            Ok((StmtOutcome::Normal(Value::Undefined), env.clone()))
        }

        Stmt::ForIn {
            left, right, body, ..
        } => {
            let r = eval_expr(state, env, right)?;
            let keys: Vec<String> = match r {
                Value::Object(loc) => match state.heap.get(loc) {
                    Some(Cell::Object(props)) => props.keys().map(|k| k.0.clone()).collect(),
                    _ => return Err(Stuck::NotImplemented("for-in object cell")),
                },
                Value::Array(loc) => match state.heap.get(loc) {
                    Some(Cell::Array(v)) => (0..v.len()).map(|i| i.to_string()).collect(),
                    _ => return Err(Stuck::NotImplemented("for-in array cell")),
                },
                other => {
                    return Err(Stuck::TypeMismatch {
                        op: "for-in",
                        expected: "object or array",
                        got: other.type_string(),
                    })
                }
            };
            for key in keys {
                let v = Value::String(key);
                let loop_env = bind_for_lhs(state, env, left, v)?;
                match eval_stmt(state, &loop_env, body)?.0 {
                    StmtOutcome::Normal(_) | StmtOutcome::Continue(None) => continue,
                    StmtOutcome::Break(None) => break,
                    other => return Ok((other, env.clone())),
                }
            }
            Ok((StmtOutcome::Normal(Value::Undefined), env.clone()))
        }

        Stmt::ForOf {
            left, right, body, ..
        } => {
            let r = eval_expr(state, env, right)?;
            // An array is read afresh at each step, as JavaScript's array
            // iterator reads it: what the body adds is iterated too. A
            // string, which nothing changes, is iterated by code points.
            let chars: Option<Vec<Value>> = match &r {
                Value::Array(_) => None,
                Value::String(s) => Some(s.chars().map(|c| Value::String(c.to_string())).collect()),
                other => {
                    return Err(Stuck::TypeMismatch {
                        op: "for-of",
                        expected: "iterable",
                        got: other.type_string(),
                    })
                }
            };
            let mut i = 0;
            loop {
                let v = match (&r, &chars) {
                    (_, Some(cs)) => match cs.get(i) {
                        Some(c) => c.clone(),
                        None => break,
                    },
                    (Value::Array(loc), None) => match state.heap.get(*loc) {
                        Some(Cell::Array(v)) => match v.get(i) {
                            Some(x) => x.clone(),
                            None => break,
                        },
                        _ => return Err(Stuck::NotImplemented("for-of array cell")),
                    },
                    _ => unreachable!("an array or a string"),
                };
                i += 1;
                let loop_env = bind_for_lhs(state, env, left, v)?;
                match eval_stmt(state, &loop_env, body)?.0 {
                    StmtOutcome::Normal(_) | StmtOutcome::Continue(None) => continue,
                    StmtOutcome::Break(None) => break,
                    other => return Ok((other, env.clone())),
                }
            }
            Ok((StmtOutcome::Normal(Value::Undefined), env.clone()))
        }

        Stmt::Try {
            block,
            handler,
            finalizer,
            ..
        } => {
            // A `throw` out of a function called in the block reaches here
            // as `Stuck::UncaughtThrow`: it is the block's throw all the
            // same, and the handler and `finally` see it.
            let completed = |r: Result<(StmtOutcome, RuntimeEnv), Stuck>| match r {
                Ok((outcome, _)) => Ok(outcome),
                Err(Stuck::UncaughtThrow(v)) => Ok(StmtOutcome::Throw(v)),
                Err(e) => Err(e),
            };
            let outcome = completed(eval_stmt(state, env, block))?;
            let outcome = match outcome {
                StmtOutcome::Throw(v) => match handler {
                    Some(catch) => {
                        let loc = state.alloc_var(v);
                        let catch_env = env.extend(catch.param.clone(), loc);
                        completed(eval_stmt(state, &catch_env, &catch.body))?
                    }
                    None => StmtOutcome::Throw(v),
                },
                other => other,
            };
            if let Some(f) = finalizer {
                // An abrupt `finally` (`throw`, `return`, `break`,
                // `continue`) replaces the block's outcome.
                let final_outcome = completed(eval_stmt(state, env, f))?;
                if !matches!(final_outcome, StmtOutcome::Normal(_)) {
                    return Ok((final_outcome, env.clone()));
                }
            }
            Ok((outcome, env.clone()))
        }

        Stmt::Switch {
            discriminant,
            cases,
            ..
        } => {
            let d = eval_expr(state, env, discriminant)?;
            let mut matched = false;
            for case in cases {
                if !matched {
                    match &case.test {
                        Some(t) => {
                            let tv = eval_expr(state, env, t)?;
                            if strict_equal(&d, &tv) {
                                matched = true;
                            }
                        }
                        None => matched = true,
                    }
                }
                if matched {
                    for s in &case.consequent {
                        match eval_stmt(state, env, s)?.0 {
                            StmtOutcome::Normal(_) => continue,
                            StmtOutcome::Break(None) => {
                                return Ok((StmtOutcome::Normal(Value::Undefined), env.clone()));
                            }
                            other => return Ok((other, env.clone())),
                        }
                    }
                }
            }
            Ok((StmtOutcome::Normal(Value::Undefined), env.clone()))
        }

        Stmt::Labeled { body, .. } => eval_stmt(state, env, body),

        Stmt::Import { .. } | Stmt::Export { .. } => {
            Ok((StmtOutcome::Normal(Value::Undefined), env.clone()))
        }
    }
}

/// A module's statement with its `export` taken off: an exported
/// declaration runs as the declaration it is, `export default e` binds
/// `default` to `e`'s value, and an export list or a re-export runs
/// nothing here.
fn unexported(stmt: &Stmt) -> Stmt {
    use crate::ast::{ExportDecl, VarDeclarator};
    let Stmt::Export { declaration, span } = stmt else {
        return stmt.clone();
    };
    match declaration {
        ExportDecl::Var {
            kind,
            declarations,
            span,
        } => Stmt::Var {
            kind: *kind,
            declarations: declarations.clone(),
            span: *span,
        },
        ExportDecl::Function {
            name,
            params,
            body,
            type_annotation,
            name_span,
            span,
        } => Stmt::FunctionDecl {
            name: name.clone(),
            params: params.clone(),
            body: body.clone(),
            type_annotation: type_annotation.clone(),
            return_type_ast: None,
            name_span: *name_span,
            span: *span,
        },
        ExportDecl::Default {
            value:
                Expr::Function {
                    name: Some(name),
                    params,
                    body,
                    type_annotation,
                    arrow: false,
                    ..
                },
            span,
        } => Stmt::FunctionDecl {
            name: name.clone(),
            params: params.clone(),
            body: body.clone(),
            type_annotation: type_annotation.clone(),
            return_type_ast: None,
            name_span: None,
            span: *span,
        },
        ExportDecl::Default { value, span } => Stmt::Var {
            kind: crate::ast::VarKind::Const,
            declarations: vec![VarDeclarator {
                name: "default".to_string(),
                init: Some(value.clone()),
                type_annotation: None,
                type_ast: None,
                kind: crate::ast::VarKind::Const,
                span: *span,
            }],
            span: *span,
        },
        ExportDecl::List { .. } | ExportDecl::From { .. } => Stmt::Empty { span: *span },
    }
}

fn eval_block(
    state: &mut State,
    env: &RuntimeEnv,
    body: &[Stmt],
) -> Result<(StmtOutcome, RuntimeEnv), Stuck> {
    let owned: Vec<Stmt>;
    let body = if body.iter().any(|s| matches!(s, Stmt::Export { .. })) {
        owned = body.iter().map(unexported).collect();
        &owned[..]
    } else {
        body
    };
    // JS hoists `var` and `function` declarations to the top of their
    // enclosing scope. We approximate by pre-allocating a `Cell::Var`
    // for every directly-declared name in this block and binding it in
    // `block_env` before any statement runs. This is what lets a
    // closure defined earlier in the block see assignments to names
    // declared later in the same block.
    let mut block_env = env.clone();
    let mut already_bound = crate::fxhash::HashSet::default();
    for s in body {
        for name in declared_names(s) {
            if already_bound.insert(name.to_string()) {
                let loc = state.alloc_var(Value::Undefined);
                if in_dead_zone(s, name) {
                    if let Some(cell) = state.heap.get_mut(loc) {
                        *cell = Cell::DeadZone;
                    }
                }
                block_env = block_env.extend(name.to_string(), loc);
            }
        }
    }

    // Now bind every `function f() { ... }` to the closure value at
    // the loc we pre-allocated above. The closure captures `block_env`,
    // which already contains every var name in the scope.
    for s in body {
        if let Stmt::FunctionDecl {
            name, params, body, ..
        } = s
        {
            let closure = Value::Closure(Closure {
                name: Some(name.clone()),
                params: params.iter().map(|p| p.name.clone()).collect(),
                optional: optional_params(params),
                body: body.clone(),
                env: block_env.clone(),
                arrow: false,
                constructor: true,
            });
            let loc = block_env
                .lookup(name)
                .expect("function name was pre-allocated");
            if let Some(Cell::Var(slot)) = state.heap.get_mut(loc) {
                *slot = closure;
            }
        }
    }

    let mut last = Value::Undefined;
    for stmt in body {
        if matches!(stmt, Stmt::FunctionDecl { .. }) {
            continue; // already hoisted above
        }
        // For `var` decls, write into the pre-allocated cell instead
        // of allocating a fresh one (otherwise a closure captured
        // before the decl wouldn't see the new value).
        if let Stmt::Var { declarations, .. } = stmt {
            for decl in declarations {
                let v = match &decl.init {
                    Some(e) => eval_expr(state, &block_env, e)?,
                    None => Value::Undefined,
                };
                let loc = block_env
                    .lookup(&decl.name)
                    .expect("var name was pre-allocated");
                if let Some(cell) = state.heap.get_mut(loc) {
                    *cell = Cell::Var(v);
                }
            }
            continue;
        }
        let (outcome, new_env) = eval_stmt(state, &block_env, stmt)?;
        block_env = new_env;
        match outcome {
            StmtOutcome::Normal(v) => last = v,
            other => return Ok((other, block_env)),
        }
    }
    Ok((StmtOutcome::Normal(last), block_env))
}

/// Whether `name`, which `stmt` declares, is in its dead zone until that
/// has run.
fn in_dead_zone(stmt: &Stmt, name: &str) -> bool {
    let declarations = match stmt {
        Stmt::Var { declarations, .. }
        | Stmt::Export {
            declaration: crate::ast::ExportDecl::Var { declarations, .. },
            ..
        } => declarations,
        _ => return false,
    };
    declarations
        .iter()
        .any(|d| d.name == name && d.kind != crate::ast::VarKind::Var)
}

/// Names directly declared by `stmt` (not by nested blocks).
fn declared_names(stmt: &Stmt) -> Vec<&str> {
    match stmt {
        Stmt::Var { declarations, .. } => declarations.iter().map(|d| d.name.as_str()).collect(),
        Stmt::FunctionDecl { name, .. } => vec![name.as_str()],
        Stmt::Export { declaration, .. } => match declaration {
            crate::ast::ExportDecl::Var { declarations, .. } => {
                declarations.iter().map(|d| d.name.as_str()).collect()
            }
            crate::ast::ExportDecl::Function { name, .. } => vec![name.as_str()],
            crate::ast::ExportDecl::Default { value, .. } => match value {
                crate::ast::Expr::Function {
                    name: Some(name), ..
                } => vec![name.as_str(), "default"],
                _ => vec!["default"],
            },
            crate::ast::ExportDecl::List { .. } => Vec::new(),
            crate::ast::ExportDecl::From { .. } => Vec::new(),
        },
        _ => Vec::new(),
    }
}

fn bind_for_lhs(
    state: &mut State,
    env: &RuntimeEnv,
    lhs: &ForInLhs,
    value: Value,
) -> Result<RuntimeEnv, Stuck> {
    match lhs {
        ForInLhs::VarDecl(name, _, _, _) => {
            let loc = state.alloc_var(value);
            Ok(env.extend(name.clone(), loc))
        }
        ForInLhs::Expr(e) => {
            assign_to(state, env, e, value)?;
            Ok(env.clone())
        }
    }
}

/// Run a `Program`'s top-level statements to completion. The returned
/// value is the value of the last statement (matching how the type
/// inferencer reports a program's "type").
pub fn run_program(
    state: &mut State,
    env: &RuntimeEnv,
    program: &crate::ast::Program,
) -> Result<Value, Stuck> {
    let (outcome, _) = eval_block(state, env, &program.statements)?;
    match outcome {
        StmtOutcome::Normal(v) => Ok(v),
        StmtOutcome::Return(v) => Ok(v),
        StmtOutcome::Throw(v) => Err(Stuck::UncaughtThrow(v)),
        StmtOutcome::Break(_) | StmtOutcome::Continue(_) => {
            Err(Stuck::NotImplemented("top-level break/continue"))
        }
    }
}
