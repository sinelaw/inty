//! Definite assignment, and the temporal dead zone.
//!
//! Every `var` / `let` / `const` name of a scope is visible to the whole
//! scope for *typing* (so hoisted functions can refer to bindings declared
//! later — the IIFE-library pattern), but at run time reading a `let` /
//! `const` before its declaration has run throws a `ReferenceError`, and
//! reading a `let x;` or a `var` nothing has assigned yet gives `undefined`,
//! not a value of its type. Neither is visible to type inference, so this
//! pass finds them: the definite-assignment analysis of Java (JLS chapter
//! 16), extended to the functions a program calls by a summary of each.
//!
//! **Within a function** the statements are walked in the order they run,
//! with the set of variables surely declared, and surely assigned, at each
//! point (`State`). Where paths join, only what all of them assigned is
//! assigned: after an `if` both of whose branches assign, after a loop
//! nothing its body does, in a `catch` nothing its `try` does. A path that
//! ends (`return`, `throw`, `break`) constrains nothing after it. A test
//! says more on each of its outcomes: where `x === undefined` is false, or
//! `x` is true, or `x` equals something else, `x` was assigned. Once assigned, a variable never holds
//! `undefined` again unless its type says so, whatever runs in between, so
//! the set only grows along a path and what holds at a point holds at every
//! later one.
//!
//! **A function** is walked by itself, for two things, each a fixed point
//! over the functions that call each other:
//!
//! 1. what it has surely assigned when it returns (`Summary`), which a call
//!    of it adds to the state there. Every function starts as never
//!    returning, which assigns everything, and is walked again when one it
//!    calls turns out to assign less;
//! 2. what may be unassigned when it is called (`Entry`): what may be at any
//!    of its calls. Every function starts with nothing, and is walked again
//!    when that grows. Its uses are checked against it.
//!
//! A call is of a known function if its callee is a declaration, a function
//! literal bound to a name nothing else gives a value, or one called on the
//! spot. The pass follows no function passed to another, so the work grows
//! with the program and not with the ways its functions are called.
//!
//! **A function used as a value** (stored, passed, returned) may be called
//! from then on by code not followed, at once included. What may be
//! unassigned there may be when it runs, but not surely (each function has
//! an `Entry` for the calls the pass sees, and one for any that may come:
//! `TdzViolation::sure`); it surely assigns nothing. One held by an object
//! or array literal, or another name for a function, is used where the
//! binding that holds it is (`Var::holds`).
//!
//! **What runs later.** The part of an `async` function after its first
//! `await` runs once the code that called it has ended or awaits something
//! itself; so does a callback given to `setTimeout` (`ASYNC_HOSTS`). It is
//! pending (`Point::pending`): it runs at the next `await`, or when the
//! function that made the call has ended, in its caller. (An exception may
//! end that function first, before a declaration has run: in the dead zone,
//! one failure after another, not looked for. But a `let x;` then still
//! holds `undefined`, which is a wrong value: see `Walker::may_throw`.) Called
//! without `await`, an `async` function surely assigns nothing; `await f()`
//! runs it to its end. The functions an importer may call run after the
//! program, in any order: one's assignments aren't another's.
//!
//! (A `class` is lowered to a function declaration, which is hoisted: its
//! dead zone isn't checked.)
//!
//! What is found is one of three things:
//!
//! * a read of a variable that is declared and may be unassigned is of its
//!   type or `undefined`, and is typed so (`TdzReport::maybe_unassigned`): a
//!   use that needs a value is rejected, and a test first passes;
//! * a read in the dead zone that the pass sees run throws: an error;
//! * a read in the dead zone in a function that may be called by then isn't
//!   known to throw. It is a `ReferenceError` if it does, not a value of the
//!   wrong type: a fault (see "Faults" in `docs/type-system.md`), and a
//!   warning, one for each variable.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::rc::Rc;

use crate::fxhash::{HashMap, HashSet};

use super::{
    AssignOp, BinOp, ChainSegment, ExportDecl, Expr, ForInLhs, ForInit, ImportSpecifier, Literal,
    Param, PropDef, Stmt, UnaryOp, VarDeclarator, VarKind,
};
use crate::span::Span;

/// A read (or write) of a binding before its initialisation has run, or
/// that may run then.
#[derive(Debug, Clone, PartialEq)]
pub struct TdzViolation {
    pub name: String,
    pub span: Span,
    pub kind: VarKind,
    /// Whether the read surely runs there. If not, it is in a function that
    /// may be called from there on by code the pass doesn't follow.
    pub sure: bool,
}

impl TdzViolation {
    /// Whether it is a fault that may happen, to warn of, and not an error:
    /// a read in the dead zone in a function that may not be called by
    /// then.
    pub fn is_warning(&self) -> bool {
        self.kind != VarKind::Var && !self.sure
    }

    pub fn message(&self) -> String {
        let name = &self.name;
        match (self.kind, self.sure) {
            (VarKind::Var, true) => format!(
                "'{name}' is read before it is assigned: it may still be `undefined` here, not a value of its declared type"
            ),
            (VarKind::Var, false) => format!(
                "'{name}' may be read before it is assigned: this is in a function that may run \
                 before then (it was stored, passed on or left waiting), when it is still \
                 `undefined`, not a value of its declared type"
            ),
            (_, true) => format!(
                "'{name}' is used before its declaration has run (temporal dead zone): running this throws a ReferenceError"
            ),
            (_, false) => format!(
                "'{name}' may be used before its declaration has run (temporal dead zone): this is \
                 in a function that may run before then (it was stored, passed on or left waiting), \
                 which throws a ReferenceError"
            ),
        }
    }
}

/// Check a whole program (or module) body.
pub fn check_program(stmts: &[Stmt]) -> Vec<TdzViolation> {
    analyse(stmts).violations
}

/// What the pass finds: the reads that throw or may, and those that may
/// read `undefined` from a binding that holds it until it is assigned (a
/// `let x;`, or a `var` before its assignment has run).
#[derive(Debug, Default)]
pub struct TdzReport {
    /// In source order. Of those to warn of, one for each variable.
    pub violations: Vec<TdzViolation>,
    /// The spans `(start, end)` of the reads of a `let x;` or a `var` that
    /// may run before it is assigned: their type is the binding's or
    /// `undefined`.
    pub maybe_unassigned: HashSet<(usize, usize)>,
    /// The variables exported (by their name in the module) that may still
    /// be unassigned when it has run: an importer reads the binding's type
    /// or `undefined`.
    pub unassigned_exports: HashSet<String>,
}

/// [`check_program`], with the reads that may be of `undefined`.
pub fn analyse(stmts: &[Stmt]) -> TdzReport {
    let w = run(stmts);
    let mut warned = HashSet::default();
    let violations = w
        .found
        .into_iter()
        .map(|(_, (v, var))| (v, var))
        .filter(|(v, var)| !v.is_warning() || warned.insert(*var))
        .map(|(v, _)| v)
        .collect();
    TdzReport {
        violations,
        maybe_unassigned: w.maybe_unassigned,
        unassigned_exports: w.unassigned_exports,
    }
}

/// Host functions that never call their callback synchronously, but from
/// the event loop, after the script that passed it has run (HTML's timers,
/// animation frames and idle callbacks, and microtasks). Not
/// `addEventListener`: `dispatchEvent` and `click()` run a listener
/// synchronously.
const ASYNC_HOSTS: [&str; 5] = [
    "setTimeout",
    "setInterval",
    "requestAnimationFrame",
    "requestIdleCallback",
    "queueMicrotask",
];

/// `Array` methods that call their callback before they return: a
/// callback given to one, on an array literal, runs there.
const SYNC_ARRAY_METHODS: [&str; 11] = [
    "forEach",
    "map",
    "filter",
    "find",
    "findIndex",
    "some",
    "every",
    "reduce",
    "reduceRight",
    "flatMap",
    "sort",
];

// ---- facts ------------------------------------------------------------

type VarId = usize;
type FnId = usize;

/// A set of facts of variables: for each, that its declaration has run, and
/// that it was assigned.
#[derive(Debug, Clone, Default)]
struct Facts(Vec<u64>);

impl PartialEq for Facts {
    fn eq(&self, other: &Facts) -> bool {
        let n = self.0.len().min(other.0.len());
        self.0[..n] == other.0[..n] && self.0[n..].iter().chain(&other.0[n..]).all(|w| *w == 0)
    }
}

impl Facts {
    fn has(&self, bit: usize) -> bool {
        self.0
            .get(bit / 64)
            .is_some_and(|w| w & (1 << (bit % 64)) != 0)
    }

    fn insert(&mut self, bit: usize) {
        if self.0.len() <= bit / 64 {
            self.0.resize(bit / 64 + 1, 0);
        }
        self.0[bit / 64] |= 1 << (bit % 64);
    }

    fn remove(&mut self, bit: usize) {
        if let Some(w) = self.0.get_mut(bit / 64) {
            *w &= !(1 << (bit % 64));
        }
    }

    fn is_empty(&self) -> bool {
        self.0.iter().all(|w| *w == 0)
    }

    /// Keep those also in `other`.
    fn keep(&mut self, other: &Facts) {
        self.0.truncate(other.0.len());
        for (a, b) in self.0.iter_mut().zip(&other.0) {
            *a &= b;
        }
    }

    /// Add those in `other`; whether any was new.
    fn add(&mut self, other: &Facts) -> bool {
        let mut new = false;
        for (i, b) in other.0.iter().enumerate().filter(|(_, b)| **b != 0) {
            if self.0.len() <= i {
                self.0.resize(other.0.len(), 0);
            }
            new |= b & !self.0[i] != 0;
            self.0[i] |= b;
        }
        new
    }

    /// Drop those in `other`.
    fn drop_all(&mut self, other: &Facts) {
        for (a, b) in self.0.iter_mut().zip(&other.0) {
            *a &= !b;
        }
    }
}

/// That an `await` has run since the function was called: the bit no
/// variable has.
const SUSPENDED: usize = 0;

fn declared(v: VarId) -> usize {
    2 * v + 2
}

fn assigned(v: VarId) -> usize {
    2 * v + 3
}

/// What an occurrence of a variable needs of it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Use {
    Read,
    /// `x += 1`, `x++`: reads it, and gives `x`'s type.
    Update,
    /// `x = e` needs it declared. So does `x ??= e`, which tests it.
    Store,
}

/// Which part of a function runs.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Part {
    /// All of it: a timer's callback.
    Whole,
    /// Up to an `async` function's first `await`.
    Start,
    /// What comes after an `async` function's first `await`.
    Rest,
}

/// What was left to run later: which part of which function; and the
/// function it was left by, of those that have ended since (at first the
/// function itself), whose caller's variables are what is still open. Each
/// with what was surely assigned meanwhile.
type Later = BTreeMap<(FnId, Part, FnId), Left>;

#[derive(Debug, Clone, PartialEq)]
struct Left {
    facts: Rc<Facts>,
    /// Whether what an exception leaves unassigned was already passed on
    /// (`Walker::may_throw`).
    thrown: bool,
}

/// Add what `other` leaves to `later`: of what both do, what either may
/// find.
fn merge(later: &mut Later, other: &Later) {
    for (key, left) in other {
        match later.get_mut(key) {
            Some(had) => {
                if !Rc::ptr_eq(&had.facts, &left.facts) && had.facts != left.facts {
                    Rc::make_mut(&mut had.facts).keep(&left.facts);
                }
                had.thrown &= left.thrown;
            }
            None => {
                later.insert(*key, left.clone());
            }
        }
    }
}

/// A point the program can be at.
#[derive(Debug, Clone, Default)]
struct Point {
    /// What holds there, since the function was entered.
    facts: Facts,
    /// What runs at the next `await`, or once this function has ended.
    pending: Rc<Later>,
}

impl Point {
    /// What is pending finds what holds here, whatever is forgotten next
    /// (at a join, or for a loop's next run).
    fn settle(&mut self) {
        if self.pending.is_empty() {
            return;
        }
        for left in Rc::make_mut(&mut self.pending).values_mut() {
            Rc::make_mut(&mut left.facts).add(&self.facts);
        }
    }

    /// Where this and `other` meet.
    fn meet(&mut self, mut other: Point) {
        if self.facts != other.facts {
            self.settle();
            other.settle();
            self.facts.keep(&other.facts);
        }
        self.leave(&other.pending);
    }

    fn leave(&mut self, later: &Rc<Later>) {
        if later.is_empty() || Rc::ptr_eq(&self.pending, later) {
            return;
        }
        if self.pending.is_empty() {
            self.pending = later.clone();
        } else {
            merge(Rc::make_mut(&mut self.pending), later);
        }
    }
}

/// `None` where no path leads.
type State = Option<Point>;

fn join(a: State, b: State) -> State {
    match (a, b) {
        (Some(mut a), Some(b)) => {
            a.meet(b);
            Some(a)
        }
        (a, None) => a,
        (None, b) => b,
    }
}

/// What a call of a function does for its caller.
#[derive(Debug, Clone, Default, PartialEq)]
struct Summary {
    /// The variables outside it that it has surely assigned when it
    /// returns, `async` code included; `None` if it never does (or for one
    /// not summarised yet).
    end: Option<Facts>,
    /// What it leaves to run later, when it returns.
    pending: Later,
    /// All it ever leaves to run later: it may end by an exception.
    left: Later,
}

/// The variables outside a function that may be unassigned when it runs
/// (or not declared): in the call, and after its first `await`.
#[derive(Debug, Clone, Default)]
struct Entry([Facts; 2]);

/// Whether an entry is of the calls the pass sees run, or of any that may.
const SEEN: usize = 0;
const ANY: usize = 1;

struct Var {
    name: String,
    /// `None` for one that always holds a value: a parameter, a function
    /// declaration, an import, a caught value.
    kind: Option<VarKind>,
    /// The function whose variable it is.
    owner: FnId,
    /// The function it is bound to where it is declared.
    func: Option<FnId>,
    /// What its declaration's value holds, a literal's functions (`const lib
    /// = { run: helper }`) or another name for one: used where it is.
    holds: Vec<Value>,
    /// Whether it holds `undefined` once declared (`let x;`) or before (a
    /// `var`), until it is assigned.
    starts_undefined: bool,
    /// Whether anything but its declaration assigns it.
    reassigned: bool,
}

/// What a value may be called through: a function, or what a variable
/// holds.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Value {
    Function(FnId),
    Variable(VarId),
}

struct Function<'a> {
    name: Option<&'a str>,
    params: &'a [Param],
    /// A setter's parameter.
    setter: Option<&'a str>,
    body: &'a Stmt,
    is_async: bool,
    scope: Rc<Scope>,
    /// The function it is made in.
    parent: FnId,
    summary: Rc<Summary>,
    /// The functions that use its summary.
    callers: BTreeSet<FnId>,
    /// `SEEN` and `ANY`.
    entry: [Entry; 2],
}

/// Which scope of the program one is: by the address of its node, of each
/// kind (a block starts where its first statement does).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum ScopeKey {
    /// A function's (or the program's) `var`s.
    Vars(usize),
    /// A function literal's own name, in its body.
    Name(usize),
    Params(usize),
    Block(usize),
    /// A loop's header, or a `switch`'s cases.
    Header(usize),
    Catch(usize),
}

struct Scope {
    names: HashMap<String, VarId>,
    parent: Option<Rc<Scope>>,
}

fn lookup(scope: &Rc<Scope>, name: &str) -> Option<VarId> {
    let mut at = Some(scope);
    while let Some(s) = at {
        if let Some(&v) = s.names.get(name) {
            return Some(v);
        }
        at = s.parent.as_ref();
    }
    None
}

/// Where a `break` or a `continue` goes.
struct Target<'a> {
    labels: Vec<&'a str>,
    /// A loop takes `continue`, and a loop or a `switch` a `break` with no
    /// label.
    is_loop: bool,
    is_switch: bool,
    breaks: State,
    continues: State,
}

/// A function being walked.
struct Ctx<'a> {
    id: FnId,
    state: State,
    /// All it left to run later so far, whatever path did.
    left: Later,
    /// How many `await`s were walked.
    awaits: usize,
    /// The state at each `return`, joined.
    returned: State,
    targets: Vec<Target<'a>>,
}

/// What the functions are walked for.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
enum Phase {
    /// The variables, and what each is bound to.
    #[default]
    Bind,
    /// What each function has assigned when it returns (`Summary`).
    Assign,
    /// What may be unassigned where each function runs (`Entry`), and the
    /// uses that finds.
    Check,
}

#[derive(Default)]
struct Walker<'a> {
    program: &'a [Stmt],
    phase: Phase,
    vars: Vec<Var>,
    /// Variables by the scope that declares them and name: the same each
    /// time it is walked.
    var_ids: HashMap<(ScopeKey, String), VarId>,
    /// The facts of each function's own variables.
    own: HashMap<FnId, Facts>,
    /// The facts of the variables a function made in this one sees.
    visible: HashMap<FnId, Rc<Facts>>,
    /// That each variable that starts `undefined` was assigned.
    from_undefined: Facts,
    fns: Vec<Function<'a>>,
    /// Functions by the address of their body.
    fn_ids: HashMap<usize, FnId>,
    ctx: Vec<Ctx<'a>>,
    /// The functions to walk again, each once.
    queue: VecDeque<FnId>,
    queued: HashSet<FnId>,
    /// How many function bodies were walked.
    walks: usize,
    /// What each function calls or gives away.
    uses: HashMap<FnId, BTreeSet<FnId>>,
    /// What an importer can call, or read.
    exported: Vec<Value>,
    /// The variables called through in their dead zone by a function that
    /// may run later: what they hold may be called from their declaration
    /// on.
    early: HashSet<VarId>,
    /// What the uses found lack, by span, with the variable.
    found: BTreeMap<(usize, usize), (TdzViolation, VarId)>,
    maybe_unassigned: HashSet<(usize, usize)>,
    unassigned_exports: HashSet<String>,
}

/// The function that is the program itself.
const PROGRAM: FnId = usize::MAX;

fn run(stmts: &[Stmt]) -> Walker<'_> {
    let mut w = Walker {
        program: stmts,
        ..Walker::default()
    };
    // The variables, and the functions, walked as they are found.
    w.walk(PROGRAM);
    let mut f = 0;
    while f < w.fns.len() {
        w.walk(f);
        f += 1;
    }
    // What each function has assigned when it returns. Each starts as never
    // returning, and is walked again when what it calls turns out to assign
    // less: the greatest fixed point.
    // (Those it calls first, so that few are.)
    w.phase = Phase::Assign;
    for f in w.callees_first() {
        w.walk(f);
    }
    w.settle_queue();
    // Then, with that known, what may be unassigned where each runs. That
    // starts as nothing, and a function is walked again when it turns out to
    // be more: the least fixed point.
    w.phase = Phase::Check;
    w.enqueue(PROGRAM);
    (0..w.fns.len()).for_each(|f| w.enqueue(f));
    w.settle_queue();
    w
}

fn address<T>(node: &T) -> usize {
    node as *const T as usize
}

/// Whether a `for` loop's test is true when it is first run, of constants
/// alone: `for (let i = 0; i < 4; …)`, `for (i = 0; i < 4; …)`.
fn holds_at_first(init: &ForInit, test: &Expr) -> bool {
    let number = |e: &Expr| match e {
        Expr::Lit {
            value: Literal::Number(n),
            ..
        } => Some(*n),
        _ => None,
    };
    let Expr::Binary {
        op, left, right, ..
    } = test
    else {
        return false;
    };
    let (Expr::Ident { name, .. }, Some(limit)) = (left.as_ref(), number(right)) else {
        return false;
    };
    // (Of more than one, the last could assign it again.)
    let (counter, start) = match init {
        ForInit::VarDecl(decls) => match &decls[..] {
            [VarDeclarator {
                name,
                init: Some(init),
                ..
            }] => (name, init),
            _ => return false,
        },
        ForInit::Expr(Expr::Assign {
            op: AssignOp::Assign,
            left,
            right,
            ..
        }) => match left.as_ref() {
            Expr::Ident { name, .. } => (name, right.as_ref()),
            _ => return false,
        },
        ForInit::Expr(_) => return false,
    };
    counter == name
        && number(start).is_some_and(|n| match op {
            BinOp::Lt => n < limit,
            BinOp::LtEq => n <= limit,
            BinOp::Gt => n > limit,
            BinOp::GtEq => n >= limit,
            _ => false,
        })
}

/// The name declared by a pattern's temporary, always assigned.
fn is_temporary(name: &str) -> bool {
    name.starts_with("$destr$")
}

impl<'a> Walker<'a> {
    // ---- the walk of a function ----------------------------------------

    fn enqueue(&mut self, f: FnId) {
        if self.queued.insert(f) {
            self.queue.push_back(f);
        }
    }

    fn settle_queue(&mut self) {
        while let Some(f) = self.queue.pop_front() {
            self.queued.remove(&f);
            self.walk(f);
        }
    }

    fn ctx(&mut self) -> &mut Ctx<'a> {
        self.ctx.last_mut().expect("a function being walked")
    }

    fn walk(&mut self, f: FnId) {
        self.walks += 1;
        self.ctx.push(Ctx {
            id: f,
            state: Some(Point::default()),
            left: Later::new(),
            awaits: 0,
            returned: None,
            targets: Vec::new(),
        });
        if f == PROGRAM {
            self.walk_program();
            self.ctx.pop();
            return;
        }
        self.walk_body(f);
        let summary = self.leave();
        self.ctx.pop();
        if self.phase == Phase::Assign && *self.fns[f].summary != summary {
            self.fns[f].summary = Rc::new(summary);
            for caller in self.fns[f].callers.clone() {
                self.enqueue(caller);
            }
        }
    }

    fn walk_program(&mut self) {
        let stmts = self.program;
        self.exported.clear();
        let key = ScopeKey::Vars(stmts.as_ptr() as usize);
        let scope = self.scope_of(key, None, |w, names| w.hoist_vars(stmts, names));
        let scope = self.block_scope(stmts, &scope);
        self.stmts(stmts, &scope);
        // The program has run: what is pending does, and what an importer
        // may call, or a function nothing uses that a script declares.
        self.run_pending();
        for value in self.exported.clone() {
            if let (Value::Variable(v), Phase::Check) = (value, self.phase) {
                if self.vars[v].starts_undefined && self.lacks(assigned(v), ANY) {
                    self.unassigned_exports.insert(self.vars[v].name.clone());
                }
            }
            self.give_away(value);
        }
        if self.phase == Phase::Check {
            for f in self.unused() {
                self.give_away(Value::Function(f));
            }
        }
    }

    /// The top-level functions the program doesn't reach, called by nothing
    /// it has but one another: of those that call each other, one.
    fn unused(&self) -> Vec<FnId> {
        let mut seen = HashSet::default();
        let mut reach = |from: FnId| {
            let mut stack = vec![from];
            while let Some(f) = stack.pop() {
                if seen.insert(f) {
                    stack.extend(self.uses.get(&f).into_iter().flatten());
                }
            }
            seen.clone()
        };
        let mut reached = reach(PROGRAM);
        let top: Vec<FnId> = (0..self.fns.len())
            .filter(|&f| self.fns[f].parent == PROGRAM && !reached.contains(&f))
            .collect();
        let mut called: HashSet<FnId> = HashSet::default();
        for &f in &top {
            called.extend(self.uses.get(&f).into_iter().flatten().filter(|&&g| g != f));
        }
        let (called, roots): (Vec<_>, Vec<_>) = top.into_iter().partition(|f| called.contains(f));
        let mut out = Vec::new();
        for f in roots.into_iter().chain(called) {
            if !reached.contains(&f) {
                out.push(f);
                reached = reach(f);
            }
        }
        out
    }

    fn walk_body(&mut self, f: FnId) {
        let func = &self.fns[f];
        let (name, params, scope) = (func.name, func.params, func.scope.clone());
        let setter = func.setter;
        let (_, body) = super::pretty::async_body(func.body);
        // Its own name, then its parameters, with their defaults, which
        // read those before them.
        let at = address(body);
        let scope = self.scope_of(ScopeKey::Name(at), Some(&scope), |w, names| {
            if let Some(n) = name {
                let v = w.declare(names, n, None);
                w.vars[v].func = Some(f);
            }
        });
        let stmts = match body {
            Stmt::Block { body, .. } => body.as_slice(),
            other => std::slice::from_ref(other),
        };
        // Parameters are initialised in order, each in its dead zone until
        // then. The parser writes their defaults and patterns as statements
        // before the body's own.
        let start = body.span().start;
        let (initialisers, stmts) =
            stmts.split_at(stmts.iter().take_while(|s| s.span().end <= start).count());
        let kind = (!initialisers.is_empty()).then_some(VarKind::Let);
        let scope = self.scope_of(ScopeKey::Params(at), Some(&scope), |w, names| {
            let bound = initialisers.iter().flat_map(|s| match s {
                Stmt::Var { declarations, .. } => declarations.as_slice(),
                _ => &[],
            });
            for p in params
                .iter()
                .map(|p| p.name.as_str())
                .chain(setter)
                .chain(bound.map(|d| d.name.as_str()))
            {
                let v = w.declare(names, p, kind);
                w.reassign(v);
            }
        });
        for (i, p) in params.iter().enumerate() {
            let next = params.get(i + 1).map_or(start, |p| p.span.start);
            let (defaults, patterns): (Vec<_>, Vec<_>) = initialisers
                .iter()
                .filter(|s| (p.span.start..next).contains(&s.span().start))
                .partition(|s| matches!(s, Stmt::If { .. }));
            defaults
                .into_iter()
                .for_each(|s| self.initialiser(s, &scope));
            if let Some(v) = lookup(&scope, &p.name) {
                self.assign(v);
            }
            patterns
                .into_iter()
                .for_each(|s| self.initialiser(s, &scope));
        }
        let scope = self.scope_of(ScopeKey::Vars(at), Some(&scope), |w, names| {
            w.hoist_vars(stmts, names);
            // `var p` of a parameter's name is the parameter.
            names.names.retain(|n, _| !scope.names.contains_key(n));
        });
        let scope = self.block_scope(stmts, &scope);
        self.stmts(stmts, &scope);
    }

    /// What the parser writes for a parameter: a pattern's declarations, or
    /// `if (false) { p = d; }` for `p = d`.
    fn initialiser(&mut self, stmt: &'a Stmt, scope: &Rc<Scope>) {
        match stmt {
            Stmt::Var { declarations, .. } => self.declarators(declarations, false, scope),
            Stmt::If { consequent, .. } => match consequent.as_ref() {
                Stmt::Block { body, .. } => match body.as_slice() {
                    [Stmt::Expr {
                        expression: Expr::Assign { right, .. },
                        ..
                    }] => self.maybe(|w| w.expr(right, scope)),
                    _ => unreachable!("a parameter's default"),
                },
                _ => unreachable!("a parameter's default"),
            },
            _ => unreachable!("a parameter's default or pattern"),
        }
    }

    /// The function being walked ends here. What is pending runs from now
    /// on: what it finds of this function's own variables is what they are
    /// now, and the rest is its caller's. (If an exception ends it, one of
    /// its own not declared by then never is; that isn't looked for.)
    fn leave(&mut self) -> Summary {
        let ctx = self.ctx();
        let id = ctx.id;
        let end = join(ctx.returned.take(), ctx.state.take());
        let left = std::mem::take(&mut ctx.left);
        if self.phase == Phase::Bind {
            return Summary::default();
        }
        let outside = self.visible(id);
        let hand_over = |later: &Later| {
            let mut out = Later::new();
            for (&(f, part, _), left) in later {
                let mut facts = (*left.facts).clone();
                facts.keep(&outside);
                let left = Left {
                    facts: Rc::new(facts),
                    thrown: false,
                };
                merge(&mut out, &Later::from([((f, part, id), left)]));
            }
            out
        };
        let left = hand_over(&left);
        let Some(mut end) = end else {
            return Summary {
                end: None,
                pending: left.clone(),
                left,
            };
        };
        end.settle();
        if self.phase == Phase::Check {
            let own = self.own.get(&id).cloned().unwrap_or_default();
            for (&(f, part, by), left) in end.pending.iter() {
                let mut lacking = own.clone();
                lacking.drop_all(&left.facts);
                self.enter(f, by, ANY, part, lacking);
            }
        }
        let pending = hand_over(&end.pending);
        end.facts.keep(&outside);
        Summary {
            end: Some(end.facts),
            pending,
            left,
        }
    }

    /// The summary of `f`, whose caller is being walked.
    fn summary(&mut self, f: FnId) -> Rc<Summary> {
        let caller = self.ctx().id;
        let f = &mut self.fns[f];
        f.callers.insert(caller);
        f.summary.clone()
    }

    /// Every function, after those it uses (of a recursion, some), and the
    /// program.
    fn callees_first(&self) -> Vec<FnId> {
        let mut seen = HashSet::default();
        let mut out = Vec::new();
        for root in std::iter::once(PROGRAM).chain(0..self.fns.len()) {
            if !seen.insert(root) {
                continue;
            }
            let used = |f: FnId| self.uses.get(&f).into_iter().flatten();
            let mut stack = vec![(root, used(root))];
            while let Some((f, rest)) = stack.last_mut() {
                match rest.next() {
                    Some(&g) if seen.insert(g) => stack.push((g, used(g))),
                    Some(_) => {}
                    None => {
                        out.push(*f);
                        stack.pop();
                    }
                }
            }
        }
        out
    }

    /// The facts of the variables a function `f` sees outside it.
    fn visible(&mut self, f: FnId) -> Rc<Facts> {
        self.visible_in(self.fns[f].parent)
    }

    fn visible_in(&mut self, f: FnId) -> Rc<Facts> {
        if let Some(v) = self.visible.get(&f) {
            return v.clone();
        }
        let mut facts = self.own.get(&f).cloned().unwrap_or_default();
        if f != PROGRAM {
            facts.add(&self.visible(f));
        }
        let facts = Rc::new(facts);
        self.visible.insert(f, facts.clone());
        facts
    }

    // ---- what may be unassigned --------------------------------------------

    /// What may be unassigned at entry of the part of the function being
    /// walked that this point is in.
    fn entry(&self, which: usize) -> Option<&Facts> {
        let ctx = self.ctx.last()?;
        let later = ctx.state.as_ref()?.facts.has(SUSPENDED);
        let f = self.fns.get(ctx.id)?;
        Some(&f.entry[which].0[usize::from(later)])
    }

    /// Whether the fact `bit` of a variable may not hold here, by the calls
    /// the pass sees (`SEEN`) or by any (`ANY`).
    fn lacks(&self, bit: usize, which: usize) -> bool {
        let ctx = self.ctx.last().expect("a function being walked");
        let Some(p) = &ctx.state else { return false };
        if p.facts.has(bit) {
            return false;
        }
        self.vars[(bit - 2) / 2].owner == ctx.id || self.entry(which).is_some_and(|e| e.has(bit))
    }

    /// The facts that may not hold here.
    fn lacking(&self, which: usize) -> Facts {
        let ctx = self.ctx.last().expect("a function being walked");
        let Some(p) = &ctx.state else {
            return Facts::default();
        };
        let mut out = self.own.get(&ctx.id).cloned().unwrap_or_default();
        if let Some(e) = self.entry(which) {
            out.add(e);
        }
        out.drop_all(&p.facts);
        out
    }

    /// `part` of `f` may run where `lacking` may not hold, of the variables
    /// that `by` sees outside it.
    fn enter(&mut self, f: FnId, by: FnId, which: usize, part: Part, mut lacking: Facts) {
        if lacking.is_empty() {
            return;
        }
        lacking.keep(&self.visible(by));
        let entry = &mut self.fns[f].entry[which].0;
        let mut more = false;
        if part != Part::Rest {
            more |= entry[0].add(&lacking);
        }
        if part != Part::Start {
            more |= entry[1].add(&lacking);
        }
        if more {
            self.enqueue(f);
        }
    }

    /// An occurrence of `name`; its variable, if it is the program's and
    /// may be unassigned.
    fn occurrence(
        &mut self,
        name: &str,
        span: Span,
        what: Use,
        scope: &Rc<Scope>,
    ) -> Option<VarId> {
        let v = lookup(scope, name)?;
        self.vars[v].kind?;
        if self.phase == Phase::Check {
            for which in [SEEN, ANY] {
                self.check(v, span, what, which);
            }
        }
        Some(v)
    }

    fn check(&mut self, v: VarId, span: Span, what: Use, which: usize) {
        let needs = match what {
            Use::Store => declared(v),
            Use::Read | Use::Update => assigned(v),
        };
        if !self.lacks(needs, which) {
            return;
        }
        let sure = which == SEEN;
        let kind = self.vars[v].kind.expect("one that may be unassigned");
        let in_dead_zone = kind != VarKind::Var && self.lacks(declared(v), which);
        // One that may run here may run later, once it is declared.
        let undefined = !in_dead_zone || (!sure && self.vars[v].starts_undefined);
        let kind = match (what, undefined) {
            // It holds `undefined`: typed so.
            (Use::Read, true) => {
                self.maybe_unassigned.insert((span.start, span.end));
                kind
            }
            (Use::Update, true) => VarKind::Var,
            _ => kind,
        };
        if in_dead_zone {
            // What is pending may find what this leaves undone.
            self.may_throw();
        } else if what != Use::Update {
            return;
        }
        let violation = TdzViolation {
            name: self.vars[v].name.clone(),
            span,
            kind,
            sure,
        };
        let rank = |v: &TdzViolation| (v.kind == VarKind::Var, v.sure);
        self.found
            .entry((span.start, span.end))
            .and_modify(|(found, _)| {
                if rank(&violation) > rank(found) {
                    *found = violation.clone();
                }
            })
            .or_insert((violation.clone(), v));
    }

    /// `v` was assigned, so its declaration has run.
    fn assign(&mut self, v: VarId) {
        if self.vars[v].kind.is_none() {
            return;
        }
        if let Some(p) = &mut self.ctx().state {
            p.facts.insert(declared(v));
            p.facts.insert(assigned(v));
        }
        if self.early.contains(&v) {
            for f in self.functions(Value::Variable(v)) {
                let lacking = self.lacking(ANY);
                self.enter(f, f, ANY, Part::Whole, lacking);
            }
        }
    }

    // ---- functions --------------------------------------------------------

    /// The functions a value is or holds.
    fn functions(&self, value: Value) -> Vec<FnId> {
        let (mut out, mut seen) = (Vec::new(), HashSet::default());
        let mut stack = vec![value];
        while let Some(value) = stack.pop() {
            match value {
                Value::Function(f) => out.push(f),
                Value::Variable(v) if seen.insert(v) => {
                    let var = &self.vars[v];
                    out.extend(var.func);
                    stack.extend(&var.holds);
                }
                Value::Variable(_) => {}
            }
        }
        out
    }

    /// Whether calling what `through` holds runs it, rather than throwing
    /// as that is in its dead zone. If only a call that may come later
    /// does, what it holds runs from its declaration on.
    fn runs(&mut self, through: Option<VarId>, which: usize) -> bool {
        let Some(v) = through.filter(|&v| self.lacks(assigned(v), which)) else {
            return true;
        };
        if !self.lacks(assigned(v), SEEN) && self.early.insert(v) {
            self.enqueue(self.vars[v].owner);
        }
        false
    }

    fn uses(&mut self, f: FnId) {
        let by = self.ctx().id;
        self.uses.entry(by).or_default().insert(f);
    }

    /// The functions `value` is or holds may be called from here on.
    fn give_away(&mut self, value: Value) {
        let through = match value {
            Value::Variable(v) => Some(v).filter(|&v| self.vars[v].kind.is_some()),
            Value::Function(_) => None,
        };
        let functions = self.functions(value);
        for &f in &functions {
            self.uses(f);
        }
        if self.phase != Phase::Check || functions.is_empty() || !self.runs(through, ANY) {
            return;
        }
        let lacking = self.lacking(ANY);
        for f in functions {
            self.enter(f, f, ANY, Part::Whole, lacking.clone());
        }
    }

    /// `part` of `f` runs here, as the pass sees.
    fn run_here(&mut self, f: FnId, through: Option<VarId>, part: Part) {
        if self.phase == Phase::Check {
            for which in [SEEN, ANY] {
                if self.runs(through, which) {
                    let lacking = self.lacking(which);
                    self.enter(f, f, which, part, lacking);
                }
            }
        }
    }

    /// `f` is called here; `awaited`, by an `await` of what it returns.
    fn call(&mut self, (f, through): (FnId, Option<VarId>), awaited: bool) {
        self.uses(f);
        self.may_throw();
        let s = self.summary(f);
        self.run_here(f, through, Part::Start);
        if !self.fns[f].is_async {
            self.leave_later(&s.pending);
            self.end_call(&s);
        } else if awaited {
            // What is pending may run before the rest of it does.
            self.await_here();
            self.run_here(f, through, Part::Rest);
            self.leave_later(&s.pending);
            self.end_call(&s);
        } else {
            // It may have stopped anywhere, by an exception too, which its
            // promise holds: it surely assigned nothing.
            self.leave_later(&s.left);
            self.leave_part(f, Part::Rest);
        }
        merge(&mut self.ctx().left, &s.left);
    }

    fn end_call(&mut self, s: &Summary) {
        let ctx = self.ctx();
        match (&mut ctx.state, &s.end) {
            (Some(p), Some(end)) => {
                p.facts.add(end);
            }
            // It never returns.
            (state, None) => *state = None,
            (None, _) => {}
        }
    }

    /// `part` of `f` runs later.
    fn leave_part(&mut self, f: FnId, part: Part) {
        let Some(p) = &self.ctx().state else { return };
        let left = Left {
            facts: Rc::new(p.facts.clone()),
            thrown: false,
        };
        self.leave_later(&Later::from([((f, part, f), left)]));
    }

    fn leave_later(&mut self, later: &Later) {
        if self.phase == Phase::Bind || later.is_empty() {
            return;
        }
        let ctx = self.ctx();
        if let Some(p) = &mut ctx.state {
            merge(Rc::make_mut(&mut p.pending), later);
            merge(&mut ctx.left, later);
        }
    }

    /// What is pending may run here. (At a later `await` it would find no
    /// less, so it is done with.)
    fn run_pending(&mut self) {
        let Some(p) = &mut self.ctx().state else {
            return;
        };
        let pending = std::mem::take(&mut p.pending);
        self.run_later(&pending, |_| {});
    }

    /// What is in `later` may run here, where what `limit` keeps of what may
    /// be unassigned is.
    fn run_later(&mut self, later: &Later, limit: impl Fn(&mut Facts)) {
        if self.phase != Phase::Check || later.is_empty() {
            return;
        }
        let mut lacking = self.lacking(ANY);
        limit(&mut lacking);
        for (&(f, part, by), left) in later {
            let mut lacking = lacking.clone();
            lacking.drop_all(&left.facts);
            self.enter(f, by, ANY, part, lacking);
        }
    }

    /// An exception may end what is running here, before it assigns
    /// anything more, and what is pending runs all the same. In the dead
    /// zone that is one fault after another, but `undefined` is a value of
    /// the wrong type.
    fn may_throw(&mut self) {
        if self.phase != Phase::Check {
            return;
        }
        let Some(p) = &mut self.ctx().state else {
            return;
        };
        if p.pending.values().all(|left| left.thrown) {
            return;
        }
        let mut new = Later::new();
        for (key, left) in Rc::make_mut(&mut p.pending) {
            if !left.thrown {
                left.thrown = true;
                new.insert(*key, left.clone());
            }
        }
        let undefined = self.from_undefined.clone();
        self.run_later(&new, |lacking| lacking.keep(&undefined));
    }

    fn await_here(&mut self) {
        let ctx = self.ctx();
        ctx.awaits += 1;
        if let Some(p) = &mut ctx.state {
            p.facts.insert(SUSPENDED);
        }
        self.run_pending();
    }

    fn function(
        &mut self,
        name: Option<&'a str>,
        params: &'a [Param],
        body: &'a Stmt,
        scope: &Rc<Scope>,
    ) -> FnId {
        let key = address(body);
        if let Some(&f) = self.fn_ids.get(&key) {
            return f;
        }
        let f = self.fns.len();
        self.fn_ids.insert(key, f);
        let parent = self.ctx().id;
        self.fns.push(Function {
            name,
            params,
            setter: None,
            body,
            is_async: super::pretty::async_body(body).0,
            scope: scope.clone(),
            parent,
            summary: Rc::default(),
            callers: BTreeSet::new(),
            entry: Default::default(),
        });
        f
    }

    /// The function `e` is, if it surely is one: a literal, or a name that
    /// is always bound to one (its read is walked here), and that name if it
    /// may be in its dead zone.
    fn known(&mut self, e: &'a Expr, scope: &Rc<Scope>) -> Option<(FnId, Option<VarId>)> {
        match e {
            Expr::Function {
                name, params, body, ..
            } => Some((self.function(name.as_deref(), params, body, scope), None)),
            Expr::Ident { name, span } => {
                let v = lookup(scope, name)?;
                let var = &self.vars[v];
                let f = var.func.filter(|_| !var.reassigned)?;
                Some((f, self.occurrence(name, *span, Use::Read, scope)))
            }
            _ => None,
        }
    }

    // ---- scopes -----------------------------------------------------------

    /// The scope of a node, its names declared by `fill`.
    fn scope_of(
        &mut self,
        key: ScopeKey,
        parent: Option<&Rc<Scope>>,
        fill: impl FnOnce(&mut Self, &mut Names),
    ) -> Rc<Scope> {
        let mut names = Names {
            key,
            names: HashMap::default(),
        };
        fill(self, &mut names);
        Rc::new(Scope {
            names: names.names,
            parent: parent.cloned(),
        })
    }

    fn declare(&mut self, names: &mut Names, name: &str, kind: Option<VarKind>) -> VarId {
        let owner = self.ctx().id;
        let key = (names.key, name.to_string());
        let v = match self.var_ids.get(&key) {
            Some(&v) => v,
            None => {
                let v = self.vars.len();
                self.vars.push(Var {
                    name: name.to_string(),
                    kind: kind.filter(|_| !is_temporary(name)),
                    owner,
                    func: None,
                    holds: Vec::new(),
                    starts_undefined: kind == Some(VarKind::Var),
                    reassigned: false,
                });
                self.var_ids.insert(key, v);
                if self.vars[v].kind.is_some() {
                    let own = self.own.entry(owner).or_default();
                    own.insert(declared(v));
                    own.insert(assigned(v));
                }
                if kind == Some(VarKind::Var) {
                    self.from_undefined.insert(assigned(v));
                }
                v
            }
        };
        // Another run of the scope (a loop's) has its own `let`.
        if kind.is_some_and(|k| k != VarKind::Var) {
            if let Some(p) = &mut self.ctx().state {
                p.settle();
                p.facts.remove(declared(v));
                p.facts.remove(assigned(v));
            }
        }
        names.names.insert(name.to_string(), v);
        v
    }

    /// A `let` or a `const`.
    fn declare_lexical(&mut self, names: &mut Names, d: &VarDeclarator) {
        let v = self.declare(names, &d.name, Some(d.kind));
        if d.kind == VarKind::Let && d.init.is_none() {
            self.vars[v].starts_undefined = true;
            self.from_undefined.insert(assigned(v));
        }
    }

    /// The names a function's body (or the program) declares with `var`,
    /// which hold `undefined` until they are assigned.
    fn hoist_vars(&mut self, stmts: &'a [Stmt], names: &mut Names) {
        let mut found = Vec::new();
        stmts.iter().for_each(|s| vars_of(s, &mut found));
        for n in found {
            self.declare(names, n, Some(VarKind::Var));
        }
    }

    /// The scope of a block entered here: its `let`s and `const`s, in
    /// their dead zone, and its functions.
    fn block_scope(&mut self, stmts: &'a [Stmt], parent: &Rc<Scope>) -> Rc<Scope> {
        let key = ScopeKey::Block(stmts.as_ptr() as usize);
        let scope = self.scope_of(key, Some(parent), |w, names| w.block_names(stmts, names));
        self.block_functions(stmts, &scope);
        scope
    }

    fn block_names(&mut self, stmts: &'a [Stmt], names: &mut Names) {
        for s in stmts {
            match s {
                Stmt::Var {
                    kind, declarations, ..
                }
                | Stmt::Export {
                    declaration:
                        ExportDecl::Var {
                            kind, declarations, ..
                        },
                    ..
                } if *kind != VarKind::Var => {
                    for d in declarations {
                        self.declare_lexical(names, d);
                    }
                }
                Stmt::FunctionDecl { name, .. }
                | Stmt::Export {
                    declaration: ExportDecl::Function { name, .. },
                    ..
                }
                | Stmt::Export {
                    declaration:
                        ExportDecl::Default {
                            value:
                                Expr::Function {
                                    name: Some(name), ..
                                },
                            ..
                        },
                    ..
                } => {
                    // (`const P = class { … }` is in its dead zone before.)
                    let kind = s.is_constant_class().then_some(VarKind::Const);
                    self.declare(names, name, kind);
                }
                Stmt::Import { specifiers, .. } => {
                    for s in specifiers {
                        let local = match s {
                            ImportSpecifier::Named { local, .. }
                            | ImportSpecifier::Default { local, .. }
                            | ImportSpecifier::Namespace { local, .. } => local,
                        };
                        self.declare(names, local, None);
                    }
                }
                _ => {}
            }
        }
    }

    /// The functions a block's names are bound to, which code before their
    /// declaration may name.
    fn block_functions(&mut self, stmts: &'a [Stmt], scope: &Rc<Scope>) {
        for s in stmts {
            match s {
                Stmt::FunctionDecl {
                    name, params, body, ..
                }
                | Stmt::Export {
                    declaration:
                        ExportDecl::Function {
                            name, params, body, ..
                        },
                    ..
                }
                | Stmt::Export {
                    declaration:
                        ExportDecl::Default {
                            value:
                                Expr::Function {
                                    name: Some(name),
                                    params,
                                    body,
                                    ..
                                },
                            ..
                        },
                    ..
                } => {
                    let f = self.function(Some(name), params, body, scope);
                    self.bind_function(name, f, scope);
                }
                Stmt::Var { declarations, .. }
                | Stmt::Export {
                    declaration: ExportDecl::Var { declarations, .. },
                    ..
                } => {
                    for d in declarations {
                        if let Some(Expr::Function {
                            name, params, body, ..
                        }) = &d.init
                        {
                            let f = self.function(name.as_deref(), params, body, scope);
                            self.bind_function(&d.name, f, scope);
                        }
                    }
                }
                _ => {}
            }
        }
    }

    fn bind_function(&mut self, name: &str, f: FnId, scope: &Rc<Scope>) {
        let Some(v) = lookup(scope, name) else { return };
        // A `var` outlives the block it is in: called in a loop's next run,
        // it is a function of the last one's variables.
        let outlives = self.vars[v].kind == Some(VarKind::Var)
            && scope
                .parent
                .as_ref()
                .is_none_or(|p| p.names.get(name) != Some(&v));
        self.vars[v].func.get_or_insert(f);
        self.vars[v].reassigned |= outlives;
        self.bound(v, Some(f));
    }

    /// `v`'s declaration gives it a value, which is `f` if known: more than
    /// one, of a `var`, is a reassignment.
    fn bound(&mut self, v: VarId, f: Option<FnId>) {
        let var = &mut self.vars[v];
        var.reassigned |= var.func.is_some() && var.func != f;
    }

    /// Something but `v`'s declaration assigns it.
    fn reassign(&mut self, v: VarId) {
        self.vars[v].reassigned = true;
    }

    /// `v`'s declaration gives it a value that holds these.
    fn hold(&mut self, v: VarId, held: Vec<Value>) {
        let var = &mut self.vars[v];
        for value in held {
            if var.func.map(Value::Function) != Some(value) && !var.holds.contains(&value) {
                var.holds.push(value);
            }
        }
    }

    // ---- statements ---------------------------------------------------------

    fn stmts(&mut self, stmts: &'a [Stmt], scope: &Rc<Scope>) {
        for s in stmts {
            self.stmt(s, scope);
        }
    }

    fn block(&mut self, stmts: &'a [Stmt], scope: &Rc<Scope>) {
        let scope = self.block_scope(stmts, scope);
        self.stmts(stmts, &scope);
    }

    fn state(&mut self) -> State {
        self.ctx().state.clone()
    }

    fn set_state(&mut self, s: State) {
        self.ctx().state = s;
    }

    fn declarators(&mut self, decls: &'a [VarDeclarator], exported: bool, scope: &Rc<Scope>) {
        for d in decls {
            let v = lookup(scope, &d.name);
            let Some(v) = v else { continue };
            match &d.init {
                Some(init) => {
                    let held = self.held(init, scope);
                    let function = match (init, &held[..]) {
                        (Expr::Function { .. }, [Value::Function(f)]) => Some(*f),
                        _ => None,
                    };
                    self.bound(v, function);
                    self.hold(v, held);
                    self.assign(v);
                }
                // `let x;` leaves the dead zone holding `undefined`. A
                // `const x;` is not real JavaScript: in a declaration file
                // (`.d.js`) it declares an external binding, which is
                // always assigned. `var x;` does nothing.
                None => {
                    if d.kind != VarKind::Var {
                        if let Some(p) = &mut self.ctx().state {
                            p.facts.insert(declared(v));
                        }
                    }
                    if d.kind == VarKind::Const {
                        self.assign(v);
                    }
                }
            }
            if exported {
                self.export(v);
            }
        }
    }

    /// `const NAME = class { … }`, which is declared as a function: `v`
    /// leaves its dead zone here.
    fn constant_class(
        &mut self,
        v: VarId,
        name: &'a str,
        params: &'a [Param],
        body: &'a Stmt,
        scope: &Rc<Scope>,
    ) {
        let f = self.function(Some(name), params, body, scope);
        self.bound(v, Some(f));
        self.hold(v, vec![Value::Function(f)]);
        self.assign(v);
    }

    /// An importer may read `v`, and call what it holds, when the program
    /// has run.
    fn export(&mut self, v: VarId) {
        self.exported.push(Value::Variable(v));
    }

    fn stmt(&mut self, stmt: &'a Stmt, scope: &Rc<Scope>) {
        self.labelled(stmt, Vec::new(), scope);
    }

    /// A loop's or a `switch`'s body, with where its `break`s go. Gives the
    /// states at them, joined, and at its `continue`s.
    fn target(
        &mut self,
        labels: Vec<&'a str>,
        is_loop: bool,
        is_switch: bool,
        walk: impl FnOnce(&mut Self),
    ) -> (State, State) {
        self.ctx().targets.push(Target {
            labels,
            is_loop,
            is_switch,
            breaks: None,
            continues: None,
        });
        walk(self);
        let t = self.ctx().targets.pop().expect("pushed");
        (t.breaks, t.continues)
    }

    /// A loop, its state now where it starts. `walk` walks one run of it and
    /// gives the state where that goes back to the start; what it leaves
    /// pending may run in the next, whose facts are at least the first's.
    fn repeated(&mut self, walk: impl FnOnce(&mut Self) -> State) {
        let entry = self.state();
        let awaits = self.ctx().awaits;
        let Some(mut back) = walk(self) else { return };
        back.settle();
        let after = self.state();
        if self.ctx().awaits > awaits {
            self.set_state(entry);
            if let Some(p) = &mut self.ctx().state {
                p.facts.insert(SUSPENDED);
            }
            self.run_later(&back.pending, |_| {});
        }
        self.set_state(after);
        // Or on any way out of a later run.
        let ctx = self.ctx();
        let ways_out = ctx
            .targets
            .iter_mut()
            .flat_map(|t| [&mut t.breaks, &mut t.continues]);
        for p in ways_out
            .chain([&mut ctx.state, &mut ctx.returned])
            .flatten()
        {
            p.leave(&back.pending);
        }
    }

    fn labelled(&mut self, stmt: &'a Stmt, mut labels: Vec<&'a str>, scope: &Rc<Scope>) {
        match stmt {
            Stmt::Block { body, .. } if labels.is_empty() => self.block(body, scope),
            Stmt::Labeled { label, body, .. } => {
                labels.push(label);
                self.labelled(body, labels, scope);
            }
            Stmt::While { test, body, .. } => self.repeated(|w| {
                let (when_true, when_false) = w.test(test, scope);
                w.set_state(when_true);
                let (breaks, continues) = w.target(labels, true, false, |w| w.stmt(body, scope));
                let back = join(w.state(), continues);
                w.set_state(join(when_false, breaks));
                back
            }),
            Stmt::DoWhile { body, test, .. } => self.repeated(|w| {
                let (breaks, continues) = w.target(labels, true, false, |w| w.stmt(body, scope));
                let at_test = join(w.state(), continues);
                w.set_state(at_test);
                let (back, when_false) = w.test(test, scope);
                w.set_state(join(when_false, breaks));
                back
            }),
            Stmt::For {
                init,
                test,
                update,
                body,
                ..
            } => {
                let decls: &'a [VarDeclarator] = match init {
                    Some(ForInit::VarDecl(decls)) => decls,
                    _ => &[],
                };
                let inner =
                    self.scope_of(ScopeKey::Header(address(stmt)), Some(scope), |w, names| {
                        for d in decls.iter().filter(|d| d.kind != VarKind::Var) {
                            w.declare_lexical(names, d);
                        }
                    });
                for d in decls {
                    // Each run of the loop has a copy of the header's
                    // `let`s; a function made here has the first, which no
                    // later assignment is to.
                    if let (false, Some(e)) = (d.kind == VarKind::Var, &d.init) {
                        self.expr(e, &inner);
                        if let Some(v) = lookup(&inner, &d.name) {
                            self.assign(v);
                        }
                    } else {
                        self.declarators(std::slice::from_ref(d), false, &inner);
                    }
                }
                if let Some(ForInit::Expr(e)) = init {
                    self.expr(e, &inner);
                }
                let runs = match (init, test) {
                    (Some(i), Some(t)) => holds_at_first(i, t),
                    _ => false,
                };
                self.repeated(|w| {
                    let (when_true, mut when_false) = match test {
                        Some(t) => w.test(t, &inner),
                        None => (w.state(), None),
                    };
                    w.set_state(when_true);
                    let (breaks, continues) =
                        w.target(labels, true, false, |w| w.stmt(body, &inner));
                    let at_update = join(w.state(), continues);
                    w.set_state(at_update);
                    if let Some(u) = update {
                        w.expr(u, &inner);
                    }
                    let back = w.state();
                    if let Some(t) = test.as_ref().filter(|_| runs) {
                        // The test is false only after a run of the body.
                        when_false = w.test(t, &inner).1;
                    }
                    w.set_state(join(when_false, breaks));
                    back
                });
            }
            Stmt::ForIn {
                left, right, body, ..
            }
            | Stmt::ForOf {
                left, right, body, ..
            } => {
                let inner =
                    self.scope_of(ScopeKey::Header(address(stmt)), Some(scope), |w, names| {
                        if let ForInLhs::VarDecl(name, _, _, kind) = left {
                            if *kind != VarKind::Var {
                                w.declare(names, name, Some(*kind));
                            }
                        }
                    });
                // (`for (const x of x)`: the `x` declared, in its dead zone.)
                self.expr(right, &inner);
                self.may_throw();
                self.repeated(|w| {
                    let entry = w.state();
                    match left {
                        ForInLhs::VarDecl(name, ..) => {
                            if let Some(v) = lookup(&inner, name) {
                                w.bound(v, None);
                                w.assign(v);
                            }
                        }
                        ForInLhs::Expr(e) => w.store(e, &inner),
                    }
                    let (breaks, continues) =
                        w.target(labels, true, false, |w| w.stmt(body, &inner));
                    let back = join(w.state(), continues);
                    w.set_state(join(entry, breaks));
                    back
                });
            }
            Stmt::Switch {
                discriminant,
                cases,
                ..
            } => {
                self.expr(discriminant, scope);
                // The cases share one scope.
                let inner =
                    self.scope_of(ScopeKey::Header(address(stmt)), Some(scope), |w, names| {
                        for c in cases {
                            w.block_names(&c.consequent, names);
                        }
                    });
                for c in cases {
                    self.block_functions(&c.consequent, &inner);
                }
                let (breaks, _) = self.target(labels, false, true, |w| {
                    // Any case may be where it enters. (The tests run in
                    // order until one matches; what they assign isn't
                    // counted.)
                    for t in cases.iter().filter_map(|c| c.test.as_ref()) {
                        w.maybe(|w| w.expr(t, &inner));
                    }
                    let entry = w.state();
                    let mut fell = None;
                    for c in cases {
                        w.set_state(join(entry.clone(), fell));
                        w.stmts(&c.consequent, &inner);
                        fell = w.state();
                    }
                    let falls_past = cases.iter().all(|c| c.test.is_some());
                    w.set_state(join(fell, entry.filter(|_| falls_past)));
                });
                let end = join(self.state(), breaks);
                self.set_state(end);
            }
            // `l: { … break l; … }`
            other if !labels.is_empty() => {
                let (breaks, _) = self.target(labels, false, false, |w| w.stmt(other, scope));
                let end = join(self.state(), breaks);
                self.set_state(end);
            }
            Stmt::Block { .. } => unreachable!("above"),
            Stmt::Empty { .. } | Stmt::Import { .. } => {}
            Stmt::Expr { expression, .. } => self.expr(expression, scope),
            Stmt::Var { declarations, .. } => self.declarators(declarations, false, scope),
            Stmt::Export { declaration, .. } => match declaration {
                ExportDecl::Var { declarations, .. } => self.declarators(declarations, true, scope),
                ExportDecl::Function {
                    name, params, body, ..
                } => {
                    if let Some(v) = lookup(scope, name) {
                        if stmt.is_constant_class() {
                            self.constant_class(v, name, params, body, scope);
                        }
                        self.export(v);
                    }
                }
                ExportDecl::Default { value, .. } => {
                    let held = self.held(value, scope);
                    self.exported.extend(held);
                }
                // Not a read: the list exports the binding, which may be
                // assigned after it.
                ExportDecl::List { specifiers, .. } => {
                    for s in specifiers {
                        if let Some(v) = lookup(scope, &s.local) {
                            self.export(v);
                        }
                    }
                }
                ExportDecl::From { .. } => {}
            },
            Stmt::FunctionDecl {
                name, params, body, ..
            } => {
                if let Some(v) = lookup(scope, name).filter(|_| stmt.is_constant_class()) {
                    self.constant_class(v, name, params, body, scope);
                }
            }
            Stmt::If {
                test,
                consequent,
                alternate,
                ..
            } => {
                let (when_true, when_false) = self.test(test, scope);
                self.set_state(when_true);
                self.stmt(consequent, scope);
                let after = self.state();
                self.set_state(when_false);
                if let Some(a) = alternate {
                    self.stmt(a, scope);
                }
                let end = join(after, self.state());
                self.set_state(end);
            }
            Stmt::Break { label, .. } | Stmt::Continue { label, .. } => {
                let is_break = matches!(stmt, Stmt::Break { .. });
                let ctx = self.ctx();
                let state = ctx.state.take();
                let target = ctx.targets.iter_mut().rev().find(|t| match label {
                    Some(l) => t.labels.contains(&l.as_str()),
                    None => t.is_loop || (is_break && t.is_switch),
                });
                if let Some(t) = target {
                    let at = if is_break {
                        &mut t.breaks
                    } else {
                        &mut t.continues
                    };
                    *at = join(at.take(), state);
                }
            }
            Stmt::Return { argument, .. } => {
                if let Some(a) = argument {
                    self.expr(a, scope);
                }
                let ctx = self.ctx();
                let state = ctx.state.take();
                ctx.returned = join(ctx.returned.take(), state);
            }
            Stmt::Throw { argument, .. } => {
                self.expr(argument, scope);
                self.may_throw();
                self.set_state(None);
            }
            Stmt::Try {
                block,
                handler,
                finalizer,
                ..
            } => {
                // It may throw before it assigns anything.
                let mut thrown = self.state();
                self.stmt(block, scope);
                let mut end = self.state();
                if let Some(p) = &mut thrown {
                    p.leave(&Rc::new(self.ctx().left.clone()));
                }
                if let Some(h) = handler {
                    self.set_state(thrown.clone());
                    let inner =
                        self.scope_of(ScopeKey::Catch(address(h)), Some(scope), |w, names| {
                            let v = w.declare(names, &h.param, None);
                            w.reassign(v);
                        });
                    self.stmt(&h.body, &inner);
                    end = join(end, self.state());
                }
                if let Some(f) = finalizer {
                    // Run however the rest ended; past it, both hold.
                    self.set_state(thrown);
                    self.stmt(f, scope);
                    end = match (end, self.state()) {
                        (Some(mut e), Some(f)) => {
                            e.facts.add(&f.facts);
                            e.leave(&f.pending);
                            Some(e)
                        }
                        _ => None,
                    };
                }
                self.set_state(end);
            }
        }
    }

    // ---- expressions ----------------------------------------------------------

    /// The variable that was assigned if `e` isn't `undefined`: `x`, or
    /// that of `x?.p`. (Or its type says that it may be `undefined`.)
    fn shown(&self, e: &Expr, scope: &Rc<Scope>) -> Option<VarId> {
        match e {
            Expr::Ident { name, .. } => {
                lookup(scope, name).filter(|&v| self.vars[v].kind.is_some())
            }
            Expr::OptionalChain { head, .. } => self.shown(head, scope),
            _ => None,
        }
    }

    /// For `left === right`: the variables that were assigned where it is
    /// true, and those where it is false.
    fn equality(
        &self,
        left: &Expr,
        right: &Expr,
        loose: bool,
        scope: &Rc<Scope>,
    ) -> [Option<VarId>; 2] {
        let literal = |e: &Expr| match e {
            Expr::Lit { value, .. } => Some(value.clone()),
            Expr::Ident { name, .. } if name == "undefined" => {
                lookup(scope, name).is_none().then_some(Literal::Undefined)
            }
            Expr::Unary {
                op: UnaryOp::Void, ..
            } => Some(Literal::Undefined),
            _ => None,
        };
        for (x, other) in [(left, right), (right, left)] {
            let Some(value) = literal(other) else {
                continue;
            };
            if let (
                Expr::Unary {
                    op: UnaryOp::Typeof,
                    argument,
                    ..
                },
                Literal::String(name),
            ) = (x, &value)
            {
                let v = self.shown(argument, scope);
                return if name == "undefined" {
                    [None, v]
                } else {
                    [v, None]
                };
            }
            let v = self.shown(x, scope);
            // (`undefined == null`, but it isn't `null`.)
            return match value {
                Literal::Undefined => [None, v],
                Literal::Null if loose => [None, v],
                _ => [v, None],
            };
        }
        [None, None]
    }

    /// The states where a test is true, and where it is false.
    fn test(&mut self, e: &'a Expr, scope: &Rc<Scope>) -> (State, State) {
        // Where `v` was assigned.
        let holding = |w: &mut Self, v: Option<VarId>| {
            let mut s = w.state();
            if let (Some(p), Some(v)) = (&mut s, v) {
                p.facts.insert(assigned(v));
                p.facts.insert(declared(v));
            }
            s
        };
        match e {
            Expr::Lit {
                value: Literal::Boolean(b),
                ..
            } => {
                let s = self.state();
                (s.clone(), s.filter(|_| !*b))
            }
            Expr::Unary {
                op: UnaryOp::Not,
                argument,
                ..
            } => {
                let (t, f) = self.test(argument, scope);
                (f, t)
            }
            Expr::Binary {
                op: op @ (BinOp::And | BinOp::Or),
                left,
                right,
                ..
            } => {
                let is_and = *op == BinOp::And;
                let (t, f) = self.test(left, scope);
                let (on, past) = if is_and { (t, f) } else { (f, t) };
                self.set_state(on);
                let (t, f) = self.test(right, scope);
                if is_and {
                    (t, join(past, f))
                } else {
                    (join(past, t), f)
                }
            }
            Expr::Binary {
                op: op @ (BinOp::EqEqEq | BinOp::EqEq | BinOp::NotEqEq | BinOp::NotEq),
                left,
                right,
                ..
            } => {
                self.expr(left, scope);
                self.expr(right, scope);
                let loose = matches!(op, BinOp::EqEq | BinOp::NotEq);
                let [when, unless] = self.equality(left, right, loose, scope);
                let (equal, not) = (holding(self, when), holding(self, unless));
                match op {
                    BinOp::EqEqEq | BinOp::EqEq => (equal, not),
                    _ => (not, equal),
                }
            }
            other => {
                self.expr(other, scope);
                let v = match other {
                    Expr::Binary {
                        op: BinOp::Instanceof,
                        left,
                        ..
                    } => self.shown(left, scope),
                    Expr::Call {
                        callee, arguments, ..
                    } => match (callee.as_ref(), &arguments[..]) {
                        (
                            Expr::Member {
                                object, property, ..
                            },
                            [x],
                        ) if property == "isArray"
                            && matches!(object.as_ref(), Expr::Ident { name, .. }
                                if name == "Array" && lookup(scope, name).is_none()) =>
                        {
                            self.shown(x, scope)
                        }
                        _ => None,
                    },
                    other => self.shown(other, scope),
                };
                (holding(self, v), self.state())
            }
        }
    }

    /// The functions `e`'s value holds, which its use in a declaration
    /// doesn't let anything call yet: those of a literal, or what a name
    /// holds. Anything else is walked.
    fn held(&mut self, e: &'a Expr, scope: &Rc<Scope>) -> Vec<Value> {
        match e {
            Expr::Function {
                name, params, body, ..
            } => vec![Value::Function(self.function(
                name.as_deref(),
                params,
                body,
                scope,
            ))],
            Expr::Ident { name, span } => {
                self.occurrence(name, *span, Use::Read, scope);
                lookup(scope, name)
                    .map(Value::Variable)
                    .into_iter()
                    .collect()
            }
            Expr::Object { properties, .. } => {
                let mut out = Vec::new();
                for p in properties {
                    match p {
                        PropDef::Property { value, .. } => out.extend(self.held(value, scope)),
                        PropDef::Spread { argument, .. } => self.expr(argument, scope),
                        PropDef::Method { params, body, .. } => {
                            out.push(Value::Function(self.function(None, params, body, scope)))
                        }
                        PropDef::Getter { body, .. } => {
                            out.push(Value::Function(self.function(None, &[], body, scope)))
                        }
                        PropDef::Setter { param, body, .. } => {
                            let f = self.function(None, &[], body, scope);
                            self.fns[f].setter = Some(param);
                            out.push(Value::Function(f));
                        }
                    }
                }
                out
            }
            Expr::Array { elements, .. } => {
                let mut out = Vec::new();
                for el in elements.iter().flatten() {
                    match el {
                        Expr::Spread { argument, .. } => self.expr(argument, scope),
                        el => out.extend(self.held(el, scope)),
                    }
                }
                out
            }
            other => {
                self.expr(other, scope);
                Vec::new()
            }
        }
    }

    /// An assignment's target (not `=`'s to a name, which is in `expr`).
    fn store(&mut self, target: &'a Expr, scope: &Rc<Scope>) {
        match target {
            Expr::Ident { name, span } => {
                self.occurrence(name, *span, Use::Store, scope);
                if let Some(v) = lookup(scope, name) {
                    self.reassign(v);
                    self.assign(v);
                }
            }
            other => self.expr(other, scope),
        }
    }

    fn call_expr(&mut self, e: &'a Expr, awaited: bool, scope: &Rc<Scope>) {
        let (callee, arguments, is_new) = match e {
            Expr::Call {
                callee, arguments, ..
            } => (callee.as_ref(), arguments, false),
            Expr::New {
                callee, arguments, ..
            } => (callee.as_ref(), arguments, true),
            _ => unreachable!("a call"),
        };
        if let (Expr::Ident { name, .. }, false) = (callee, is_new) {
            if ASYNC_HOSTS.contains(&name.as_str()) && lookup(scope, name).is_none() {
                let mut callbacks = Vec::new();
                for a in arguments {
                    match self.known(a, scope) {
                        Some(f) => callbacks.push(f),
                        None => self.expr(a, scope),
                    }
                }
                self.may_throw();
                for (f, through) in callbacks {
                    self.uses(f);
                    let s = self.summary(f);
                    if self.runs(through, ANY) {
                        self.leave_later(&s.left);
                        self.leave_part(f, Part::Whole);
                    }
                }
                return;
            }
        }
        // An array method that calls its callback before it returns, on an
        // array literal (so surely `Array`'s).
        let at_once = matches!(
            callee,
            Expr::Member { object, property, .. }
                if !is_new
                    && matches!(object.as_ref(), Expr::Array { .. })
                    && SYNC_ARRAY_METHODS.contains(&property.as_str())
        );
        let target = self.known(callee, scope);
        if target.is_none() {
            self.expr(callee, scope);
        }
        for a in arguments {
            self.expr(a, scope);
        }
        for (_, a) in e.keyword_args() {
            self.expr(a, scope);
        }
        if let Some(f) = target {
            self.call(f, awaited);
        } else {
            self.may_throw();
            // It runs there, but may not for each element (`some`).
            if let Some((f, through)) = arguments
                .first()
                .filter(|_| at_once)
                .and_then(|a| self.known(a, scope))
            {
                self.run_here(f, through, Part::Whole);
            }
        }
    }

    /// Walk what may not run: what it assigns isn't assigned after it.
    fn maybe(&mut self, walk: impl FnOnce(&mut Self)) {
        let before = self.state();
        walk(self);
        let after = join(before, self.state());
        self.set_state(after);
    }

    /// An expression used as a value: a function it is, or holds, may be
    /// called from here on.
    fn expr(&mut self, e: &'a Expr, scope: &Rc<Scope>) {
        match e {
            Expr::Lit { .. } | Expr::This { .. } | Expr::NewTarget { .. } => {}
            Expr::Ident { .. }
            | Expr::Function { .. }
            | Expr::Object { .. }
            | Expr::Array { .. } => {
                for value in self.held(e, scope) {
                    self.give_away(value);
                }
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
                    self.expr(e, scope);
                }
                self.may_throw();
            }
            // (A getter may throw.)
            Expr::Member { object, .. } => {
                self.expr(object, scope);
                self.may_throw();
            }
            Expr::ComputedMember {
                object, property, ..
            } => {
                self.expr(object, scope);
                self.expr(property, scope);
                self.may_throw();
            }
            Expr::Call { .. } | Expr::New { .. } => self.call_expr(e, false, scope),
            Expr::Unary { op, argument, .. } => match (op, argument.as_ref()) {
                (UnaryOp::Await, _) => {
                    match argument.as_ref() {
                        call @ Expr::Call { .. } => self.call_expr(call, true, scope),
                        other => self.expr(other, scope),
                    }
                    self.await_here();
                }
                (
                    UnaryOp::PreInc | UnaryOp::PreDec | UnaryOp::PostInc | UnaryOp::PostDec,
                    Expr::Ident { name, span },
                ) => {
                    self.occurrence(name, *span, Use::Update, scope);
                    if let Some(v) = lookup(scope, name) {
                        self.reassign(v);
                    }
                }
                // (`typeof x` throws in the dead zone too.)
                (_, argument) => self.expr(argument, scope),
            },
            Expr::Binary {
                op: BinOp::And | BinOp::Or,
                ..
            } => {
                let (t, f) = self.test(e, scope);
                self.set_state(join(t, f));
            }
            Expr::Binary { left, right, .. } => {
                self.expr(left, scope);
                self.expr(right, scope);
            }
            Expr::NullishCoalesce { left, right, .. } => {
                self.expr(left, scope);
                self.maybe(|w| w.expr(right, scope));
            }
            Expr::Assign {
                op, left, right, ..
            } => match op {
                AssignOp::Assign => {
                    // The parts of `o.p` or `o[k]` are evaluated first.
                    if !matches!(left.as_ref(), Expr::Ident { .. }) {
                        self.store(left, scope);
                    }
                    self.expr(right, scope);
                    if matches!(left.as_ref(), Expr::Ident { .. }) {
                        self.store(left, scope);
                    }
                }
                AssignOp::NullishAssign
                | AssignOp::LogicalOrAssign
                | AssignOp::LogicalAndAssign => {
                    // (What it tests isn't a read of a value.)
                    if let Expr::Ident { name, span } = left.as_ref() {
                        self.occurrence(name, *span, Use::Store, scope);
                    } else {
                        self.expr(left, scope);
                    }
                    self.maybe(|w| w.expr(right, scope));
                    if let Expr::Ident { name, .. } = left.as_ref() {
                        if let Some(v) = lookup(scope, name) {
                            self.reassign(v);
                            // `x ??= e`, `x ||= e`: assigned if it wasn't.
                            if *op != AssignOp::LogicalAndAssign {
                                self.assign(v);
                            }
                        }
                    }
                }
                _ => {
                    match left.as_ref() {
                        Expr::Ident { name, span } => {
                            self.occurrence(name, *span, Use::Update, scope);
                            if let Some(v) = lookup(scope, name) {
                                self.reassign(v);
                            }
                        }
                        other => self.expr(other, scope),
                    }
                    self.expr(right, scope);
                }
            },
            Expr::Conditional {
                test,
                consequent,
                alternate,
                ..
            } => {
                let (when_true, when_false) = self.test(test, scope);
                self.set_state(when_true);
                self.expr(consequent, scope);
                let after = self.state();
                self.set_state(when_false);
                self.expr(alternate, scope);
                let end = join(after, self.state());
                self.set_state(end);
            }
            Expr::OptionalChain { head, segments, .. } => {
                self.expr(head, scope);
                self.may_throw();
                self.maybe(|w| {
                    for s in segments {
                        match s {
                            ChainSegment::Member { .. } => {}
                            ChainSegment::Computed { property, .. } => w.expr(property, scope),
                            ChainSegment::Call { arguments, .. } => {
                                for a in arguments {
                                    w.expr(a, scope);
                                }
                            }
                        }
                    }
                });
            }
            Expr::Spread { argument, .. } => {
                self.expr(argument, scope);
                self.may_throw();
            }
            Expr::RestArray { source, .. } | Expr::RestRow { source, .. } => {
                self.expr(source, scope)
            }
        }
    }
}

/// The names a scope declares.
struct Names {
    key: ScopeKey,
    names: HashMap<String, VarId>,
}

/// The names `stmt` declares with `var`, which are the function's.
fn vars_of<'a>(stmt: &'a Stmt, out: &mut Vec<&'a str>) {
    let mut declared = |decls: &'a [VarDeclarator]| {
        out.extend(
            decls
                .iter()
                .filter(|d| d.kind == VarKind::Var)
                .map(|d| d.name.as_str()),
        )
    };
    match stmt {
        Stmt::Block { body, .. } => body.iter().for_each(|s| vars_of(s, out)),
        Stmt::Var { declarations, .. }
        | Stmt::Export {
            declaration: ExportDecl::Var { declarations, .. },
            ..
        } => declared(declarations),
        Stmt::If {
            consequent,
            alternate,
            ..
        } => {
            vars_of(consequent, out);
            if let Some(a) = alternate {
                vars_of(a, out);
            }
        }
        Stmt::For { init, body, .. } => {
            if let Some(ForInit::VarDecl(decls)) = init {
                declared(decls);
            }
            vars_of(body, out);
        }
        Stmt::ForIn { left, body, .. } | Stmt::ForOf { left, body, .. } => {
            if let ForInLhs::VarDecl(name, _, _, VarKind::Var) = left {
                out.push(name);
            }
            vars_of(body, out);
        }
        Stmt::While { body, .. } | Stmt::DoWhile { body, .. } | Stmt::Labeled { body, .. } => {
            vars_of(body, out)
        }
        Stmt::Try {
            block,
            handler,
            finalizer,
            ..
        } => {
            vars_of(block, out);
            if let Some(h) = handler {
                vars_of(&h.body, out);
            }
            if let Some(f) = finalizer {
                vars_of(f, out);
            }
        }
        Stmt::Switch { cases, .. } => cases
            .iter()
            .flat_map(|c| &c.consequent)
            .for_each(|s| vars_of(s, out)),
        Stmt::Empty { .. }
        | Stmt::Expr { .. }
        | Stmt::Import { .. }
        | Stmt::Export { .. }
        | Stmt::Break { .. }
        | Stmt::Continue { .. }
        | Stmt::Return { .. }
        | Stmt::Throw { .. }
        | Stmt::FunctionDecl { .. } => {}
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The names read where they may be `undefined` (`maybe_unassigned`),
    /// in order.
    fn maybe(src: &str) -> Vec<String> {
        let program = crate::frontends::javascript::parse_source(src).unwrap();
        let mut spans: Vec<(usize, usize)> = analyse(&program.statements)
            .maybe_unassigned
            .into_iter()
            .collect();
        spans.sort();
        spans
            .into_iter()
            .map(|(a, b)| src[a..b].to_string())
            .collect()
    }

    /// The names read in the dead zone where the read surely runs.
    fn violations(src: &str) -> Vec<String> {
        reported(src, true)
    }

    /// The names read in the dead zone in a function that may run there
    /// (`TdzViolation::sure`).
    fn may_violations(src: &str) -> Vec<String> {
        reported(src, false)
    }

    fn reported(src: &str, sure: bool) -> Vec<String> {
        let program = crate::frontends::javascript::parse_source(src).unwrap();
        check_program(&program.statements)
            .into_iter()
            .filter(|v| v.sure == sure)
            .map(|v| v.name)
            .collect()
    }

    #[test]
    fn direct_use_before_const() {
        assert_eq!(
            violations("const r = f(1);\nconst f = (x) => x + 1;"),
            ["f"]
        );
        assert_eq!(violations("const a = b;\nconst b = a;"), ["b"]);
        assert_eq!(violations("const x = x + 1;"), ["x"]);
    }

    #[test]
    fn hoisted_function_call_reads_later_const() {
        assert_eq!(
            violations("f();\nconst x = 1;\nfunction f() { return x; }"),
            ["x"]
        );
        // Called only after the const: fine.
        assert!(violations("const x = 1;\nfunction f() { return x; }\nf();").is_empty());
    }

    #[test]
    fn deferred_functions_are_fine() {
        // Declared and referenced before `lib`, but only run later.
        assert!(violations(
            "function helper() { return lib.foo; }\n\
             const lib = { foo: 1, run: helper };\n\
             const r = helper();"
        )
        .is_empty());
        assert!(violations("const g = () => later;\nconst later = 2;\ng();").is_empty());
        assert!(violations("function f(x) { return x + 1; }\nconst r = f(1);").is_empty());
    }

    /// A function that escapes may be called at once by what it escapes
    /// to: its body is walked where it escapes, as one that may run. These
    /// passed, and threw: a callback run synchronously (`map`), a function
    /// stored in an object and called through it, an alias called. A read
    /// in the dead zone there surely runs only where the pass sees the
    /// call: of the function by its name, or by an array method on a literal.
    #[test]
    fn an_escaping_function_may_run_where_it_escapes() {
        // (A `let x;` read too early is of `undefined`: typed so, not an
        // error here.)
        for src in [
            "let s;\nconst g = (x) => s.length + x;\nconst r = [1].map(g);\ns = \"abc\";",
            "let s;\nfunction f() { return s.length; }\nconst o = { run: f };\no.run();\ns = \"abc\";",
            "let s;\nconst g = () => s.length;\nconst h = g;\nh();\ns = \"abc\";",
        ] {
            assert_eq!(maybe(src), ["s"], "{src}");
        }
        for src in [
            "[1].forEach(() => x);\nconst x = 1;",
            "const g = () => x;\nkeep(g);\ng();\nconst x = 1;",
        ] {
            assert!(!violations(src).is_empty(), "{src}");
        }
        // Escaping isn't being called: stored, passed to a function the
        // pass doesn't see call it, handed to a constructor. What it is
        // given to may call it before the declaration, so the read may
        // throw: reported as one that may.
        for src in [
            "const g = make({ current: () => app.n });\nconst app = { n: 1 };",
            // (What a function does with its parameter isn't followed.)
            "function make(f) { return f(); }\nconst app = make(() => app);",
            "function keep(f) { return f; }\nconst g = keep(() => app.n);\nconst app = { n: 1 };\ng();",
            "function reg(f) { list.push(f); }\nreg(() => app.n);\nconst app = { n: 1 };",
            "const gallery = new Gallery({ list: () => app.list });\nconst app = { list: [] };",
            "const o = { list: () => app.list };\nregister(o);\nconst app = { list: [] };",
        ] {
            assert!(violations(src).is_empty(), "{src}");
            assert_eq!(may_violations(src), ["app"], "{src}");
        }
        // Held by a literal that is never used, it can't be called.
        assert!(check_program(
            &crate::frontends::javascript::parse_source(
                "const held = [() => app.n];\nconst app = { n: 1 };"
            )
            .unwrap()
            .statements
        )
        .is_empty());
        // Declared first and assigned later, the read may be of
        // `undefined`, as its type says: no dead zone.
        let src =
            "let app;\nconst gallery = new Gallery({ list: () => app.list });\napp = { list: [] };";
        assert!(violations(src).is_empty() && may_violations(src).is_empty());
        assert_eq!(maybe(src), ["app"]);
        // A read that surely runs there too is reported as sure.
        let src = "const g = () => x;\nkeep(g);\ng();\nconst x = 1;";
        assert_eq!(violations(src), ["x"]);
        assert!(may_violations(src).is_empty());
        // Escaping after what it reads is set: fine. A literal's functions
        // escape where the binding is used, not where it is made.
        for src in [
            "let s;\ns = \"abc\";\nconst g = () => s.length;\nconst r = [1].map(g);",
            "function helper() { return lib.foo; }\nconst lib = { foo: 1, run: helper };\nlib.run();",
        ] {
            assert!(violations(src).is_empty() && maybe(src).is_empty(), "{src}");
        }
    }

    /// A chain of `n` functions, each with a local `const` and passing the
    /// next one as a value twice (`use(f1); use(f1);`), as `n` arrows.
    fn escaping_chain(n: usize, arrows: bool) -> String {
        let mut src = String::from("function use(f) { return 0; }\n");
        for i in 0..n {
            let next = if i + 1 < n {
                format!("f{}", i + 1)
            } else {
                "use".into()
            };
            let body = format!("{{ const a{i} = 1; use({next}); use({next}); return a{i}; }}");
            if arrows {
                src += &format!("const f{i} = () => {body};\n");
            } else {
                src += &format!("function f{i}() {body}\n");
            }
        }
        src + "export const r = f0();\n"
    }

    /// Each body is walked once a round, and the rounds don't depend on how
    /// often it is used. Following each call and each escape walked the
    /// chain above 2^n times: the Fresh editor's web client (`app.js`) ran
    /// inty out of memory.
    #[test]
    fn escaping_functions_are_walked_a_linear_number_of_times() {
        for arrows in [false, true] {
            let walks = |n: usize| {
                let src = escaping_chain(n, arrows);
                let program = crate::frontends::javascript::parse_source(&src).unwrap();
                run(&program.statements).walks
            };
            // (Small enough that the old 2^n walks fail fast: 2^16.)
            let (small, big) = (walks(8), walks(16));
            assert!(
                big <= 2 * small + 16,
                "arrows: {arrows}: {small} walks for 8 functions, {big} for 16"
            );
        }
    }

    #[test]
    fn iife_runs_immediately() {
        assert_eq!(
            violations("(function() { return x; })();\nconst x = 1;"),
            ["x"]
        );
        assert!(violations("const x = 1;\n(function() { return x; })();").is_empty());
    }

    #[test]
    fn transitive_calls_and_recursion() {
        assert_eq!(
            violations(
                "a();\nconst z = 1;\n\
                 function a() { return b(); }\n\
                 function b() { return z + a(); }"
            ),
            ["z"]
        );
    }

    #[test]
    fn var_read_before_assignment() {
        // A `var` holds `undefined` until it is assigned.
        assert_eq!(maybe("const y = v * 2;\nvar v = 3;"), ["v"]);
        assert!(maybe("var v = 3;\nconst y = v * 2;").is_empty());
        assert!(maybe("var v;\nv = 3;\nconst y = v * 2;").is_empty());
    }

    #[test]
    fn inner_function_order() {
        assert_eq!(
            violations("function g() { h(); const y = 1; function h() { return y; } }"),
            ["y"]
        );
    }

    #[test]
    fn let_without_initialiser_is_unassigned_until_assigned() {
        // A read that may run before the assignment is of `undefined`.
        assert_eq!(maybe("let x;\nconst y = x;\nx = 1;"), ["x"]);
        assert_eq!(maybe("let s;\ns.length;\ns = \"a\";"), ["s"]);
        // `x += 1` reads it first: an error.
        assert_eq!(violations("let n;\nn += 1;"), ["n"]);
        // So is one in a function called before the assignment.
        assert_eq!(
            maybe("let x;\nfunction f() { return x; }\nf();\nx = 1;"),
            ["x"]
        );
        // After an assignment, wherever it runs, it isn't.
        assert!(maybe("let x;\nx = 1;\nconst y = x;").is_empty());
        assert!(maybe("let x;\nif (c) { x = 1; } else { x = 2; }\nx;").is_empty());
        assert!(maybe("let x;\nx = 1;\nexport function f() { return x; }").is_empty());
        // A function run after the program, which another such function
        // assigns (an importer may call `use` first): it may be.
        assert_eq!(
            maybe("let h;\nexport function attach(v) { h = v; }\nexport function use() { return h.k; }"),
            ["h"]
        );
    }

    /// A callback is one that may be called from where it is given away,
    /// whatever the function given it does with it: each function has one
    /// summary, not one for each callback.
    #[test]
    fn a_callback_may_run_where_it_is_given_away() {
        const APP: &str = "\nconst app = { n: 1 };";
        for src in [
            // Called there, through others, stored, returned, or dropped.
            "function now(f) { return f(); }\nnow(() => app.n);",
            "function call(f) { return f(); }\nfunction wrap(g) { return call(() => g()); }\nwrap(() => app.n);",
            "function reg(f) { list.push(f); }\nreg(() => app.n);",
            "function via(f) { return arguments[0](); }\nvia(() => app.n);",
            "function r(f) { return r(() => f()); }\nr(() => app.n);",
            "function outer(cb) { return () => cb(); }\nconst k = outer(() => app.n);\nk();",
            "function pick(c, f, g) { if (c) return f; return g; }\npick(true, () => 1, () => app.n)();",
        ] {
            let before = format!("{src}{APP}");
            assert!(violations(&before).is_empty(), "{src}");
            assert_eq!(may_violations(&before), ["app"], "{src}");
            // Given away after the declaration, it is fine.
            let after = format!("{APP}\n{src}");
            assert!(check_program(&parse(&after)).is_empty(), "{src}");
        }
    }

    /// Where paths join, a variable is assigned if each of them assigned
    /// it. Each of these is of `undefined` when run: walking what may not
    /// run as if it did passed them all.
    #[test]
    fn what_one_path_assigns_is_not_assigned() {
        for maybe_assign in [
            "if (c) { s = \"a\"; }",
            "if (c) {} else { s = \"a\"; }",
            "for (const x of xs) { s = x; }",
            "for (const k in o) { s = k; }",
            "for (let i = 0; i < n; i++) { s = \"a\"; }",
            "for (let i = 0; i < 0; i++) { s = \"a\"; }",
            "while (c) { s = \"a\"; }",
            "while (true) { if (c) { break; } s = \"a\"; break; }",
            "do { if (c) { continue; } s = \"a\"; } while (c);",
            "l: { if (c) { break l; } s = \"a\"; }",
            "try { g(); s = \"a\"; } catch (e) { g(); }",
            "try { s = \"a\"; } catch (e) {} finally { g(); }",
            "c && (s = \"a\");",
            "c || (s = \"a\");",
            "c ?? (s = \"a\");",
            "c?.f(s = \"a\");",
            "c ? (s = \"a\") : 0;",
            "switch (c) { case 1: s = \"a\"; }",
            "switch (c) { case 1: s = \"a\"; break; default: }",
            "function f() { if (c) return; s = \"a\"; }\nf();",
            "async function f() { await g(); s = \"a\"; }\nf();",
            // (It may stop before it, too, and its promise is dropped.)
            "async function f() { g(); s = \"a\"; }\nf();",
        ] {
            assert_eq!(
                maybe(&format!("let s;\n{maybe_assign}\ns.length;")),
                ["s"],
                "{maybe_assign}"
            );
        }
    }

    #[test]
    fn what_every_path_assigns_is_assigned() {
        for assign in [
            "if (c) { s = \"a\"; } else { s = \"b\"; }",
            "if (c) { s = \"a\"; } else { throw c; }",
            "while (true) { if (c) { s = \"a\"; break; } }",
            "do { s = \"a\"; } while (c);",
            "do { if (c) { s = \"b\"; continue; } s = \"a\"; } while (c);",
            // Its first test is of constants.
            "for (let i = 0; i < 4; i++) { s = \"a\"; if (c) { break; } }",
            "let i; for (i = 3; i >= 0; i--) { s = \"a\"; }",
            "l: { if (c) { s = \"b\"; break l; } s = \"a\"; }",
            "try { s = g(); } catch (e) { s = \"b\"; }",
            "try { s = g(); } catch (e) { throw e; }",
            "try { g(); } finally { s = \"a\"; }",
            "(s = \"a\") && c;",
            "c ? (s = \"a\") : (s = \"b\");",
            "switch (c) { case 1: s = \"a\"; break; default: s = \"b\"; }",
            "switch (c) { case 1: case 2: s = \"a\"; break; case 3: throw c; default: s = \"b\"; }",
            "s ??= \"a\";",
            "function f() { if (c) { s = \"b\"; return; } s = \"a\"; }\nf();",
            "function f() { g(); }\nfunction g() { s = \"a\"; }\nf();",
            "(() => { s = \"a\"; })();",
        ] {
            // (`s ??= e` only tests `s`, which isn't a read of its value.)
            let src = format!("let s;\n{assign}\ns.length;");
            assert!(maybe(&src).is_empty(), "{assign}");
        }
    }

    /// Where a test shows it isn't `undefined`, a variable was assigned.
    #[test]
    fn a_test_shows_a_variable_was_assigned() {
        for (src, reads) in [
            ("if (s !== undefined) { s.length; }", 1),
            ("if (s === undefined) { g(); } else { s.length; }", 1),
            ("if (s) { s.length; }", 1),
            ("if (!s) { throw 1; } s.length;", 1),
            ("s === undefined ? 0 : s.length;", 1),
            ("s !== undefined && s.length;", 1),
            ("s === undefined || s.length;", 1),
            ("if (s != null) { s.length; }", 1),
            ("if (typeof s !== \"undefined\") { s.length; }", 1),
            ("while (s === undefined) { s = g(); } s.length;", 1),
            // Any comparison `undefined` fails.
            ("if (typeof s === \"string\") { s.length; }", 1),
            ("if (typeof s !== \"string\") { throw 1; } s.length;", 1),
            ("if (\"undefined\" !== typeof s) { s.length; }", 1),
            ("if (s === \"a\") { s.length; }", 1),
            ("if (s?.length === 1) { s.length; }", 1),
            ("if (s?.length) { s.length; }", 1),
            ("if (s instanceof C) { s.length; }", 1),
            ("if (Array.isArray(s)) { s.length; }", 1),
            ("if (s !== \"a\") { s.length; }", 2),
            ("if (typeof s !== \"string\") { s.length; }", 2),
            ("if (typeof s === \"undefined\") { s.length; }", 2),
            ("if (s?.length !== 1) { s.length; }", 2),
            ("if (s === t) { s.length; }", 2),
            // (`undefined` isn't `null`.)
            ("if (s !== null) { s.length; }", 2),
            ("if (s === undefined) { s.length; }", 2),
            ("if (s || c) { s.length; }", 2),
        ] {
            let src = format!("let s;\nif (c) {{ s = \"a\"; }}\n{src}");
            assert_eq!(maybe(&src).len(), reads, "{src}");
            // In a function that may run at any time, the same.
            let src = src.replace("}\n", "}\nregister(() => {") + " });";
            assert_eq!(maybe(&src).len(), reads, "{src}");
        }
        // A function that throws unless it was assigned shows it too.
        let src =
            "let s;\nfunction need() { if (s === undefined) { throw 1; } }\nneed();\ns.length;";
        assert_eq!(maybe(src).len(), 1);
    }

    /// An `async` function runs up to its first `await` where it is called,
    /// and to its end where its promise is awaited.
    #[test]
    fn async_functions_run_in_two_parts() {
        const F: &str = "async function f() { await g(); return app.n; }\n";
        const APP: &str = "const app = { n: 1 };";
        // The rest runs after the program's end, or at another `await`.
        assert!(check_program(&parse(&format!("{F}f();\n{APP}"))).is_empty());
        let src = format!("{F}async function main() {{ f(); await g(); {APP} }}\nmain();");
        let src = src.replace("async function f() { await g(); return app.n; }", "");
        let src = src.replace(
            "f();",
            "async function f() { await g(); return app.n; } f();",
        );
        assert_eq!(may_violations(&src), ["app"]);
        // Before the first `await` it runs in the call.
        let src = format!("async function f() {{ return app.n; }}\nf();\n{APP}");
        assert_eq!(violations(&src), ["app"]);
        // Awaited, all of it runs there, and assigns what it does.
        let src = format!("{F}async function main() {{ await f(); }}\nmain();\n{APP}");
        assert!(violations(&src).is_empty());
        assert!(maybe(
            "let s;\nasync function f() { await g(); s = \"a\"; }\n\
             async function main() { await f(); s.length; }\nmain();"
        )
        .is_empty());
        // What it leaves for later runs in a later run of a loop too.
        let src = "async function main() { for (;;) { await g(); (async () => { await g(); k; })(); const k = 1; } }\nmain();";
        assert!(check_program(&parse(src)).is_empty());
    }

    /// A timer's callback runs once the running code has ended, or at an
    /// `await`. What a `let x;` still holds then is `undefined`, and an
    /// exception may end the code before it assigns it.
    #[test]
    fn a_timers_callback_runs_later() {
        assert!(check_program(&parse("setTimeout(() => x);\nconst x = 1;")).is_empty());
        let main = |rest: &str| {
            format!("async function main() {{ setTimeout(() => x); {rest} }}\nmain();")
        };
        assert_eq!(may_violations(&main("await g(); const x = 1;")), ["x"]);
        assert!(check_program(&parse(&main("const x = 1; await g();"))).is_empty());
        // A way out before the declaration: it never runs.
        assert_eq!(
            may_violations(&main("if (c) { return; } const x = 1;")),
            ["x"]
        );
        assert!(check_program(&parse(&main("if (c) { throw c; } const x = 1;"))).is_empty());
        // While another function is awaited, before that assigns it.
        assert_eq!(
            maybe(
                "let s;\nasync function f() { await g(); s = \"a\"; }\n\
                 async function main() { setTimeout(() => s.length); await f(); }\nmain();"
            ),
            ["s"]
        );
        assert_eq!(
            maybe("function f() { let s; setTimeout(() => s.length); g(); s = \"a\"; }\nf();"),
            ["s"]
        );
        // Unless it is a function of the program's of that name.
        assert_eq!(
            may_violations("function setTimeout(f) { f(); }\nsetTimeout(() => x);\nconst x = 1;"),
            ["x"]
        );
    }

    /// A function that may be called before a `let x;` is assigned, and is
    /// given away before that is declared or before the helper that reads
    /// it is, may read `undefined`: it is typed so, whatever is warned of.
    #[test]
    fn a_dead_zone_does_not_hide_an_unassigned_read() {
        assert_eq!(
            maybe("register(() => s.length);\nlet s;\ng();\ns = \"a\";"),
            ["s"]
        );
        let src = "let s;\nregister(() => f());\nconst f = () => s.length;\ng();\ns = \"a\";";
        assert_eq!(may_violations(src), ["f"]);
        assert_eq!(maybe(src), ["s"]);
        // Assigned before the helper is declared: `f` can't run sooner.
        let src = "let s;\nregister(() => f());\ns = \"a\";\nconst f = () => s.length;";
        assert_eq!(may_violations(src), ["f"]);
        assert!(maybe(src).is_empty());
        // Called in its dead zone, `f` throws: `x` is never reached.
        let src = "f();\nconst x = 1;\nconst f = () => x;";
        assert_eq!(violations(src), ["f"]);
    }

    /// What may be a fault is warned of once for each variable; what surely
    /// is one is an error, each time.
    #[test]
    fn one_warning_for_each_variable() {
        let found = check_program(&parse(
            "register(() => app.a);\nregister(() => app.b);\nregister(() => lib.c);\napp.d;\napp.e;\n\
             const app = 1;\nconst lib = 2;",
        ));
        let found: Vec<_> = found
            .iter()
            .map(|v| (v.name.as_str(), v.is_warning()))
            .collect();
        assert_eq!(
            found,
            [("app", true), ("lib", true), ("app", false), ("app", false)]
        );
    }

    /// Functions that call each other settle on what they do together.
    #[test]
    fn recursion_settles() {
        // Both assign, by either way out.
        assert!(maybe(
            "let s;\nfunction a(n) { if (n) { return b(n); } s = \"a\"; }\n\
             function b(n) { return a(n - 1); }\na(3);\ns.length;"
        )
        .is_empty());
        // One way out of `b` doesn't.
        assert_eq!(
            maybe(
                "let s;\nfunction a(n) { if (n) { return b(n); } s = \"a\"; }\n\
                 function b(n) { if (n > 5) { return; } return a(n - 1); }\na(9);\ns.length;"
            ),
            ["s"]
        );
        // A name assigned another function isn't known to be the first.
        assert_eq!(
            maybe("let s;\nlet f = () => { s = \"a\"; };\nf = () => {};\nf();\ns.length;"),
            ["s"]
        );
    }

    /// A function an exported binding holds (`export const k = make(…)`,
    /// `export { k }`) may be called by an importer, after the program:
    /// it is walked then, as an exported function is.
    #[test]
    fn a_function_an_export_holds_runs_later() {
        for src in [
            "let h;\nfunction keep(f) { return f; }\nexport const k = keep(() => h.x);\n\
             export function set(v) { h = v; }",
            "let h;\nfunction keep(f) { return f; }\nconst k = keep(() => h.x);\nexport { k };\n\
             export function set(v) { h = v; }",
        ] {
            assert_eq!(maybe(src), ["h"], "{src}");
        }
    }

    fn parse(src: &str) -> Vec<Stmt> {
        crate::frontends::javascript::parse_source(src)
            .unwrap()
            .statements
    }

    /// A function a call returns, which nothing the pass follows takes
    /// (the call's result dropped, or the call made by code not followed,
    /// or by `new`), escapes: its reads may be of `undefined`, and of a
    /// binding not yet declared. (These were dropped once returned
    /// functions went to their caller.)
    #[test]
    fn a_function_returned_where_nothing_takes_it_escapes() {
        // Called by code not followed (`map`, a host function).
        assert_eq!(
            maybe("let s;\nfunction make() { return () => s.length; }\nconst k = [1].map(make);\nk[0]();\ns = \"abc\";"),
            ["s"]
        );
        assert_eq!(
            maybe(
                "let s;\nfunction make() { return () => s.length; }\nregister(make);\ns = \"abc\";"
            ),
            ["s"]
        );
        assert_eq!(
            may_violations("function make() { return () => x; }\nregister(make);\nconst x = 1;"),
            ["x"]
        );
        // `new`'s result.
        assert_eq!(
            maybe("let s;\nfunction F() { return () => s.length; }\nconst o = new F();\no();\ns = \"abc\";"),
            ["s"]
        );
        // Run later, by an importer.
        assert_eq!(
            maybe("let h;\nexport function make() { return () => h.x; }\nexport function set(v) { h = v; }"),
            ["h"]
        );
        // A function returning itself is let escape once.
        assert!(violations("function f() { return f; }\nregister(f);").is_empty());
    }

    /// An assignment in a function that may not run (one that escaped)
    /// assigns nothing for what follows: the read after it may be of
    /// `undefined`. The function's own bindings are assigned in it.
    #[test]
    fn an_assignment_in_a_function_that_may_not_run_assigns_nothing() {
        assert_eq!(
            maybe("let s;\nconst cbs = [];\nfunction reg(f) { cbs.push(f); }\nreg(() => { s = \"abc\"; });\nconst n = s.length;"),
            ["s"]
        );
        assert!(maybe("register(() => { let t; t = 1; return t + 1; });").is_empty());
        // Within its walk the assignment holds: a read after it in the
        // function is of the value (as in a benchmark's `global_read`).
        assert!(
            maybe("var g;\nfunction read() { g = 0; return g + 1; }\nregister(read);").is_empty()
        );
        // Run later, the same.
        assert!(maybe("var g;\nfunction read() { g = 0; return g + 1; }").is_empty());
        assert!(maybe("var g;\nexport function read() { g = 0; return g + 1; }").is_empty());
        // And it is undone after: a read outside may still be of `undefined`.
        assert_eq!(
            maybe("var g;\nfunction read() { g = 0; return g + 1; }\nregister(read);\nconst n = g + 1;"),
            ["g"]
        );
    }

    /// Functions an exported literal holds (`export const api = { run }`,
    /// `export { api }`) an importer may call, after the program.
    #[test]
    fn a_function_an_exported_literal_holds_runs_later() {
        assert_eq!(
            maybe(
                "let h;\nexport const api = { run: () => h.x };\nexport function set(v) { h = v; }"
            ),
            ["h"]
        );
        assert_eq!(
            maybe("let h;\nconst api = { run: () => h.x };\nexport { api };\nexport function set(v) { h = v; }"),
            ["h"]
        );
    }

    /// An export list exports the binding, which isn't read there: it may
    /// be declared after it.
    #[test]
    fn an_export_list_before_the_declaration_reads_nothing() {
        assert!(violations("export { k };\nconst k = 1;").is_empty());
        assert!(may_violations("export { k };\nconst k = 1;").is_empty());
        // What it holds an importer may still call.
        assert_eq!(
            maybe("let h;\nexport { run };\nconst run = () => h.x;\nexport function set(v) { h = v; }"),
            ["h"]
        );
    }

    /// A function calling itself with functions is walked as often as any
    /// other (keyed by the literals it passes, this one was walked n!
    /// times).
    #[test]
    fn a_function_calling_itself_with_many_literals_is_walked_once() {
        let mut src = String::from("function r(g) {");
        for i in 0..24 {
            src.push_str(&format!(" r(() => {i});"));
        }
        src.push_str(" return g(); }\nr(() => 0);");
        assert!(violations(&src).is_empty());
        let stmts = parse(&src);
        assert!(run(&stmts).walks < 200);
        // What its arguments read is still walked, as what may run.
        assert_eq!(
            may_violations("function r(g, n) { if (n) r(() => y, 0); return g(); }\nr(() => 1, 1);\nconst y = 1;"),
            ["y"]
        );
    }

    /// `const g = f` names what `f` holds: returning, calling or storing
    /// `g` is of that function, and binding `g` doesn't let it escape.
    #[test]
    fn a_binding_naming_a_function_holds_it() {
        assert!(may_violations("const f = () => y;\nconst g = f;\nconst y = 1;\ng();").is_empty());
        // Stored through it: escapes where it is.
        assert_eq!(
            may_violations("const f = () => y;\nconst g = f;\nregister(g);\nconst y = 1;"),
            ["y"]
        );
        // And where it is called: which function `g` is isn't followed.
        assert_eq!(
            may_violations("const f = () => y;\nconst g = f;\ng();\nconst y = 1;"),
            ["y"]
        );
    }

    /// A name with more than one value isn't the function it was declared as:
    /// a call of it surely assigns nothing.
    #[test]
    fn a_var_bound_twice_is_not_a_known_function() {
        for src in [
            "let s;\nvar f = () => { s = \"a\"; };\nvar f = g;\nf();\ns.length;",
            "let s;\nvar f = () => { s = \"a\"; };\nvar f = c ? g : g;\nf();\ns.length;",
            "let s;\nvar f = () => { s = \"a\"; };\nvar { f } = g;\nf();\ns.length;",
            "let s;\nvar f = () => { s = \"a\"; };\nif (c) var f = g;\nf();\ns.length;",
            "let s;\nvar f = () => { s = \"a\"; };\nfor (var f of g) { f(); }\ns.length;",
            "function o() { let s; function f() { s = \"a\"; } var f = g; f(); s.length; }\no();",
            // One loop's run calls the function of the last, whose `s` is
            // another.
            "for (const i of c) { let s; if (i) { h(); s.length; } var h = () => { s = \"a\"; }; }",
            // A parameter has the value it is given.
            "let s;\nfunction o(f) { f(); var f = () => { s = \"a\"; }; }\no(g);\ns.length;",
            // A function in a loop's header has the first run's `s`.
            "for (let s, set = () => { s = \"a\"; }, i = 0; i < 1; i++) { set(); s.length; }",
        ] {
            assert_eq!(maybe(src).last().unwrap(), "s", "{src}");
        }
        // The last one's variables were declared, in its run.
        assert!(violations(
            "for (const i of c) { if (h) { h(); } const x = 1; var h = () => { x; }; }"
        )
        .is_empty());
    }

    /// `undefined` is a name like another, which a scope may declare.
    #[test]
    fn a_declared_undefined_shows_nothing() {
        let src = "function f(undefined) { let s; if (s !== undefined) { s.length; } s = 1; }";
        assert_eq!(maybe(src).len(), 2);
    }

    /// What may run and leaves something to run later may have left it.
    #[test]
    fn what_a_part_that_may_run_leaves_pending_is_kept() {
        const LATER: &str = "const later = () => { setTimeout(() => { x; }, 0); };\n";
        for run in [
            "c ?? later();",
            "c?.[later()];",
            "s ||= later();",
            "switch (c) { case later(): break; }",
            "const f = (a = later()) => a; f();",
            "for (const i of c) { later(); if (i) break; }",
            "try { later(); throw 1; } catch (e) { }",
        ] {
            let src = format!(
                "async function m(c, s) {{\n{LATER}{run}\nawait g();\nconst x = 1;\n}}\nm();"
            );
            assert_eq!(may_violations(&src), ["x"], "{src}");
        }
    }

    /// A parameter is in its dead zone until those before it are set, and a
    /// `for`'s variable while what it iterates over is evaluated.
    #[test]
    fn parameters_and_loop_variables_have_a_dead_zone() {
        for (src, name) in [
            ("function f(a = b, b = 1) { return a; }\nf();", "b"),
            ("function f(a = a) { return a; }\nf();", "a"),
            ("function f(a = b, { b }) { return a; }\nf();", "b"),
            ("const f = async (a = b, b = 1) => a;\nf();", "b"),
            ("for (const x of x) { }", "x"),
            ("for (const x in g(x)) { }", "x"),
            ("switch (c) { case 1: let y = 1; break; case 2: y; }", "y"),
        ] {
            assert_eq!(violations(src), [name], "{src}");
        }
        for src in [
            "function f(a, b = a) { return b; }\nf();",
            "function f({ a }, b = a, ...c) { return [b, c]; }\nf();",
            "function f([a = 1, b = a] = [], c = b) { return c; }\nf();",
            "function f(a = 1) { var a; return a; }\nf();",
            "for (const x of [1]) { x; }",
        ] {
            assert!(violations(src).is_empty() && maybe(src).is_empty(), "{src}");
        }
    }

    /// A default export is hoisted as any function declaration.
    #[test]
    fn a_default_exported_function_is_known() {
        const F: &str = "export default function f() { return x.n; }";
        assert_eq!(
            violations(&format!("f();\nconst x = {{ n: 1 }};\n{F}")),
            ["x"]
        );
        assert_eq!(maybe(&format!("let x;\nf();\nx = {{ n: 1 }};\n{F}")), ["x"]);
    }

    /// The exports an importer may find `undefined`.
    #[test]
    fn exports_that_may_be_unassigned() {
        let found = |src: &str| {
            let mut names: Vec<_> = analyse(&parse(src))
                .unassigned_exports
                .into_iter()
                .collect();
            names.sort();
            names
        };
        assert_eq!(
            found("export let s;\nexport function set() { s = 1; }"),
            ["s"]
        );
        assert_eq!(
            found("let s;\nif (c) { s = 1; }\nexport { s as t };"),
            ["s"]
        );
        assert!(found("let s;\nexport { s };\ns = 1;\nexport const k = 1;").is_empty());
    }

    /// Functions that call each other are walked a number of times that
    /// grows with them. (Every one was walked again until none changed:
    /// a line of 400 neighbours took 400 rounds.)
    #[test]
    fn functions_that_call_each_other_are_walked_a_linear_number_of_times() {
        let line = |n: usize| {
            let mut src = String::from("let s;\n");
            for i in 0..n {
                let (next, last) = ((i + 1).min(n - 1), i.saturating_sub(1));
                src +=
                    &format!("function f{i}(n) {{ if (n) {{ f{next}(n); f{last}(n); }} x{i}; }}\n");
            }
            src += "f0(1);\n";
            (0..n).for_each(|i| src += &format!("const x{i} = 1;\n"));
            src
        };
        let ring = |n: usize| {
            let mut src = String::from("let s;\n");
            for i in 0..n {
                let next = (i + 1) % n;
                src +=
                    &format!("function f{i}(n) {{ if (n) {{ f{next}(n); return; }} s = {i}; }}\n");
            }
            src + "f0(1);\ns;\n"
        };
        for (shape, src) in [("line", &line as &dyn Fn(usize) -> String), ("ring", &ring)] {
            let walks = |n: usize| run(&parse(&src(n))).walks;
            let (small, big) = (walks(20), walks(80));
            assert!(
                big <= 5 * small,
                "{shape}: {small} walks for 20, {big} for 80"
            );
        }
    }
}
