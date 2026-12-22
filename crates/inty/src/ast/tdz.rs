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
//! `x` is true, `x` was assigned. Once assigned, a variable never holds
//! `undefined` again unless its type says so, whatever runs in between, so
//! the set only grows along a path and what holds at a point holds at every
//! later one.
//!
//! **A function** is walked once, for a summary (`Summary`): the variables
//! from outside it that it reads before it has assigned them itself, and
//! those it has surely assigned when it returns. A call of a known function
//! (a declaration, a function literal bound to a name never reassigned or
//! called on the spot) checks the first against the state at the call, and
//! adds the second to it. Functions that call each other are summarised
//! together, up to a fixed point. The pass follows no function passed to
//! another: each is summarised once whatever it is given, so the work grows
//! with the program and not with the ways it is called.
//!
//! **A function used as a value** (stored, passed, returned) may be called
//! from then on by code not followed, at once included. Its reads are
//! checked there, the strictest point, as ones that may run
//! (`TdzViolation::sure`); it surely assigns nothing. One held by an object
//! or array literal, or another name for a function, is used where the
//! binding that holds it is (`Var::holds`).
//!
//! **What runs later.** The part of an `async` function after its first
//! `await` runs once the code that called it has ended or awaits something
//! itself; so does a callback given to `setTimeout` (`ASYNC_HOSTS`). Its
//! reads are pending (`Point::pending`): checked at each `await` that
//! follows, and when the function that made the call ends, then in its
//! caller. (An exception may end that function first, before a declaration
//! has run: a fault after a fault, not looked for. But a `let x;` then
//! still holds `undefined`, which is a wrong value, so a read of one is
//! checked where the function is given away, as any other's.) Called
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

use std::collections::BTreeMap;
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
                "'{name}' may be read before it is assigned: this is in a function that can be called \
                 before then (it was stored or passed on), when it is still `undefined`, not a value of \
                 its declared type"
            ),
            (_, true) => format!(
                "'{name}' is used before its declaration has run (temporal dead zone): this throws a ReferenceError"
            ),
            (_, false) => format!(
                "'{name}' may be used before its declaration has run (temporal dead zone): this function \
                 is stored or passed on before then, and calling it by then throws a ReferenceError"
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

/// A set of facts that hold at a point: for each variable, that its
/// declaration has run, and that it was assigned.
#[derive(Debug, Clone, Default, PartialEq)]
struct Facts(Vec<u64>);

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

    fn both(&mut self, other: &Facts) {
        self.0.truncate(other.0.len());
        for (a, b) in self.0.iter_mut().zip(&other.0) {
            *a &= b;
        }
    }

    fn all_of(&mut self, other: &Facts) {
        if self.0.len() < other.0.len() {
            self.0.resize(other.0.len(), 0);
        }
        for (a, b) in self.0.iter_mut().zip(&other.0) {
            *a |= b;
        }
    }

    /// Whether `o` finds a value.
    fn gives(&self, (_, _, v, what): Occurrence) -> bool {
        match what {
            Use::Store => self.has(declared(v)),
            Use::Read | Use::Update => self.has(assigned(v)),
        }
    }

    fn bits(&self) -> impl Iterator<Item = usize> + '_ {
        self.0.iter().enumerate().flat_map(|(i, w)| {
            (0..64)
                .filter(move |b| w & (1 << b) != 0)
                .map(move |b| i * 64 + b)
        })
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

// ---- summaries ----------------------------------------------------------

/// What an occurrence of a variable needs of it.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Use {
    Read,
    /// `x += 1`, `x++`: reads it, and gives `x`'s type.
    Update,
    /// `x = e` needs it declared.
    Store,
}

/// An occurrence of a variable: by its span, `(start, end)`.
type Occurrence = (usize, usize, VarId, Use);

/// Occurrences, each with the variable whose value has to be called for it
/// to run, if any (`const f = () => x`): while that one is in its dead zone,
/// calling it throws, and nothing in the function runs. (Of a chain of
/// calls, the first.) And whether the pass sees it run, or it is in a
/// function that may be called by then.
type Uses = BTreeMap<(Occurrence, Option<VarId>), bool>;

fn merge(uses: &mut Uses, other: &Uses) {
    for (&(o, through), &sure) in other {
        add_use(uses, o, through, sure);
    }
}

fn add_use(uses: &mut Uses, o: Occurrence, through: Option<VarId>, sure: bool) {
    *uses.entry((o, through)).or_insert(false) |= sure;
}

/// A function a value is or holds, and the variable it was read from, as
/// for `Uses`.
type Held = (FnId, Option<VarId>);

/// A point the program can be at.
#[derive(Debug, Clone, Default)]
struct Point {
    /// What holds there, since the function was entered.
    facts: Facts,
    /// What was left to run later, after an `await` or this function's end:
    /// the uses of the rest of an `async` function called without `await`,
    /// or of a timer's callback, that nothing on the way here satisfies.
    pending: Uses,
}

impl Point {
    /// Drop the pending uses that find a value from now on, wherever they
    /// run: once assigned, a variable stays so.
    fn settle(&mut self) {
        let facts = &self.facts;
        self.pending.retain(|(o, _), _| !facts.gives(*o));
    }

    /// Where this and `other` meet.
    fn meet(&mut self, mut other: Point) {
        self.settle();
        other.settle();
        self.facts.both(&other.facts);
        merge(&mut self.pending, &other.pending);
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

/// What a function does to the variables outside it.
#[derive(Debug, Clone, Default, PartialEq)]
struct Summary {
    /// The uses that run in the call and that it doesn't assign first.
    now: Uses,
    /// Those after an `async` function's first `await`.
    later: Uses,
    /// Those of what it leaves to run later (see `Point::pending`), when it
    /// returns.
    pending: Uses,
    /// Those of all it ever leaves to run later: it may end by an exception.
    left: Uses,
    /// What it has surely assigned when it returns, `async` code included;
    /// `None` if it never does (or for one not summarised yet).
    end: Option<Facts>,
    is_async: bool,
}

struct Var {
    name: String,
    /// `None` for one that always holds a value: a parameter, a function
    /// declaration, an import, a caught value.
    kind: Option<VarKind>,
    /// The function whose variable it is.
    owner: FnId,
    /// The function it is bound to where it is declared.
    func: Option<FnId>,
    /// The functions its declaration's value holds, a literal's (`const lib
    /// = { run: helper }`) or another name for one: used where it is.
    holds: Vec<FnId>,
    /// Whether it holds `undefined` once declared (`let x;`) or before (a
    /// `var`), until it is assigned.
    starts_undefined: bool,
    /// Whether anything but its declaration assigns it.
    reassigned: bool,
}

struct Function<'a> {
    name: Option<&'a str>,
    params: &'a [Param],
    /// A setter's parameter.
    setter: Option<&'a str>,
    body: &'a Stmt,
    scope: Rc<Scope>,
    summary: Rc<Summary>,
    /// The round that last walked it.
    round: usize,
    walking: bool,
    /// Whether anything calls it or uses it as a value.
    used: bool,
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
    now: Uses,
    later: Uses,
    /// The uses a function that may be called makes through a variable that
    /// was in its dead zone where it was given away: they run from that
    /// one's declaration on.
    waiting: BTreeMap<VarId, Uses>,
    /// All it left to run later so far, whatever path did.
    left: Uses,
    /// How many `await`s were walked.
    awaits: usize,
    /// The state at each `return`, joined.
    returned: State,
    targets: Vec<Target<'a>>,
}

#[derive(Default)]
struct Walker<'a> {
    vars: Vec<Var>,
    /// Variables by the scope that declares them and name: the same each
    /// time it is walked.
    var_ids: HashMap<(ScopeKey, String), VarId>,
    fns: Vec<Function<'a>>,
    /// Functions by the address of their body.
    fn_ids: HashMap<usize, FnId>,
    ctx: Vec<Ctx<'a>>,
    round: usize,
    changed: Changed,
    /// How many function bodies were walked.
    walks: usize,
    /// The functions an importer can call.
    exported: Vec<FnId>,
    /// What the uses found lack, by span, with the variable.
    found: BTreeMap<(usize, usize), (TdzViolation, VarId)>,
    maybe_unassigned: HashSet<(usize, usize)>,
}

/// The function that is the program itself.
const PROGRAM: FnId = usize::MAX;

fn run(stmts: &[Stmt]) -> Walker<'_> {
    let mut w = Walker::default();
    // First what each function assigns (`Summary::end`), which depends on
    // nothing else. It starts as everything, and each round, which walks
    // each function once with the summaries so far, only takes from it:
    // the greatest fixed point.
    while w.walk_all(stmts).facts {}
    // Then, with that known, what each uses: from nothing, each round only
    // adds, up to the least fixed point.
    for f in &mut w.fns {
        f.summary = Rc::new(Summary {
            end: f.summary.end.clone(),
            is_async: f.summary.is_async,
            ..Summary::default()
        });
    }
    while w.walk_all(stmts).uses {}
    w
}

/// What a round found that the one before didn't.
#[derive(Debug, Clone, Copy, Default)]
struct Changed {
    /// What functions assign, or which function a name is bound to.
    facts: bool,
    /// What they use.
    uses: bool,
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

fn is_undefined(e: &Expr) -> bool {
    match e {
        Expr::Ident { name, .. } => name == "undefined",
        Expr::Lit { value, .. } => matches!(value, Literal::Undefined),
        Expr::Unary {
            op: UnaryOp::Void, ..
        } => true,
        _ => false,
    }
}

impl<'a> Walker<'a> {
    /// Walk every function, once.
    fn walk_all(&mut self, stmts: &'a [Stmt]) -> Changed {
        self.round += 1;
        self.changed = Changed::default();
        self.found.clear();
        self.maybe_unassigned.clear();
        self.exported.clear();
        self.program(stmts);
        // The functions nothing calls: what is wrong in them alone.
        let mut f = 0;
        while f < self.fns.len() {
            self.summary(f);
            f += 1;
        }
        self.changed
    }

    // ---- the walk of a function ----------------------------------------

    fn enter(&mut self, id: FnId) {
        self.walks += 1;
        self.ctx.push(Ctx {
            id,
            state: Some(Point::default()),
            now: Uses::new(),
            later: Uses::new(),
            waiting: BTreeMap::new(),
            left: Uses::new(),
            awaits: 0,
            returned: None,
            targets: Vec::new(),
        });
    }

    fn ctx(&mut self) -> &mut Ctx<'a> {
        self.ctx.last_mut().expect("a function being walked")
    }

    fn program(&mut self, stmts: &'a [Stmt]) {
        self.enter(PROGRAM);
        let key = ScopeKey::Vars(stmts.as_ptr() as usize);
        let scope = self.scope_of(key, None, |w, names| w.hoist_vars(stmts, names));
        let scope = self.block_scope(stmts, &scope);
        self.stmts(stmts, &scope);
        // The program has run: what is pending does, and what an importer
        // may call, or a function nothing used that a script declares.
        self.settle_pending();
        for f in std::mem::take(&mut self.exported) {
            self.use_as_value((f, None));
        }
        for f in 0..self.fns.len() {
            if !self.fns[f].used
                && self.fns[f]
                    .scope
                    .parent
                    .as_ref()
                    .is_some_and(|p| p.parent.is_none())
            {
                self.use_as_value((f, None));
                self.fns[f].used = false;
            }
        }
        self.settle_pending();
        self.ctx.pop();
    }

    /// The summary of `f`, walked once a round. One being walked (a
    /// recursion) gives its last.
    fn summary(&mut self, f: FnId) -> Rc<Summary> {
        let func = &mut self.fns[f];
        if func.walking || func.round == self.round {
            return func.summary.clone();
        }
        func.round = self.round;
        func.walking = true;
        let (name, params, scope) = (func.name, func.params, func.scope.clone());
        let setter = func.setter;
        let (is_async, body) = super::pretty::async_body(func.body);
        self.enter(f);
        // Its own name, then its parameters, with their defaults.
        let at = address(body);
        let scope = self.scope_of(ScopeKey::Name(at), Some(&scope), |w, names| {
            if let Some(n) = name {
                let v = w.declare(names, n, None);
                w.vars[v].func = Some(f);
            }
        });
        let scope = self.scope_of(ScopeKey::Params(at), Some(&scope), |w, names| {
            for p in params.iter().map(|p| p.name.as_str()).chain(setter) {
                w.declare(names, p, None);
            }
        });
        for p in params {
            if let Some(d) = &p.default {
                let before = self.ctx().state.clone();
                self.expr(d, &scope);
                self.ctx().state = before;
            }
        }
        let stmts = match body {
            Stmt::Block { body, .. } => body.as_slice(),
            other => std::slice::from_ref(other),
        };
        let scope = self.scope_of(ScopeKey::Vars(at), Some(&scope), |w, names| {
            w.hoist_vars(stmts, names);
            // `var p` of a parameter's name is the parameter.
            names
                .names
                .retain(|n, _| !params.iter().any(|p| &p.name == n));
        });
        let scope = self.block_scope(stmts, &scope);
        self.stmts(stmts, &scope);
        self.leave();
        let ctx = self.ctx.pop().expect("entered");
        let mut left = ctx.left;
        left.retain(|(o, _), _| self.vars[o.2].owner != f);
        let (end, pending) = match ctx.returned {
            Some(p) => (Some(self.outer_facts(f, p.facts)), p.pending),
            None => (None, left.clone()),
        };
        let s = Summary {
            now: ctx.now,
            later: ctx.later,
            pending,
            left,
            end,
            is_async,
        };
        let func = &mut self.fns[f];
        func.walking = false;
        if *func.summary != s {
            self.changed.facts |= func.summary.end != s.end;
            self.changed.uses = true;
            func.summary = Rc::new(s);
        }
        func.summary.clone()
    }

    /// What a function's end says to its caller: of the variables outside
    /// it.
    fn outer_facts(&self, f: FnId, mut end: Facts) -> Facts {
        end.remove(SUSPENDED);
        let own: Vec<usize> = end
            .bits()
            .filter(|b| self.vars[(b - 2) / 2].owner == f)
            .collect();
        own.into_iter().for_each(|b| end.remove(b));
        end
    }

    /// The function being walked ends here: what is pending may run from
    /// now on. The uses of its own variables are checked, the others are
    /// its caller's. (If an exception ends it, a variable of its own not
    /// declared by then never is; that isn't looked for.)
    fn leave(&mut self) {
        let ctx = self.ctx();
        let end = join(ctx.returned.take(), ctx.state.take());
        ctx.state = end;
        let Some(p) = &mut ctx.state else {
            return;
        };
        let mut rest = Uses::new();
        for ((o, through), sure) in std::mem::take(&mut p.pending) {
            if let Some((o, through)) = self.lacking(o, through, sure) {
                add_use(&mut rest, o, through, sure);
            }
        }
        let ctx = self.ctx();
        ctx.returned = ctx.state.take().map(|p| Point {
            facts: p.facts,
            pending: rest,
        });
    }

    // ---- uses -----------------------------------------------------------

    /// Whether the state here doesn't show `o` to find a value.
    fn lacks(&mut self, o: Occurrence) -> bool {
        self.ctx().state.as_ref().is_some_and(|p| !p.facts.gives(o))
    }

    /// Of `o`, running here through `through`, what is left to check in the
    /// caller: nothing if the state shows it finds a value, or doesn't run.
    /// One of the function's own variables is reported.
    fn lacking(
        &mut self,
        o: Occurrence,
        through: Option<VarId>,
        sure: bool,
    ) -> Option<(Occurrence, Option<VarId>)> {
        if !self.lacks(o) {
            return None;
        }
        let through = through.filter(|&f| self.lacks((0, 0, f, Use::Read)));
        let id = self.ctx().id;
        if let Some(f) = through.filter(|&f| self.vars[f].owner == id) {
            // A call here throws, and nothing in it runs. One that may come
            // later finds what holds once `f` is declared.
            if !sure {
                add_use(self.ctx().waiting.entry(f).or_default(), o, None, false);
            }
            return None;
        }
        if self.vars[o.2].owner == id {
            self.report(o, sure);
            return None;
        }
        Some((o, through))
    }

    /// `o` runs here (or may, if not `sure`).
    fn use_var(&mut self, o: Occurrence, through: Option<VarId>, sure: bool) {
        let Some((o, through)) = self.lacking(o, through, sure) else {
            return;
        };
        let ctx = self.ctx();
        let suspended = ctx.state.as_ref().is_some_and(|p| p.facts.has(SUSPENDED));
        let uses = if suspended {
            &mut ctx.later
        } else {
            &mut ctx.now
        };
        add_use(uses, o, through, sure);
    }

    /// The uses of a function called here, by the variable `by`, if any.
    fn use_all(&mut self, uses: &Uses, by: Option<VarId>, surely: bool) {
        let by = by.filter(|&f| self.lacks((0, 0, f, Use::Read)));
        for (&(o, through), &sure) in uses {
            self.use_var(o, by.or(through), sure && surely);
        }
    }

    /// A use of a variable of the function being walked finds no value.
    fn report(&mut self, o: Occurrence, sure: bool) {
        let (start, end, v, what) = o;
        let state = self.ctx().state.as_ref().expect("reachable");
        let declared = state.facts.has(declared(v));
        let kind = self.vars[v].kind.expect("one that may be unassigned");
        // One that may run here may run later, before it is assigned.
        let undefined = declared || (!sure && self.vars[v].starts_undefined);
        let kind = match (what, undefined || kind == VarKind::Var) {
            // It holds `undefined`: typed so.
            (Use::Read, true) => {
                self.maybe_unassigned.insert((start, end));
                if declared || kind == VarKind::Var {
                    return;
                }
                kind
            }
            (Use::Update, true) => VarKind::Var,
            (Use::Store, true) => return,
            (_, false) => kind,
        };
        let violation = TdzViolation {
            name: self.vars[v].name.clone(),
            span: Span::new(start, end),
            kind,
            sure,
        };
        self.found
            .entry((start, end))
            .and_modify(|(found, _)| {
                if (violation.kind == VarKind::Var, sure) > (found.kind == VarKind::Var, found.sure)
                {
                    *found = violation.clone();
                }
            })
            .or_insert((violation.clone(), v));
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
        self.use_var((span.start, span.end, v, what), None, true);
        Some(v)
    }

    /// `v` was assigned, so its declaration has run.
    fn assign(&mut self, v: VarId) {
        if self.vars[v].kind.is_none() {
            return;
        }
        let ctx = self.ctx();
        if let Some(p) = &mut ctx.state {
            p.facts.insert(declared(v));
            p.facts.insert(assigned(v));
        }
        if let Some(uses) = ctx.waiting.get(&v).cloned() {
            self.use_all(&uses, None, false);
        }
    }

    // ---- functions --------------------------------------------------------

    /// `f` may be called from here on.
    fn use_as_value(&mut self, (f, by): Held) {
        self.fns[f].used = true;
        let s = self.summary(f);
        self.use_all(&s.now, by, false);
        self.use_all(&s.later, by, false);
        self.leave_pending(&s.left, by);
    }

    /// `f` is called here; `awaited`, by an `await` of what it returns.
    fn call(&mut self, (f, by): Held, awaited: bool) {
        self.fns[f].used = true;
        let s = self.summary(f);
        self.use_all(&s.now, by, true);
        if !s.is_async {
            self.add_end(&s);
        } else if awaited {
            // What is pending may run before the rest of it does.
            self.await_here();
            self.use_all(&s.later, by, true);
            self.add_end(&s);
        } else {
            // It may have stopped anywhere, by an exception too, which
            // its promise holds: it surely assigned nothing.
            self.leave_pending(&s.later, by);
        }
        self.leave_pending(&s.pending, by);
        merge(&mut self.ctx().left, &s.left);
    }

    fn add_end(&mut self, s: &Summary) {
        let ctx = self.ctx();
        match (&mut ctx.state, &s.end) {
            (Some(p), Some(end)) => p.facts.all_of(end),
            // It never returns.
            (state, None) => *state = None,
            (None, _) => {}
        }
    }

    fn leave_pending(&mut self, uses: &Uses, by: Option<VarId>) {
        let by = by.filter(|&f| self.lacks((0, 0, f, Use::Read)));
        for &(o, through) in uses.keys() {
            // An exception may end what is running before it assigns the
            // variable, and what is pending runs all the same. In the dead
            // zone that is one fault after another, but `undefined` is a
            // value of the wrong type.
            if self.vars[o.2].starts_undefined && o.3 != Use::Store {
                self.use_var(o, by.or(through), false);
            } else if self.lacks(o) {
                let ctx = self.ctx();
                let through = by.or(through);
                add_use(&mut ctx.left, o, through, false);
                if let Some(p) = &mut ctx.state {
                    add_use(&mut p.pending, o, through, false);
                }
            }
        }
    }

    /// What is pending may run here.
    fn settle_pending(&mut self) {
        let pending = self.ctx().state.as_ref().map(|p| p.pending.clone());
        self.use_all(&pending.unwrap_or_default(), None, false);
    }

    fn await_here(&mut self) {
        let ctx = self.ctx();
        ctx.awaits += 1;
        if let Some(p) = &mut ctx.state {
            p.facts.insert(SUSPENDED);
        }
        self.settle_pending();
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
        self.fns.push(Function {
            name,
            params,
            setter: None,
            body,
            scope: scope.clone(),
            summary: Rc::default(),
            round: 0,
            walking: false,
            used: false,
        });
        f
    }

    /// The function `e` is, if it surely is one: a literal, or a name that
    /// is always bound to one (its read is walked here).
    fn known(&mut self, e: &'a Expr, scope: &Rc<Scope>) -> Option<Held> {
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
        self.vars[v].starts_undefined = d.kind == VarKind::Let && d.init.is_none();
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
                } => {
                    self.declare(names, name, None);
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
        if let Some(v) = lookup(scope, name) {
            match self.vars[v].func {
                // Declared twice (a `var`): either.
                Some(g) if g != f => self.reassign(v),
                _ => self.vars[v].func = Some(f),
            }
        }
    }

    fn reassign(&mut self, v: VarId) {
        if !self.vars[v].reassigned {
            self.vars[v].reassigned = true;
            self.changed.facts = true;
        }
    }

    /// `v`'s declaration gives it a value that holds these.
    fn hold(&mut self, v: VarId, held: Vec<Held>) {
        for (f, _) in held {
            if self.vars[v].func != Some(f) && !self.vars[v].holds.contains(&f) {
                self.vars[v].holds.push(f);
                self.changed.facts = true;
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

    /// An importer may call what `v` holds, when the program has run.
    fn export(&mut self, v: VarId) {
        let var = &self.vars[v];
        self.exported.extend(var.func.iter().chain(&var.holds));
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
        let pending = back.pending;
        let after = self.state();
        if self.ctx().awaits > awaits {
            self.set_state(entry);
            if let Some(p) = &mut self.ctx().state {
                p.facts.insert(SUSPENDED);
            }
            self.use_all(&pending, None, false);
        }
        self.set_state(after);
        let ctx = self.ctx();
        for p in [&mut ctx.state, &mut ctx.returned].into_iter().flatten() {
            merge(&mut p.pending, &pending);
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
                    if let Some(Expr::Function {
                        name, params, body, ..
                    }) = &d.init
                    {
                        let f = self.function(name.as_deref(), params, body, &inner);
                        self.bind_function(&d.name, f, &inner);
                    }
                }
                self.declarators(decls, false, &inner);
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
                self.expr(right, scope);
                let inner =
                    self.scope_of(ScopeKey::Header(address(stmt)), Some(scope), |w, names| {
                        if let ForInLhs::VarDecl(name, _, _, kind) = left {
                            if *kind != VarKind::Var {
                                w.declare(names, name, None);
                            }
                        }
                    });
                self.repeated(|w| {
                    let entry = w.state();
                    match left {
                        ForInLhs::VarDecl(name, ..) => {
                            if let Some(v) = lookup(&inner, name) {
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
                    let entry = w.state();
                    let mut fell = None;
                    for c in cases {
                        w.set_state(entry.clone());
                        if let Some(t) = &c.test {
                            w.expr(t, &inner);
                        }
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
                ExportDecl::Function { name, .. } => {
                    if let Some(v) = lookup(scope, name) {
                        self.export(v);
                    }
                }
                ExportDecl::Default { value, .. } => {
                    let held = self.held(value, scope);
                    self.exported.extend(held.into_iter().map(|(f, _)| f));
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
            Stmt::FunctionDecl { .. } => {}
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
                    merge(&mut p.pending, &self.ctx().left);
                }
                if let Some(h) = handler {
                    self.set_state(thrown.clone());
                    let inner =
                        self.scope_of(ScopeKey::Catch(address(h)), Some(scope), |w, names| {
                            w.declare(names, &h.param, None);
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
                            e.facts.all_of(&f.facts);
                            merge(&mut e.pending, &f.pending);
                            e.settle();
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

    /// The states where a test is true, and where it is false.
    fn test(&mut self, e: &'a Expr, scope: &Rc<Scope>) -> (State, State) {
        // A variable not found `undefined` was assigned (or its type says
        // it may be `undefined`).
        let found = |w: &mut Self, e: &'a Expr| match e {
            Expr::Ident { name, .. } => lookup(scope, name).filter(|&v| w.vars[v].kind.is_some()),
            _ => None,
        };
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
                if *b {
                    (s, None)
                } else {
                    (None, s)
                }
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
                // (`x === null` false leaves `undefined`; `x == null` false
                // leaves neither.)
                let nothing = |e: &Expr| match e {
                    Expr::Lit {
                        value: Literal::Null,
                        ..
                    } => loose,
                    e => is_undefined(e),
                };
                let v = if nothing(right) {
                    found(self, left)
                } else if nothing(left) {
                    found(self, right)
                } else if let (
                    Expr::Unary {
                        op: UnaryOp::Typeof,
                        argument,
                        ..
                    },
                    Expr::Lit {
                        value: Literal::String(s),
                        ..
                    },
                ) = (left.as_ref(), right.as_ref())
                {
                    found(self, argument).filter(|_| s == "undefined")
                } else {
                    None
                };
                let (s, holds) = (self.state(), holding(self, v));
                match op {
                    BinOp::EqEqEq | BinOp::EqEq => (s, holds),
                    _ => (holds, s),
                }
            }
            other => {
                self.expr(other, scope);
                let v = found(self, other);
                (holding(self, v), self.state())
            }
        }
    }

    /// The functions `e`'s value holds, which its use in a declaration
    /// doesn't let anything call yet: those of a literal, or what a name
    /// holds. Anything else is walked.
    fn held(&mut self, e: &'a Expr, scope: &Rc<Scope>) -> Vec<Held> {
        match e {
            Expr::Function {
                name, params, body, ..
            } => vec![(self.function(name.as_deref(), params, body, scope), None)],
            Expr::Ident { name, span } => {
                let by = self.occurrence(name, *span, Use::Read, scope);
                let Some(v) = lookup(scope, name) else {
                    return Vec::new();
                };
                let var = &self.vars[v];
                let held = var.func.iter().chain(&var.holds);
                held.map(|&f| (f, by)).collect()
            }
            Expr::Object { properties, .. } => {
                let mut out = Vec::new();
                for p in properties {
                    match p {
                        PropDef::Property { value, .. } => out.extend(self.held(value, scope)),
                        PropDef::Spread { argument, .. } => self.expr(argument, scope),
                        PropDef::Method { params, body, .. } => {
                            out.push((self.function(None, params, body, scope), None))
                        }
                        PropDef::Getter { body, .. } => {
                            out.push((self.function(None, &[], body, scope), None))
                        }
                        PropDef::Setter { param, body, .. } => {
                            let f = self.function(None, &[], body, scope);
                            self.fns[f].setter = Some(param);
                            out.push((f, None));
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
                for a in arguments {
                    match self.known(a, scope) {
                        Some((f, by)) => {
                            self.fns[f].used = true;
                            let s = self.summary(f);
                            for uses in [&s.now, &s.later, &s.left] {
                                self.leave_pending(uses, by);
                            }
                        }
                        None => self.expr(a, scope),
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
        } else if at_once {
            // It surely runs there, but may not for each element (`some`).
            if let Some((f, by)) = arguments.first().and_then(|a| self.known(a, scope)) {
                let s = self.summary(f);
                self.use_all(&s.now, by, true);
            }
        }
    }

    /// Walk what may not run: what it assigns isn't assigned after it.
    fn maybe(&mut self, walk: impl FnOnce(&mut Self)) {
        let before = self.state();
        walk(self);
        self.set_state(before);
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
                for f in self.held(e, scope) {
                    self.use_as_value(f);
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
            }
            Expr::Member { object, .. } => self.expr(object, scope),
            Expr::ComputedMember {
                object, property, ..
            } => {
                self.expr(object, scope);
                self.expr(property, scope);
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
                    self.expr(left, scope);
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
            Expr::Spread { argument, .. } => self.expr(argument, scope),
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
            // (`s ??= e` tests what it reads: typed as maybe `undefined`.)
            let tested = usize::from(assign.contains("??="));
            let src = format!("let s;\n{assign}\ns.length;");
            assert_eq!(maybe(&src).len(), tested, "{assign}");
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
}
