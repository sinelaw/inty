//! Use-before-initialisation ("temporal dead zone") analysis.
//!
//! Every `var` / `let` / `const` name of a scope is visible to the whole
//! scope for *typing* (so hoisted functions can refer to bindings declared
//! later — the IIFE-library pattern), but at runtime reading a `let` /
//! `const` before its declaration has run throws a `ReferenceError`, and a
//! `var` read before its assignment is `undefined`, not a value of its
//! declared type. Neither is visible to type inference, so this pass checks
//! it separately.
//!
//! It is an abstract interpretation of *execution order*: statements are
//! walked in the order they run, tracking which bindings have been
//! initialised.
//!
//! * A direct call of a known function — a `function` declaration, a
//!   function-valued `let` / `const` / `var`, or an immediately-invoked
//!   function expression — runs its body at that point, in the scope chain
//!   where the function was defined, so `f(); const x = 1; function f() {
//!   return x; }` is caught. Its parameters are bound to the known
//!   functions passed to them, so a parameter it calls runs that argument
//!   (`run(() => x)` with `function run(f) { return f(); }`), and one it
//!   passes on runs where that is called. A call of a function that
//!   surely returns a known one, a closure included, is bound to it, so a
//!   call of the result runs it in the scope it was made in (`const k =
//!   make(() => x); k();`, `make(() => x)()`). So does a callback given to
//!   an array method that calls it before returning, on an array literal
//!   (`[1].forEach(() => x)`, `SYNC_ARRAY_METHODS`).
//! * A function that *escapes* — read as a value rather than called
//!   (stored, passed as a callback, aliased), a function expression used as
//!   a value, an object literal's methods — may be called by code the pass
//!   doesn't follow, at any time from then on, at once included
//!   (`o.run()` after `{ run: f }`): its body is walked at that point, as
//!   one that *may* run (`Walker::maybe`). Bindings only become
//!   initialised, so that is the strictest point, and it covers every
//!   later call too. A read there that may be of `undefined` is typed so
//!   (below), but a read in the dead zone isn't reported: nothing shows
//!   that it runs before the declaration, and the usual case is parts
//!   wired together with callbacks before the `const` they read
//!   (`new Gallery({ list: () => app.list })` before `const app = …`),
//!   which throws only if something calls the callback first.
//! * A callback given to a host function that only ever calls it from the
//!   event loop (`setTimeout`, `ASYNC_HOSTS`) runs after the script: it is
//!   deferred, as below.
//! * A function that is declared and never escapes nor is called (an
//!   exported API, one only another such function mentions) is assumed to
//!   run later; its body is checked at the end, once everything that was
//!   going to be initialised has been. Such functions run in any order (an
//!   importer chooses), so what one assigns isn't assigned for another.
//!
//! A read of a `let x;` (or a `var`) that may run before it is assigned
//! isn't an error here: it reads `undefined`, and the type checker types it
//! as the binding's type or `undefined` (`TdzReport::maybe_unassigned`), so
//! a use that needs a value is rejected there, and a test first passes.
//!
//! Recursion is cut (a call with other functions for its parameters isn't
//! one), each function body is re-walked only when a binding of a scope it
//! was made in was initialised since its last walk (`Walker::stamp`), and
//! a function is walked at most `WALKS_PER_CALL` times with the same
//! functions for its parameters, so the pass is linear in practice.

use crate::fxhash::{HashMap, HashSet};
use std::rc::Rc;

use super::{
    ChainSegment, ExportDecl, Expr, ForInLhs, ForInit, ImportSpecifier, Param, PropDef, Stmt,
    VarDeclarator, VarKind,
};
use crate::span::Span;

/// A read (or write) of a binding before its initialisation has run.
#[derive(Debug, Clone, PartialEq)]
pub struct TdzViolation {
    pub name: String,
    pub span: Span,
    pub kind: VarKind,
}

impl TdzViolation {
    pub fn message(&self) -> String {
        match self.kind {
            VarKind::Var => format!(
                "'{}' is read before it is assigned: it is still `undefined` here, not a value of its declared type",
                self.name
            ),
            VarKind::Let | VarKind::Const => format!(
                "'{}' is used before its declaration has run (temporal dead zone): this throws a ReferenceError",
                self.name
            ),
        }
    }
}

/// Check a whole program (or module) body.
pub fn check_program(stmts: &[Stmt]) -> Vec<TdzViolation> {
    analyse(stmts).violations
}

/// What the pass finds: the reads that throw, and those that may read
/// `undefined` from a binding that holds it until it is assigned (a `let
/// x;`, or a `var` before its assignment has run).
#[derive(Debug, Default)]
pub struct TdzReport {
    pub violations: Vec<TdzViolation>,
    /// The spans `(start, end)` of the reads of a `let x;` or a `var` that
    /// may run before it is assigned: their type is the binding's or
    /// `undefined`. A read the pass finds assigned wherever it runs is of
    /// the binding's type: an assignment stores one of those, so once
    /// assigned a binding never holds `undefined` again, whatever runs in
    /// between.
    pub maybe_unassigned: HashSet<(usize, usize)>,
}

/// [`check_program`], with the reads that may be of `undefined`.
pub fn analyse(stmts: &[Stmt]) -> TdzReport {
    let w = run(stmts);
    TdzReport {
        violations: w.violations,
        maybe_unassigned: w.maybe_unassigned,
    }
}

/// The walk of a program, to its end.
fn run(stmts: &[Stmt]) -> Walker<'_> {
    let mut w = Walker::default();
    w.frames.push(Frame {
        bindings: HashMap::default(),
        is_function: true,
        version: 0,
    });
    w.walk_stmts(stmts, &[0], false);
    // Functions that were only referenced run "later": check their bodies
    // now that the program has run to completion.
    w.later = true;
    w.later_frames = w.frames.len();
    while let Some(f) = w.deferred.pop() {
        if !w.ever.contains(&f.id) {
            w.call(&f);
        }
    }
    w
}

#[derive(Clone)]
struct FuncRef<'a> {
    /// Identity of the function literal (address of its body).
    id: usize,
    name: Option<&'a str>,
    params: &'a [Param],
    body: &'a Stmt,
    /// Scope chain (frame indices) where the function was defined.
    def_chain: Rc<Vec<usize>>,
}

#[derive(Clone, Copy, PartialEq)]
enum State {
    /// Parameters, function declarations, imports, catch parameters.
    Always,
    Uninit(VarKind),
    /// A `let x;` whose declaration has run: it holds `undefined` until
    /// something assigns it. A read that may run before that is of the
    /// binding's type or `undefined` (`TdzReport::maybe_unassigned`): `let
    /// s; s.length; s = "a";` reads `undefined`, a `TypeError` the type
    /// checker then rejects. In a function run after the program, what the
    /// program assigned is assigned, and what such functions assign is
    /// not, as they run in any order.
    Unassigned,
    Init,
}

struct Binding<'a> {
    state: State,
    func: Option<FuncRef<'a>>,
    /// The functions the binding's value holds, an object or array literal
    /// of its declaration's (`const lib = { run: helper }`): they escape
    /// when it is used, not when it is made.
    stored: Vec<FuncRef<'a>>,
}

struct Frame<'a> {
    bindings: HashMap<String, Binding<'a>>,
    /// `var` declarations bind in the nearest function frame.
    is_function: bool,
    /// Bumped whenever one of its bindings becomes initialised.
    version: u64,
}

/// What the `return`s of a body walked so far give.
enum Returned<'a> {
    /// No `return` with a value yet.
    Nothing,
    /// The same function, at each.
    Function(FuncRef<'a>),
    /// Something else, at some.
    Other,
}

/// A function instance: its body, and the frame of the scope it was made
/// in (a closure made by each call of its parent is a different one).
type Instance = (usize, Option<usize>);

/// A function's body walked with its parameters bound to these functions
/// (`Walker::call_with`).
type WalkKey = (Instance, Vec<Option<Instance>>);

#[derive(Default)]
struct Walker<'a> {
    /// Whether the bodies being walked are of functions only referenced,
    /// run "later", after the program.
    later: bool,
    /// How many frames the program had made when it finished: the
    /// bindings of the scopes the functions run later share.
    later_frames: usize,
    /// The reads that may be of `undefined` (see `TdzReport`).
    maybe_unassigned: HashSet<(usize, usize)>,
    frames: Vec<Frame<'a>>,
    violations: Vec<TdzViolation>,
    seen: HashSet<(usize, usize)>,
    /// How many of the bodies being walked are of functions that may not
    /// run at all here: ones that escaped (see `escape`). A read in the dead
    /// zone there isn't reported, as nothing shows that it runs.
    maybe: u32,
    /// When each function body was last walked, with the functions its
    /// parameters were bound to (see `call`): the version of what the walk
    /// read (`Walker::stamp`), whether that walk was of a call that surely
    /// runs, and the function it returns (`Walker::returned`).
    walked_at: HashMap<WalkKey, (u64, bool, Option<FuncRef<'a>>)>,
    /// The functions whose body is being walked, each with the functions
    /// its parameters are bound to (recursion guard). A call with other
    /// functions for its parameters isn't a recursion
    /// (`function run(f) { return f(); }` run with `() => run(g)`), and
    /// each of these is on the stack once, so the walk ends.
    active: HashSet<(usize, Vec<Option<usize>>)>,
    /// For each body being walked, the function its `return`s give
    /// (see `Returned`).
    returns: Vec<Returned<'a>>,
    /// How many times each function was walked with the function literals
    /// its parameters are bound to (see `WALKS_PER_CALL`).
    walks: HashMap<(usize, Vec<Option<usize>>), u32>,
    /// Functions walked at least once.
    ever: HashSet<usize>,
    /// Functions referenced but not (yet) called.
    deferred: Vec<FuncRef<'a>>,
}

/// How many times a function is walked with its parameters bound to the
/// same function literals. A walk is of a function instance (`Instance`),
/// so each closure a call makes is new, and a chain of functions each
/// handing the next a closure of the callback it was given, twice, would
/// be walked 2^n times. A call past the limit isn't followed, as one of an
/// unknown function. The calls not followed are of the same code, with the
/// same functions for its parameters: bindings only become initialised,
/// and calls are walked in the order they run, so what those walks would
/// read in the dead zone or unassigned, the earlier ones mostly have.
const WALKS_PER_CALL: u32 = 8;

/// Host functions that never call their callback synchronously, but from
/// the event loop, after the script that passed it has run (HTML's timers,
/// animation frames and idle callbacks, and microtasks): a callback given to
/// one is deferred, not escaping. Not `addEventListener`: `dispatchEvent`
/// and `click()` run a listener synchronously.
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

/// Whether a function body ends in a `return` of a value, so it doesn't run
/// off its end.
fn ends_in_return(body: &Stmt) -> bool {
    match body {
        Stmt::Block { body, .. } => body.last().is_some_and(ends_in_return),
        Stmt::Return { argument, .. } => argument.is_some(),
        _ => false,
    }
}

/// A function instance's identity (see `Instance`).
fn instance(f: &FuncRef<'_>) -> Instance {
    (f.id, f.def_chain.last().copied())
}

fn func_id(body: &Stmt) -> usize {
    body as *const Stmt as usize
}

fn function_init(d: &VarDeclarator) -> Option<(Option<&str>, &[Param], &Stmt)> {
    match &d.init {
        Some(Expr::Function {
            name, params, body, ..
        }) => Some((name.as_deref(), params.as_slice(), body.as_ref())),
        _ => None,
    }
}

impl<'a> Walker<'a> {
    // ---- scopes -------------------------------------------------------

    fn lookup(&self, chain: &[usize], name: &str) -> Option<usize> {
        chain
            .iter()
            .rev()
            .copied()
            .find(|&f| self.frames[f].bindings.contains_key(name))
    }

    fn bind(&mut self, frame: usize, name: &str, state: State, func: Option<FuncRef<'a>>) {
        self.frames[frame].bindings.insert(
            name.to_string(),
            Binding {
                state,
                func,
                stored: Vec::new(),
            },
        );
    }

    fn function_frame(&self, chain: &[usize]) -> usize {
        chain
            .iter()
            .rev()
            .copied()
            .find(|&f| self.frames[f].is_function)
            .unwrap_or(chain[0])
    }

    fn new_frame(&mut self, is_function: bool) -> usize {
        self.frames.push(Frame {
            bindings: HashMap::default(),
            is_function,
            version: 0,
        });
        self.frames.len() - 1
    }

    fn func_ref(
        &self,
        name: Option<&'a str>,
        params: &'a [Param],
        body: &'a Stmt,
        chain: &[usize],
    ) -> FuncRef<'a> {
        FuncRef {
            id: func_id(body),
            name,
            params,
            body,
            def_chain: Rc::new(chain.to_vec()),
        }
    }

    fn violation(&mut self, name: &str, span: Span, kind: VarKind) {
        // Only a read the pass shows runs: not one in a function that
        // escaped, which may never be called before the binding is set.
        if self.maybe > 0 {
            return;
        }
        if self.seen.insert((span.start, span.end)) {
            self.violations.push(TdzViolation {
                name: name.to_string(),
                span,
                kind,
            });
        }
    }

    /// A read of `name`; returns the function it is bound to, if known.
    fn read(&mut self, chain: &[usize], name: &str, span: Span) -> Option<FuncRef<'a>> {
        let frame = self.lookup(chain, name)?;
        let b = &self.frames[frame].bindings[name];
        match b.state {
            // A `var` or a `let x;` holds `undefined` until it is
            // assigned: the read may be of it.
            State::Uninit(VarKind::Var) | State::Unassigned => {
                self.maybe_unassigned.insert((span.start, span.end));
                None
            }
            State::Uninit(kind) => {
                self.violation(name, span, kind);
                None
            }
            _ => b.func.clone(),
        }
    }

    fn initialise(&mut self, chain: &[usize], name: &str) {
        if let Some(frame) = self.lookup(chain, name) {
            // What runs after the program runs in any order: an assignment
            // there sets nothing for the others (`export function init() { s
            // = …; }` doesn't run before `export function get() { return
            // s.length; }` unless the importer says so). A function's own
            // bindings, made as it runs, are its own.
            if self.later && frame < self.later_frames {
                return;
            }
            let b = self.frames[frame].bindings.get_mut(name).expect("bound");
            if matches!(b.state, State::Uninit(_) | State::Unassigned) {
                b.state = State::Init;
                self.frames[frame].version += 1;
            }
        }
    }

    // ---- functions ----------------------------------------------------

    /// What a walk of `f`'s body, its parameters bound to `args`, reads
    /// from outside it: the bindings of the scopes `f` and the arguments
    /// were made in. A walk makes frames of its own for the rest, fresh
    /// each time. The functions it reaches by name were made in those
    /// scopes too, so theirs are among them. Their versions only grow, so
    /// their sum is the same exactly when none of them changed. (It was
    /// one count of every initialisation anywhere, a function's own
    /// locals included: each walk then made every later one new, and a
    /// chain of functions each passing the next twice was walked
    /// 2^n times.)
    fn stamp(&self, f: &FuncRef<'a>, args: &[Option<FuncRef<'a>>]) -> u64 {
        let chain_version =
            |chain: &[usize]| -> u64 { chain.iter().map(|&i| self.frames[i].version).sum() };
        chain_version(&f.def_chain)
            + args
                .iter()
                .flatten()
                .map(|a| chain_version(&a.def_chain))
                .sum::<u64>()
    }

    /// Run a function's body now.
    fn call(&mut self, f: &FuncRef<'a>) {
        self.call_with(f, &[]);
    }

    /// Run a function's body now, its parameters bound to the functions
    /// given as its arguments (`None` for an argument that isn't a known
    /// function): a parameter called in the body runs that function
    /// (`function make(f) { return f(); }`). Returns the function the
    /// call surely returns, if it is a known one (`Walker::returned`).
    fn call_with(&mut self, f: &FuncRef<'a>, args: &[Option<FuncRef<'a>>]) -> Option<FuncRef<'a>> {
        let sure = self.maybe == 0;
        let args = &args[..args.len().min(f.params.len())];
        let key: WalkKey = (
            instance(f),
            args.iter().map(|a| a.as_ref().map(instance)).collect(),
        );
        let active_key = (
            f.id,
            args.iter().map(|a| a.as_ref().map(|a| a.id)).collect(),
        );
        if self.active.contains(&active_key) {
            return None;
        }
        let stamp = self.stamp(f, args);
        // A walk that read the same covers this one, unless that walk may
        // not have run and this one surely does.
        if let Some((at, was_sure, returned)) = self.walked_at.get(&key) {
            if *at == stamp && (*was_sure || !sure) {
                return returned.clone();
            }
        }
        let walks = self.walks.entry(active_key.clone()).or_default();
        if *walks >= WALKS_PER_CALL {
            return None;
        }
        *walks += 1;
        self.ever.insert(f.id);
        self.active.insert(active_key.clone());
        self.returns.push(Returned::Nothing);
        let frame = self.new_frame(true);
        let mut chain = (*f.def_chain).clone();
        chain.push(frame);
        if let Some(name) = f.name {
            self.bind(frame, name, State::Always, Some(f.clone()));
        }
        for (i, p) in f.params.iter().enumerate() {
            let func = args.get(i).cloned().flatten();
            self.bind(frame, &p.name, State::Always, func);
        }
        for p in f.params {
            if let Some(d) = &p.default {
                self.walk_expr(d, &chain);
            }
        }
        match f.body {
            Stmt::Block { body, .. } => self.walk_stmts(body, &chain, false),
            other => self.walk_stmts(std::slice::from_ref(other), &chain, false),
        }
        self.active.remove(&active_key);
        let returned = match self.returns.pop() {
            Some(Returned::Function(r)) if ends_in_return(f.body) => Some(r),
            _ => None,
        };
        self.walked_at.insert(key, (stamp, sure, returned.clone()));
        returned
    }

    /// A `return` of the body being walked gives `value`: the function it
    /// is, if it is a known one. A call's result is that function when
    /// each `return` gives the same one and the body ends in a `return`
    /// (so it doesn't run off its end, giving `undefined`), so a call of
    /// the result runs it (`const k = make(cb); k();`, `make(cb)()`), in
    /// the scope it was made in.
    fn returned(&mut self, value: Option<FuncRef<'a>>) {
        let Some(top) = self.returns.last_mut() else {
            return;
        };
        *top = match (std::mem::replace(top, Returned::Other), value) {
            (Returned::Nothing, Some(f)) => Returned::Function(f),
            (Returned::Function(g), Some(f)) if instance(&g) == instance(&f) => {
                Returned::Function(g)
            }
            _ => Returned::Other,
        };
    }

    fn defer(
        &mut self,
        name: Option<&'a str>,
        params: &'a [Param],
        body: &'a Stmt,
        chain: &[usize],
    ) {
        let f = self.func_ref(name, params, body, chain);
        self.deferred.push(f);
    }

    /// A function escapes: code the pass doesn't follow may call it from
    /// now on, now included, so its body is walked here, as one that may
    /// run (see the module docs): its reads may be of `undefined`, but a
    /// read in the dead zone isn't reported, as nothing shows it runs.
    fn escape(&mut self, f: &FuncRef<'a>) {
        self.maybe += 1;
        self.call(f);
        self.maybe -= 1;
    }

    /// The known function an argument is, if any: a function literal, or
    /// a name bound to one (read here).
    fn argument_function(&mut self, a: &'a Expr, chain: &[usize]) -> Option<FuncRef<'a>> {
        match a {
            Expr::Function {
                name, params, body, ..
            } => Some(self.func_ref(name.as_deref(), params, body, chain)),
            Expr::Ident { name, .. } => {
                let frame = self.lookup(chain, name)?;
                let b = &self.frames[frame].bindings[name.as_str()];
                match b.state {
                    State::Always | State::Init => b.func.clone(),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    /// The functions a call's arguments are, by position, up to the first
    /// spread (after it, positions are unknown).
    fn argument_functions(
        &mut self,
        args: &'a [Expr],
        chain: &[usize],
    ) -> Vec<Option<FuncRef<'a>>> {
        let mut out = Vec::new();
        for a in args {
            if matches!(a, Expr::Spread { .. }) {
                break;
            }
            out.push(self.argument_function(a, chain));
        }
        out
    }

    /// The functions `name`'s value holds (see `Binding::stored`).
    fn stored(&self, chain: &[usize], name: &str) -> Vec<FuncRef<'a>> {
        match self.lookup(chain, name) {
            Some(frame) => self.frames[frame].bindings[name].stored.clone(),
            None => Vec::new(),
        }
    }

    /// An object or array literal's value: the functions it holds, a
    /// method, a function literal or a known function as an element or a
    /// field (nested literals' too), go into `sink`, not escaping (the
    /// literal holds them, and calls none); anything else is walked as it
    /// runs.
    fn walk_held(&mut self, e: &'a Expr, chain: &[usize], sink: &mut Vec<FuncRef<'a>>) {
        match e {
            Expr::Ident { name, span } => {
                if let Some(f) = self.read(chain, name, *span) {
                    sink.push(f);
                }
                sink.extend(self.stored(chain, name));
            }
            Expr::Function {
                name, params, body, ..
            } => sink.push(self.func_ref(name.as_deref(), params, body, chain)),
            Expr::Object { properties, .. } => {
                for p in properties {
                    match p {
                        PropDef::Property { value, .. } => self.walk_held(value, chain, sink),
                        PropDef::Spread { argument, .. } => self.walk_expr(argument, chain),
                        PropDef::Method { params, body, .. } => {
                            sink.push(self.func_ref(None, params, body, chain))
                        }
                        PropDef::Getter { body, .. } | PropDef::Setter { body, .. } => {
                            sink.push(self.func_ref(None, &[], body, chain))
                        }
                    }
                }
            }
            Expr::Array { elements, .. } => {
                for el in elements.iter().flatten() {
                    match el {
                        Expr::Spread { argument, .. } => self.walk_expr(argument, chain),
                        el => self.walk_held(el, chain, sink),
                    }
                }
            }
            other => self.walk_expr(other, chain),
        }
    }

    /// An argument of a host function that calls it only later (see
    /// `ASYNC_HOSTS`): a function is deferred, run after the program;
    /// anything else is walked as it runs.
    fn defer_argument(&mut self, a: &'a Expr, chain: &[usize]) {
        match a {
            Expr::Function {
                name, params, body, ..
            } => self.defer(name.as_deref(), params, body, chain),
            Expr::Ident { name, span } => {
                if let Some(f) = self.read(chain, name, *span) {
                    self.deferred.push(f);
                }
            }
            other => self.walk_expr(other, chain),
        }
    }

    /// A function literal used as a value escapes where it is made.
    fn escape_literal(
        &mut self,
        name: Option<&'a str>,
        params: &'a [Param],
        body: &'a Stmt,
        chain: &[usize],
    ) {
        let f = self.func_ref(name, params, body, chain);
        self.escape(&f);
    }

    // ---- statements ---------------------------------------------------

    fn walk_stmts(&mut self, stmts: &'a [Stmt], chain: &[usize], new_frame: bool) {
        let mut chain = chain.to_vec();
        if new_frame {
            let f = self.new_frame(false);
            chain.push(f);
        }
        let here = *chain.last().expect("chain");
        for stmt in stmts {
            self.hoist(stmt, &chain, here);
        }
        for stmt in stmts {
            self.walk_stmt(stmt, &chain);
        }
    }

    /// Bind the names a statement declares in its scope, before any of the
    /// scope's statements run.
    fn hoist(&mut self, stmt: &'a Stmt, chain: &[usize], here: usize) {
        match stmt {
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
                let f = self.func_ref(Some(name), params, body, chain);
                self.bind(here, name, State::Always, Some(f));
            }
            Stmt::Var {
                kind, declarations, ..
            }
            | Stmt::Export {
                declaration:
                    ExportDecl::Var {
                        kind, declarations, ..
                    },
                ..
            } => self.hoist_decls(*kind, declarations, chain, here),
            Stmt::Import { specifiers, .. } => {
                for s in specifiers {
                    let local = match s {
                        ImportSpecifier::Named { local, .. }
                        | ImportSpecifier::Default { local, .. }
                        | ImportSpecifier::Namespace { local, .. } => local,
                    };
                    self.bind(here, local, State::Always, None);
                }
            }
            _ => {}
        }
    }

    fn hoist_decls(
        &mut self,
        kind: VarKind,
        decls: &'a [VarDeclarator],
        chain: &[usize],
        here: usize,
    ) {
        for d in decls {
            let func = function_init(d)
                .map(|(name, params, body)| self.func_ref(name, params, body, chain));
            match kind {
                VarKind::Let | VarKind::Const => {
                    self.bind(here, &d.name, State::Uninit(kind), func);
                }
                VarKind::Var => {
                    let target = self.function_frame(chain);
                    if !self.frames[target].bindings.contains_key(&d.name) {
                        self.bind(target, &d.name, State::Uninit(VarKind::Var), func);
                    }
                }
            }
        }
    }

    fn walk_decls(&mut self, decls: &'a [VarDeclarator], chain: &[usize]) {
        for d in decls {
            if let Some(init) = &d.init {
                // A function initialiser doesn't run its body.
                if let Some((name, params, body)) = function_init(d) {
                    self.defer(name, params, body, chain);
                } else if matches!(init, Expr::Object { .. } | Expr::Array { .. }) {
                    // The literal's functions stay with the binding, and
                    // escape where it is used.
                    let mut held = Vec::new();
                    self.walk_held(init, chain, &mut held);
                    if let Some(frame) = self.lookup(chain, &d.name) {
                        if let Some(b) = self.frames[frame].bindings.get_mut(d.name.as_str()) {
                            b.stored = held;
                        }
                    }
                } else if matches!(init, Expr::Call { .. }) {
                    // The function the call returns, if known: a call of
                    // the binding runs it.
                    let returned = self.walk_call(init, chain);
                    if let Some(frame) = self.lookup(chain, &d.name) {
                        if let Some(b) = self.frames[frame].bindings.get_mut(d.name.as_str()) {
                            b.func = returned;
                        }
                    }
                } else {
                    self.walk_expr(init, chain);
                }
                self.initialise(chain, &d.name);
            } else if !d.name.starts_with("$destr$") {
                // `let x;` leaves the dead zone holding `undefined`, which
                // isn't a value of the type its assignments give it: like a
                // `var x;`, it is unassigned until something assigns it, and
                // a read before that is one of `undefined` (`let s; s.length;
                // s = "a";` throws a `TypeError`). A `const x;` with no
                // initialiser is not real JavaScript: in declaration files
                // (`.d.js`) it declares an external binding, which is always
                // initialised.
                if let Some(frame) = self.lookup(chain, &d.name) {
                    let binding = self.frames[frame].bindings.get_mut(d.name.as_str());
                    match binding.map(|b| &mut b.state) {
                        Some(state @ State::Uninit(VarKind::Let)) => *state = State::Unassigned,
                        Some(State::Uninit(VarKind::Const)) => self.initialise(chain, &d.name),
                        _ => {}
                    }
                }
            }
        }
    }

    fn walk_stmt(&mut self, stmt: &'a Stmt, chain: &[usize]) {
        match stmt {
            Stmt::Block { body, .. } => self.walk_stmts(body, chain, true),
            Stmt::Empty { .. }
            | Stmt::Break { .. }
            | Stmt::Continue { .. }
            | Stmt::Import { .. } => {}
            Stmt::Expr { expression, .. } => self.walk_expr(expression, chain),
            Stmt::Var { declarations, .. } => self.walk_decls(declarations, chain),
            Stmt::Export { declaration, .. } => match declaration {
                ExportDecl::Var { declarations, .. } => self.walk_decls(declarations, chain),
                ExportDecl::Function {
                    name, params, body, ..
                } => self.defer(Some(name), params, body, chain),
                ExportDecl::Default { value, .. } => self.walk_expr(value, chain),
                ExportDecl::List { specifiers, span } => {
                    for s in specifiers {
                        if s.local != "default" {
                            self.read(chain, &s.local, *span);
                        }
                    }
                }
                ExportDecl::From { .. } => {}
            },
            Stmt::FunctionDecl {
                name, params, body, ..
            } => self.defer(Some(name), params, body, chain),
            Stmt::If {
                test,
                consequent,
                alternate,
                ..
            } => {
                self.walk_expr(test, chain);
                self.walk_stmt(consequent, chain);
                if let Some(a) = alternate {
                    self.walk_stmt(a, chain);
                }
            }
            Stmt::While { test, body, .. } | Stmt::DoWhile { body, test, .. } => {
                self.walk_expr(test, chain);
                self.walk_stmt(body, chain);
            }
            Stmt::For {
                init,
                test,
                update,
                body,
                ..
            } => {
                let f = self.new_frame(false);
                let mut inner = chain.to_vec();
                inner.push(f);
                match init {
                    Some(ForInit::VarDecl(decls)) => {
                        let kind = if decls.iter().all(|d| d.kind == VarKind::Var) {
                            VarKind::Var
                        } else {
                            decls.first().map(|d| d.kind).unwrap_or(VarKind::Let)
                        };
                        self.hoist_decls(kind, decls, &inner, f);
                        self.walk_decls(decls, &inner);
                    }
                    Some(ForInit::Expr(e)) => self.walk_expr(e, &inner),
                    None => {}
                }
                if let Some(t) = test {
                    self.walk_expr(t, &inner);
                }
                self.walk_stmt(body, &inner);
                if let Some(u) = update {
                    self.walk_expr(u, &inner);
                }
            }
            Stmt::ForIn {
                left, right, body, ..
            }
            | Stmt::ForOf {
                left, right, body, ..
            } => {
                self.walk_expr(right, chain);
                let f = self.new_frame(false);
                let mut inner = chain.to_vec();
                inner.push(f);
                match left {
                    ForInLhs::VarDecl(name, _, _, _) => self.bind(f, name, State::Always, None),
                    ForInLhs::Expr(e) => self.walk_target(e, &inner, false),
                }
                self.walk_stmt(body, &inner);
            }
            Stmt::Return { argument, .. } => {
                if let Some(a) = argument {
                    let value = self.argument_function(a, chain);
                    self.walk_expr(a, chain);
                    self.returned(value);
                }
            }
            Stmt::Throw { argument, .. } => self.walk_expr(argument, chain),
            Stmt::Try {
                block,
                handler,
                finalizer,
                ..
            } => {
                self.walk_stmt(block, chain);
                if let Some(h) = handler {
                    let f = self.new_frame(false);
                    let mut inner = chain.to_vec();
                    inner.push(f);
                    self.bind(f, &h.param, State::Always, None);
                    self.walk_stmt(&h.body, &inner);
                }
                if let Some(fin) = finalizer {
                    self.walk_stmt(fin, chain);
                }
            }
            Stmt::Switch {
                discriminant,
                cases,
                ..
            } => {
                self.walk_expr(discriminant, chain);
                // The case clauses share one block scope.
                let f = self.new_frame(false);
                let mut inner = chain.to_vec();
                inner.push(f);
                for c in cases {
                    for s in &c.consequent {
                        self.hoist(s, &inner, f);
                    }
                }
                for c in cases {
                    if let Some(t) = &c.test {
                        self.walk_expr(t, &inner);
                    }
                    for s in &c.consequent {
                        self.walk_stmt(s, &inner);
                    }
                }
            }
            Stmt::Labeled { body, .. } => self.walk_stmt(body, chain),
        }
    }

    // ---- expressions --------------------------------------------------

    /// An assignment target. `compound` targets (`x += 1`, `x++`) read
    /// the old value first.
    fn walk_target(&mut self, target: &'a Expr, chain: &[usize], compound: bool) {
        match target {
            Expr::Ident { name, span } => {
                let Some(frame) = self.lookup(chain, name) else {
                    return;
                };
                match self.frames[frame].bindings[name.as_str()].state {
                    State::Uninit(VarKind::Var) | State::Unassigned if !compound => {
                        self.initialise(chain, name)
                    }
                    State::Uninit(kind) => self.violation(name, *span, kind),
                    // `x += 1` reads `x` first.
                    State::Unassigned => self.violation(name, *span, VarKind::Var),
                    _ => {}
                }
            }
            other => self.walk_expr(other, chain),
        }
    }

    /// A call, walked as it runs (`walk_expr`): returns the function it
    /// surely returns, if known (`Walker::returned`).
    fn walk_call(&mut self, expr: &'a Expr, chain: &[usize]) -> Option<FuncRef<'a>> {
        let Expr::Call {
            callee,
            arguments,
            keywords,
            ..
        } = expr
        else {
            self.walk_expr(expr, chain);
            return None;
        };
        // A host function that only ever calls its callback later
        // (`setTimeout`), not one of the program's: the callback is
        // deferred, not escaping.
        if let Expr::Ident { name, .. } = callee.as_ref() {
            if ASYNC_HOSTS.contains(&name.as_str()) && self.lookup(chain, name).is_none() {
                for a in arguments {
                    self.defer_argument(a, chain);
                }
                return None;
            }
        }
        // An array method that calls its callback before it
        // returns, on an array literal (so surely `Array`'s).
        let sync_callback = matches!(
            callee.as_ref(),
            Expr::Member { object, property, .. }
                if matches!(object.as_ref(), Expr::Array { .. })
                    && SYNC_ARRAY_METHODS.contains(&property.as_str())
        );
        let target = match callee.as_ref() {
            Expr::Ident { name, span } => self.read(chain, name, *span),
            // An immediately-invoked function expression.
            Expr::Function {
                name, params, body, ..
            } => Some(self.func_ref(name.as_deref(), params, body, chain)),
            // A call of what a call returns (`make(cb)()`).
            call @ Expr::Call { .. } => self.walk_call(call, chain),
            other => {
                self.walk_expr(other, chain);
                None
            }
        };
        // The arguments escape (they may be called), and a known
        // callee runs with its parameters bound to them, so a
        // parameter it calls runs that argument.
        for a in arguments {
            self.walk_expr(a, chain);
        }
        for (_, a) in keywords {
            self.walk_expr(a, chain);
        }
        if let Some(f) = target {
            let args = self.argument_functions(arguments, chain);
            return self.call_with(&f, &args);
        } else if sync_callback {
            if let Some(Some(f)) = arguments.first().map(|a| self.argument_function(a, chain)) {
                self.call(&f);
            }
        }
        None
    }

    fn walk_expr(&mut self, expr: &'a Expr, chain: &[usize]) {
        match expr {
            Expr::Lit { .. } | Expr::This { .. } | Expr::NewTarget { .. } => {}
            // A known function read as a value escapes, and so do those a
            // binding's literal holds, where the binding is used.
            Expr::Ident { name, span } => {
                if let Some(f) = self.read(chain, name, *span) {
                    self.escape(&f);
                }
                for f in self.stored(chain, name) {
                    self.escape(&f);
                }
            }
            // A literal used as a value (an argument, a field, a return):
            // what it holds escapes with it.
            Expr::Array { .. } | Expr::Object { .. } => {
                let mut held = Vec::new();
                self.walk_held(expr, chain, &mut held);
                for f in held {
                    self.escape(&f);
                }
            }
            Expr::Tuple { elements, .. }
            | Expr::Sequence {
                expressions: elements,
                ..
            } => {
                for e in elements {
                    self.walk_expr(e, chain);
                }
            }
            Expr::TemplateLiteral { expressions, .. } => {
                for e in expressions {
                    self.walk_expr(e, chain);
                }
            }
            Expr::Function {
                name, params, body, ..
            } => self.escape_literal(name.as_deref(), params, body, chain),
            Expr::Member { object, .. } => self.walk_expr(object, chain),
            Expr::ComputedMember {
                object, property, ..
            } => {
                self.walk_expr(object, chain);
                self.walk_expr(property, chain);
            }
            Expr::Call { .. } => {
                self.walk_call(expr, chain);
            }
            Expr::New {
                callee, arguments, ..
            } => {
                let target = match callee.as_ref() {
                    Expr::Ident { name, span } => self.read(chain, name, *span),
                    other => {
                        self.walk_expr(other, chain);
                        None
                    }
                };
                for a in arguments {
                    self.walk_expr(a, chain);
                }
                if let Some(f) = target {
                    let args = self.argument_functions(arguments, chain);
                    self.call_with(&f, &args);
                }
            }
            Expr::Unary { op, argument, .. } => {
                use super::UnaryOp::*;
                match op {
                    PreInc | PreDec | PostInc | PostDec => self.walk_target(argument, chain, true),
                    // `typeof x` doesn't throw for an undeclared global, but
                    // does in the dead zone; keep it a read.
                    _ => self.walk_expr(argument, chain),
                }
            }
            Expr::Binary { left, right, .. } | Expr::NullishCoalesce { left, right, .. } => {
                self.walk_expr(left, chain);
                self.walk_expr(right, chain);
            }
            Expr::Assign {
                op, left, right, ..
            } => {
                let compound = *op != super::AssignOp::Assign;
                if compound {
                    self.walk_target(left, chain, true);
                }
                self.walk_expr(right, chain);
                if !compound {
                    self.walk_target(left, chain, false);
                }
            }
            Expr::Conditional {
                test,
                consequent,
                alternate,
                ..
            } => {
                self.walk_expr(test, chain);
                self.walk_expr(consequent, chain);
                self.walk_expr(alternate, chain);
            }
            Expr::OptionalChain { head, segments, .. } => {
                self.walk_expr(head, chain);
                for s in segments {
                    match s {
                        ChainSegment::Member { .. } => {}
                        ChainSegment::Computed { property, .. } => self.walk_expr(property, chain),
                        ChainSegment::Call { arguments, .. } => {
                            for a in arguments {
                                self.walk_expr(a, chain);
                            }
                        }
                    }
                }
            }
            Expr::Spread { argument, .. } => self.walk_expr(argument, chain),
            Expr::RestArray { source, .. } | Expr::RestRow { source, .. } => {
                self.walk_expr(source, chain)
            }
        }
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

    fn violations(src: &str) -> Vec<String> {
        let program = crate::frontends::javascript::parse_source(src).unwrap();
        check_program(&program.statements)
            .into_iter()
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
    /// in the dead zone there is reported only where the pass sees the
    /// call: an array method on a literal, a known function calling its
    /// parameter.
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
            "const m = make(() => m);\nfunction make(f) { return f(); }",
            "const m = via(() => m);\nfunction via(f) { return make(f); }\nfunction make(g) { return g(); }",
            "const g = () => x;\nkeep(g);\ng();\nconst x = 1;",
        ] {
            assert!(!violations(src).is_empty(), "{src}");
        }
        // Escaping isn't being called: stored, passed to a function the
        // pass doesn't see call it, handed to a constructor.
        for src in [
            "const g = make({ current: () => app.n });\nconst app = { n: 1 };",
            "const g = keep(() => app.n);\nconst app = { n: 1 };\nfunction keep(f) { return f; }",
            "const gallery = new Gallery({ list: () => app.list });\nconst app = { list: [] };",
            "const held = [() => app.n];\nconst app = { n: 1 };",
        ] {
            assert!(violations(src).is_empty(), "{src}");
        }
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

    /// Each body is walked again only when a binding of a scope it was
    /// made in has been initialised since. Counting every initialisation
    /// anywhere (a walked function's own `const`s too) re-walked each
    /// function at each of its escapes, so the chain above was walked 2^n
    /// times: the Fresh editor's web client (`app.js`) ran inty out of
    /// memory. The walks (frames made) now grow linearly.
    #[test]
    fn escaping_functions_are_walked_a_linear_number_of_times() {
        for arrows in [false, true] {
            let frames = |n: usize| {
                let src = escaping_chain(n, arrows);
                let program = crate::frontends::javascript::parse_source(&src).unwrap();
                run(&program.statements).frames.len()
            };
            // (Small enough that the old 2^n walks fail fast: 2^16.)
            let (small, big) = (frames(8), frames(16));
            assert!(
                big <= 2 * small + 16,
                "arrows: {arrows}: {small} frames for 8 functions, {big} for 16"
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

    #[test]
    fn a_callback_passed_on_runs_where_it_is_called() {
        // `inner` calls `run` again, with another function for its
        // parameter: not a recursion, so the callback runs.
        assert_eq!(
            violations(
                "function run(f) { return f(); }\n\
                 function outer(cb) { const inner = () => run(cb); return run(inner); }\n\
                 outer(() => y);\nlet y = 1;"
            ),
            ["y"]
        );
        // Through two levels of nesting, once the callback is another one.
        assert_eq!(
            violations(
                "function outer(cb) { function inner() { function deep() { return cb(); } return deep(); } return inner(); }\n\
                 outer(() => 1);\nouter(() => 2);\nouter(() => y);\nlet y = 1;"
            ),
            ["y"]
        );
        // A recursion is still cut.
        assert!(violations(
            "function a(f) { return b(() => f()); }\nfunction b(g) { return a(() => g()); }\na(() => 1);"
        )
        .is_empty());
        assert!(violations("function r(f) { return r(() => f()); }\nr(() => 1);").is_empty());
    }

    #[test]
    fn a_returned_closure_runs_where_it_is_called() {
        assert_eq!(
            violations(
                "function outer(cb) { function inner() { return cb(); } return inner; }\n\
                 const k = outer(() => y);\nk();\nlet y = 1;"
            ),
            ["y"]
        );
        // Each closure with the callback its call was given.
        assert_eq!(
            violations(
                "function outer(cb) { return () => cb(); }\n\
                 const k1 = outer(() => 1);\nconst k2 = outer(() => y);\nk1();\nk2();\nlet y = 1;"
            ),
            ["y"]
        );
        assert_eq!(
            violations("function outer(cb) { return () => cb(); }\nouter(() => y)();\nlet y = 1;"),
            ["y"]
        );
        // Called after the declaration: fine.
        assert!(violations(
            "function outer(cb) { return () => cb(); }\nconst k = outer(() => y);\nlet y = 1;\nk();"
        )
        .is_empty());
        // Not known which function it returns, or whether it returns
        // one: not followed.
        assert!(violations(
            "function pick(c, f, g) { if (c) return f; return g; }\n\
             const k = pick(true, () => 1, () => y);\nk();\nlet y = 1;"
        )
        .is_empty());
        assert!(violations(
            "function m(c, cb) { if (c) return () => cb(); }\n\
             const k = m(true, () => y);\nk();\nlet y = 1;"
        )
        .is_empty());
    }
}
