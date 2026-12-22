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
//!   passes on runs where that is called. What the callee does with a
//!   function it is given, its walk shows, so the function escapes where
//!   the callee lets it (stores it, passes it to code not followed),
//!   not where it is given; one it returns goes to its caller. A call of a function that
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
//!   (below), and a read in the dead zone is reported as one that may
//!   throw (`TdzViolation::sure`): parts wired together with callbacks
//!   before the `const` they read (`new Gallery({ list: () => app.list })`
//!   before `const app = …`) throw if something calls the callback first,
//!   which the pass can't rule out. Declared first (`let app;`) and
//!   assigned there instead, the callback reads `app` as possibly
//!   `undefined`, which its type then says.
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
//! one), and each function body is re-walked only when a binding of a scope
//! it was made in was initialised since its last walk (`Walker::stamp`).

use crate::fxhash::{HashMap, HashSet};
use std::rc::Rc;

use super::{
    ChainSegment, ExportDecl, Expr, ForInLhs, ForInit, ImportSpecifier, Param, PropDef, Stmt,
    VarDeclarator, VarKind,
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
    /// may be called from there on by code the pass doesn't follow (one that
    /// escaped: stored, or passed to a function whose calls aren't known),
    /// before the declaration has run: it may throw.
    pub sure: bool,
}

impl TdzViolation {
    pub fn message(&self) -> String {
        let name = &self.name;
        match (self.kind, self.sure) {
            (VarKind::Var, true) => format!(
                "'{name}' is read before it is assigned: it is still `undefined` here, not a value of its declared type"
            ),
            (VarKind::Var, false) => format!(
                "'{name}' may be read before it is assigned: this is in a function that can be called \
                 before then (it was stored or passed on where its calls aren't followed), when it is \
                 still `undefined`, not a value of its declared type"
            ),
            (_, true) => format!(
                "'{name}' is used before its declaration has run (temporal dead zone): this throws a ReferenceError"
            ),
            (_, false) => format!(
                "'{name}' may be used before its declaration has run (temporal dead zone): this is in a \
                 function that can be called before then (it was stored or passed on where its calls \
                 aren't followed), and that throws a ReferenceError. Declare it before (`let {name};`) \
                 and assign it where it is declared now: a read before that is then of `undefined`, \
                 as its type says"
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
    // They run in any order: what one assigns holds in its own walk, and
    // is undone after it, for the others (`export function init() { s =
    // …; }` doesn't run before `export function get() { return s.length;
    // }` unless the importer says so).
    while let Some(f) = w.deferred.pop() {
        if !w.ever.contains(&f.id) {
            w.undone(|w| w.call(&f));
        }
    }
    for (chain, name) in std::mem::take(&mut w.exported_names) {
        if let Some(frame) = w.lookup(&chain, name) {
            let b = &w.frames[frame].bindings[name];
            let held: Vec<FuncRef<'_>> = b.func.iter().cloned().chain(b.stored.clone()).collect();
            w.exported.extend(held);
        }
    }
    for f in std::mem::take(&mut w.exported) {
        w.undone(|w| w.call(&f));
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
#[derive(Default)]
struct Returns<'a> {
    /// The known functions they give, each instance once.
    funcs: Vec<FuncRef<'a>>,
    /// Whether one gives something else (or may: a call's result that is
    /// one of several functions).
    other: bool,
}

/// The functions a call returns. They aren't escaping where the callee
/// returns them, as only its caller has them: the caller binds the one it
/// surely returns (`const k = make(cb)`) or calls it (`make(cb)()`), and
/// any other use escapes them (`Walker::walk_call`).
#[derive(Clone, Default)]
struct CallResult<'a> {
    funcs: Vec<FuncRef<'a>>,
    /// Whether the call surely returns `funcs[0]`, the only one: each
    /// `return` gives it, and the body ends in one (so it doesn't run off
    /// its end, giving `undefined`).
    one: bool,
}

/// A function instance: its body, and the frame of the scope it was made
/// in (a closure made by each call of its parent is a different one).
type Instance = (usize, Option<usize>);

/// A function's body walked with its parameters bound to these functions
/// (`Walker::call_with`).
type WalkKey = (Instance, Vec<Option<Instance>>);

/// A binding initialised in a walk whose assignments are undone after it
/// (`Walker::undone`): its frame, its name, and its state before.
type Undo = (usize, String, State);

#[derive(Default)]
struct Walker<'a> {
    /// The reads that may be of `undefined` (see `TdzReport`).
    maybe_unassigned: HashSet<(usize, usize)>,
    frames: Vec<Frame<'a>>,
    violations: Vec<TdzViolation>,
    /// Each read reported, by span: its index in `violations`.
    seen: HashMap<(usize, usize), usize>,
    /// How many of the bodies being walked are of functions that may not
    /// run at all here: ones that escaped (see `escape`). A read in the dead
    /// zone there is reported as one that may throw (`sure` false).
    maybe: u32,
    /// When each function body was last walked, with the functions its
    /// parameters were bound to (see `call`): the version of what the walk
    /// read (`Walker::stamp`), whether that walk was of a call that surely
    /// runs, and the functions it returns.
    walked_at: HashMap<WalkKey, (u64, bool, CallResult<'a>)>,
    /// The functions whose body is being walked (recursion guard). A call
    /// of one of them isn't walked again: its arguments escape instead
    /// (`walk_call`), so what they read is still walked, as what may run.
    /// (Keyed by the function and its arguments, a function calling
    /// itself with n literals of its own was walked n! times.)
    active: HashSet<usize>,
    /// The functions a call nothing consumes returned, being let escape
    /// (`call`): one returning itself is let escape once.
    escaping_results: HashSet<Instance>,
    /// For each walk under way whose assignments don't hold after it
    /// (`undone`), innermost last: how many frames there were when it
    /// began, and the bindings of those frames it initialised, with their
    /// state before. When the walk ends they are put back: what follows
    /// doesn't see them assigned (`initialise`). Within the walk they are,
    /// in the order it runs.
    maybe_frames: Vec<(usize, Vec<Undo>)>,
    /// For each body being walked, what its `return`s give.
    returns: Vec<Returns<'a>>,
    /// Functions held by exported bindings (`export const k = make(cb)`):
    /// an importer may call them, after the program (see `run`).
    exported: Vec<FuncRef<'a>>,
    /// The names an export list (`export { k }`) exports, with where it
    /// is: an importer may call a function the binding holds when the
    /// program is done, whenever it was assigned. (Not a read: the list
    /// exports the binding, which may be assigned after it.)
    exported_names: Vec<(Vec<usize>, &'a str)>,
    /// Whether each function's body reads `arguments` (see `walk_call`).
    reads_arguments: HashMap<usize, bool>,
    /// Functions walked at least once.
    ever: HashSet<usize>,
    /// Functions referenced but not (yet) called.
    deferred: Vec<FuncRef<'a>>,
}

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

    /// A read in the dead zone: one that surely runs there, or, in a
    /// function that escaped (`Walker::maybe`), one that may.
    fn violation(&mut self, name: &str, span: Span, kind: VarKind) {
        let sure = self.maybe == 0;
        match self.seen.get(&(span.start, span.end)) {
            Some(&i) => self.violations[i].sure |= sure,
            None => {
                self.seen
                    .insert((span.start, span.end), self.violations.len());
                self.violations.push(TdzViolation {
                    name: name.to_string(),
                    span,
                    kind,
                    sure,
                });
            }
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
            let b = self.frames[frame].bindings.get_mut(name).expect("bound");
            if matches!(b.state, State::Uninit(_) | State::Unassigned) {
                let before = b.state;
                b.state = State::Init;
                self.frames[frame].version += 1;
                // In a walk whose assignments don't hold after it (see
                // `undone`), a binding from before it: undone when it ends.
                if let Some((base, undo)) = self.maybe_frames.last_mut() {
                    if frame < *base {
                        undo.push((frame, name.to_string(), before));
                    }
                }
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

    /// Run a function's body now, where nothing takes what it returns:
    /// the functions it returns escape (code the pass doesn't follow may
    /// have them, and call them).
    fn call(&mut self, f: &FuncRef<'a>) {
        if let Some(r) = self.call_with(f, &[]) {
            self.escape_results(r.funcs);
        }
    }

    /// The functions a call returned, which nothing the pass follows
    /// takes, escape. (Each once at a time: `function f() { return f; }`
    /// returns itself.)
    fn escape_results(&mut self, funcs: Vec<FuncRef<'a>>) {
        for g in funcs {
            if self.escaping_results.insert(instance(&g)) {
                self.escape(&g);
                self.escaping_results.remove(&instance(&g));
            }
        }
    }

    /// Run a function's body now, its parameters bound to the functions
    /// given as its arguments (`None` for an argument that isn't a known
    /// function): a parameter called in the body runs that function
    /// (`function make(f) { return f(); }`). Returns the functions the
    /// call returns, or `None` when it isn't walked, as a recursion.
    fn call_with(
        &mut self,
        f: &FuncRef<'a>,
        args: &[Option<FuncRef<'a>>],
    ) -> Option<CallResult<'a>> {
        let sure = self.maybe == 0;
        let args = &args[..args.len().min(f.params.len())];
        let key: WalkKey = (
            instance(f),
            args.iter().map(|a| a.as_ref().map(instance)).collect(),
        );
        if self.active.contains(&f.id) {
            return None;
        }
        let stamp = self.stamp(f, args);
        // A walk that read the same covers this one, unless that walk may
        // not have run and this one surely does.
        if let Some((at, was_sure, returned)) = self.walked_at.get(&key) {
            if *at == stamp && (*was_sure || !sure) {
                return Some(returned.clone());
            }
        }
        self.ever.insert(f.id);
        self.active.insert(f.id);
        self.returns.push(Returns::default());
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
        self.active.remove(&f.id);
        let r = self.returns.pop().unwrap_or_default();
        let returned = CallResult {
            one: !r.other && r.funcs.len() == 1 && ends_in_return(f.body),
            funcs: r.funcs,
        };
        self.walked_at.insert(key, (stamp, sure, returned.clone()));
        Some(returned)
    }

    /// A `return` of the body being walked gives `funcs` (`one`: surely
    /// the one of them; else it may give something else). With no body
    /// being walked, nothing has them: they escape.
    fn returned(&mut self, funcs: Vec<FuncRef<'a>>, one: bool) {
        let Some(top) = self.returns.last_mut() else {
            for f in &funcs {
                self.escape(f);
            }
            return;
        };
        if !(one && funcs.len() == 1) {
            top.other = true;
        }
        for f in funcs {
            if !top.funcs.iter().any(|g| instance(g) == instance(&f)) {
                top.funcs.push(f);
            }
        }
    }

    /// A `return`'s value: a known function, or a call's (`return
    /// make(cb)`), goes to the caller (see `CallResult`).
    fn walk_return(&mut self, value: &'a Expr, chain: &[usize]) {
        match value {
            Expr::Call { .. } => {
                let r = self.walk_call(value, chain);
                self.returned(r.funcs, r.one);
            }
            Expr::Function {
                name, params, body, ..
            } => {
                let f = self.func_ref(name.as_deref(), params, body, chain);
                self.returned(vec![f], true);
            }
            Expr::Ident { name, span } => {
                let f = self.read(chain, name, *span);
                for g in self.stored(chain, name) {
                    self.escape(&g);
                }
                match f {
                    Some(f) => self.returned(vec![f], true),
                    None => self.returned(Vec::new(), false),
                }
            }
            other => {
                self.walk_expr(other, chain);
                self.returned(Vec::new(), false);
            }
        }
    }

    /// Whether `f`'s body (or a default) reads `arguments`, which reaches
    /// the arguments without naming the parameters.
    fn reads_arguments(&mut self, f: &FuncRef<'a>) -> bool {
        if let Some(&r) = self.reads_arguments.get(&f.id) {
            return r;
        }
        let r = super::free_idents::free_identifiers_in_stmt(f.body).contains("arguments")
            || f.params.iter().any(|p| {
                p.default.as_ref().is_some_and(|d| {
                    super::free_idents::free_identifiers_in_expr(d).contains("arguments")
                })
            });
        self.reads_arguments.insert(f.id, r);
        r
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
    /// run (see the module docs): its reads may be of `undefined`, a read
    /// in the dead zone is reported as one that may throw (`sure` false),
    /// and its assignments to bindings outside it may not happen, so they
    /// hold only within its walk (see `maybe_frames`).
    fn escape(&mut self, f: &FuncRef<'a>) {
        self.maybe += 1;
        self.undone(|w| w.call(f));
        self.maybe -= 1;
    }

    /// Walk what may not run, or may run in another order than here (an
    /// escaped function; one run after the program): its assignments to
    /// bindings from before it hold while it is walked, and are undone
    /// after it.
    fn undone(&mut self, walk: impl FnOnce(&mut Self)) {
        self.maybe_frames.push((self.frames.len(), Vec::new()));
        walk(self);
        let (_, undo) = self.maybe_frames.pop().expect("pushed");
        for (frame, name, before) in undo.into_iter().rev() {
            if let Some(b) = self.frames[frame].bindings.get_mut(&name) {
                b.state = before;
            }
            // A change all the same, for the walks remembered (`stamp`).
            self.frames[frame].version += 1;
        }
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

    /// A declaration's declarators, run; `exported`, of an `export`.
    fn walk_decls(&mut self, decls: &'a [VarDeclarator], chain: &[usize], exported: bool) {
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
                    // Exported, an importer may call them.
                    if exported {
                        self.exported.extend(held.iter().cloned());
                    }
                    if let Some(frame) = self.lookup(chain, &d.name) {
                        if let Some(b) = self.frames[frame].bindings.get_mut(d.name.as_str()) {
                            b.stored = held;
                        }
                    }
                } else if let Expr::Ident { name, span } = init {
                    // Another name for what that one holds (`const g = f`):
                    // the binding holds it too, and it escapes, or runs,
                    // where the binding is used. (A later assignment's
                    // value escapes where it is assigned.)
                    let func = self.read(chain, name, *span);
                    let stored = self.stored(chain, name);
                    if exported {
                        self.exported.extend(func.iter().cloned());
                        self.exported.extend(stored.iter().cloned());
                    }
                    if let Some(frame) = self.lookup(chain, &d.name) {
                        if let Some(b) = self.frames[frame].bindings.get_mut(d.name.as_str()) {
                            b.func = func;
                            b.stored = stored;
                        }
                    }
                } else if matches!(init, Expr::Call { .. }) {
                    // The function the call surely returns: a call of the
                    // binding runs it, and it escapes where the binding is
                    // used. Any others it may return escape here.
                    let r = self.walk_call(init, chain);
                    let held = if r.one {
                        r.funcs.first().cloned()
                    } else {
                        None
                    };
                    if held.is_none() {
                        for f in &r.funcs {
                            self.escape(f);
                        }
                    }
                    if let (true, Some(f)) = (exported, &held) {
                        self.exported.push(f.clone());
                    }
                    if let Some(frame) = self.lookup(chain, &d.name) {
                        if let Some(b) = self.frames[frame].bindings.get_mut(d.name.as_str()) {
                            b.func = held;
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
            // A call's result dropped: what it returns nothing has, so it
            // can't be called.
            Stmt::Expr { expression, .. } if matches!(expression, Expr::Call { .. }) => {
                self.walk_call(expression, chain);
            }
            Stmt::Expr { expression, .. } => self.walk_expr(expression, chain),
            Stmt::Var { declarations, .. } => self.walk_decls(declarations, chain, false),
            Stmt::Export { declaration, .. } => match declaration {
                ExportDecl::Var { declarations, .. } => self.walk_decls(declarations, chain, true),
                ExportDecl::Function {
                    name, params, body, ..
                } => self.defer(Some(name), params, body, chain),
                ExportDecl::Default { value, .. } => self.walk_expr(value, chain),
                ExportDecl::List { specifiers, .. } => {
                    for s in specifiers {
                        if s.local != "default" {
                            // A function it holds an importer may call.
                            self.exported_names.push((chain.to_vec(), s.local.as_str()));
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
                        self.walk_decls(decls, &inner, false);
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
                    self.walk_return(a, chain);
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

    /// A call, walked as it runs: returns the functions it returns
    /// (`CallResult`), which the caller binds, calls or escapes.
    fn walk_call(&mut self, expr: &'a Expr, chain: &[usize]) -> CallResult<'a> {
        let Expr::Call {
            callee,
            arguments,
            keywords,
            ..
        } = expr
        else {
            self.walk_expr(expr, chain);
            return CallResult::default();
        };
        // A host function that only ever calls its callback later
        // (`setTimeout`), not one of the program's: the callback is
        // deferred, not escaping.
        if let Expr::Ident { name, .. } = callee.as_ref() {
            if ASYNC_HOSTS.contains(&name.as_str()) && self.lookup(chain, name).is_none() {
                for a in arguments {
                    self.defer_argument(a, chain);
                }
                return CallResult::default();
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
            // A call of what a call returns (`make(cb)()`): the one it
            // surely returns runs; any others escape.
            call @ Expr::Call { .. } => {
                let r = self.walk_call(call, chain);
                if r.one {
                    r.funcs.into_iter().next()
                } else {
                    for f in &r.funcs {
                        self.escape(f);
                    }
                    None
                }
            }
            other => {
                self.walk_expr(other, chain);
                None
            }
        };
        // A known callee runs with its parameters bound to the functions
        // passed (`argument_functions`): its walk shows what it does with
        // each (calls it, stores it, passes it on, returns it), so one
        // bound to a parameter escapes only where the callee lets it. Any
        // other argument escapes here, as does every argument of a callee
        // that isn't known, or reads `arguments`, or isn't walked (a
        // recursion).
        let bound = match &target {
            Some(f) if !self.reads_arguments(f) => {
                let n = f.params.len();
                let fs = self.argument_functions(arguments, chain);
                fs.into_iter()
                    .take(n)
                    .map(|a| a.is_some())
                    .collect::<Vec<_>>()
            }
            _ => Vec::new(),
        };
        let is_bound = |i: usize| bound.get(i).copied().unwrap_or(false);
        for (i, a) in arguments.iter().enumerate() {
            if !is_bound(i) {
                self.walk_expr(a, chain);
            }
        }
        for (_, a) in keywords {
            self.walk_expr(a, chain);
        }
        if let Some(f) = target {
            let args = self.argument_functions(arguments, chain);
            match self.call_with(&f, &args) {
                Some(r) => return r,
                None => {
                    for (i, a) in arguments.iter().enumerate() {
                        if is_bound(i) {
                            self.walk_expr(a, chain);
                        }
                    }
                }
            }
        } else if sync_callback {
            if let Some(Some(f)) = arguments.first().map(|a| self.argument_function(a, chain)) {
                self.call(&f);
            }
        }
        CallResult::default()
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
            // The functions it returns escape: used as a value.
            Expr::Call { .. } => {
                for f in self.walk_call(expr, chain).funcs {
                    self.escape(&f);
                }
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
                    // What `new` gives back (a function the constructor
                    // returns) is taken by nothing the pass follows.
                    if let Some(r) = self.call_with(&f, &args) {
                        self.escape_results(r.funcs);
                    }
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
        // pass doesn't see call it, handed to a constructor. What it is
        // given to may call it before the declaration, so the read may
        // throw: reported as one that may.
        for src in [
            "const g = make({ current: () => app.n });\nconst app = { n: 1 };",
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
        // `inner` calls `run` again, inside `run`: a recursion, so not
        // walked again; its argument escapes there, so the callback's
        // read is reported, as one that may run in the dead zone.
        let src = "function run(f) { return f(); }\n\
                   function outer(cb) { const inner = () => run(cb); return run(inner); }\n\
                   outer(() => y);\nlet y = 1;";
        assert!(violations(src).is_empty());
        assert_eq!(may_violations(src), ["y"]);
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
        // one: the call of `k` isn't followed, so they escape, and the
        // read may run in the dead zone.
        let pick = "function pick(c, f, g) { if (c) return f; return g; }\n\
                    const k = pick(true, () => 1, () => y);\nk();\nlet y = 1;";
        assert!(violations(pick).is_empty());
        assert_eq!(may_violations(pick), vec!["y"]);
        let m = "function m(c, cb) { if (c) return () => cb(); }\n\
                 const k = m(true, () => y);\nk();\nlet y = 1;";
        assert!(violations(m).is_empty());
        assert_eq!(may_violations(m), vec!["y"]);
    }

    /// A function given to a known function escapes where that function
    /// lets it (stores it, passes it to code not followed, returns it to a
    /// caller that does), not where it is given: the callee's walk shows
    /// what it does with it. Each edge, either way.
    #[test]
    fn a_callback_escapes_where_its_callee_lets_it() {
        const APP: &str = "\nconst app = { n: 1 };";
        let case = |src: &str| format!("{src}{APP}");
        // Wrapped and returned, registered once `app` is set: never run
        // before it. Registered before, it may.
        let wrapped = "function wrap(fn) { return (e) => fn(e); }\n\
                       const up = wrap((e) => { app.n; return up; });";
        let listen = "\nwindow.addEventListener(\"pointerup\", up);";
        let src = format!("{wrapped}{APP}{listen}");
        assert!(check_program(&parse(&src)).is_empty(), "{src}");
        assert_eq!(
            may_violations(&case(&format!("{wrapped}{listen}"))),
            ["app"]
        );
        // Called by the callee: surely runs.
        let src = case("function now(f) { return f(); }\nnow(() => app.n);");
        assert_eq!(violations(&src), ["app"]);
        // Stored by the callee where its calls aren't followed: may run.
        let src = case("function reg(f) { list.push(f); }\nreg(() => app.n);");
        assert_eq!(may_violations(&src), ["app"]);
        // Reached through `arguments`, or not a parameter's: escapes here.
        let src = case("function via(f) { return arguments[0](); }\nvia(() => app.n);");
        assert_eq!(may_violations(&src), ["app"]);
        let src = case("function one(a) { return a; }\none(1, () => app.n);");
        assert_eq!(may_violations(&src), ["app"]);
        // A recursion isn't walked: what it is given escapes here.
        let src = case("function r(f) { return r(f); }\nr(() => app.n);");
        assert_eq!(may_violations(&src), ["app"]);
        // Returned: the caller has it. Dropped, nothing can call it.
        let src = case("function keep(f) { return f; }\nkeep(() => app.n);");
        assert!(check_program(&parse(&src)).is_empty(), "{src}");
        // Used as a value, it escapes there.
        let src = case("function keep(f) { return f; }\nregister(keep(() => app.n));");
        assert_eq!(may_violations(&src), ["app"]);
        // Bound, it runs where it is called.
        let src = "function keep(f) { return f; }\nconst g = keep(() => app.n);\ng();";
        assert_eq!(violations(&case(src)), ["app"]);
        let src = "function keep(f) { return f; }\nconst g = keep(() => app.n);\nconst app = { n: 1 };\ng();";
        assert!(check_program(&parse(src)).is_empty(), "{src}");
        // One of two, or maybe none: what is called may be it.
        let src = "function pick(c, f, g) { if (c) return f; return g; }\n\
                   const k = pick(true, () => 1, () => app.n);\nk();";
        assert_eq!(may_violations(&case(src)), ["app"]);
        let src = "function m(c, f) { if (c) return f; }\nconst k = m(true, () => app.n);\nk();";
        assert_eq!(may_violations(&case(src)), ["app"]);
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

    /// Every call is followed, however often its function was walked with
    /// the same callbacks: the tenth walk of `call` with the same arrow is
    /// the one that reads `y` in its dead zone.
    #[test]
    fn a_call_is_followed_however_often_its_shape_was_walked() {
        let mut src = String::from(
            "function call(f) { return f(); }\nfunction wrap(g) { return call(() => g()); }\n",
        );
        for i in 0..9 {
            src += &format!("wrap(() => {i});\n");
        }
        src += "wrap(() => y);\nlet y = 1;";
        assert_eq!(violations(&src), ["y"]);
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

    /// A function calling itself is walked once, whatever it passes
    /// itself: its arguments escape at the recursion (keyed by the
    /// literals it passes, a function calling itself with n of its own
    /// was walked n! times; this one would not finish).
    #[test]
    fn a_function_calling_itself_with_many_literals_is_walked_once() {
        let mut src = String::from("function r(g) {");
        for i in 0..24 {
            src.push_str(&format!(" r(() => {i});"));
        }
        src.push_str(" return g(); }\nr(() => 0);");
        assert!(violations(&src).is_empty());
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
        let keep = "function keep(f) { const g = f; return g; }\n\
                    function f() { const k = keep(() => app.n); const app = { n: 1 }; return k(); }\nf();";
        assert!(violations(keep).is_empty());
        assert!(may_violations(keep).is_empty());
        // Called through it before the declaration: surely runs there.
        assert_eq!(
            violations("const f = () => y;\nconst g = f;\ng();\nconst y = 1;"),
            ["y"]
        );
        // Stored through it: escapes where it is.
        assert_eq!(
            may_violations("const f = () => y;\nconst g = f;\nregister(g);\nconst y = 1;"),
            ["y"]
        );
    }
}
