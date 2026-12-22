//! inty's programs in the Lean model's wire format (`lean/Inty/Wire.lean`),
//! so the model runs on inty's own programs (ground rule 4 of
//! `lean/ROADMAP.md`), not only on the differential test's generated ones.
//!
//! [`lower_program`] writes a parsed JavaScript program as one wire line,
//! and [`lower_entry`] a program of several modules, or says why it
//! can't: the program uses something the model doesn't have (a bitwise
//! operator, a comparison of strings, a class, a builtin, …), or
//! something whose lowering would change its meaning (a name used before
//! its declaration). The lowering is the inverse of the
//! differential test's printer (`tests/differential.rs`): a statement list
//! is a sequence whose value is its last statement's, a declaration binds
//! the rest of its block, a function's body ends in what it returns, and a
//! test of a binding for nothing, of its `typeof` or of its tag field takes
//! the binding apart (`unwrap`, `typetest`, `casetag`), shadowing it in
//! each branch with the binding the model's form makes.

use crate::ast::{
    AssignOp, BinOp, ChainSegment, ExportDecl, ExportFromKind, Expr, ForInLhs, ForInit,
    ImportSpecifier, Literal, Param, Program, PropDef, PropKey, Stmt, UnaryOp, VarDeclarator,
    VarKind,
};
use crate::fxhash::HashMap;
use crate::span::Span;
use crate::types::{LitValue, Nothing, Presence, RowTail, TVarName, Type};
use std::path::{Path, PathBuf};

/// Why a program isn't in the model's fragment.
pub type Unsupported = String;

type Lowered = Result<String, Unsupported>;

fn unsupported<T>(what: impl Into<String>) -> Result<T, Unsupported> {
    Err(what.into())
}

/// The program in the wire format, or what keeps it out of the model.
pub fn lower_program(program: &Program) -> Lowered {
    let module = read_module(
        program,
        &mut |source| unsupported(format!("an import of `{source}`")),
        None,
    )?;
    let wire = lower_modules(vec![module]);
    // An annotation with an optional field (`x?: T`): a read inty types
    // `T | Undefined`, as it found when it read the field, is a read of a
    // field that may be left out (`getopt`), which only inty's inference
    // tells apart.
    if !wire.as_ref().is_ok_and(|w| w.contains("(? s:")) {
        return wire;
    }
    let mut module = read_module(
        program,
        &mut |source| unsupported(format!("an import of `{source}`")),
        None,
    )?;
    module.optional_reads = optional_reads(program);
    lower_modules(vec![module])
}

/// The spans of the program's reads of a field whose presence was a
/// variable when inty's inference read it (`InferState::optional_reads`).
fn optional_reads(program: &Program) -> crate::fxhash::HashSet<(usize, usize)> {
    let program = program.clone();
    crate::worker::run_with_inference_stack("model-wire", move || {
        let Ok((env, mut state)) = crate::stdlib::initial_env_with_stdlib() else {
            return Default::default();
        };
        let _ = state.infer_program(&env, &program);
        std::mem::take(&mut state.optional_reads)
    })
}

/// Everything that keeps the program out of the model, where
/// [`lower_program`] says only the first: empty for a program in the
/// fragment. The common reasons (a type alias, a class, a name the program
/// doesn't bind or uses before its declaration, an annotated function, a
/// declaration without an initialiser, an operator, a property no object
/// has) are each noted and passed over; any other
/// stops the lowering, and is the last reason given. Reasons can repeat
/// and each appears once.
pub fn blockers(program: &Program) -> Vec<String> {
    let mut found = Vec::new();
    let module = read_module(
        program,
        &mut |source| unsupported(format!("an import of `{source}`")),
        Some(&mut found),
    );
    match module {
        Ok(module) => {
            let (r, more) = lower_modules_in(vec![module], true);
            found.extend(more);
            if let Err(why) = r {
                found.push(why);
            }
        }
        Err(why) => found.push(why),
    }
    let mut seen = std::collections::HashSet::new();
    found.retain(|why| seen.insert(why.clone()));
    found
}

/// The program whose entry module is the file `path`, with the modules it
/// imports, in the wire format; or what keeps it out of the model.
///
/// The modules run in the order JavaScript runs them, each once: those an
/// importer imports first, in the order it imports them. Each module's
/// declarations bind the modules after it, which see only what they
/// import: an import is the exporting module's binding itself, so a use
/// takes a new instance of its scheme, and an exported `let` is live.
pub fn lower_entry(path: &Path) -> Lowered {
    let mut loader = Loader {
        modules: Vec::new(),
        index: HashMap::default(),
    };
    loader.load(path)?;
    lower_modules(loader.modules)
}

/// The modules of a program, in the order they run.
struct Loader {
    modules: Vec<Module>,
    /// Each file's module, or `None` while its imports load.
    index: HashMap<PathBuf, Option<usize>>,
}

impl Loader {
    fn load(&mut self, path: &Path) -> Result<usize, Unsupported> {
        let path = path.canonicalize().unwrap_or_else(|_| path.to_path_buf());
        match self.index.get(&path) {
            Some(Some(k)) => return Ok(*k),
            Some(None) => return unsupported("a cycle of imports"),
            None => {}
        }
        self.index.insert(path.clone(), None);
        let Ok(text) = std::fs::read_to_string(&path) else {
            return unsupported(format!("a module that can't be read ({})", path.display()));
        };
        let Ok(program) = crate::frontends::javascript::parse_source(&text) else {
            return unsupported(format!("a module that doesn't parse ({})", path.display()));
        };
        let dir = path.parent().map(Path::to_path_buf).unwrap_or_default();
        let module = read_module(
            &program,
            &mut |source| {
                let target = match crate::modules::resolve_path(&dir, source) {
                    Ok(t) => t,
                    Err(_) => return unsupported(format!("an import of `{source}`, not found")),
                };
                let name = target.to_string_lossy();
                if name.starts_with(crate::stdlib::BUILTIN_MODULE_PREFIX) || name.ends_with(".d.js")
                {
                    return unsupported(format!("an import of `{source}`, a declared module"));
                }
                self.load(&target)
            },
            None,
        )?;
        self.modules.push(module);
        let k = self.modules.len() - 1;
        self.index.insert(path, Some(k));
        Ok(k)
    }
}

/// A module of the program: its statements, its imports and exports read
/// off them.
struct Module {
    stmts: Vec<Stmt>,
    /// The reads that may come before their `let x;` is assigned
    /// (`ast::tdz::TdzReport::maybe_unassigned`), of the module as written:
    /// its exports included, which an importer may call, as inty reads
    /// them. (Of `stmts`, without them, an exported function holding the
    /// read was never walked.)
    unassigned: crate::fxhash::HashSet<(usize, usize)>,
    /// Each local name an import binds, and what to.
    imports: Vec<(String, Imported)>,
    /// Each name it exports, and what.
    exports: Vec<(String, Exported)>,
    /// What each name it exports is, once its declarations are lowered.
    table: HashMap<String, Target>,
    /// Its type aliases, as inty's checker reads them: the state they were
    /// loaded into, with the definitions of the recursive ones.
    types: crate::infer::InferState,
    /// The spans of its reads of a field that may be left out, which inty
    /// types `T | Undefined` (`InferState::optional_reads`).
    optional_reads: crate::fxhash::HashSet<(usize, usize)>,
    /// The spans of the function declarations the parser made of class
    /// declarations (`Program::class_decls`): each the class's factory.
    classes: crate::fxhash::HashSet<(usize, usize)>,
}

enum Imported {
    /// The export of that name of the module.
    Name(usize, String),
    /// `import * as ns`: the module's namespace.
    Namespace(usize),
}

enum Exported {
    /// A binding of the module's own.
    Local(String),
    /// `export { x } from "…"`: the export of that name of the module.
    From(usize, String),
    /// `export * from "…"`: the module's exports but its default.
    All(usize),
    /// `export * as ns from "…"`: the module's namespace.
    Namespace(usize),
}

#[derive(Clone, Copy)]
enum Target {
    /// A binder, by its id.
    Binder(usize),
    /// A module's namespace, whose members are its exports.
    Namespace(usize),
}

/// The methods of strings and arrays the model has, natives, by their name
/// and number of arguments (`dynamics`' `BUILTIN_METHODS`).
const NATIVE_METHODS: &[(&str, usize)] = &[
    ("slice", 0),
    ("slice", 1),
    ("slice", 2),
    ("toUpperCase", 0),
    ("charCodeAt", 1),
    ("indexOf", 1),
];

/// Whether inty gives a string, an array, a number or a boolean the
/// property `l` (a method, or an array's iterator key): the builtin
/// receivers a program in the model's fragment can have.
fn builtin_property(l: &str) -> bool {
    let mut state = crate::infer::InferState::new();
    crate::builtins::string_method_type(&mut state, l).is_some()
        || crate::builtins::array_method_type(&mut state, &Type::Number, l).is_some()
        || crate::builtins::number_method_type(&mut state, l).is_some()
        || crate::builtins::boolean_method_type(l).is_some()
}

/// The array's iteration methods the model has as builtins, by their
/// positions in its builtins' context (`builtinCtx` in
/// `lean/Inty/Builtins.lean`): after `Boolean` and `Math.abs`.
const ITERATIONS: &[(&str, usize)] = &[
    ("map", 2),
    ("filter", 3),
    ("find", 4),
    ("some", 5),
    ("every", 6),
    ("forEach", 7),
];

/// The `Math` functions of one number the model has, by their positions
/// in its builtins' context (`builtinCtx`, `num1s`).
const MATH1: &[(&str, usize)] = &[
    ("abs", 1),
    ("floor", 8),
    ("ceil", 9),
    ("round", 10),
    ("trunc", 11),
    ("sign", 12),
    ("sqrt", 13),
];

/// `Math.max` and `Math.min`, of two numbers (more are their folds).
const MATH2: &[(&str, usize)] = &[("max", 14), ("min", 15)];

/// The name an `export default` of what isn't a named function binds.
const DEFAULT: &str = "*default*";

/// A module's statements, without its imports and with its exports'
/// declarations; `resolve` gives the module an import names.
fn read_module(
    program: &Program,
    resolve: &mut dyn FnMut(&str) -> Result<usize, Unsupported>,
    mut collect: Option<&mut Vec<String>>,
) -> Result<Module, Unsupported> {
    let mut whole = Vec::new();
    // A structural alias is inlined where it's used, as inty does, by
    // inty's own alias table; one that refers to itself is a named,
    // equi-recursive type, which `wire_ty` leaves out. A nominal alias is a
    // brand, with a constructor of its own.
    let mut state = crate::infer::InferState::new();
    if program.type_aliases.iter().any(|a| a.nominal) {
        whole.push("a nominal type");
    } else {
        state.load_type_aliases(&program.type_aliases);
        if !state.take_errors().is_empty() {
            whole.push("a type alias inty rejects");
        }
    }
    // The parser lowers a class to a factory function.
    // (A class, which the parser makes a factory function of, is lowered
    // to the model's constructor and instance: `Cx::class`.)
    if program.typescript_syntax {
        whole.push("TypeScript's syntax, which no JavaScript engine runs");
    }
    for why in whole {
        match collect.as_deref_mut() {
            Some(found) => found.push(why.to_string()),
            None => return unsupported(why),
        }
    }
    let mut module = Module {
        stmts: Vec::new(),
        unassigned: crate::ast::tdz::analyse(&program.statements).maybe_unassigned,
        imports: Vec::new(),
        exports: Vec::new(),
        table: HashMap::default(),
        types: state,
        optional_reads: Default::default(),
        classes: program
            .class_decls
            .iter()
            .map(|s| (s.start, s.end))
            .collect(),
    };
    for s in &program.statements {
        match s {
            Stmt::Import {
                specifiers, source, ..
            } => {
                let m = resolve(source)?;
                for spec in specifiers {
                    module.imports.push(match spec {
                        ImportSpecifier::Named {
                            imported, local, ..
                        } => (local.clone(), Imported::Name(m, imported.clone())),
                        ImportSpecifier::Default { local, .. } => {
                            (local.clone(), Imported::Name(m, "default".to_string()))
                        }
                        ImportSpecifier::Namespace { local, .. } => {
                            (local.clone(), Imported::Namespace(m))
                        }
                    });
                }
            }
            Stmt::Export { declaration, .. } => match declaration {
                ExportDecl::Var {
                    kind,
                    declarations,
                    span,
                } => {
                    for d in declarations {
                        module
                            .exports
                            .push((d.name.clone(), Exported::Local(d.name.clone())));
                    }
                    module.stmts.push(Stmt::Var {
                        kind: *kind,
                        declarations: declarations.clone(),
                        span: *span,
                    });
                }
                ExportDecl::Function {
                    name,
                    params,
                    body,
                    type_annotation,
                    name_span,
                    span,
                } => {
                    module
                        .exports
                        .push((name.clone(), Exported::Local(name.clone())));
                    module.stmts.push(Stmt::FunctionDecl {
                        name: name.clone(),
                        params: params.clone(),
                        body: body.clone(),
                        type_annotation: type_annotation.clone(),
                        return_type_ast: None,
                        name_span: *name_span,
                        span: *span,
                    });
                }
                // `export default function f() {}` declares `f`.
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
                } => {
                    module
                        .exports
                        .push(("default".to_string(), Exported::Local(name.clone())));
                    module.stmts.push(Stmt::FunctionDecl {
                        name: name.clone(),
                        params: params.clone(),
                        body: body.clone(),
                        type_annotation: type_annotation.clone(),
                        return_type_ast: None,
                        name_span: None,
                        span: *span,
                    });
                }
                ExportDecl::Default { value, span } => {
                    module
                        .exports
                        .push(("default".to_string(), Exported::Local(DEFAULT.to_string())));
                    module.stmts.push(Stmt::Var {
                        kind: VarKind::Const,
                        declarations: vec![VarDeclarator {
                            name: DEFAULT.to_string(),
                            init: Some(value.clone()),
                            type_annotation: None,
                            type_ast: None,
                            kind: VarKind::Const,
                            span: *span,
                        }],
                        span: *span,
                    });
                }
                ExportDecl::List { specifiers, .. } => {
                    for sp in specifiers {
                        module
                            .exports
                            .push((sp.exported.clone(), Exported::Local(sp.local.clone())));
                    }
                }
                ExportDecl::From { kind, source, .. } => {
                    let m = resolve(source)?;
                    match kind {
                        ExportFromKind::Named(specs) => {
                            for sp in specs {
                                module.exports.push((
                                    sp.exported.clone(),
                                    Exported::From(m, sp.local.clone()),
                                ));
                            }
                        }
                        ExportFromKind::All => {
                            module.exports.push((String::new(), Exported::All(m)))
                        }
                        ExportFromKind::AllAs(ns) => {
                            module.exports.push((ns.clone(), Exported::Namespace(m)))
                        }
                    }
                }
            },
            s => module.stmts.push(s.clone()),
        }
    }
    Ok(module)
}

/// The modules, in the order they run, the last the program's entry.
fn lower_modules(modules: Vec<Module>) -> Lowered {
    lower_modules_in(modules, false).0
}

/// [`lower_modules`], and, when `collect`, the reasons [`blockers`] notes
/// and passes over (the result is then an error only for a reason that
/// stops the lowering, and the program's wire is of no use).
fn lower_modules_in(modules: Vec<Module>, collect: bool) -> (Lowered, Vec<String>) {
    let mut collected = collect.then(Vec::new);
    let r = lower_modules_with(modules, &mut collected);
    (r, collected.unwrap_or_default())
}

/// `why` keeps the program out: noted in `collected` when collecting,
/// else the error.
fn note(collected: &mut Option<Vec<String>>, why: String) -> Result<(), Unsupported> {
    match collected {
        Some(found) => {
            found.push(why);
            Ok(())
        }
        None => Err(why),
    }
}

fn lower_modules_with(modules: Vec<Module>, collected: &mut Option<Vec<String>>) -> Lowered {
    // What a module exports of its own it declares, or imports (inty
    // rejects an export of what it doesn't).
    for m in &modules {
        let local: Vec<String> = m
            .stmts
            .iter()
            .flat_map(declared)
            .chain(m.imports.iter().map(|(l, _)| l.clone()))
            .collect();
        for (_, e) in &m.exports {
            if let Exported::Local(l) = e {
                if !local.contains(l) {
                    return unsupported(format!("an export of `{l}`, which isn't declared"));
                }
            }
        }
    }
    let entry = modules.len() - 1;
    let reexports: Vec<(usize, String)> = modules[entry]
        .exports
        .iter()
        .filter_map(|(_, e)| match e {
            Exported::From(m, x) => Some((*m, x.clone())),
            _ => None,
        })
        .collect();
    let mut cx = Cx {
        scope: Vec::new(),
        depth: 0,
        defined: vec!["length".to_string()],
        read: Vec::new(),
        arrow: false,
        new: false,
        next_id: 0,
        tested: Vec::new(),
        assigned: Vec::new(),
        var_ok: true,
        iteration: Vec::new(),
        groups: HashMap::default(),
        modules,
        module: 0,
        this_users: Vec::new(),
        natives: Vec::new(),
        collected: collected.take(),
        param_sums: Vec::new(),
        builtins: false,
        declared: Default::default(),
        unassigned: Default::default(),
        opt_fns: HashMap::default(),
    };
    let wire = cx.enter_module(0);
    *collected = cx.collected.take();
    let wire = wire?;
    for (m, x) in reexports {
        if !cx.modules[m].table.contains_key(&x) {
            return unsupported(format!("a re-export of `{x}`, which isn't exported"));
        }
    }
    // The declared globals' types' labels are the program's too.
    for (_, scheme) in cx.declared.borrow().iter() {
        for tok in scheme.split(['(', ')', ' ']) {
            if let Some(l) = tok.strip_prefix("s:") {
                cx.defined.push(l.to_string());
            }
        }
    }
    // A property only a builtin has (`xs.map`, `n.toFixed`): the model's
    // strings and arrays have only `length` and the natives. A property
    // nothing has is the model's to reject, as inty does: its records have
    // a slot for every label the program reads.
    for l in cx.read.iter().filter(|l| !cx.defined.contains(l)) {
        if builtin_property(l) {
            note(
                collected,
                format!("the property `{l}`, which only a builtin has"),
            )?;
        }
    }
    // A method of the program's objects that a string or an array has
    // too: which a call means depends on the receiver's type.
    for l in cx.natives.iter().filter(|l| cx.defined.contains(l)) {
        note(
            collected,
            format!("a method `{l}` of the program's, which strings or arrays have too"),
        )?;
    }
    // An arrow function isn't a constructor; the model's functions are.
    if cx.arrow && cx.new {
        note(
            collected,
            "`new` in a program with an arrow function".into(),
        )?;
    }
    if cx.tested.iter().any(|t| cx.assigned.contains(t)) {
        note(
            collected,
            "a `let` or a parameter taken apart by a test and assigned".into(),
        )?;
    }
    // (A program using a builtin is checked and run with them in scope; one
    // using a declared global is checked with it, past them, and not run.)
    let declared = cx.declared.borrow();
    Ok(if !declared.is_empty() {
        let schemes: Vec<&str> = declared.iter().map(|(_, s)| s.as_str()).collect();
        format!(
            "(builtins (declared {} {} {wire}))",
            schemes.len(),
            schemes.join(" ")
        )
    } else if cx.builtins {
        format!("(builtins {wire})")
    } else {
        wire
    })
}

/// A binder in scope, innermost last.
#[derive(Clone)]
struct Binder {
    name: Option<String>,
    kind: Kind,
    /// Which binder it is, for `tested` and `assigned`.
    id: usize,
    /// The sum its annotation declares, if any: what a test of its tag
    /// field or of its `typeof` can take apart in the model.
    sum: Option<Sum>,
    /// How many functions it is declared inside.
    depth: usize,
    /// The module it is declared in: only that module's code sees it.
    module: usize,
    /// A `for` loop's `let`, which JavaScript binds afresh each iteration:
    /// the model's one binding is the same only where no closure sees it.
    per_iteration: bool,
    /// Its annotation's type, if it is monomorphic (in the wire format):
    /// a call of it checks its arguments against the parameters' types.
    ann: Option<String>,
    /// A `let x;`, the model's `letOpt`: it holds `undefined` until it is
    /// assigned, a `τ?`.
    opt: bool,
}

/// The sum a binding of the type `t` (in the wire format) holds, if any:
/// what a test of it can take apart in the model.
fn sum_of(t: &str) -> Option<Sum> {
    // A recursive type is its first equation (`(mu 0 T₀ …)` is `T₀`, its
    // `self`s aside), which `caseTag` and `unwrap` see through.
    let t = t.strip_prefix("(mu 0 ").unwrap_or(t);
    if t.starts_with("(variant") {
        Some(Sum::Variant)
    } else if t.starts_with("(sum") {
        Some(Sum::Typeof)
    } else if t.starts_with("(nullable") || t.starts_with("(optional") {
        Some(Sum::Maybe)
    } else {
        None
    }
}

/// The parameter types of a function type `(fn R P₀ …)` in the wire
/// format, or `None` if `t` isn't one.
fn fn_params(t: &str) -> Option<Vec<&str>> {
    let inner = t.strip_prefix("(fn ")?.strip_suffix(')')?;
    // Its top-level parts: the result, then the parameters.
    let mut parts = Vec::new();
    let (mut depth, mut start) = (0usize, 0usize);
    for (i, c) in inner.char_indices() {
        match c {
            '(' => depth += 1,
            ')' => depth -= 1,
            ' ' if depth == 0 => {
                parts.push(&inner[start..i]);
                start = i + 1;
            }
            _ => {}
        }
    }
    parts.push(&inner[start..]);
    Some(parts.split_off(1))
}

/// A declared sum a test takes apart.
#[derive(Clone, Copy, PartialEq)]
enum Sum {
    /// A variant tagged by a field: `x.l === "t"`.
    Variant,
    /// A sum told apart by `typeof`.
    Typeof,
    /// `T | Null` or `T | Undefined`: a test of its truthiness takes it
    /// apart.
    Maybe,
}

#[derive(Clone, Copy, PartialEq)]
enum Kind {
    /// A `const`, a function's own name, or what `unwrap`, `typetest` and
    /// `casetag` bind.
    Const,
    /// A `let` or a parameter.
    Mut,
    /// A function's `this`.
    This,
    /// A function declaration's name, which JavaScript lets the program
    /// assign to (the model's is a `const`).
    FnName,
    /// An arrow function's `this`, unused: its `this` is its context's.
    ArrowThis,
    /// What a test of a binding binds in a branch (`unwrap`, `typetest`,
    /// `casetag`), a `const` of the model's: assigning to it would assign
    /// to a copy, so the program is left out.
    Shadow,
    /// A name declared later in an enclosing block, hoisted by JavaScript
    /// (a function) or in its temporal dead zone: a use resolves to it,
    /// which the model's scoping can't say. Not a binder of the model's.
    Later,
    /// A function of a group of mutually recursive ones, inside the group:
    /// the field of that name of what the group's function (the binder of
    /// that id) returns. Not a binder of the model's.
    Member(usize),
    /// An import: the binder of that id, another module's. Not a binder
    /// of the model's.
    Alias(usize),
    /// `import * as ns`: that module's namespace, whose members are its
    /// exports. Not a binder of the model's.
    Namespace(usize),
}

impl Kind {
    /// Whether the model has a binder for it.
    fn bound(self) -> bool {
        !matches!(
            self,
            Kind::Later | Kind::Member(_) | Kind::Alias(_) | Kind::Namespace(_)
        )
    }
}

struct Cx {
    scope: Vec<Binder>,
    /// How many functions the lowering is inside.
    depth: usize,
    /// The labels the program's objects and annotations have.
    defined: Vec<String>,
    /// The labels the program reads or calls.
    read: Vec<String>,
    /// Whether the program has an arrow function, and `new`.
    arrow: bool,
    new: bool,
    /// The last binder's id; the `let`s and parameters a test took apart,
    /// and those assigned.
    next_id: usize,
    tested: Vec<usize>,
    assigned: Vec<usize>,
    /// Whether the block being lowered is a function's body or the
    /// program, where a `var` is a `let` (in a nested block it would be
    /// the function's).
    var_ok: bool,
    /// The names a `for` loop's initialiser is about to declare.
    iteration: Vec<String>,
    /// The groups of mutually recursive function declarations of the
    /// blocks being lowered: each group's first declaration, and how many
    /// it has (`hoist` puts them together).
    groups: HashMap<*const Stmt, usize>,
    /// The program's modules, in the order they run, and the one being
    /// lowered.
    modules: Vec<Module>,
    module: usize,
    /// The function declarations whose body uses `this`, by their binders'
    /// ids.
    this_users: Vec<usize>,
    /// The natives' names the program calls.
    natives: Vec<String>,
    /// When collecting what keeps the program out ([`blockers`]), the
    /// reasons noted and passed over so far.
    collected: Option<Vec<String>>,
    /// The sums the parameters of the function about to be lowered hold,
    /// from its annotation: what a test of a parameter can take apart.
    param_sums: Vec<Option<Sum>>,
    /// Whether the program uses a builtin of the model's (`map`): it is
    /// then written `(builtins …)`, to be checked and run with them.
    builtins: bool,
    /// The standard library's globals the program uses that the model has
    /// no definition of, each with its declared scheme (`(n T)`): typed
    /// assumptions, written `(declared …)`, past the builtins.
    declared: std::cell::RefCell<Vec<(String, String)>>,
    /// The reads of the module being lowered that may come before their
    /// `let x;` is assigned (`ast::tdz::TdzReport::maybe_unassigned`), by
    /// span: of `τ?`. Any other read of one is after an assignment, of `τ`.
    unassigned: crate::fxhash::HashSet<(usize, usize)>,
    /// The function declarations with optional parameters (defaults), by
    /// binder id: how many parameters are required, and how many there are.
    /// A call of one is the model's `appopt`.
    opt_fns: HashMap<usize, (usize, usize)>,
}

/// What the end of a statement list is.
#[derive(Clone, Copy, PartialEq)]
enum Tail {
    /// The program's: its value is the last statement's.
    Program,
    /// A module's other than the entry's: the next module follows it.
    Module,
    /// A function body's: it returns what its last statement returns, or
    /// `undefined` when it falls off its end.
    Body,
    /// A statement's, whose value is dropped (a branch of an `if`, a
    /// loop's body, a block).
    Stmt,
}

impl Cx {
    /// An annotation's type, read with the module's aliases. Its record
    /// labels are the program's too.
    fn annotation(&mut self, content: &str) -> Result<Ann, Unsupported> {
        let ann = annotation(content, &self.modules[self.module].types)?;
        let t = match &ann {
            Ann::Mono(t) | Ann::Poly(_, t) => t,
        };
        for tok in t.split(['(', ')', ' ']) {
            if let Some(l) = tok.strip_prefix("s:") {
                self.defined.push(l.to_string());
            }
        }
        Ok(ann)
    }

    /// The parameter types (in the wire format) of the function `f`
    /// names, if it is a binding with a monomorphic function annotation.
    fn annotated_params(&self, f: &Expr) -> Option<Vec<String>> {
        let Expr::Ident { name, .. } = f else {
            return None;
        };
        let (_, b) = self.binder(name).ok()?;
        let t = b.ann?;
        Some(fn_params(&t)?.into_iter().map(str::to_string).collect())
    }

    /// Whether `e` is the global `name` (not a binding of the program's).
    fn global(&self, e: &Expr, name: &str) -> bool {
        matches!(e, Expr::Ident { name: n, .. } if n == name) && self.lookup_program(name).is_err()
    }

    /// The de Bruijn index of the builtin at position `k` of the model's
    /// builtins' context: past every binder of the program in scope.
    fn builtin(&mut self, k: usize) -> usize {
        self.builtins = true;
        self.scope.iter().filter(|b| b.kind.bound()).count() + k
    }

    /// `why` keeps the program out: when collecting, noted, and the
    /// lowering goes on with `fallback` in its place; else the error.
    fn skip<T>(&mut self, why: impl Into<String>, fallback: T) -> Result<T, Unsupported> {
        match &mut self.collected {
            Some(found) => {
                found.push(why.into());
                Ok(fallback)
            }
            None => Err(why.into()),
        }
    }

    fn push(&mut self, name: Option<&str>, kind: Kind) {
        self.push_sum(name, kind, None);
    }

    fn push_sum(&mut self, name: Option<&str>, kind: Kind, sum: Option<Sum>) {
        self.next_id += 1;
        self.scope.push(Binder {
            name: name.map(str::to_string),
            kind,
            id: self.next_id,
            sum,
            depth: self.depth,
            module: self.module,
            per_iteration: false,
            ann: None,
            opt: false,
        });
    }

    /// The binder `name` resolves to (an import's, the exporting module's),
    /// and its de Bruijn index.
    fn binder(&self, name: &str) -> Result<(usize, Binder), Unsupported> {
        let (i, _) = self.lookup(name)?;
        let b = self.own(name).expect("looked up");
        let b = match b.kind {
            Kind::Alias(id) => self
                .scope
                .iter()
                .find(|t| t.id == id)
                .expect("an import's binding"),
            _ => b,
        };
        Ok((i, b.clone()))
    }

    /// The binder of the current module `name` names (an import's alias
    /// itself).
    fn own(&self, name: &str) -> Option<&Binder> {
        self.scope
            .iter()
            .rev()
            .find(|b| b.module == self.module && b.name.as_deref() == Some(name))
    }

    /// `name` taken apart by a test, in the branches: a `let` or a
    /// parameter so tested mustn't be assigned anywhere (the branches see
    /// a copy, and a closure may assign the original).
    fn tested(&mut self, b: &Binder) {
        if b.kind == Kind::Mut {
            self.tested.push(b.id);
        }
    }

    fn pop(&mut self, n: usize) {
        self.scope.truncate(self.scope.len() - n);
    }

    /// `name`'s de Bruijn index and kind; a group's member's is its
    /// group's function's index.
    fn lookup(&self, name: &str) -> Result<(usize, Kind), Unsupported> {
        self.lookup_program(name)
    }

    /// The index of the typed assumption `key` of the scheme `scheme`, past
    /// the program's binders and the builtins: its position among those the
    /// program uses, the first used first.
    fn assume(&self, key: &str, scheme: String) -> usize {
        let mut declared = self.declared.borrow_mut();
        let j = match declared.iter().position(|(n, _)| n == key) {
            Some(j) => j,
            None => {
                declared.push((key.to_string(), scheme));
                declared.len() - 1
            }
        };
        let bound = self.scope.iter().filter(|b| b.kind.bound()).count();
        bound + BUILTINS + j
    }

    /// `object.property`'s typed assumption, when `object` is a global the
    /// standard library declares and the program doesn't bind, and the
    /// member is a function: its index, or why the model has no type for
    /// it; `None` otherwise.
    fn declared_method(
        &self,
        object: &Expr,
        property: &str,
        n: usize,
    ) -> Option<Result<usize, Unsupported>> {
        let Expr::Ident { name, .. } = object else {
            return None;
        };
        if !self.unbound(name) {
            return None;
        }
        let scheme = declaration_call(name, Some(property), n)?;
        Some(match scheme {
            Ok(scheme) => Ok(self.assume(&format!("{name}.{property}/{n}"), scheme)),
            Err(why) => unsupported(format!("`{name}.{property}`, declared with {why}")),
        })
    }

    /// A call of `name` with `n` arguments, when `name` is a global the
    /// standard library declares as callable and the program doesn't bind:
    /// its typed assumption's index, or why the model has no type for it.
    fn declared_call(&self, name: &str, n: usize) -> Option<Result<usize, Unsupported>> {
        if !self.unbound(name) {
            return None;
        }
        let scheme = declaration_call(name, None, n)?;
        Some(match scheme {
            Ok(scheme) => Ok(self.assume(&format!("{name}()/{n}"), scheme)),
            Err(why) => unsupported(format!("`{name}(…)`, declared with {why}")),
        })
    }

    /// Whether the program binds no `name` (a use of it is a global's).
    fn unbound(&self, name: &str) -> bool {
        matches!(self.lookup_program(name), Err(why) if why.ends_with("isn't bound in the program"))
    }

    /// [`Self::lookup`] in the program's own binders only.
    fn lookup_program(&self, name: &str) -> Result<(usize, Kind), Unsupported> {
        let mut i = 0;
        let mut member = None;
        let mut alias = None;
        for b in self.scope.iter().rev() {
            if let Some(g) = member {
                if b.id == g {
                    return Ok((i, Kind::Member(g)));
                }
            } else if let Some(a) = alias {
                if b.id == a {
                    return Ok((i, b.kind));
                }
            } else if b.module == self.module && b.name.as_deref() == Some(name) {
                match b.kind {
                    Kind::Later => {
                        return unsupported(format!("`{name}` used before its declaration"))
                    }
                    Kind::Member(g) => member = Some(g),
                    Kind::Alias(a) => alias = Some(a),
                    Kind::Namespace(_) => return Ok((0, b.kind)),
                    _ if b.per_iteration && b.depth < self.depth => {
                        return unsupported("a closure seeing a `for` loop's `let`")
                    }
                    k => return Ok((i, k)),
                }
            }
            if b.kind.bound() {
                i += 1;
            }
        }
        unsupported(format!("`{name}` isn't bound in the program"))
    }

    /// The de Bruijn index of the binder of that id.
    fn index_of(&self, id: usize) -> usize {
        self.scope
            .iter()
            .rev()
            .take_while(|b| b.id != id)
            .filter(|b| b.kind.bound())
            .count()
    }

    fn this(&self) -> Lowered {
        let mut i = 0;
        for b in self.scope.iter().rev() {
            match b.kind {
                Kind::This => return Ok(format!("(var {i})")),
                k if !k.bound() => continue,
                _ => i += 1,
            }
        }
        unsupported("`this` outside a function")
    }

    /// A statement list: each declaration binds the rest of the list.
    fn block(&mut self, stmts: &[Stmt], tail: Tail) -> Lowered {
        let (stmts, groups) = hoist(
            stmts
                .iter()
                .filter(|s| !matches!(s, Stmt::Empty { .. }))
                .collect(),
            &self.modules[self.module].classes,
        );
        self.groups.extend(groups);
        // The names the list declares are in scope, as `Later`, until
        // their declarations.
        let mut names: Vec<String> = stmts.iter().flat_map(|s| declared(s)).collect();
        let n = names.len();
        names.sort();
        names.dedup();
        if names.len() != n {
            return unsupported("a name declared twice in a block");
        }
        let base = self.scope.len();
        let mut later = 0;
        for s in &stmts {
            for name in declared(s) {
                self.push(Some(&name), Kind::Later);
                later += 1;
            }
        }
        let falls_off = tail == Tail::Body && !stmts.last().is_some_and(|s| returns(s));
        let r = self.stmts(&stmts, tail, falls_off);
        // A list that fails part way leaves what its statements pushed,
        // and an enclosing list's `Later` markers sit just below this
        // one's: counting `Later`s from the top would take them too.
        if r.is_err() {
            self.scope.truncate(base);
            return r;
        }
        // Drop what's left of the list's own scope: its `Later` markers
        // (all of them, now that each declaration replaced its own), and,
        // when collecting every blocker, whatever a part passed over left.
        debug_assert!(self.collected.is_some() || self.scope.len() <= base + later);
        self.scope.truncate(base);
        r
    }

    fn stmts(&mut self, stmts: &[&Stmt], tail: Tail, falls_off: bool) -> Lowered {
        let Some((first, rest)) = stmts.split_first() else {
            return self.rest(&[], tail, falls_off);
        };
        let last = rest.is_empty();
        // `… await e …`, where `e` is the first thing the statement
        // evaluates: `const t = await e; … t …`, the model's `await`.
        let name = format!("$await${}", self.next_id + 1);
        if let Some((awaited, rewritten)) = await_first(first, &name) {
            let a = self.expr(&awaited)?;
            self.push(Some(&name), Kind::Const);
            let mut list: Vec<&Stmt> = vec![&rewritten];
            list.extend_from_slice(rest);
            let r = self.stmts(&list, tail, falls_off);
            self.pop(1);
            return Ok(format!("(await {a} {})", r?));
        }
        match first {
            Stmt::FunctionDecl { .. } | Stmt::Var { .. }
                if self.groups.contains_key(&(*first as *const Stmt)) =>
            {
                let k = self
                    .groups
                    .remove(&(*first as *const Stmt))
                    .expect("a group");
                self.group(&stmts[..k], &stmts[k..], tail, falls_off)
            }
            Stmt::Var {
                kind, declarations, ..
            } => {
                if *kind == VarKind::Var && !self.var_ok {
                    return unsupported("a `var` in a nested block");
                }
                self.decls(declarations, rest, tail, falls_off)
            }
            Stmt::FunctionDecl {
                name,
                params,
                body,
                type_annotation,
                return_type_ast,
                span,
                ..
            } => {
                // `/** function f(x: T) => U */`: the parser keeps the
                // function type, `(x: T) => U`, which the function is
                // checked against, as an annotated `const` is.
                if return_type_ast.is_some() {
                    self.skip("an annotated function", ())?;
                }
                let ann = match type_annotation {
                    Some(a) => Some(self.annotation(&a.content)?),
                    None => None,
                };
                // (In a nested block, sloppy JavaScript also assigns it to
                // the function's `var` of that name.)
                if !self.var_ok {
                    return unsupported("a function declaration in a nested block");
                }
                self.unlater(name);
                if let Some(Ann::Mono(t) | Ann::Poly(_, t)) = &ann {
                    self.param_sums = fn_params(t)
                        .unwrap_or_default()
                        .into_iter()
                        .map(sum_of)
                        .collect();
                }
                let f = if self.modules[self.module]
                    .classes
                    .contains(&(span.start, span.end))
                {
                    self.class(name, params, body, span.start)?
                } else {
                    self.function_named(Some(name), Kind::FnName, params, body, false)?
                };
                self.push(Some(name), Kind::FnName);
                if let Some(o) = opt_params(params)? {
                    self.opt_fns.insert(self.next_id, o);
                }
                if let Some(Ann::Mono(t)) = &ann {
                    self.scope.last_mut().expect("pushed").ann = Some(t.clone());
                }
                if crate::ast::free_idents::mentions_this_in_stmt(body) {
                    self.this_users.push(self.next_id);
                }
                let rest = self.rest(rest, tail, falls_off);
                self.pop(1);
                let rest = rest?;
                Ok(match ann {
                    None => format!("(let {f} {rest})"),
                    Some(Ann::Mono(t)) => format!("(letann {t} {f} {rest})"),
                    Some(Ann::Poly(n, t)) => format!("(letpoly {n} {t} {f} {rest})"),
                })
            }
            // An early exit, `if (v.kind !== "a") { return …; } rest`: the
            // rest runs only where the test fails, so it is that branch of
            // the test, and sees what the test takes apart (inty narrows
            // what follows an exit by the test's facts).
            Stmt::If {
                test,
                consequent,
                alternate: None,
                ..
            } if !last && pattern(test).is_some() && exits(consequent) => self.test(
                test,
                |cx| {
                    cx.branch(
                        consequent,
                        if tail == Tail::Module {
                            Tail::Stmt
                        } else {
                            tail
                        },
                    )
                },
                |cx| cx.stmts(rest, tail, falls_off),
            ),
            // A program ending in a statement other than an expression
            // has no value inty types (it types it `undefined`).
            s if last && tail == Tail::Program && !matches!(s, Stmt::Expr { .. }) => {
                let s = self.stmt(first, Tail::Stmt)?;
                Ok(format!("(seq {s} (undef))"))
            }
            // A module's last statement, then the next module.
            _ if last && tail == Tail::Module => {
                let s = self.stmt(first, Tail::Stmt)?;
                Ok(format!("(seq {s} {})", self.next_module()?))
            }
            _ => {
                let s = self.stmt(first, if last { tail } else { Tail::Stmt })?;
                if last {
                    if falls_off {
                        Ok(format!("(seq {s} (undef))"))
                    } else {
                        Ok(s)
                    }
                } else {
                    let rest = self.stmts(rest, tail, falls_off)?;
                    Ok(format!("(seq {s} {rest})"))
                }
            }
        }
    }

    /// A group of mutually recursive function declarations, `function f(…)
    /// {… g(…) …} function g(…) {… f(…) …}`: the model's recursive group
    /// (`Expr.letrec`), whose functions are made together, each seeing all
    /// of them, the first innermost. Inside the group, its functions have
    /// one type each; after it, they are generalised as one: the typing of
    /// a strongly connected component (`docs/scc-inference.md`).
    fn group(&mut self, members: &[&Stmt], rest: &[&Stmt], tail: Tail, falls_off: bool) -> Lowered {
        let mut fns = Vec::new();
        for s in members {
            if let Some((name, params, body, arrow)) = const_definition(s) {
                let Stmt::Var { declarations, .. } = s else {
                    unreachable!("a `const` definition");
                };
                if declarations[0].type_annotation.is_some() {
                    self.skip("an annotated function", ())?;
                }
                if let Some(Expr::Function {
                    type_annotation: Some(_),
                    ..
                }) = &declarations[0].init
                {
                    self.skip("an annotated function", ())?;
                }
                fns.push((name, params, body, arrow));
                continue;
            }
            let Stmt::FunctionDecl {
                name,
                params,
                body,
                type_annotation,
                return_type_ast,
                span,
                ..
            } = s
            else {
                unreachable!("a group holds definitions");
            };
            if self.modules[self.module]
                .classes
                .contains(&(span.start, span.end))
            {
                return unsupported("a class in a group of definitions that refer to each other");
            }
            if type_annotation.is_some() || return_type_ast.is_some() {
                self.skip("an annotated function", ())?;
            }
            if !self.var_ok {
                return unsupported("a function declaration in a nested block");
            }
            fns.push((name.as_str(), params.as_slice(), &**body, false));
        }
        for (name, ..) in &fns {
            self.unlater(name);
        }
        // The group's functions, the first innermost: `var j` is `fns[j]`.
        // (An arrow function's `this` is its context's.)
        for (name, params, body, arrow) in fns.iter().rev() {
            self.push(Some(name), Kind::FnName);
            if let Some(o) = opt_params(params)? {
                self.opt_fns.insert(self.next_id, o);
            }
            if !arrow && crate::ast::free_idents::mentions_this_in_stmt(body) {
                self.this_users.push(self.next_id);
            }
        }
        let lowered: Result<Vec<String>, Unsupported> = fns
            .iter()
            .map(|(name, params, body, arrow)| {
                self.function_named(Some(name), Kind::FnName, params, body, *arrow)
            })
            .collect();
        let rest = match lowered {
            Ok(_) => self.rest(rest, tail, falls_off),
            Err(_) => Ok(String::new()),
        };
        self.pop(fns.len());
        let (fs, rest) = (lowered?, rest?);
        Ok(format!("(letrec {} {rest})", fs.join(" ")))
    }

    /// Module `k`, with its imports, and those after it.
    fn enter_module(&mut self, k: usize) -> Lowered {
        self.module = k;
        let imports = std::mem::take(&mut self.modules[k].imports);
        let mut pushed = 0;
        for (local, imported) in imports {
            let target = match imported {
                Imported::Name(m, x) => match self.modules[m].table.get(&x) {
                    Some(t) => *t,
                    None => {
                        return unsupported(format!("an import of `{x}`, which isn't exported"))
                    }
                },
                Imported::Namespace(m) => Target::Namespace(m),
            };
            self.push(
                Some(&local),
                match target {
                    Target::Binder(id) => Kind::Alias(id),
                    Target::Namespace(m) => Kind::Namespace(m),
                },
            );
            pushed += 1;
        }
        let stmts = std::mem::take(&mut self.modules[k].stmts);
        self.unassigned = std::mem::take(&mut self.modules[k].unassigned);
        let tail = if k + 1 == self.modules.len() {
            Tail::Program
        } else {
            Tail::Module
        };
        let r = self.block(&stmts, tail);
        self.pop(pushed);
        r
    }

    /// The end of the current module: its exports, then the next module.
    fn next_module(&mut self) -> Lowered {
        let k = self.module;
        for (name, exported) in std::mem::take(&mut self.modules[k].exports) {
            match exported {
                Exported::Local(l) => {
                    let Some(b) = self
                        .scope
                        .iter()
                        .rev()
                        .find(|b| b.module == k && b.name.as_deref() == Some(&*l))
                    else {
                        return unsupported(format!("an export of `{l}`, which isn't declared"));
                    };
                    let t = match b.kind {
                        Kind::Alias(id) => Target::Binder(id),
                        Kind::Namespace(m) => Target::Namespace(m),
                        k if k.bound() => Target::Binder(b.id),
                        _ => return unsupported(format!("an export of `{l}`")),
                    };
                    self.modules[k].table.insert(name, t);
                }
                Exported::From(m, x) => {
                    let Some(t) = self.modules[m].table.get(&x).copied() else {
                        return unsupported(format!("a re-export of `{x}`, which isn't exported"));
                    };
                    self.modules[k].table.insert(name, t);
                }
                Exported::All(m) => {
                    let all: Vec<(String, Target)> = self.modules[m]
                        .table
                        .iter()
                        .filter(|(x, _)| *x != "default")
                        .map(|(x, t)| (x.clone(), *t))
                        .collect();
                    for (x, t) in all {
                        self.modules[k].table.entry(x).or_insert(t);
                    }
                }
                Exported::Namespace(m) => {
                    self.modules[k].table.insert(name, Target::Namespace(m));
                }
            }
        }
        let r = self.enter_module(k + 1);
        self.module = k;
        r
    }

    /// A module's export, `ns.x`, as the binder it is.
    fn namespace_member(&self, m: usize, x: &str) -> Lowered {
        match self.modules[m].table.get(x) {
            Some(Target::Binder(id)) => Ok(format!("(var {})", self.index_of(*id))),
            Some(Target::Namespace(_)) => {
                unsupported("a namespace in a namespace, used as a value")
            }
            None => unsupported(format!("`{x}`, which the module doesn't export")),
        }
    }

    /// The module whose namespace `e` is, if it is one.
    fn namespace(&self, e: &Expr) -> Option<usize> {
        let Expr::Ident { name, .. } = e else {
            return None;
        };
        match self.lookup(name) {
            Ok((_, Kind::Namespace(m))) => Some(m),
            _ => None,
        }
    }

    /// The rest of a list after a declaration: `undefined` if nothing.
    fn rest(&mut self, rest: &[&Stmt], tail: Tail, falls_off: bool) -> Lowered {
        if rest.is_empty() && tail == Tail::Module {
            self.next_module()
        } else if rest.is_empty() {
            Ok("(undef)".to_string())
        } else {
            self.stmts(rest, tail, falls_off)
        }
    }

    /// Remove `name`'s `Later` marker: its declaration is reached.
    fn unlater(&mut self, name: &str) {
        if let Some(i) = self
            .scope
            .iter()
            .rposition(|b| b.kind == Kind::Later && b.name.as_deref() == Some(name))
        {
            self.scope.remove(i);
        }
    }

    fn decls(
        &mut self,
        decls: &[crate::ast::VarDeclarator],
        rest: &[&Stmt],
        tail: Tail,
        falls_off: bool,
    ) -> Lowered {
        let Some((d, more)) = decls.split_first() else {
            return self.rest(rest, tail, falls_off);
        };
        if d.type_ast.is_some() {
            return unsupported("a declared type in the TypeAst channel");
        }
        let mutable = d.kind != VarKind::Const;
        // `let x;`: a cell holding `undefined` until it is assigned, of an
        // optional type (the model's `letOpt`).
        if d.init.is_none()
            && d.kind == VarKind::Let
            && d.type_annotation.is_none()
            && !d.name.starts_with("$destr$")
        {
            self.unlater(&d.name);
            self.push(Some(&d.name), Kind::Mut);
            self.scope.last_mut().expect("pushed").opt = true;
            if let Some(k) = self.iteration.iter().position(|n| *n == d.name) {
                self.iteration.remove(k);
                self.scope.last_mut().expect("pushed").per_iteration = true;
            }
            let body = self.decls(more, rest, tail, falls_off);
            self.pop(1);
            return Ok(format!("(letopt {})", body?));
        }
        let init = match &d.init {
            // `const f = (x) => … f(…) …`: the function's own name, which
            // the model's function binds, is `f`, the `const` it is.
            Some(
                e @ Expr::Function {
                    name: None,
                    params,
                    body,
                    type_annotation: None,
                    arrow,
                    ..
                },
            ) if !mutable
                && d.type_annotation.is_none()
                && crate::ast::free_idents::free_identifiers_in_expr(e).contains(&d.name) =>
            {
                self.function_named(Some(&d.name), Kind::FnName, params, body, *arrow)?
            }
            Some(e) => self.expr(e)?,
            // (inty gives `let x;` a type its later assignments decide.)
            None => self.skip(
                "a declaration without an initialiser",
                "(undef)".to_string(),
            )?,
        };
        let ann = match &d.type_annotation {
            Some(a) => Some(self.annotation(&a.content)?),
            None => None,
        };
        // The sum the binding declares, or an alias's (`const w = v`).
        let sum = match &ann {
            Some(Ann::Mono(t)) => sum_of(t),
            Some(_) => None,
            None => match &d.init {
                // (A read of a `let x;` that may come before its assignment
                // holds a `τ?`.)
                Some(Expr::Ident { name, span }) => self.binder(name).ok().and_then(|(_, b)| {
                    if b.opt && self.unassigned.contains(&(span.start, span.end)) {
                        Some(Sum::Maybe)
                    } else {
                        b.sum
                    }
                }),
                _ => None,
            },
        };
        self.unlater(&d.name);
        self.push_sum(
            Some(&d.name),
            if mutable { Kind::Mut } else { Kind::Const },
            sum,
        );
        if let Some(Ann::Mono(t)) = &ann {
            self.scope.last_mut().expect("pushed").ann = Some(t.clone());
        }
        // A `const` of a function with optional parameters: a call by its
        // name may leave them out (`appopt`).
        if let Some(Expr::Function { params, .. }) = &d.init {
            if !mutable && ann.is_none() {
                if let Some(o) = opt_params(params)? {
                    self.opt_fns.insert(self.next_id, o);
                }
            }
        }
        if let Some(k) = self.iteration.iter().position(|n| *n == d.name) {
            self.iteration.remove(k);
            self.scope.last_mut().expect("pushed").per_iteration = true;
        }
        let body = self.decls(more, rest, tail, falls_off);
        self.pop(1);
        let body = body?;
        Ok(match (ann, mutable) {
            (None, false) => format!("(let {init} {body})"),
            (None, true) => format!("(letmut {init} {body})"),
            (Some(Ann::Mono(t)), false) => format!("(letann {t} {init} {body})"),
            (Some(Ann::Mono(t)), true) => format!("(letmutann {t} {init} {body})"),
            // The model generalises an annotation's scheme over a value only
            // (inty checks the others with flexible variables).
            (Some(Ann::Poly(..)), false)
                if !matches!(d.init, Some(Expr::Function { .. } | Expr::Lit { .. })) =>
            {
                return unsupported("a polymorphic annotation on what isn't a value");
            }
            (Some(Ann::Poly(n, t)), false) => format!("(letpoly {n} {t} {init} {body})"),
            (Some(Ann::Poly(..)), true) => {
                return unsupported("a polymorphic annotation on a `let`");
            }
        })
    }

    fn stmt(&mut self, s: &Stmt, tail: Tail) -> Lowered {
        match s {
            // `x++` and `x--` whose value is dropped: `x = x - -1` (a
            // subtraction, which takes numbers only, as `++` does).
            Stmt::Expr {
                expression:
                    Expr::Unary {
                        op:
                            op @ (UnaryOp::PreInc
                            | UnaryOp::PostInc
                            | UnaryOp::PreDec
                            | UnaryOp::PostDec),
                        argument,
                        ..
                    },
                ..
            } if tail != Tail::Program => {
                let Expr::Ident { name, .. } = &**argument else {
                    return unsupported(format!("the operator {op:?} on what isn't a binding"));
                };
                let one = if matches!(op, UnaryOp::PreInc | UnaryOp::PostInc) {
                    "(neg (num 1 0))"
                } else {
                    "(num 1 0)"
                };
                // (Its read, of a `let x;` too, is after an assignment:
                // inty rejects `x++` on one not yet assigned.)
                let (_, b) = self.binder(name)?;
                self.assign(name, |_, i| {
                    Ok(format!("(minus {} {one})", Self::assigned_read(i, &b)))
                })
            }
            Stmt::Expr { expression, .. } => self.expr(expression),
            Stmt::Block { body, .. } => {
                let var_ok = std::mem::replace(&mut self.var_ok, false);
                let r = self.block(body, tail);
                self.var_ok = var_ok;
                r
            }
            Stmt::Return { .. } if self.depth == 0 => unsupported("`return` outside a function"),
            Stmt::Return { argument, .. } => match argument {
                Some(e) => Ok(format!("(ret {})", self.expr(e)?)),
                None => Ok("(ret (undef))".to_string()),
            },
            Stmt::Throw { argument, .. } => Ok(format!("(throw {})", self.expr(argument)?)),
            Stmt::If {
                test,
                consequent,
                alternate,
                ..
            } => {
                // A function's last `if`: its branches' `return`s are its
                // results (`returns`); anything else's value is dropped.
                self.test(
                    test,
                    |cx| cx.branch(consequent, tail),
                    |cx| match alternate {
                        Some(a) => cx.branch(a, tail),
                        None => Ok("(undef)".to_string()),
                    },
                )
            }
            Stmt::While { test, body, .. } => {
                let c = self.expr(test)?;
                let b = self.branch(body, Tail::Stmt)?;
                Ok(format!("(while {c} {b})"))
            }
            // `for (const x of e) body`: the model's `forOf`, which binds
            // each element afresh, as JavaScript does (a closure in the body
            // sees its own).
            Stmt::ForOf {
                left, right, body, ..
            } => {
                let ForInLhs::VarDecl(name, ann, _, kind) = left else {
                    return unsupported("a `for … of` assigning to an existing variable");
                };
                if ann.is_some() {
                    self.skip("an annotated loop variable", ())?;
                }
                if *kind == VarKind::Var {
                    return unsupported("a `var` in a `for … of` loop");
                }
                let e = self.expr(right)?;
                let mutable = *kind != VarKind::Const;
                self.push(Some(name), if mutable { Kind::Mut } else { Kind::Const });
                let b = self.branch(body, Tail::Stmt);
                self.pop(1);
                Ok(format!(
                    "({} {e} {})",
                    if mutable { "forofmut" } else { "forof" },
                    b?
                ))
            }
            // `for (init; test; update) body` is `{ init; while (test) {
            // body; update } }`, where no `continue` skips the update and
            // no closure sees the `let`s JavaScript binds afresh each
            // iteration.
            Stmt::For {
                init,
                test,
                update,
                body,
                span,
            } => {
                if continues(body) {
                    return unsupported("a `continue` in a `for` loop");
                }
                let test = test.clone().unwrap_or(Expr::Lit {
                    value: Literal::Boolean(true),
                    span: *span,
                });
                let mut each = vec![(**body).clone()];
                if let Some(u) = update {
                    each.push(Stmt::Expr {
                        expression: u.clone(),
                        span: *span,
                    });
                }
                let w = Stmt::While {
                    test,
                    body: Box::new(Stmt::Block {
                        body: each,
                        span: *span,
                    }),
                    span: *span,
                };
                match init {
                    None => self.stmt(&w, Tail::Stmt),
                    Some(ForInit::Expr(e)) => {
                        let e = self.expr(e)?;
                        Ok(format!("(seq {e} {})", self.stmt(&w, Tail::Stmt)?))
                    }
                    Some(ForInit::VarDecl(ds)) => {
                        if ds.iter().any(|d| d.kind == VarKind::Var) {
                            return unsupported("a `var` in a `for` loop");
                        }
                        self.iteration = ds.iter().map(|d| d.name.clone()).collect();
                        let r = self.decls(ds, &[&w], Tail::Stmt, false);
                        self.iteration.clear();
                        r
                    }
                }
            }
            Stmt::Break { label: None, .. } => Ok("(break)".to_string()),
            Stmt::Continue { label: None, .. } => Ok("(continue)".to_string()),
            Stmt::Try {
                block,
                handler,
                finalizer,
                ..
            } => {
                let b = self.branch(block, tail)?;
                let caught = match handler {
                    Some(h) => {
                        self.push(Some(&h.param), Kind::Mut);
                        let body = self.branch(&h.body, tail);
                        self.pop(1);
                        format!("(trycatch {b} {})", body?)
                    }
                    None => b,
                };
                match finalizer {
                    Some(f) => {
                        let f = self.branch(f, Tail::Stmt)?;
                        Ok(format!("(tryfinally {caught} {f})"))
                    }
                    None => Ok(caught),
                }
            }
            Stmt::Var { .. } | Stmt::FunctionDecl { .. } => {
                unsupported("a declaration as a branch")
            }
            _ => unsupported(stmt_name(s)),
        }
    }

    /// A branch of an `if`, a loop's body, a `try` block: a statement,
    /// its declarations scoped to it.
    fn branch(&mut self, s: &Stmt, tail: Tail) -> Lowered {
        let tail = if tail == Tail::Body && !returns(s) {
            Tail::Stmt
        } else {
            tail
        };
        let var_ok = std::mem::replace(&mut self.var_ok, false);
        let r = match s {
            Stmt::Block { body, .. } => self.block(body, tail),
            s => self.block(std::slice::from_ref(s), tail),
        };
        self.var_ok = var_ok;
        r
    }

    /// A test, with what its branches are: a test of a binding for
    /// nothing, of its `typeof` or of its tag takes it apart.
    fn test(
        &mut self,
        test: &Expr,
        yes: impl Fn(&mut Self) -> Lowered,
        no: impl Fn(&mut Self) -> Lowered,
    ) -> Lowered {
        match pattern(test) {
            Some(Pattern::Truthy { name, negated }) => {
                // (A name the program doesn't bind, a builtin's, is tested
                // as any value is.)
                let Ok((i, b)) = self.binder(name) else {
                    return self.plain_test(test, yes, no);
                };
                if b.sum != Some(Sum::Maybe) {
                    return self.plain_test(test, yes, no);
                }
                self.tested(&b);
                // `x ? truthy : falsy` on a sum of nothing is
                // `unwrap x falsy (x' ? truthy : falsy)`: `truthy` sees
                // `x`'s value; `falsy` runs once either way, and sees `x`
                // as it is, as inty's does.
                let (truthy, falsy): (&Branch<Self>, &Branch<Self>) =
                    if negated { (&no, &yes) } else { (&yes, &no) };
                let none = falsy(self)?;
                self.push_sum(Some(name), Kind::Shadow, None);
                let some = truthy(self);
                self.pop(1);
                let some = some?;
                self.push(None, Kind::Const);
                let other = falsy(self);
                self.pop(1);
                Ok(format!(
                    "(unwrap (var {i}) {none} (cond (var 0) {some} {}))",
                    other?
                ))
            }
            Some(Pattern::Nothing { name, negated }) => {
                let (i, b) = self.binder(name)?;
                self.tested(&b);
                // `x != null ? some : none`: `some` sees `x`'s value.
                let (none, some) = if negated {
                    let none = no(self)?;
                    self.push_sum(Some(name), Kind::Shadow, b.sum);
                    let some = yes(self);
                    self.pop(1);
                    (none, some)
                } else {
                    let none = yes(self)?;
                    self.push_sum(Some(name), Kind::Shadow, b.sum);
                    let some = no(self);
                    self.pop(1);
                    (none, some)
                };
                Ok(format!("(unwrap (var {i}) {none} {})", some?))
            }
            Some(Pattern::Typeof { name, tag, negated }) => {
                let (i, b) = self.binder(name)?;
                if b.sum != Some(Sum::Typeof) {
                    // Not a sum: a plain test (`===` on its `typeof`).
                    return self.plain_test(test, yes, no);
                }
                self.tested(&b);
                let (case, rest) = self.split(&b, yes, no, negated)?;
                let tag = tok(tag)?;
                Ok(format!("(typetest (var {i}) s:{tag} {rest} {case})"))
            }
            Some(Pattern::Tag {
                name,
                label,
                tag,
                negated,
            }) => {
                let (i, b) = self.binder(name)?;
                if b.sum != Some(Sum::Variant) {
                    return self.plain_test(test, yes, no);
                }
                self.tested(&b);
                let (label, tag) = (tok(label)?, tok(tag)?);
                let (case, rest) = self.split(&b, yes, no, negated)?;
                Ok(format!(
                    "(casetag (var {i}) s:{label} s:{tag} {rest} {case})"
                ))
            }
            None => self.plain_test(test, yes, no),
        }
    }

    /// A test that takes nothing apart: `?:` on its value.
    fn plain_test(
        &mut self,
        test: &Expr,
        yes: impl FnOnce(&mut Self) -> Lowered,
        no: impl FnOnce(&mut Self) -> Lowered,
    ) -> Lowered {
        let c = self.expr(test)?;
        let t = yes(self)?;
        let e = no(self)?;
        Ok(format!("(cond {c} {t} {e})"))
    }

    /// The branches of a test that takes `name` apart, each seeing it
    /// rebound: the case's, then the rest's.
    fn split(
        &mut self,
        b: &Binder,
        yes: impl FnOnce(&mut Self) -> Lowered,
        no: impl FnOnce(&mut Self) -> Lowered,
        negated: bool,
    ) -> Result<(String, String), Unsupported> {
        self.push_sum(b.name.as_deref(), Kind::Shadow, b.sum);
        let r = (|| {
            let y = yes(self)?;
            let n = no(self)?;
            Ok(if negated { (n, y) } else { (y, n) })
        })();
        self.pop(1);
        r
    }

    fn function(
        &mut self,
        name: Option<&str>,
        params: &[Param],
        body: &Stmt,
        arrow: bool,
    ) -> Lowered {
        self.function_named(name, Kind::Const, params, body, arrow)
    }

    /// A function, its own name bound as `kind`.
    fn function_named(
        &mut self,
        name: Option<&str>,
        kind: Kind,
        params: &[Param],
        body: &Stmt,
        arrow: bool,
    ) -> Lowered {
        self.arrow |= arrow;
        for p in params {
            if !lowerable_param(p) {
                return unsupported("an optional or annotated parameter");
            }
        }
        let opt = opt_params(params)?;
        // An `async` function's body, which the parser hands to
        // `Promise.resolve` in an arrow called at once: the model's
        // `async` function, whose body runs until it awaits.
        let (is_async, body) = crate::ast::pretty::async_body(body);
        if is_async && opt.is_some() {
            return unsupported("an async function with default parameters");
        }
        // inty types that `Promise.resolve` with the standard library's
        // `Promise`: the program is checked with it (`(builtins …)`, which
        // a closed program runs alike).
        self.builtins |= is_async;
        // `this`, the function itself, then the parameters, the first
        // innermost.
        self.push(None, if arrow { Kind::ArrowThis } else { Kind::This });
        self.push(name, kind);
        if let Some(o) = opt {
            self.opt_fns.insert(self.next_id, o);
        }
        self.depth += 1;
        let var_ok = std::mem::replace(&mut self.var_ok, true);
        let sums = std::mem::take(&mut self.param_sums);
        for (i, p) in params.iter().enumerate().rev() {
            self.push_sum(Some(&p.name), Kind::Mut, sums.get(i).copied().flatten());
        }
        let b = match body {
            Stmt::Block { body, .. } if opt.is_some() => self.defaulted(body, params),
            Stmt::Block { body, .. } => self.block(body, Tail::Body),
            // An arrow's expression body.
            Stmt::Return {
                argument: Some(e), ..
            } => self.expr(e),
            s => self.block(std::slice::from_ref(s), Tail::Body),
        };
        self.var_ok = var_ok;
        self.depth -= 1;
        self.pop(params.len() + 2);
        let head = if is_async { "async" } else { "func" };
        Ok(format!("({head} {} {})", params.len(), b?))
    }

    /// A class, from the factory function the parser makes of it: the
    /// model's constructor, `(ctor n (class …))`, whose instance has the
    /// class's fields, set in order (each initialiser seeing the fields
    /// before it, which the parser keeps in locals, `$field$k`), its arrow
    /// fields (functions whose `this` is the instance), and its methods
    /// and getters, on the prototype. A constructor doing more than set
    /// fields, a field set twice, and a base class are left out.
    ///
    /// inty's classes are nominal: an instance is of its class, not of
    /// another class with the same members, nor of a record type. The
    /// instance has, in the model, a method only its class has (on its
    /// prototype, which nothing reads, calls or copies), so its record
    /// type is no other's; reading its members is as before. (A nominal
    /// type only rejects more programs than its record would: the model's
    /// soundness covers it without one.)
    fn class(&mut self, name: &str, params: &[Param], body: &Stmt, at: usize) -> Lowered {
        let Stmt::Block { body: stmts, .. } = body else {
            return unsupported("a class whose constructor isn't a block");
        };
        for p in params {
            if !lowerable_param(p) || p.optional {
                return unsupported("an optional or annotated parameter");
            }
        }
        let Some((
            Stmt::Return {
                argument: Some(Expr::Object { properties, .. }),
                ..
            },
            sets,
        )) = stmts.split_last()
        else {
            return unsupported("a class's constructor");
        };
        // The fields' locals, in the order they are set.
        // (A field's value is checked against its annotation, `/**
        // this.x: T */` on its line or `x: T` in the class's body, as a
        // `const`'s is.)
        let mut locals: Vec<(&str, &Expr, Option<&crate::ast::TypeAnnotation>)> = Vec::new();
        for s in sets {
            match s {
                Stmt::Var {
                    kind: VarKind::Const,
                    declarations,
                    ..
                } if declarations.len() == 1 && declarations[0].name.starts_with("$field$") => {
                    let d = &declarations[0];
                    let Some(init) = &d.init else {
                        return unsupported("a class's constructor");
                    };
                    locals.push((d.name.as_str(), init, d.type_annotation.as_ref()));
                }
                _ => return unsupported("a constructor doing more than set fields"),
            }
        }
        // Each field once, from its local, in the order set.
        let mut fields: Vec<String> = Vec::new();
        let mut members: Vec<&PropDef> = Vec::new();
        for p in properties {
            match p {
                PropDef::Property {
                    key,
                    value: Expr::Ident { name: v, .. },
                    type_annotation,
                    type_ast: None,
                    ..
                } if v.starts_with("$field$") => {
                    let Some(local) = locals.get_mut(fields.len()) else {
                        return unsupported("a field set twice");
                    };
                    if local.0 != v.as_str() {
                        return unsupported("a field set twice");
                    }
                    if let Some(a) = type_annotation {
                        if local.2.is_some() {
                            return unsupported("a field annotated twice");
                        }
                        local.2 = Some(a);
                    }
                    fields.push(key_label(key)?);
                }
                PropDef::Property { .. } => return unsupported("an annotated field"),
                PropDef::Spread { .. } => return unsupported("a class that extends another"),
                PropDef::Setter { .. } => return unsupported("a setter"),
                m => members.push(m),
            }
        }
        if fields.len() != locals.len() {
            return unsupported("a field set twice");
        }
        // The constructor's `this`, the class itself, then its parameters,
        // the first innermost: what each field's initialiser sees, with the
        // fields before it.
        self.push(None, Kind::This);
        self.push(Some(name), Kind::FnName);
        self.depth += 1;
        let var_ok = std::mem::replace(&mut self.var_ok, true);
        for p in params.iter().rev() {
            self.push(Some(&p.name), Kind::Mut);
        }
        let mut out = String::new();
        let mut pushed = 0;
        let mut r = Ok(());
        for (l, (local, init, ann)) in fields.iter().zip(&locals) {
            if crate::ast::free_idents::mentions_this(init) {
                r = unsupported("`this` in a field's initialiser");
                break;
            }
            let ann = match ann.map(|a| self.annotation(&a.content)).transpose() {
                Ok(a) => a,
                Err(e) => {
                    r = Err(e);
                    break;
                }
            };
            let e = self.expr(init).and_then(|e| match ann {
                None => Ok(e),
                Some(Ann::Mono(t)) => Ok(format!("(letann {t} {e} (var 0))")),
                Some(Ann::Poly(..)) => unsupported("a polymorphic annotation on a field"),
            });
            match e {
                Ok(e) => out.push_str(&format!(" (field s:{l} {e})")),
                Err(e) => {
                    r = Err(e);
                    break;
                }
            }
            self.push(Some(local), Kind::Const);
            pushed += 1;
        }
        self.pop(pushed);
        // The members see the constructor's context, not its fields.
        if r.is_ok() {
            for &m in &members {
                let m = match m {
                    PropDef::Method {
                        return_type_ast: Some(_),
                        ..
                    }
                    | PropDef::Method {
                        type_annotation: Some(_),
                        ..
                    } => unsupported("an annotated method"),
                    PropDef::Method {
                        key,
                        params,
                        body,
                        proto,
                        ..
                    } => key_label(key).and_then(|l| {
                        let f = self.function(None, params, body, false)?;
                        Ok(format!(
                            " ({} s:{l} {f})",
                            if *proto { "method" } else { "arrow" }
                        ))
                    }),
                    PropDef::Getter { key, body, .. } => key_label(key).and_then(|l| {
                        let f = self.function(None, &[], body, false)?;
                        Ok(format!(" (getter s:{l} {f})"))
                    }),
                    _ => unreachable!("fields, spreads and setters are above"),
                };
                match m {
                    Ok(m) => out.push_str(&m),
                    Err(e) => {
                        r = Err(e);
                        break;
                    }
                }
            }
        }
        self.var_ok = var_ok;
        self.depth -= 1;
        self.pop(params.len() + 2);
        r?;
        let brand = tok(&format!("$class${name}${at}"))?;
        out.push_str(&format!(" (method s:{brand} (func 0 (undef)))"));
        let mut labels: Vec<String> = fields;
        labels.extend(members.iter().filter_map(|m| match m {
            PropDef::Method { key, .. } | PropDef::Getter { key, .. } => key_label(key).ok(),
            _ => None,
        }));
        labels.push(brand);
        self.defined.extend(labels);
        Ok(format!("(ctor {} (class{out}))", params.len()))
    }

    /// A function's body that starts by taking its optional parameters'
    /// defaults: the parser writes `b = d` as a dead `if (false) { b = d;
    /// }`, which only types `b`; JavaScript gives `b` the default where the
    /// call leaves it out (or passes `undefined`). In the model `b` is a
    /// `σ?` (`appopt` passes `undefined` for it), and the body sees, in its
    /// place, `b` taken apart with `d` for nothing.
    /// The default sees the parameters before `b`: `b` and those after it
    /// are in their dead zone.
    fn defaulted(&mut self, stmts: &[Stmt], params: &[Param]) -> Lowered {
        let Some((k, d)) = stmts.first().and_then(|s| param_default(s, params)) else {
            if stmts.iter().any(|s| param_default(s, params).is_some()) {
                return unsupported("a default after a parameter's pattern");
            }
            return self.block(stmts, Tail::Body);
        };
        let name = &params[k].name;
        let (i, _) = self.binder(name)?;
        for p in &params[k..] {
            self.push(Some(&p.name), Kind::Later);
        }
        let d = self.expr(d);
        self.pop(params.len() - k);
        let d = d?;
        self.push(Some(name), Kind::Mut);
        let rest = self.defaulted(&stmts[1..], params);
        self.pop(1);
        Ok(format!("(letmut (unwrap (var {i}) {d} (var 0)) {})", rest?))
    }

    /// An assignment to the binding `name` of `value`, given `name`'s
    /// index.
    fn assign(&mut self, name: &str, value: impl FnOnce(&mut Self, usize) -> Lowered) -> Lowered {
        // (JavaScript's imports are read-only.)
        if self
            .own(name)
            .is_some_and(|b| matches!(b.kind, Kind::Alias(_) | Kind::Namespace(_)))
        {
            return unsupported("an assignment to an import");
        }
        let (i, b) = self.binder(name)?;
        self.assigned.push(b.id);
        if b.kind == Kind::Shadow {
            return unsupported("an assignment to a binding a test took apart");
        }
        if matches!(b.kind, Kind::FnName | Kind::Member(_)) {
            return unsupported("an assignment to a function declaration's name");
        }
        // (A `let x;`'s: what is stored is a `τ` where a `τ?` is held.)
        let op = if b.opt { "assignopt" } else { "assign" };
        Ok(format!("({op} {i} {})", value(self, i)?))
    }

    /// The value of the variable `i`, the binder `b`, where it is surely
    /// assigned: a `let x;`'s taken apart by a test that can't fail, as
    /// it holds a `τ` there (`(unwrap (var i) (throw (undef)) (var 0))`).
    fn assigned_read(i: usize, b: &Binder) -> String {
        if b.opt {
            format!("(unwrap (var {i}) (throw (undef)) (var 0))")
        } else {
            format!("(var {i})")
        }
    }

    fn exprs(&mut self, es: &[Expr]) -> Lowered {
        let mut out = String::new();
        for e in es {
            out.push(' ');
            out.push_str(&self.expr(e)?);
        }
        Ok(out)
    }

    fn expr(&mut self, e: &Expr) -> Lowered {
        match e {
            Expr::Lit { value, .. } => literal(value),
            Expr::Ident { name, span } => match self.lookup(name) {
                Ok((i, Kind::Member(_))) => Ok(format!("(get (app (var {i})) s:{})", tok(name)?)),
                Ok((_, Kind::Namespace(_))) => unsupported("a module's namespace as a value"),
                // A `let x;`'s read: of `τ?` where it may come before an
                // assignment, of `τ` where it surely doesn't.
                Ok((i, _)) => {
                    let (_, b) = self.binder(name)?;
                    // (A function with optional parameters is called by its
                    // name, `appopt`; as a value, inty takes it at any number
                    // of them, which the model's function types don't say.)
                    if self.opt_fns.contains_key(&b.id) {
                        return unsupported("a function with default parameters used as a value");
                    }
                    if b.opt && !self.unassigned.contains(&(span.start, span.end)) {
                        Ok(Self::assigned_read(i, &b))
                    } else {
                        Ok(format!("(var {i})"))
                    }
                }
                Err(_) if name == "undefined" => Ok("(undef)".to_string()),
                // A name the program doesn't bind but the standard library
                // declares: a typed assumption, past the builtins
                // (`(declared …)`).
                Err(why) if why.ends_with("isn't bound in the program") => {
                    match declaration(name) {
                        Some(Ok(scheme)) => Ok(format!("(var {})", self.assume(name, scheme))),
                        Some(Err(w)) => {
                            self.skip(format!("`{name}`, declared with {w}"), "(undef)".into())
                        }
                        None => self.skip(format!("{why} (nor declared)"), "(undef)".into()),
                    }
                }
                Err(why) => self.skip(why, "(undef)".to_string()),
            },
            Expr::This { .. } => self.this(),
            // `[a, ...b, c]`: the model's array of the elements before the
            // first spread, then each spread array or run of elements
            // joined on (`concat`), left to right, as JavaScript makes it
            // (a leading spread joins onto `[]`, so a spread of what isn't
            // an array has no array type in the model).
            Expr::Array { elements, .. }
                if elements
                    .iter()
                    .any(|e| matches!(e, Some(Expr::Spread { .. }))) =>
            {
                let mut acc: Option<String> = None;
                let mut run: Vec<String> = Vec::new();
                for el in elements {
                    match el {
                        Some(Expr::Spread { argument, .. }) => {
                            let base = match (acc.take(), run.is_empty()) {
                                (None, true) => "(arr)".to_string(),
                                (None, false) => format!("(arr {})", run.join(" ")),
                                (Some(a), true) => a,
                                (Some(a), false) => {
                                    format!("(mcall {a} s:concat/1 (arr {}))", run.join(" "))
                                }
                            };
                            run.clear();
                            acc = Some(format!(
                                "(mcall {base} s:concat/1 {})",
                                self.expr(argument)?
                            ));
                        }
                        Some(e) => run.push(self.expr(e)?),
                        None => return unsupported("an array hole"),
                    }
                }
                self.natives.push("concat".into());
                let acc = acc.expect("a spread");
                Ok(if run.is_empty() {
                    acc
                } else {
                    format!("(mcall {acc} s:concat/1 (arr {}))", run.join(" "))
                })
            }
            Expr::Array { elements, .. } => {
                let mut out = String::from("(arr");
                for el in elements {
                    match el {
                        Some(Expr::Spread { .. }) => unreachable!("a spread is above"),
                        Some(e) => {
                            out.push(' ');
                            out.push_str(&self.expr(e)?);
                        }
                        None => return unsupported("an array hole"),
                    }
                }
                out.push(')');
                Ok(out)
            }
            Expr::Object { properties, .. } => self.object(properties),
            Expr::Function {
                name,
                params,
                body,
                type_annotation,
                arrow,
                ..
            } => {
                if type_annotation.is_some() {
                    self.skip("an annotated function", ())?;
                }
                self.function(name.as_deref(), params, body, *arrow)
            }
            // `ns.x`, of a module's namespace: its export `x`, a new
            // instance of its scheme at each use.
            Expr::Member {
                object, property, ..
            } if self.namespace(object).is_some() => {
                self.namespace_member(self.namespace(object).expect("a namespace"), property)
            }
            // `Math.PI`, the number.
            Expr::Member {
                object, property, ..
            } if property == "PI" && self.global(object, "Math") => {
                // (A builtin of inty's standard library, which checks it.)
                self.builtins = true;
                Ok("(num 3141592653589793 15)".into())
            }
            Expr::Member {
                object,
                property,
                span,
            } => {
                self.read.push(property.clone());
                let property = tok(property)?;
                // A read of a field that may be left out: `T | Undefined`.
                let form = if self.modules[self.module]
                    .optional_reads
                    .contains(&(span.start, span.end))
                {
                    "getopt"
                } else {
                    "get"
                };
                Ok(format!("({form} {} s:{property})", self.expr(object)?))
            }
            Expr::ComputedMember { property, .. }
                if matches!(
                    **property,
                    Expr::Lit {
                        value: Literal::String(_),
                        ..
                    }
                ) =>
            {
                unsupported("a property read by a string index")
            }
            Expr::ComputedMember {
                object, property, ..
            } => Ok(format!(
                "(index {} {})",
                self.expr(object)?,
                self.expr(property)?
            )),
            Expr::Call {
                callee,
                arguments,
                keywords,
                ..
            } => {
                if !keywords.is_empty() {
                    return unsupported("keyword arguments");
                }
                if arguments.iter().any(|a| matches!(a, Expr::Spread { .. })) {
                    return unsupported("a spread argument");
                }
                // An `async` body's `return e`, marked by the parser: the
                // model's `return` from an `async` body adopts a promise.
                if let ([a], Expr::Ident { name, .. }) = (arguments.as_slice(), &**callee) {
                    if name == crate::types::ASYNC_RETURN {
                        return self.expr(a);
                    }
                }
                match &**callee {
                    // `Math.floor(x)` and the others the model has, and
                    // `Boolean(x)`: its builtins' variables. (`Math.max`
                    // and `Math.min` of more than two numbers, their folds.)
                    Expr::Member {
                        object, property, ..
                    } if self.global(object, "Math")
                        && arguments.len() == 1
                        && MATH1.iter().any(|(m, _)| m == property) =>
                    {
                        let k = MATH1.iter().find(|(m, _)| m == property).expect("one").1;
                        let x = self.expr(&arguments[0])?;
                        Ok(format!("(app (var {}) {x})", self.builtin(k)))
                    }
                    Expr::Member {
                        object, property, ..
                    } if self.global(object, "Math")
                        && arguments.len() >= 2
                        && MATH2.iter().any(|(m, _)| m == property) =>
                    {
                        let k = MATH2.iter().find(|(m, _)| m == property).expect("one").1;
                        let mut acc = self.expr(&arguments[0])?;
                        for a in &arguments[1..] {
                            let a = self.expr(a)?;
                            acc = format!("(app (var {}) {acc} {a})", self.builtin(k));
                        }
                        Ok(acc)
                    }
                    // A call of a function with optional parameters: those
                    // left out get `undefined`.
                    Expr::Ident { name, .. }
                        if self
                            .binder(name)
                            .is_ok_and(|(_, b)| self.opt_fns.contains_key(&b.id)) =>
                    {
                        let (i, b) = self.binder(name)?;
                        let (r, n) = self.opt_fns[&b.id];
                        Ok(format!(
                            "(appopt {r} {n} (var {i}){})",
                            self.exprs(arguments)?
                        ))
                    }
                    Expr::Ident { name, .. }
                        if name == "Boolean"
                            && arguments.len() == 1
                            && self.lookup_program("Boolean").is_err() =>
                    {
                        let x = self.expr(&arguments[0])?;
                        Ok(format!("(app (var {}) {x})", self.builtin(0)))
                    }
                    // (Its `this` is the namespace, which the model has no
                    // value for: a function using it is left out.)
                    Expr::Member {
                        object, property, ..
                    } if self.namespace(object).is_some() => {
                        let m = self.namespace(object).expect("a namespace");
                        if let Some(Target::Binder(id)) = self.modules[m].table.get(property) {
                            if self.this_users.contains(id) {
                                return unsupported(
                                    "a call through a namespace of a function using `this`",
                                );
                            }
                        }
                        Ok(format!(
                            "(app {}{})",
                            self.namespace_member(m, property)?,
                            self.exprs(arguments)?
                        ))
                    }
                    // A method of a declared global (`JSON.parse(s)`): a
                    // typed assumption of its own, the function bound to the
                    // global, as JavaScript calls it (its `this` is the
                    // global), of the member's declared type.
                    Expr::Member {
                        object, property, ..
                    } if self
                        .declared_method(object, property, arguments.len())
                        .is_some() =>
                    {
                        let k = self
                            .declared_method(object, property, arguments.len())
                            .expect("a declared method")?;
                        Ok(format!("(app (var {k}){})", self.exprs(arguments)?))
                    }
                    // A call of a declared global (`String(x)`, `parseInt(s)`):
                    // a typed assumption of its own, the global's call at
                    // this number of arguments, of its declared signature.
                    Expr::Ident { name, .. }
                        if self.declared_call(name, arguments.len()).is_some() =>
                    {
                        let k = self
                            .declared_call(name, arguments.len())
                            .expect("a declared call")?;
                        Ok(format!("(app (var {k}){})", self.exprs(arguments)?))
                    }
                    // A string's or an array's method: the model's native of
                    // that name and number of arguments (`lean/Inty/Classes.lean`,
                    // `stringMethod`, `arrayMethod`).
                    Expr::Member {
                        object, property, ..
                    } if NATIVE_METHODS.iter().any(|(m, _)| m == property) => {
                        let n = arguments.len();
                        if !NATIVE_METHODS.contains(&(property.as_str(), n)) {
                            return unsupported(format!("`{property}` with {n} arguments"));
                        }
                        self.natives.push(property.clone());
                        Ok(format!(
                            "(mcall {} s:{}/{n}{})",
                            self.expr(object)?,
                            tok(property)?,
                            self.exprs(arguments)?
                        ))
                    }
                    // `xs.map(f)`, `xs.filter(f)`, …: the builtin of that
                    // name (`ITERATIONS`), the model's variable past the
                    // program's binders, applied to the array and the
                    // callback. Noted as a native, so a program whose own
                    // objects have a member of that name is left out (which
                    // one a call means would depend on the receiver's type).
                    Expr::Member {
                        object, property, ..
                    } if arguments.len() == 1 && ITERATIONS.iter().any(|(m, _)| m == property) => {
                        let k = ITERATIONS
                            .iter()
                            .find(|(m, _)| m == property)
                            .map(|(_, k)| *k)
                            .expect("an iteration");
                        if let Expr::Function { params, .. } = &arguments[0] {
                            if params.len() != 1 {
                                return unsupported(format!(
                                    "`{property}` with a callback of {} parameters",
                                    params.len()
                                ));
                            }
                        }
                        self.natives.push(property.clone());
                        let array = self.expr(object)?;
                        let callback = self.expr(&arguments[0])?;
                        Ok(format!(
                            "(app (var {}) {array} {callback})",
                            self.builtin(k)
                        ))
                    }
                    Expr::Member {
                        object, property, ..
                    } => {
                        self.read.push(property.clone());
                        let property = tok(property)?;
                        Ok(format!(
                            "(mcall {} s:{property}{})",
                            self.expr(object)?,
                            self.exprs(arguments)?
                        ))
                    }
                    Expr::ComputedMember { .. } => unsupported("a call of a computed member"),
                    f => {
                        let f_wire = self.expr(f)?;
                        let params = self.annotated_params(f);
                        let mut out = format!("(app {f_wire}");
                        for (i, a) in arguments.iter().enumerate() {
                            let a = self.expr(a)?;
                            out.push(' ');
                            // An argument checked against its parameter's
                            // type, as inty checks it, where that injects a
                            // case into a sum or a string into a literal
                            // type: `let x: T = a; x`, the same value.
                            match params.as_ref().and_then(|ps| ps.get(i)) {
                                Some(t) if sum_of(t).is_some() || t.starts_with("(strlit") => {
                                    out.push_str(&format!("(letann {t} {a} (var 0))"))
                                }
                                _ => out.push_str(&a),
                            }
                        }
                        out.push(')');
                        Ok(out)
                    }
                }
            }
            // `new G(args)` of a declared constructor (`new Error(m)`, `new
            // Set()`): a typed assumption of its own, what `new` of it at
            // this number of arguments makes, of its declared signature, as
            // inty types it.
            Expr::New {
                callee, arguments, ..
            } if matches!(&**callee, Expr::Ident { name, .. }
                if self.unbound(name) && declaration_call(name, None, arguments.len()).is_some()) =>
            {
                let Expr::Ident { name, .. } = &**callee else {
                    unreachable!("a declared constructor");
                };
                let n = arguments.len();
                let k = match declaration_call(name, None, n).expect("declared") {
                    Ok(scheme) => self.assume(&format!("new {name}/{n}"), scheme),
                    Err(why) => return unsupported(format!("`new {name}`, declared with {why}")),
                };
                Ok(format!("(app (var {k}){})", self.exprs(arguments)?))
            }
            Expr::New {
                callee, arguments, ..
            } => {
                self.new = true;
                Ok(format!(
                    "(new {}{})",
                    self.expr(callee)?,
                    self.exprs(arguments)?
                ))
            }
            Expr::Unary { op, argument, .. } => match op {
                UnaryOp::Neg => Ok(format!("(neg {})", self.expr(argument)?)),
                UnaryOp::Not => Ok(format!("(not {})", self.expr(argument)?)),
                UnaryOp::Typeof => Ok(format!("(typeof {})", self.expr(argument)?)),
                UnaryOp::Void => match &**argument {
                    Expr::Lit { .. } => Ok("(undef)".to_string()),
                    a => Ok(format!("(seq {} (undef))", self.expr(a)?)),
                },
                // What `stmts` doesn't take out, as the first thing its
                // statement evaluates (`await_first`).
                UnaryOp::Await => {
                    if self.collected.is_some() {
                        self.expr(argument)?;
                    }
                    self.skip(
                        "an `await` the model can't take out of its statement",
                        "(undef)".to_string(),
                    )
                }
                op => {
                    // (Its operand, only for what else keeps it out.)
                    if self.collected.is_some() {
                        self.expr(argument)?;
                    }
                    self.skip(format!("the operator {op:?}"), "(undef)".to_string())
                }
            },
            Expr::Binary {
                op, left, right, ..
            } => match op {
                BinOp::Add => Ok(format!("(plus {} {})", self.expr(left)?, self.expr(right)?)),
                BinOp::Sub => Ok(format!(
                    "(minus {} {})",
                    self.expr(left)?,
                    self.expr(right)?
                )),
                BinOp::Mul
                | BinOp::Div
                | BinOp::Mod
                | BinOp::Lt
                | BinOp::LtEq
                | BinOp::Gt
                | BinOp::GtEq
                | BinOp::EqEqEq
                | BinOp::NotEqEq => {
                    let form = match op {
                        BinOp::Mul => "times",
                        BinOp::Div => "div",
                        BinOp::Mod => "mod",
                        BinOp::Lt => "lt",
                        BinOp::LtEq => "le",
                        BinOp::Gt => "gt",
                        BinOp::GtEq => "ge",
                        BinOp::EqEqEq => "eq",
                        _ => "ne",
                    };
                    Ok(format!(
                        "({form} {} {})",
                        self.expr(left)?,
                        self.expr(right)?
                    ))
                }
                // A test on the left (a boolean): `a && b` is `a ? b : false`,
                // so `b` sees what `a` takes apart.
                BinOp::And | BinOp::Or
                    if matches!(pattern(left), Some(p) if !matches!(p, Pattern::Truthy { .. }))
                        && boolean(right) =>
                {
                    if *op == BinOp::And {
                        self.test(left, |cx| cx.expr(right), |_| Ok("(bool false)".into()))
                    } else {
                        self.test(left, |_| Ok("(bool true)".into()), |cx| cx.expr(right))
                    }
                }
                // Otherwise `const t = a; t ? b : t` (`t ? t : b` for `||`),
                // whose branches have one type, or an expected type pushed
                // into each; inty's union of two known types (`c && obj`)
                // is a join the model leaves out on purpose (lean/GAPS.md).
                BinOp::And | BinOp::Or => {
                    let a = self.expr(left)?;
                    self.push(None, Kind::Const);
                    let b = self.expr(right);
                    self.pop(1);
                    let b = b?;
                    Ok(if *op == BinOp::And {
                        format!("(let {a} (cond (var 0) {b} (var 0)))")
                    } else {
                        format!("(let {a} (cond (var 0) (var 0) {b}))")
                    })
                }
                op => {
                    if self.collected.is_some() {
                        self.expr(left)?;
                        self.expr(right)?;
                    }
                    self.skip(format!("the operator {op:?}"), "(undef)".to_string())
                }
            },
            // `x += e` is `x = x + e`, and so on, for a binding.
            Expr::Assign {
                op, left, right, ..
            } if *op != AssignOp::Assign => {
                let form = match op {
                    AssignOp::AddAssign => "plus",
                    AssignOp::SubAssign => "minus",
                    AssignOp::MulAssign => "times",
                    AssignOp::DivAssign => "div",
                    AssignOp::ModAssign => "mod",
                    op => return unsupported(format!("the assignment {op:?}")),
                };
                let Expr::Ident { name, .. } = &**left else {
                    return unsupported(format!("the assignment {op:?} to what isn't a binding"));
                };
                self.assign(name, |cx, i| {
                    Ok(format!("({form} (var {i}) {})", cx.expr(right)?))
                })
            }
            Expr::Assign { left, right, .. } => match &**left {
                Expr::Ident { name, .. } => self.assign(name, |cx, _| cx.expr(right)),
                Expr::Member {
                    object, property, ..
                } => {
                    self.defined.push(property.clone());
                    let property = tok(property)?;
                    Ok(format!(
                        "(set {} s:{property} {})",
                        self.expr(object)?,
                        self.expr(right)?
                    ))
                }
                Expr::ComputedMember {
                    object, property, ..
                } => Ok(format!(
                    "(setindex {} {} {})",
                    self.expr(object)?,
                    self.expr(property)?,
                    self.expr(right)?
                )),
                _ => unsupported("a destructuring assignment"),
            },
            Expr::Conditional {
                test,
                consequent,
                alternate,
                ..
            } => self.test(test, |cx| cx.expr(consequent), |cx| cx.expr(alternate)),
            Expr::Sequence { expressions, .. } => {
                let (last, init) = expressions
                    .split_last()
                    .ok_or_else(|| "an empty sequence".to_string())?;
                let mut out = self.expr(last)?;
                for e in init.iter().rev() {
                    out = format!("(seq {} {out})", self.expr(e)?);
                }
                Ok(out)
            }
            Expr::OptionalChain { segments, .. } => {
                if segments.iter().any(|s| match s {
                    ChainSegment::Member { optional, .. }
                    | ChainSegment::Computed { optional, .. }
                    | ChainSegment::Call { optional, .. } => *optional,
                }) {
                    unsupported("`?.`")
                } else {
                    unsupported("a call chain")
                }
            }
            Expr::Tuple { .. } => unsupported("a tuple"),
            Expr::NewTarget { .. } => unsupported("`new.target`"),
            // `a ?? b` is `unwrap a b x`: `a`'s value if it isn't nothing,
            // else `b`'s.
            Expr::NullishCoalesce { left, right, .. } => {
                let a = self.expr(left)?;
                let b = self.expr(right)?;
                Ok(format!("(unwrap {a} {b} (var 0))"))
            }
            Expr::Spread { .. } => unsupported("a spread"),
            // `const [h, ...rest] = xs`: `rest` is `xs.slice(skip)`, as
            // JavaScript's iterator gives an array's elements past those
            // taken (inty types the source an array).
            Expr::RestArray { source, skip, .. } => {
                self.natives.push("slice".into());
                Ok(format!(
                    "(mcall {} s:slice/1 (num {skip} 0))",
                    self.expr(source)?
                ))
            }
            // (An object less some keys, which the model can't make.)
            Expr::RestRow { .. } => unsupported("an object rest pattern"),
            // `` `q₀${e₀}q₁…` ``: each part joined in turn, a substitution
            // converted as it is reached (the model's `strcat`).
            Expr::TemplateLiteral {
                quasis,
                expressions,
                ..
            } => {
                let mut out = format!("(str s:{})", tok(&quasis[0])?);
                for (e, q) in expressions.iter().zip(&quasis[1..]) {
                    out = format!("(strcat {out} {})", self.expr(e)?);
                    if !q.is_empty() {
                        out = format!("(strcat {out} (str s:{}))", tok(q)?);
                    }
                }
                Ok(out)
            }
        }
    }

    /// An object literal: its runs of fields between spreads are literals,
    /// spread left to right (`{a: 1, ...o}` is `{...{a: 1}, ...o}`).
    fn object(&mut self, props: &[PropDef]) -> Lowered {
        // A getter or a method beside a spread would be lowered into an
        // operand of the spread: a getter would run there, with the
        // operand as `this`, and a method's `this` would be the operand's
        // type.
        if props.iter().any(|p| matches!(p, PropDef::Spread { .. }))
            && props
                .iter()
                .any(|p| matches!(p, PropDef::Getter { .. } | PropDef::Method { .. }))
        {
            return unsupported("a getter or a method in a literal with a spread");
        }
        let mut parts: Vec<String> = Vec::new();
        let mut run: Vec<String> = Vec::new();
        let mut labels: Vec<String> = Vec::new();
        let mut spread = false;
        for p in props {
            match p {
                PropDef::Property {
                    key,
                    value,
                    type_annotation,
                    type_ast,
                    ..
                } => {
                    if type_annotation.is_some() || type_ast.is_some() {
                        return unsupported("an annotated field");
                    }
                    let l = key_label(key)?;
                    labels.push(l.clone());
                    run.push(format!(" (field s:{l} {})", self.expr(value)?));
                }
                PropDef::Method {
                    key,
                    params,
                    body,
                    return_type_ast,
                    proto: false,
                    ..
                } => {
                    if return_type_ast.is_some() {
                        return unsupported("an annotated method");
                    }
                    let l = key_label(key)?;
                    labels.push(l.clone());
                    let f = self.function(None, params, body, false)?;
                    run.push(format!(" (method s:{l} {f})"));
                }
                PropDef::Getter {
                    key,
                    body,
                    proto: false,
                    ..
                } => {
                    let l = key_label(key)?;
                    labels.push(l.clone());
                    let f = self.function(None, &[], body, false)?;
                    run.push(format!(" (getter s:{l} {f})"));
                }
                PropDef::Spread { argument, .. } => {
                    spread = true;
                    if !run.is_empty() {
                        parts.push(format!("(obj{})", run.concat()));
                        run.clear();
                    }
                    parts.push(self.expr(argument)?);
                }
                PropDef::Setter { .. } => return unsupported("a setter"),
                PropDef::Method { .. } | PropDef::Getter { .. } => {
                    return unsupported("a class member");
                }
            }
        }
        self.defined.extend(labels.iter().cloned());
        let mut sorted = labels.clone();
        sorted.sort();
        sorted.dedup();
        if sorted.len() != labels.len() {
            return unsupported("a label written twice in a literal");
        }
        if !spread {
            return Ok(format!("(obj{})", run.concat()));
        }
        if !run.is_empty() {
            parts.push(format!("(obj{})", run.concat()));
        }
        let mut parts = parts.into_iter();
        let first = parts.next().expect("a spread");
        let mut out = match parts.next() {
            Some(second) => format!("(spread {first} {second})"),
            None => format!("(spread {first} (obj))"),
        };
        for p in parts {
            out = format!("(spread {out} {p})");
        }
        Ok(out)
    }
}

/// A block with its definitions in an order the model takes, each after
/// the declarations it refers to: the model has no forward reference.
///
/// A definition makes a function and runs nothing: a function
/// declaration, or a `const` whose initialiser is a function literal
/// (`const_definition`). A function declaration may go anywhere before its
/// first use, as JavaScript initialises it on entry to the block. A
/// `const` definition stays within its run, between the statements that
/// evaluate something around it: in that run nothing runs, so no read can
/// see the order the run's functions were made in, and moving it is
/// invisible. The other statements keep their order. A use of a name
/// before its definition that something runs (`f(); const g = …;`, `f`
/// calling `g`: a `ReferenceError` in JavaScript) leaves no order, and the
/// block is left as it is (and out of the model, by `Later`).
///
/// Definitions reaching each other through the ones they mention are a
/// group, moved as one (the model's `letrec`), and returned beside the
/// block; the groups are placed in the order of what they mention, as
/// inty generalises a block's strongly connected components.
fn hoist<'s>(
    stmts: Vec<&'s Stmt>,
    classes: &crate::fxhash::HashSet<(usize, usize)>,
) -> (Vec<&'s Stmt>, Vec<(*const Stmt, usize)>) {
    let n = stmts.len();
    // (A class, which the parser makes a function declaration of, isn't
    // hoisted: inty types it where it stands, with the facts that hold
    // there, so it keeps its place, as any other statement does.)
    let is_class = |s: &Stmt| matches!(s, Stmt::FunctionDecl { span, .. } if classes.contains(&(span.start, span.end)));
    let is_fn = |s: &Stmt| {
        !is_class(s) && (matches!(s, Stmt::FunctionDecl { .. }) || const_definition(s).is_some())
    };
    let is_decl = |s: &Stmt| !is_class(s) && matches!(s, Stmt::FunctionDecl { .. });
    let declares: Vec<Vec<String>> = stmts.iter().map(|s| declared(s)).collect();
    // `after[j]`: the statements `j` must follow.
    let mut after: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (j, s) in stmts.iter().enumerate() {
        let free = crate::ast::free_idents::free_identifiers_in_stmt(s);
        for (i, names) in declares.iter().enumerate() {
            if i != j && names.iter().any(|d| free.contains(d)) {
                after[j].push(i);
            }
        }
        // Statements other than definitions keep their order; a `const`
        // definition stays between the two around it.
        if !is_decl(s) {
            if let Some(i) = (0..j).rev().find(|&i| !is_fn(stmts[i])) {
                after[j].push(i);
            }
        }
        if !is_fn(s) {
            for i in (0..j).rev().take_while(|&i| is_fn(stmts[i])) {
                if !is_decl(stmts[i]) {
                    after[j].push(i);
                }
            }
        }
    }
    // Functions that reach each other through the functions they call are
    // one group, placed as one: `unit[j]` is the first of `j`'s.
    let fns: Vec<usize> = (0..n).filter(|&j| is_fn(stmts[j])).collect();
    let mut reach = vec![vec![false; n]; n];
    for &j in &fns {
        for &i in &after[j] {
            reach[j][i] = is_fn(stmts[i]);
        }
    }
    for &k in &fns {
        for &a in &fns {
            if reach[a][k] {
                for &b in &fns {
                    reach[a][b] |= reach[k][b];
                }
            }
        }
    }
    let unit: Vec<usize> = (0..n)
        .map(|j| {
            if is_fn(stmts[j]) {
                fns.iter()
                    .copied()
                    .find(|&i| i == j || (reach[i][j] && reach[j][i]))
                    .expect("j itself")
            } else {
                j
            }
        })
        .collect();
    let members = |u: usize| -> Vec<usize> { (0..n).filter(|&j| unit[j] == u).collect() };
    let mut out = Vec::with_capacity(n);
    let mut groups = Vec::new();
    let mut placed = vec![false; n];
    while out.len() < n {
        // The first unit whose predecessors are all placed, a definition
        // first: it makes a function and runs nothing, so it goes as early
        // as it may, and a program's last value isn't a definition's (whose
        // completion is empty in JavaScript).
        let ready = |u: usize| {
            unit[u] == u
                && !placed[u]
                && members(u)
                    .iter()
                    .all(|&j| after[j].iter().all(|&i| unit[i] == u || placed[i]))
        };
        let Some(u) = (0..n)
            .find(|&u| ready(u) && is_fn(stmts[u]))
            .or_else(|| (0..n).find(|&u| ready(u)))
        else {
            return (stmts, Vec::new());
        };
        let ms = members(u);
        if ms.len() > 1 {
            groups.push((stmts[u] as *const Stmt, ms.len()));
        }
        for j in ms {
            placed[j] = true;
            out.push(stmts[j]);
        }
    }
    (out, groups)
}

/// Whether `e` is a boolean whatever its operands: a test, a comparison,
/// `!`, a boolean literal, or `&&`/`||` of those.
fn boolean(e: &Expr) -> bool {
    match e {
        Expr::Lit {
            value: Literal::Boolean(_),
            ..
        } => true,
        Expr::Unary {
            op: UnaryOp::Not, ..
        } => true,
        Expr::Binary {
            op, left, right, ..
        } => match op {
            BinOp::Lt
            | BinOp::LtEq
            | BinOp::Gt
            | BinOp::GtEq
            | BinOp::EqEq
            | BinOp::NotEq
            | BinOp::EqEqEq
            | BinOp::NotEqEq => true,
            BinOp::And | BinOp::Or => boolean(left) && boolean(right),
            _ => false,
        },
        _ => false,
    }
}

/// Whether a statement always leaves the statements after it: it
/// returns, throws, breaks or continues on every path (as inty's
/// `always_exits` reads it).
fn exits(s: &Stmt) -> bool {
    match s {
        Stmt::Return { .. } | Stmt::Throw { .. } | Stmt::Break { .. } | Stmt::Continue { .. } => {
            true
        }
        Stmt::Block { body, .. } => body.iter().any(exits),
        Stmt::If {
            consequent,
            alternate: Some(alt),
            ..
        } => exits(consequent) && exits(alt),
        _ => false,
    }
}

/// Whether a loop's body has a `continue` of that loop.
fn continues(s: &Stmt) -> bool {
    match s {
        Stmt::Continue { .. } => true,
        Stmt::Block { body, .. } => body.iter().any(continues),
        Stmt::If {
            consequent,
            alternate,
            ..
        } => continues(consequent) || alternate.as_deref().is_some_and(continues),
        Stmt::Try {
            block,
            handler,
            finalizer,
            ..
        } => {
            continues(block)
                || handler.as_ref().is_some_and(|h| continues(&h.body))
                || finalizer.as_deref().is_some_and(continues)
        }
        Stmt::Switch { cases, .. } => cases.iter().any(|c| c.consequent.iter().any(continues)),
        Stmt::Labeled { body, .. } => continues(body),
        _ => false,
    }
}

/// The names a statement declares in its block.
/// A `const` definition, `const f = (…) => …` or `const f = function (…)
/// {…}`: one binding, of an anonymous function literal, which makes a
/// function and runs nothing. Its name, parameters, body and whether it is
/// an arrow function.
fn const_definition(s: &Stmt) -> Option<(&str, &[Param], &Stmt, bool)> {
    let Stmt::Var {
        kind: VarKind::Const,
        declarations,
        ..
    } = s
    else {
        return None;
    };
    let [d] = declarations.as_slice() else {
        return None;
    };
    match &d.init {
        Some(Expr::Function {
            name: None,
            params,
            body,
            arrow,
            ..
        }) if d.type_ast.is_none() => Some((&d.name, params, body, *arrow)),
        _ => None,
    }
}

fn declared(s: &Stmt) -> Vec<String> {
    match s {
        Stmt::Var { declarations, .. } => declarations.iter().map(|d| d.name.clone()).collect(),
        Stmt::FunctionDecl { name, .. } => vec![name.clone()],
        _ => Vec::new(),
    }
}

/// Whether every path through `s` returns or throws: a function's body
/// ending in it doesn't fall off its end.
fn returns(s: &Stmt) -> bool {
    match s {
        Stmt::Return { .. } | Stmt::Throw { .. } => true,
        Stmt::Block { body, .. } => body
            .iter()
            .rfind(|s| !matches!(s, Stmt::Empty { .. }))
            .is_some_and(returns),
        Stmt::If {
            consequent,
            alternate: Some(a),
            ..
        } => returns(consequent) && returns(a),
        Stmt::Try {
            block,
            handler,
            finalizer,
            ..
        } => {
            finalizer.as_deref().is_some_and(returns)
                || (returns(block) && handler.as_ref().is_none_or(|h| returns(&h.body)))
        }
        _ => false,
    }
}

/// The statement `s` with the `await` it evaluates first replaced by the
/// variable `name`, and what that `await` awaits; `None` if it evaluates
/// something else first (a call, a read of a variable another job could
/// assign while it waits), or has no `await` outside a nested function.
fn await_first(s: &Stmt, name: &str) -> Option<(Expr, Stmt)> {
    let first = match s {
        Stmt::Expr { expression: e, .. }
        | Stmt::Return {
            argument: Some(e), ..
        }
        | Stmt::Throw { argument: e, .. }
        | Stmt::If { test: e, .. }
        | Stmt::ForOf { right: e, .. } => e,
        Stmt::Var { declarations, .. } => declarations.first()?.init.as_ref()?,
        _ => return None,
    };
    if !leads_with_await(first) {
        return None;
    }
    let mut s = s.clone();
    let first = match &mut s {
        Stmt::Expr { expression: e, .. }
        | Stmt::Return {
            argument: Some(e), ..
        }
        | Stmt::Throw { argument: e, .. }
        | Stmt::If { test: e, .. }
        | Stmt::ForOf { right: e, .. } => e,
        Stmt::Var { declarations, .. } => declarations[0].init.as_mut()?,
        _ => return None,
    };
    let awaited = take_await(first, name)?;
    Some((awaited, s))
}

/// Whether evaluating `e` reaches an `await` before anything with an
/// effect: only literals and what earlier `await`s gave come before it.
fn leads_with_await(e: &Expr) -> bool {
    let seq = |es: &[&Expr]| {
        for e in es {
            if leads_with_await(e) {
                return true;
            }
            if !inert(e) {
                return false;
            }
        }
        false
    };
    match e {
        Expr::Unary {
            op: UnaryOp::Await, ..
        } => true,
        Expr::Unary {
            op: UnaryOp::Neg | UnaryOp::Not | UnaryOp::Typeof | UnaryOp::Void,
            argument,
            ..
        } => leads_with_await(argument),
        Expr::Binary { left, right, .. } => seq(&[left, right]),
        Expr::ComputedMember {
            object, property, ..
        } => seq(&[object, property]),
        Expr::Member { object, .. } => leads_with_await(object),
        Expr::Call {
            callee, arguments, ..
        } if is_async_return(callee) => arguments.first().is_some_and(leads_with_await),
        Expr::Call {
            callee, arguments, ..
        } => {
            let mut es: Vec<&Expr> = vec![callee];
            es.extend(arguments.iter());
            seq(&es)
        }
        Expr::Array { elements, .. } => {
            let es: Option<Vec<&Expr>> = elements.iter().map(|e| e.as_ref()).collect();
            es.is_some_and(|es| seq(&es))
        }
        Expr::Assign {
            op: AssignOp::Assign,
            left,
            right,
            ..
        } if matches!(**left, Expr::Ident { .. }) => leads_with_await(right),
        Expr::Conditional { test, .. } => leads_with_await(test),
        Expr::NullishCoalesce { left, .. } => leads_with_await(left),
        _ => false,
    }
}

/// What evaluates to the same value whenever it is evaluated: a literal,
/// or what an earlier `await` gave (`await_first`'s variable).
fn inert(e: &Expr) -> bool {
    match e {
        Expr::Lit { .. } => true,
        Expr::Ident { name, .. } => name.starts_with("$await$"),
        _ => false,
    }
}

fn is_async_return(callee: &Expr) -> bool {
    matches!(callee, Expr::Ident { name, .. } if name == crate::types::ASYNC_RETURN)
}

/// Replace the `await` `leads_with_await` finds in `e` with the variable
/// `name`, and give what it awaits.
fn take_await(e: &mut Expr, name: &str) -> Option<Expr> {
    let seq = |es: Vec<&mut Expr>| {
        for e in es {
            if leads_with_await(e) {
                return take_await(e, name);
            }
            if !inert(e) {
                return None;
            }
        }
        None
    };
    match e {
        Expr::Unary {
            op: UnaryOp::Await,
            argument,
            span,
        } => {
            if leads_with_await(argument) {
                return take_await(argument, name);
            }
            let var = Expr::Ident {
                name: name.to_string(),
                span: *span,
            };
            let Expr::Unary { argument, .. } = std::mem::replace(e, var) else {
                unreachable!("an await");
            };
            Some(*argument)
        }
        Expr::Unary {
            op: UnaryOp::Neg | UnaryOp::Not | UnaryOp::Typeof | UnaryOp::Void,
            argument,
            ..
        } => take_await(argument, name),
        Expr::Binary { left, right, .. } => seq(vec![left, right]),
        Expr::ComputedMember {
            object, property, ..
        } => seq(vec![object, property]),
        Expr::Member { object, .. } => take_await(object, name),
        Expr::Call {
            callee, arguments, ..
        } if is_async_return(callee) => take_await(arguments.first_mut()?, name),
        Expr::Call {
            callee, arguments, ..
        } => {
            let mut es: Vec<&mut Expr> = vec![&mut **callee];
            es.extend(arguments.iter_mut());
            seq(es)
        }
        Expr::Array { elements, .. } => {
            let es: Option<Vec<&mut Expr>> = elements.iter_mut().map(|e| e.as_mut()).collect();
            seq(es?)
        }
        Expr::Assign {
            op: AssignOp::Assign,
            right,
            ..
        } => take_await(right, name),
        Expr::Conditional { test, .. } => take_await(test, name),
        Expr::NullishCoalesce { left, .. } => take_await(left, name),
        _ => None,
    }
}

fn stmt_name(s: &Stmt) -> String {
    match s {
        Stmt::DoWhile { .. } => "`do … while`",
        Stmt::For { .. } => "`for`",
        Stmt::ForIn { .. } => "`for … in`",
        Stmt::ForOf { .. } => "`for … of`",
        Stmt::Switch { .. } => "`switch`",
        Stmt::Labeled { .. } | Stmt::Break { .. } | Stmt::Continue { .. } => "a label",
        Stmt::Import { .. } | Stmt::Export { .. } => "a module",
        _ => "a statement",
    }
    .to_string()
}

/// A test the model has a form for.
enum Pattern<'a> {
    /// `x != null` (`negated`, the value's branch first) or `x == null`.
    Nothing { name: &'a str, negated: bool },
    /// `typeof x === "t"`, or `!==` (`negated`).
    Typeof {
        name: &'a str,
        tag: &'a str,
        negated: bool,
    },
    /// `x.l === "t"`, or `!==` (`negated`).
    Tag {
        name: &'a str,
        label: &'a str,
        tag: &'a str,
        negated: bool,
    },
    /// `x` as a test, or `!x` (`negated`): truthy only if not nothing.
    Truthy { name: &'a str, negated: bool },
}

/// One branch of a test, lowered in the scope it sees.
type Branch<'a, S> = dyn Fn(&mut S) -> Lowered + 'a;

fn pattern(test: &Expr) -> Option<Pattern<'_>> {
    match test {
        Expr::Ident { name, .. } => {
            return Some(Pattern::Truthy {
                name,
                negated: false,
            })
        }
        Expr::Unary {
            op: UnaryOp::Not,
            argument,
            ..
        } => {
            if let Expr::Ident { name, .. } = &**argument {
                return Some(Pattern::Truthy {
                    name,
                    negated: true,
                });
            }
        }
        _ => {}
    }
    let Expr::Binary {
        op, left, right, ..
    } = test
    else {
        return None;
    };
    fn ident(e: &Expr) -> Option<&str> {
        match e {
            Expr::Ident { name, .. } => Some(name.as_str()),
            _ => None,
        }
    }
    fn string(e: &Expr) -> Option<&str> {
        match e {
            Expr::Lit {
                value: Literal::String(s),
                ..
            } => Some(s.as_str()),
            _ => None,
        }
    }
    match op {
        BinOp::NotEq | BinOp::EqEq => {
            let negated = *op == BinOp::NotEq;
            let null = |e: &Expr| {
                matches!(
                    e,
                    Expr::Lit {
                        value: Literal::Null,
                        ..
                    }
                )
            };
            if null(right) {
                ident(left).map(|name| Pattern::Nothing { name, negated })
            } else {
                None
            }
        }
        BinOp::EqEqEq | BinOp::NotEqEq => {
            let negated = *op == BinOp::NotEqEq;
            let tag = string(right)?;
            match &**left {
                Expr::Unary {
                    op: UnaryOp::Typeof,
                    argument,
                    ..
                } => ident(argument).map(|name| Pattern::Typeof { name, tag, negated }),
                Expr::Member {
                    object, property, ..
                } => ident(object).map(|name| Pattern::Tag {
                    name,
                    label: property,
                    tag,
                    negated,
                }),
                _ => None,
            }
        }
        _ => None,
    }
}

/// A label's or a string's text as one wire token: `%XX` for a character
/// of hex code `XX` a token can't hold (`unescape` in `Wire.lean`).
fn tok(l: &str) -> Lowered {
    if l.contains('\x01') {
        return unsupported("a label or string holding \\x01, inty's call signature's key");
    }
    Ok(l.chars()
        .map(|c| {
            if c.is_ascii_whitespace() || c.is_ascii_control() || "()%".contains(c) {
                format!("%{:02X}", c as u32)
            } else {
                c.to_string()
            }
        })
        .collect())
}

fn key_label(k: &PropKey) -> Result<String, Unsupported> {
    match k {
        PropKey::Ident(l) | PropKey::String(l) => tok(l),
        PropKey::Number(_) => unsupported("a numeric key"),
    }
}

fn literal(v: &Literal) -> Lowered {
    match v {
        Literal::Null => Ok("(null)".to_string()),
        Literal::Undefined => Ok("(undef)".to_string()),
        Literal::Boolean(b) => Ok(format!("(bool {b})")),
        Literal::Number(n) => number(*n),
        Literal::String(s) => Ok(format!("(str s:{})", tok(s)?)),
        Literal::Regex { .. } => unsupported("a regular expression"),
    }
}

/// A number literal as `(num M E)`, `M × 10^-E`: its shortest decimal.
fn number(n: f64) -> Lowered {
    if !n.is_finite() || n.is_sign_negative() {
        return unsupported("a number literal that isn't finite and non-negative");
    }
    let s = format!("{n}");
    let (int, frac) = s.split_once('.').unwrap_or((&s, ""));
    let digits = format!("{int}{frac}");
    let digits = digits.trim_start_matches('0');
    let digits = if digits.is_empty() { "0" } else { digits };
    Ok(format!("(num {digits} {})", frac.len()))
}

/// An annotation's type: monomorphic, or quantifying some variables.
enum Ann {
    Mono(String),
    Poly(usize, String),
}

/// How many builtins the model has (`builtinCtx`): a declared global's
/// index is past them.
const BUILTINS: usize = 16;

thread_local! {
    /// inty's standard library (`core.d.js`, `dom.d.js`), whose
    /// declarations are the declared globals' types.
    static STDLIB: Option<(crate::infer::TypeEnv, crate::infer::InferState)> =
        crate::stdlib::initial_env_with_stdlib().ok();
}

/// The scheme inty's standard library declares `name` with (`core.d.js`,
/// `dom.d.js`), in the wire format, `(n T)`, or why the model has no type
/// for it; `None` if it declares none.
fn declaration(name: &str) -> Option<Result<String, Unsupported>> {
    STDLIB.with(|std| {
        let (env, types) = std.as_ref()?;
        let scheme = env.lookup(name)?;
        Some(scheme_wire(scheme, types))
    })
}

/// The scheme of a call with `n` arguments of the global `name` the
/// standard library declares (with `property`, of its member of that
/// name): the global's quantified variables, and those of its constraints
/// that reach the call's type, over the declared signature at that arity
/// (`at_arity`). `None` if `name` (or its member) isn't declared callable.
fn declaration_call(
    name: &str,
    property: Option<&str>,
    n: usize,
) -> Option<Result<String, Unsupported>> {
    STDLIB.with(|std| {
        let (env, types) = std.as_ref()?;
        let scheme = env.lookup(name)?;
        let callee = match property {
            None => scheme.body.ty.clone(),
            Some(property) => {
                let Type::Row(row) = &scheme.body.ty else {
                    return None;
                };
                let entry = row
                    .props
                    .get(&crate::types::PropName(property.to_string()))?;
                if !entry.presence.is_pre() {
                    return None;
                }
                entry.ty.clone()
            }
        };
        let (_, params, ret) = callee.as_callable()?;
        let ty = match at_arity(params, ret, n) {
            Ok(ty) => ty,
            Err(why) => return Some(Err(why)),
        };
        // (A constraint on the global's other members doesn't bind it.)
        let mentioned = ty.free_vars();
        let preds = scheme
            .body
            .preds
            .iter()
            .filter(|p| {
                p.types
                    .iter()
                    .any(|t| t.free_vars().iter().any(|v| mentioned.contains(v)))
            })
            .cloned()
            .collect();
        let member = crate::types::TypeScheme {
            vars: scheme.vars.clone(),
            pvars: Vec::new(),
            body: crate::types::QualType { preds, ty },
        };
        Some(scheme_wire(&member, types))
    })
}

/// A declared signature at a call of `n` arguments: the parameters the call
/// passes, required, and the result. JavaScript passes nothing for the
/// others, which must be optional.
fn at_arity(params: &[crate::types::FuncParam], ret: &Type, n: usize) -> Result<Type, Unsupported> {
    if n > params.len() {
        return unsupported("more arguments than the declared parameters");
    }
    if params[n..].iter().any(|p| p.presence.is_pre()) {
        return unsupported("fewer arguments than the declared parameters");
    }
    Ok(Type::Func {
        this_type: None,
        params: params[..n]
            .iter()
            .map(|p| crate::types::FuncParam::required(p.ty.clone()))
            .collect(),
        ret: Box::new(ret.clone()),
    })
}

/// A declaration's scheme in the wire format: `(n T)`, `T` over its `n`
/// quantified variables.
fn scheme_wire(
    s: &crate::types::TypeScheme,
    types: &crate::infer::InferState,
) -> Result<String, Unsupported> {
    if !s.pvars.is_empty() {
        return unsupported("a scheme over optional parameters");
    }
    let index: HashMap<u32, usize> = s
        .vars
        .iter()
        .enumerate()
        .map(|(i, v)| (v.id(), i))
        .collect();
    let mut wire = TyWire {
        vars: &index,
        pvars: &HashMap::default(),
        types,
        sys: None,
    };
    let t = wire.ty(&s.body.ty)?;
    if s.body.preds.is_empty() {
        return Ok(format!("({} {t})", s.vars.len()));
    }
    // Its constraints, of the classes the model has.
    let mut preds = Vec::new();
    for p in &s.body.preds {
        let cls = match p.class {
            crate::types::ClassName::Stringable => "stringable",
            crate::types::ClassName::Testable => "testable",
            crate::types::ClassName::Plus => "plus",
            c => return unsupported(format!("a scheme with a `{c}` constraint")),
        };
        let [arg] = p.types.as_slice() else {
            return unsupported("a constraint of several types");
        };
        preds.push(format!("({cls} {})", wire.ty(arg)?));
    }
    Ok(format!(
        "({} {t} (where {}))",
        s.vars.len(),
        preds.join(" ")
    ))
}

fn annotation(content: &str, types: &crate::infer::InferState) -> Result<Ann, Unsupported> {
    let (ty, vars) = crate::infer::type_parser::parse_type_annotation_with_aliases(
        content,
        Span::default(),
        0,
        &types.type_aliases,
    )
    .map_err(|_| format!("an annotation inty's parser rejects: {content}"))?;
    // The quantified variables, in the order of their ids: the type
    // variables, then the optional fields' presences (`x?: T`), which a
    // caller decides as it does a type variable.
    let mut ids: Vec<u32> = vars.values().copied().collect();
    ids.sort();
    let index: HashMap<u32, usize> = ids.iter().enumerate().map(|(i, &id)| (id, i)).collect();
    let mut pids: Vec<u32> = ty.free_pvars().iter().map(|p| p.id()).collect();
    pids.sort();
    let pindex: HashMap<u32, usize> = pids
        .iter()
        .enumerate()
        .map(|(i, &id)| (id, index.len() + i))
        .collect();
    let t = TyWire {
        vars: &index,
        pvars: &pindex,
        types,
        sys: None,
    }
    .ty(&ty)?;
    let n = index.len() + pindex.len();
    Ok(if n == 0 {
        Ann::Mono(t)
    } else {
        Ann::Poly(n, t)
    })
}

/// Writing types in the wire format: an annotation's quantified variables,
/// the state holding the recursive aliases' definitions, and the system of
/// equations being written for a recursive type, if one is.
struct TyWire<'a> {
    vars: &'a HashMap<u32, usize>,
    /// The optional fields' presence variables, by id, as the quantified
    /// variables they are written as.
    pvars: &'a HashMap<u32, usize>,
    types: &'a crate::infer::InferState,
    /// Each recursive alias at its arguments that the system has an
    /// equation for, the `j`-th written `(self j)`.
    sys: Option<Vec<(crate::types::TypeId, Vec<Type>)>>,
}

/// The most equations a recursive type's system may have: inty accepts
/// only non-expansive recursion, which reaches finitely many alias
/// instances.
const MAX_EQUATIONS: usize = 64;

impl TyWire<'_> {
    /// A type in the wire format.
    fn ty(&mut self, t: &Type) -> Lowered {
        match t {
            Type::Number => Ok("number".into()),
            Type::String => Ok("string".into()),
            Type::Boolean => Ok("boolean".into()),
            Type::Undefined => Ok("undefined".into()),
            Type::Null => Ok("null".into()),
            Type::Literal(LitValue::String(s)) => Ok(format!("(strlit s:{})", tok(s)?)),
            Type::Array(t) => Ok(format!("(arr {})", self.ty(t)?)),
            Type::Maybe(Nothing::Null, t) => Ok(format!("(nullable {})", self.ty(t)?)),
            Type::Maybe(Nothing::Undefined, t) => Ok(format!("(optional {})", self.ty(t)?)),
            Type::Var(TVarName::Skolem(id) | TVarName::Flex(id)) => match self.vars.get(id) {
                // (A type variable inside a recursive type's system would be
                // the model's free variable, not the scheme's: left out.)
                Some(_) if self.sys.is_some() => {
                    unsupported("a polymorphic annotation through a recursive alias")
                }
                Some(i) => Ok(format!("(tv {i})")),
                None => unsupported("a type variable that isn't quantified"),
            },
            Type::Union(members) => {
                if members.len() == 2 {
                    for (a, b) in [(&members[0], &members[1]), (&members[1], &members[0])] {
                        match b {
                            Type::Null => return Ok(format!("(nullable {})", self.ty(a)?)),
                            Type::Undefined => return Ok(format!("(optional {})", self.ty(a)?)),
                            _ => {}
                        }
                    }
                }
                if t.is_typeof_sum() {
                    let mut out = String::from("(sum");
                    for m in members {
                        out.push(' ');
                        out.push_str(&self.ty(m)?);
                    }
                    out.push(')');
                    return Ok(out);
                }
                self.variant(members)
            }
            _ if t.as_callable().is_some() => {
                let Some((this, params, ret)) = t.as_callable() else {
                    unreachable!()
                };
                if this.is_some_and(|t| *t != Type::Undefined) {
                    return unsupported("a function type with a `this`");
                }
                if let Type::Row(row) = t {
                    if row.props.len() != 1 || !matches!(row.tail, RowTail::Closed) {
                        return unsupported("a callable row with fields");
                    }
                }
                let mut out = format!("(fn {}", self.ty(ret)?);
                for p in params {
                    if p.presence != Presence::Pre {
                        return unsupported("an optional parameter's type");
                    }
                    out.push(' ');
                    out.push_str(&self.ty(&p.ty)?);
                }
                out.push(')');
                Ok(out)
            }
            Type::Row(row) => {
                if !matches!(row.tail, RowTail::Closed) {
                    return unsupported("an open record type");
                }
                let mut out = String::from("(rec");
                for (l, f) in &row.props {
                    match &f.presence {
                        Presence::Pre => {
                            out.push_str(&format!(" (s:{} {})", tok(&l.0)?, self.ty(&f.ty)?));
                        }
                        // An optional field, `l?: T`: there or not, as the
                        // annotation's caller decides.
                        Presence::Var(p) => match self.pvars.get(&p.id()) {
                            Some(i) => out.push_str(&format!(
                                " (? s:{} (tv {i}) {})",
                                tok(&l.0)?,
                                self.ty(&f.ty)?
                            )),
                            None => return unsupported("an optional field"),
                        },
                        Presence::Abs => return unsupported("an optional field"),
                    }
                }
                out.push(')');
                Ok(out)
            }
            Type::Named(id, args) => self.named(*id, args),
            _ => unsupported(format!("the type {t}")),
        }
    }

    /// A union of records told apart by a field holding a different string
    /// literal type in each: a variant tagged by that field.
    fn variant(&mut self, members: &[Type]) -> Lowered {
        let rows: Vec<&crate::types::RowType> = members
            .iter()
            .map(|m| match m {
                Type::Row(r) if !m.is_func() => Some(r),
                _ => None,
            })
            .collect::<Option<_>>()
            .ok_or_else(|| "a union the model has no sum for".to_string())?;
        let tag_of = |r: &crate::types::RowType, l: &crate::types::PropName| match r.props.get(l) {
            Some(f) => match &f.ty {
                Type::Literal(LitValue::String(s)) => Some(s.clone()),
                _ => None,
            },
            None => None,
        };
        let label = rows[0]
            .props
            .keys()
            .find(|l| {
                let tags: Option<Vec<String>> = rows.iter().map(|r| tag_of(r, l)).collect();
                tags.is_some_and(|mut ts| {
                    let n = ts.len();
                    ts.sort();
                    ts.dedup();
                    ts.len() == n
                })
            })
            .ok_or_else(|| "a union of records with no tag field".to_string())?;
        let mut out = format!("(variant s:{}", tok(&label.0)?);
        for m in members {
            out.push(' ');
            out.push_str(&self.ty(m)?);
        }
        out.push(')');
        Ok(out)
    }

    /// A recursive alias at its arguments, `Type::Named`: inside a system, its
    /// equation's `(self j)`; else a system of its own, `(mu 0 T₀ T₁ …)`, with
    /// an equation for each alias instance it reaches, each the alias's body at
    /// its arguments, as inty unrolls it (`unroll_named_literal`).
    fn named(&mut self, id: crate::types::TypeId, args: &[Type]) -> Lowered {
        let key = (id, args.to_vec());
        if let Some(sys) = &mut self.sys {
            let j = match sys.iter().position(|k| *k == key) {
                Some(j) => j,
                None => {
                    sys.push(key);
                    sys.len() - 1
                }
            };
            return Ok(format!("(self {j})"));
        }
        let outer = self.sys.replace(vec![key]);
        let mut equations = Vec::new();
        let r = (|| {
            while equations.len() < self.sys.as_ref().map_or(0, Vec::len) {
                if equations.len() == MAX_EQUATIONS {
                    return unsupported("an expansive recursive type");
                }
                let (id, args) = self.sys.as_ref().expect("a system")[equations.len()].clone();
                let body = self
                    .types
                    .unroll_named_literal(id, &args)
                    .ok_or_else(|| "a named type with no definition".to_string())?;
                equations.push(self.ty(&body)?);
            }
            Ok(format!("(mu 0 {})", equations.join(" ")))
        })();
        self.sys = outer;
        r
    }
}

/// The parameter whose default `stmt` is, as the parser writes one (`if
/// (false) { p = d; }`, its test where `p` is), and the default.
fn param_default<'a>(stmt: &'a Stmt, params: &[Param]) -> Option<(usize, &'a Expr)> {
    let Stmt::If {
        test: Expr::Lit {
            value: Literal::Boolean(false),
            span,
        },
        consequent,
        alternate: None,
        ..
    } = stmt
    else {
        return None;
    };
    let k = params.iter().position(|p| p.optional && p.span == *span)?;
    match consequent.as_ref() {
        Stmt::Block { body, .. } => match body.as_slice() {
            [Stmt::Expr {
                expression: Expr::Assign { right, .. },
                ..
            }] => Some((k, right)),
            _ => None,
        },
        _ => None,
    }
}

/// Whether the model can take the parameter `p`: a plain one, or a
/// JavaScript parameter with a default (`d = 1000`), which the parser
/// makes optional and whose default it lowers to a dead `if (false) { d =
/// 1000; }` in the body. The model has no optional parameters, so such a
/// parameter is lowered as a required one: the two agree on every call
/// that passes it, and a call that leaves it out (which inty accepts and
/// the model rejects) shows as a disagreement rather than being hidden.
/// A function's optional parameters (JavaScript defaults): how many are
/// required, and how many parameters there are, if any is optional. The
/// optional ones are the last.
fn opt_params(params: &[Param]) -> Result<Option<(usize, usize)>, Unsupported> {
    let r = params.iter().take_while(|p| !p.optional).count();
    if r == params.len() {
        return Ok(None);
    }
    if !params[r..].iter().all(is_js_default) {
        return unsupported("a required parameter after an optional one");
    }
    Ok(Some((r, params.len())))
}

fn lowerable_param(p: &Param) -> bool {
    p.type_ast.is_none() && p.default.is_none() && (!p.optional || is_js_default(p))
}

/// A JavaScript parameter with a default (see [`lowerable_param`]): optional,
/// with no default expression of its own (a Python one keeps it) and not a
/// rest parameter's slot.
fn is_js_default(p: &Param) -> bool {
    p.optional && crate::types::rest_param_of(&p.name).is_none()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn lower(src: &str) -> Lowered {
        lower_program(&crate::frontends::javascript::parse_source(src).unwrap())
    }

    /// A default sees the parameters before it, not itself nor those after:
    /// they are in their dead zone, which the model doesn't have.
    #[test]
    fn a_default_sees_the_parameters_before_it() {
        assert_eq!(
            lower("function f(a, b = a) { return b; } f(1);").unwrap(),
            "(let (func 2 (letmut (unwrap (var 1) (var 0) (var 0)) (ret (var 0)))) \
             (appopt 1 2 (var 0) (num 1 0)))"
        );
        for (src, why) in [
            (
                "function f(a = b, b = 1) { return a; } f();",
                "`b` used before its declaration",
            ),
            (
                "function f(a = a) { return a; } f();",
                "`a` used before its declaration",
            ),
            (
                "function f([a] = [1], c = a) { return c; } f();",
                "a default after a parameter's pattern",
            ),
        ] {
            assert_eq!(lower(src).unwrap_err(), why, "{src}");
        }
    }

    #[test]
    fn lowers_a_class() {
        // A class is the model's constructor of its instance: its fields,
        // each initialiser seeing the fields before it, its arrow fields,
        // methods and getters, and a method only it has (inty's classes
        // are nominal). Called without `new`, it is rejected.
        assert_eq!(
            lower(
                "class C { k = 5; constructor(n) { this.n = n + this.k; } get() { return this.n; } \
                 get twice() { return this.n * 2; } } new C(1).get();"
            )
            .unwrap(),
            "(let (ctor 1 (class (field s:k (num 5 0)) (field s:n (plus (var 1) (var 0))) \
             (method s:get (func 0 (ret (get (var 1) s:n)))) (getter s:twice (func 0 (ret \
             (times (get (var 1) s:n) (num 2 0))))) (method s:$class$C$0 (func 0 (undef))))) \
             (mcall (new (var 0) (num 1 0)) s:get))"
        );
        assert_eq!(
            lower("class C { private n = 1; }"),
            Err("TypeScript's syntax, which no JavaScript engine runs".into())
        );
    }

    #[test]
    fn lowers_async_functions() {
        // An `async` function is the model's (checked with the standard
        // library, whose `Promise` inty's lowering of one uses); each `await` it evaluates
        // first in its statement binds the rest of the body to what it
        // gives, the first innermost.
        assert_eq!(
            lower(
                "async function g() { return 7; } \
                 async function f() { const x = await g(); return x + 1; } f();"
            )
            .unwrap(),
            "(builtins (let (async 0 (ret (num 7 0))) (let (async 0 (await (app (var 2)) (let \
             (var 0) (ret (plus (var 0) (num 1 0)))))) (app (var 0)))))"
        );
        assert_eq!(
            lower("const f = async (p) => (await p) + (await p); f;").unwrap(),
            "(builtins (let (async 1 (await (var 0) (await (var 1) (ret (plus (var 1) (var 0)))))) \
             (var 0)))"
        );
        // An `async` function expression, as a declaration.
        assert_eq!(
            lower("const f = async function (p) { return await p; }; f;").unwrap(),
            "(builtins (let (async 1 (await (var 0) (ret (var 0)))) (var 0)))"
        );
        // A rejection is thrown at the `await`, inside the `try`.
        assert_eq!(
            lower(
                "async function f(p) { try { return await p; } catch (e) { return 0; } \
                 finally { 1; } } f;"
            )
            .unwrap(),
            "(builtins (let (async 1 (tryfinally (trycatch (await (var 0) (ret (var 0))) (ret \
             (num 0 0))) (num 1 0))) (var 0)))"
        );
        // `g()` runs before the `await`, and a loop's test each time round.
        for src in [
            "async function f(g) { return g() + (await g()); } f;",
            "async function f(p) { while (await p) { } } f;",
        ] {
            assert_eq!(
                lower(src),
                Err("an `await` the model can't take out of its statement".into())
            );
        }
    }

    #[test]
    fn lowers_a_default_parameter() {
        // The default takes the parameter, a `σ?`, apart; a call by the
        // function's name may leave it out (`appopt`).
        assert_eq!(
            lower("function f(a, b = 10) { return a + b; } f(1) + f(1, 2);").unwrap(),
            "(let (func 2 (letmut (unwrap (var 1) (num 10 0) (var 0)) (ret (plus (var 1) \
             (var 0))))) (plus (appopt 1 2 (var 0) (num 1 0)) (appopt 1 2 (var 0) (num 1 0) \
             (num 2 0))))"
        );
        assert_eq!(
            lower("function f(a, b = 1) { return a + b; } const h = f;"),
            Err("a function with default parameters used as a value".into())
        );
    }

    #[test]
    fn lowers_the_differential_tests_forms() {
        assert_eq!(
            lower("const x = 1; x + 2;").unwrap(),
            "(let (num 1 0) (plus (var 0) (num 2 0)))"
        );
        assert_eq!(
            lower("function f(a, b) { return a; } f(1, 2);").unwrap(),
            "(let (func 2 (ret (var 0))) (app (var 0) (num 1 0) (num 2 0)))"
        );
        assert_eq!(
            lower("/** const v: Number | String */ const v = 1; typeof v === \"number\" ? v - 1 : 0;")
                .unwrap(),
            "(letann (sum number string) (num 1 0) (typetest (var 0) s:number (num 0 0) (minus (var 0) (num 1 0))))"
        );
        assert_eq!(
            lower("let x = 1.5; x = 2;").unwrap(),
            "(letmut (num 15 1) (assign 0 (num 2 0)))"
        );
        // A body that falls off its end returns `undefined`.
        assert_eq!(
            lower("(function () { 1; });").unwrap(),
            "(func 0 (seq (num 1 0) (undef)))"
        );
    }

    fn blockers_of(src: &str) -> Vec<String> {
        blockers(&crate::frontends::javascript::parse_source(src).unwrap())
    }

    #[test]
    fn lowers_for_of_as_the_models_loop() {
        assert_eq!(
            lower("let s = 0; for (const x of [1, 2]) { s = s + x; } s;").unwrap(),
            "(letmut (num 0 0) (seq (forof (arr (num 1 0) (num 2 0)) (assign 1 (plus (var 1) (var 0)))) \
             (var 0)))"
        );
        assert_eq!(
            lower("for (let x of [1]) { x = 2; }").unwrap(),
            "(seq (forofmut (arr (num 1 0)) (assign 0 (num 2 0))) (undef))"
        );
        assert!(lower("let x; for (x of [1]) {}").is_err());
        assert!(lower("for (var x of [1]) {}").is_err());
    }

    #[test]
    fn lowers_a_let_without_initialiser_as_an_optional_cell() {
        // A read after the assignment is of the value's type: a test that
        // can't fail takes `undefined` off.
        assert_eq!(
            lower("let x; x = 1; x + 1;").unwrap(),
            "(letopt (seq (assignopt 0 (num 1 0)) (plus (unwrap (var 0) (throw (undef)) (var 0)) (num 1 0))))"
        );
        // One that may come before it is of the optional type.
        assert_eq!(
            lower("let x; const y = x; x = 1;").unwrap(),
            "(letopt (let (var 0) (assignopt 1 (num 1 0))))"
        );
    }

    #[test]
    fn a_declared_global_is_a_typed_assumption() {
        // `JSON` (`core.d.js`): `<T>{parse: (String) => T, stringify: (T)
        // => String}`, past the 16 builtins.
        // `JSON.parse(s)` calls `parse` on `JSON`: the assumption is the
        // method bound to it, of its declared type.
        assert_eq!(
            lower("const n = JSON.parse(\"1\") + 1;").unwrap(),
            "(builtins (declared 1 (1 (fn (tv 0) string)) \
             (let (plus (app (var 16) (str s:1)) (num 1 0)) (undef))))"
        );
        // A call of a declared global: its signature, its constraint too
        // (`String`: `<a> where Stringable a => …`).
        assert_eq!(
            lower("const s = String(1);").unwrap(),
            "(builtins (declared 1 (1 (fn string (tv 0)) (where (stringable (tv 0)))) \
             (let (app (var 16) (num 1 0)) (undef))))"
        );
        // At the call's arity: the optional parameters it passes required,
        // the others dropped.
        assert_eq!(
            lower("Math.hypot(1, 2, 3);").unwrap(),
            "(builtins (declared 1 (0 (fn number number number number)) \
             (app (var 16) (num 1 0) (num 2 0) (num 3 0))))"
        );
        assert!(lower("parseInt(\"7\");")
            .unwrap()
            .contains("(0 (fn number string))"));
        // `new` of a declared constructor, at its arity.
        assert!(lower("const e = new Error(\"x\");")
            .unwrap()
            .starts_with("(builtins (declared 1 (0 (fn "));
        // A name nothing declares stays out.
        assert!(lower("use(1);").unwrap_err().contains("nor declared"));
    }

    #[test]
    fn orders_a_run_of_const_definitions_by_what_they_mention() {
        // `h0` mentions `h1`, declared after it: nothing runs between them,
        // so `h1` is made first.
        assert_eq!(
            lower("const h0 = (x) => h1(x); const h1 = (y) => y; h0(1);").unwrap(),
            "(let (func 1 (ret (var 0))) (let (func 1 (ret (app (var 3) (var 0)))) \
             (app (var 0) (num 1 0))))"
        );
        // Two that mention each other are a group.
        assert!(lower(
            "const ev = (n) => n === 0 ? true : od(n - 1); \
             const od = (n) => n === 0 ? false : ev(n - 1); ev(4);"
        )
        .unwrap()
        .starts_with("(letrec "));
        // A function declaration and a `const` definition, together.
        assert!(lower(
            "function f(n) { return n === 0 ? 0 : g(n - 1); } \
             const g = (n) => f(n); f(3);"
        )
        .unwrap()
        .starts_with("(letrec "));
    }

    #[test]
    fn leaves_out_a_use_that_runs_before_the_definition() {
        // Each throws a `ReferenceError` in JavaScript: what runs reads the
        // `const` before it is made.
        for src in [
            "const r = f(1); const f = (x) => x;",
            "const f = () => g(); f(); const g = () => 1;",
            "f(); const g = () => 1; function f() { return g(); }",
            "const h = g; const g = () => 1;",
        ] {
            assert!(lower(src).is_err(), "{src}");
        }
        // A `let`, or a `const` of what isn't a function literal, keeps its
        // place.
        assert!(lower("const f = () => g; let g = 1; f();").is_err());
    }

    #[test]
    fn lowers_a_template_literal_as_its_parts_joined() {
        assert_eq!(
            lower("const n = 1; `n is ${n}!`;").unwrap(),
            "(let (num 1 0) (strcat (strcat (str s:n%20is%20) (var 0)) (str s:!)))"
        );
        assert_eq!(
            lower("`${1}${2}`;").unwrap(),
            "(strcat (strcat (str s:) (num 1 0)) (num 2 0))"
        );
        assert_eq!(lower("`plain`;").unwrap(), "(str s:plain)");
    }

    #[test]
    fn lowers_math_to_the_models_builtins() {
        assert_eq!(
            lower("Math.round(Math.max(1, 2, 3) / Math.PI);").unwrap(),
            "(builtins (app (var 10) (div (app (var 14) (app (var 14) (num 1 0) (num 2 0)) (num 3 0)) \
             (num 3141592653589793 15))))"
        );
        assert_eq!(
            lower("Boolean(\"\");").unwrap(),
            "(builtins (app (var 0) (str s:)))"
        );
        // Past the program's binders.
        assert_eq!(
            lower("const x = 1; Math.floor(x);").unwrap(),
            "(builtins (let (num 1 0) (app (var 9) (var 0))))"
        );
        // Those whose precision the implementation chooses: typed
        // assumptions of their declared types, checked but not run.
        assert_eq!(
            lower("Math.sin(1);").unwrap(),
            "(builtins (declared 1 (0 (fn number number)) (app (var 16) (num 1 0))))"
        );
        // `Math.max` of one number: its declaration at that arity.
        assert_eq!(
            lower("Math.max(1);").unwrap(),
            "(builtins (declared 1 (0 (fn number number)) (app (var 16) (num 1 0))))"
        );
    }

    #[test]
    fn collecting_blockers_keeps_the_scope_balanced() {
        // A default parameter reading an unbound name, then a `for … of`:
        // each passed over, and the block still ends where it began.
        let found = blockers_of(
            "export function history(turns, maxTurns = MAX_TURNS) { \
             const out = []; for (const t of turns.slice(-maxTurns)) {} }",
        );
        assert!(!found.is_empty());
    }

    #[test]
    fn inlines_type_aliases_as_inty_does() {
        assert_eq!(
            lower("/** type P = {a: Number} */ /** const p: P */ const p = {a: 1}; p.a;").unwrap(),
            "(letann (rec (s:a number)) (obj (field s:a (num 1 0))) (get (var 0) s:a))"
        );
        // A generic alias, its parameter substituted; one alias through
        // another, declared after it.
        assert_eq!(
            lower(
                "/** type Pair<T> = {first: T, second: T} */ /** type N = Pair<Num> */ \
                 /** type Num = Number */ /** const p: N */ const p = {first: 1, second: 2}; p.first;"
            )
            .unwrap(),
            "(letann (rec (s:first number) (s:second number)) \
             (obj (field s:first (num 1 0)) (field s:second (num 2 0))) (get (var 0) s:first))"
        );
        // An alias in a function type, a sum and a polymorphic annotation.
        assert_eq!(
            lower(
                "/** type F<T> = (T) => T */ /** const id: <a>F<a> */ const id = (x) => x; id(1);"
            )
            .unwrap(),
            "(letpoly 1 (fn (tv 0) (tv 0)) (func 1 (ret (var 0))) (app (var 0) (num 1 0)))"
        );
        // A recursive alias is a system of equations, `(mu 0 …)`, one for
        // each alias instance it reaches, `(self j)` the `j`-th; a nominal
        // one is a brand.
        assert_eq!(
            lower("/** type L = {v: Number, next: L | Null} */ /** const l: L */ const l = {v: 1, next: null}; l;")
                .unwrap(),
            "(letann (mu 0 (rec (s:next (nullable (self 0))) (s:v number))) \
             (obj (field s:v (num 1 0)) (field s:next (null))) (var 0))"
        );
        assert_eq!(
            lower("/** type A = {b: B | Null} */ /** type B = {a: A} */ /** const x: A */ const x = {b: null}; x;")
                .unwrap(),
            "(letann (mu 0 (rec (s:b (nullable (self 1)))) (rec (s:a (self 0)))) (obj (field s:b (null))) (var 0))"
        );
        assert_eq!(
            lower("/** type List<T> = {head: T, tail: List<T> | Null} */ /** const xs: List<String> */ const xs = {head: \"a\", tail: null}; xs;")
                .unwrap(),
            "(letann (mu 0 (rec (s:head string) (s:tail (nullable (self 0))))) \
             (obj (field s:head (str s:a)) (field s:tail (null))) (var 0))"
        );
        // Through a recursive alias, a quantified variable would be the
        // model's free one: left out.
        assert_eq!(
            lower("/** type List<T> = {head: T, tail: List<T> | Null} */ /** const f: <a>(List<a>) => a */ const f = (xs) => xs.head; f;")
                .unwrap_err(),
            "a polymorphic annotation through a recursive alias"
        );
        assert_eq!(
            lower("/** nominal type Id = Number */ 1;").unwrap_err(),
            "a nominal type"
        );
        // A property no object has is the model's to reject, as inty does;
        // one a builtin has stays out.
        assert_eq!(
            lower("const r = 1; r.first;").unwrap(),
            "(let (num 1 0) (get (var 0) s:first))"
        );
        assert_eq!(
            lower("const xs = [1]; xs.reduce((x) => x);").unwrap_err(),
            "the property `reduce`, which only a builtin has"
        );
        // An alias unused, or used where there's no annotation, is nothing.
        assert_eq!(
            lower("/** type P = {a: Number} */ 1;").unwrap(),
            "(num 1 0)"
        );
    }

    #[test]
    fn calls_the_iteration_builtins() {
        assert_eq!(
            lower("const xs = [1, 2]; xs.filter((x) => x > 1);").unwrap(),
            "(builtins (let (arr (num 1 0) (num 2 0)) (app (var 4) (var 0) (func 1 (ret (gt (var 0) (num 1 0)))))))"
        );
        assert_eq!(
            lower("const xs = [1, 2]; xs.find((x) => x > 1);").unwrap(),
            "(builtins (let (arr (num 1 0) (num 2 0)) (app (var 5) (var 0) (func 1 (ret (gt (var 0) (num 1 0)))))))"
        );
        assert_eq!(
            lower("const xs = [1, 2]; xs.forEach((x) => { x; });").unwrap(),
            "(builtins (let (arr (num 1 0) (num 2 0)) (app (var 8) (var 0) (func 1 (seq (var 0) (undef))))))"
        );
        assert_eq!(
            lower("const xs = [1]; xs.some((x, i) => i > 0);").unwrap_err(),
            "`some` with a callback of 2 parameters"
        );
    }

    #[test]
    fn calls_the_map_builtin() {
        // `xs.map(f)` is the builtin `map` (the model's variable past the
        // program's binders, 2 among the builtins) of the array and `f`.
        assert_eq!(
            lower("const xs = [1, 2]; xs.map((x) => x + 1);").unwrap(),
            "(builtins (let (arr (num 1 0) (num 2 0)) (app (var 3) (var 0) (func 1 (ret (plus (var 0) (num 1 0)))))))"
        );
        assert_eq!(
            lower("function f(xs) { return xs.map((x) => x * 2); }").unwrap(),
            "(builtins (let (func 1 (ret (app (var 5) (var 0) (func 1 (ret (times (var 0) (num 2 0))))))) (undef)))"
        );
        // A callback of other than one parameter, or a program with a `map`
        // of its own, stays out.
        assert_eq!(
            lower("const xs = [1]; xs.map((x, i) => x + i);").unwrap_err(),
            "`map` with a callback of 2 parameters"
        );
        assert_eq!(
            lower("const o = {map: (f) => 1}; const xs = [1]; xs.map((x) => x);").unwrap_err(),
            "a method `map` of the program's, which strings or arrays have too"
        );
    }

    #[test]
    fn checks_an_annotated_function_declaration_against_its_type() {
        assert_eq!(
            lower("/** function add(a: Number, b: Number) => Number */ function add(a, b) { return a + b; } add(1, 2);")
                .unwrap(),
            "(letann (fn number number number) (func 2 (ret (plus (var 0) (var 1)))) \
             (app (var 0) (num 1 0) (num 2 0)))"
        );
        assert_eq!(
            lower("/** function id<T>(x: T) => T */ function id(x) { return x; } id(1);").unwrap(),
            "(letpoly 1 (fn (tv 0) (tv 0)) (func 1 (ret (var 0))) (app (var 0) (num 1 0)))"
        );
        // A call of an annotated function checks an argument against a
        // parameter's sum, as inty does: `let x: T = a; x`.
        assert_eq!(
            lower("/** function f(s: String | Null) => Number */ function f(s) { return 1; } f(\"a\") + f(null);")
                .unwrap(),
            "(letann (fn number (nullable string)) (func 1 (ret (num 1 0))) \
             (plus (app (var 0) (letann (nullable string) (str s:a) (var 0))) \
             (app (var 0) (letann (nullable string) (null) (var 0)))))"
        );
        // A parameter holds the sum its annotation declares, which a test
        // takes apart.
        assert_eq!(
            lower("/** function f(x: String | Null) => Number */ function f(x) { return x ? x.length : 0; }")
                .unwrap(),
            "(letann (fn number (nullable string)) \
             (func 1 (ret (unwrap (var 0) (num 0 0) (cond (var 0) (get (var 0) s:length) (num 0 0))))) (undef))"
        );
    }

    #[test]
    fn says_everything_that_keeps_a_program_out() {
        assert!(blockers_of("const x = 1; x + 2;").is_empty());
        // Each reason once, in the order met; a property no object has is
        // found at the end.
        assert_eq!(
            blockers_of(
                "/** type L = {next: L} */ let y; const z = Math.abs(1) | 2; \
                 const w = Math.max(y, ~z); w.first; w.toFixed(1);"
            ),
            vec![
                "the operator BitOr",
                "the operator BitNot",
                "the property `toFixed`, which only a builtin has",
            ]
        );
        // A reason that stops the lowering is the last.
        assert_eq!(
            blockers_of("/** type L = {next: L} */ x; switch (y) {}"),
            vec!["`x` isn't bound in the program (nor declared)", "`switch`"]
        );
        // What `lower_program` says is the first.
        for src in [
            "let y; ~y;",
            "x; let x = 1;",
            "class C { constructor() { f(); } } 1;",
        ] {
            assert_eq!(lower(src).unwrap_err(), blockers_of(src)[0], "for {src}");
        }
    }

    #[test]
    fn leaves_out_what_the_model_lacks() {
        assert!(lower("x => x++;").is_err());
        // `Math`'s functions are the model's builtins; a program's own
        // `Math` is its binding.
        assert_eq!(
            lower("Math.abs(1);").unwrap(),
            "(builtins (app (var 1) (num 1 0)))"
        );
        assert!(lower("const Math = {abs: (x) => x}; Math.abs(1);")
            .unwrap()
            .starts_with("(let "));
        // Used before its declaration (hoisted).
        assert!(lower("const y = f(); function f() { return x; } const x = 1;").is_err());
        assert!(lower("function f() { return x; } f(); const x = 1;").is_err());
        // A function declaration moves up after what it reads.
        assert_eq!(
            lower("const x = 1; f(); function f() { return x; }").unwrap(),
            "(let (num 1 0) (let (func 0 (ret (var 2))) (app (var 0))))"
        );
        assert!(lower("(() => this);").is_err());
        // A nested block that fails part way, inside one that declares a
        // name after it: an error, not a panic.
        assert!(lower(
            "function f(c) { if (c) { const t = notDeclared(c); return t; } const id = (x) => x; return id(0); }"
        )
        .is_err());
        // A tested `let` assigned elsewhere: the branch sees a copy.
        assert!(lower(
            "/** let x: Number | Null */ let x = 1; let f = function () { return 0; }; \
             if (x != null) { f = function () { return x - 1; }; } x = null; f();"
        )
        .is_err());
        // A getter beside a spread.
        assert!(
            lower("const o = {x: 1}; const p = {...o, get g() { return this.x; }}; p.g;").is_err()
        );
        // A test of `typeof` or of a tag on what isn't a declared sum is a
        // plain one.
        assert_eq!(
            lower("const n = 1; typeof n === \"number\" ? n - 1 : 0;").unwrap(),
            "(let (num 1 0) (cond (eq (typeof (var 0)) (str s:number)) (minus (var 0) (num 1 0)) (num 0 0)))"
        );
        assert_eq!(
            lower("const a = 1; const b = 2; a < b && b < a;").unwrap(),
            "(let (num 1 0) (let (num 2 0) (let (lt (var 1) (var 0)) (cond (var 0) (lt (var 1) (var 2)) (var 0)))))"
        );
        // `a && b` of anything: `const t = a; t ? b : t`.
        assert_eq!(
            lower("const a = 1; const b = 2; a && b;").unwrap(),
            "(let (num 1 0) (let (num 2 0) (let (var 1) (cond (var 0) (var 1) (var 0)))))"
        );
        // `??`, and a test of a sum's truthiness.
        assert_eq!(
            lower("/** const x: Number | Null */ const x = 1; x ?? 0;").unwrap(),
            "(letann (nullable number) (num 1 0) (unwrap (var 0) (num 0 0) (var 0)))"
        );
        assert_eq!(
            lower("/** const x: Number | Null */ const x = 1; x ? x - 1 : 0;").unwrap(),
            "(letann (nullable number) (num 1 0) (unwrap (var 0) (num 0 0) \
             (cond (var 0) (minus (var 0) (num 1 0)) (num 0 0))))"
        );
        // An early exit: what follows is the branch the test doesn't take.
        assert_eq!(
            lower(
                "/** const x: Number | Null */ const x = 1; \
                 function f() { if (x == null) { return 0; } return x - 1; } f();"
            )
            .unwrap(),
            "(letann (nullable number) (num 1 0) (let (func 0 (unwrap (var 2) (ret (num 0 0)) \
             (ret (minus (var 0) (num 1 0))))) (app (var 0))))"
        );
        // Comparisons of strings are in the model; bitwise operators are
        // left out on purpose (`lean/GAPS.md`).
        assert_eq!(lower("\"a\" < \"b\";").unwrap(), "(lt (str s:a) (str s:b))");
        assert!(lower("1 | 2;").is_err());
    }

    #[test]
    fn lowers_for_loops_and_updates() {
        assert_eq!(lower("7 % 2;").unwrap(), "(mod (num 7 0) (num 2 0))");
        // `for (init; test; update) body` is `{ init; while (test) { body;
        // update } }`; `i++` whose value is dropped is `i = i - -1`.
        assert_eq!(
            lower("let s = 0; for (let i = 0; i < 3; i++) { s += i; }").unwrap(),
            "(letmut (num 0 0) (seq (letmut (num 0 0) (while (lt (var 0) (num 3 0)) \
             (seq (assign 1 (plus (var 1) (var 0))) (assign 0 (minus (var 0) (neg (num 1 0))))))) \
             (undef)))"
        );
        assert_eq!(
            lower("let i = 0; for (i = 1; ; i--) { break; }").unwrap(),
            "(letmut (num 0 0) (seq (seq (assign 0 (num 1 0)) (while (bool true) \
             (seq (break) (assign 0 (minus (var 0) (num 1 0)))))) (undef)))"
        );
        // A `continue` would skip the update.
        assert!(lower("for (let i = 0; i < 3; i++) { continue; }").is_err());
        // A `continue` of a nested loop doesn't.
        assert!(lower("for (let i = 0; i < 3; i++) { while (false) { continue; } }").is_ok());
        // A closure would see one binding where JavaScript makes one each
        // iteration.
        assert!(lower("for (let i = 0; i < 3; i++) { const f = () => i; }").is_err());
        assert!(lower("for (var i = 0; i < 3; i++) {}").is_err());
        // The value of `i++` is the old `i`'s.
        assert!(lower("let i = 0; i++;").is_err());
        assert!(lower("let i = 0; const j = i++;").is_err());
    }

    #[test]
    fn lowers_mutual_recursion_as_a_group() {
        // The model's recursive group: inside each function, its parameter,
        // itself and `this`, then the group's functions, the first
        // innermost.
        assert_eq!(
            lower("function f(n) { return g(n); } function g(n) { return f(n); } f(1);").unwrap(),
            "(letrec (func 1 (ret (app (var 4) (var 0)))) (func 1 (ret (app (var 3) (var 0)))) \
             (app (var 0) (num 1 0)))"
        );
        // A group moves up as one, after what it reads.
        assert!(lower(
            "const a = f(1); function f(n) { return n > 0 ? g(n - 1) : k; } \
             function g(n) { return f(n); } const k = 0;"
        )
        .is_err());
        assert!(lower(
            "const k = 0; const a = f(1); function f(n) { return n > 0 ? g(n - 1) : k; } \
             function g(n) { return f(n); }"
        )
        .is_ok());
        // A function of a group may use `this`, as any function may.
        assert!(
            lower("function f() { g; return this; } function g() { return f(); } g();").is_ok()
        );
        assert!(lower("function f() { return g(); } function g() { return f(); } f = 1;").is_err());
        // A `const` function calling itself: the function's own name.
        assert_eq!(
            lower("const f = (n) => n > 0 ? f(n - 1) : 0; f(3);").unwrap(),
            "(let (func 1 (ret (cond (gt (var 0) (num 0 0)) (app (var 1) (minus (var 0) (num 1 0))) \
             (num 0 0)))) (app (var 0) (num 3 0)))"
        );
        assert!(lower("let f = (n) => n > 0 ? f(n - 1) : 0; f(3);").is_err());
    }

    #[test]
    fn lowers_native_methods_by_their_arguments() {
        // `s.slice(1)` is the native `slice/1` (no optional parameters).
        assert_eq!(
            lower("\"abc\".slice(1).toUpperCase();").unwrap(),
            "(mcall (mcall (str s:abc) s:slice/1 (num 1 0)) s:toUpperCase/0)"
        );
        assert_eq!(
            lower("[1, 2].indexOf(2);").unwrap(),
            "(mcall (arr (num 1 0) (num 2 0)) s:indexOf/1 (num 2 0))"
        );
        assert!(lower("\"abc\".indexOf(\"b\", 1);").is_err());
        assert!(lower("\"abc\".trim(1);").is_err());
        // A program whose objects have such a method too.
        assert!(lower("const o = {slice: function (a) { return a; }}; o.slice(1);").is_err());
    }

    #[test]
    fn lowers_a_module() {
        // Its exports' declarations; the program's value is its last
        // statement's.
        assert_eq!(
            lower("export function f(x) { return x; } export default 1; f(2);").unwrap(),
            "(let (func 1 (ret (var 0))) (let (num 1 0) (app (var 1) (num 2 0))))"
        );
        assert!(lower("export { ghost };").is_err());
        assert!(lower("import { f } from \"./f.js\"; f(1);").is_err());
    }
}
