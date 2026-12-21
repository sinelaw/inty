//! A constructor's annotation, `/** method constructor(x: T) => Undefined
//! */`, types its parameters. It was read as no annotation at all: the
//! parser looked for a method's annotation on every method but the
//! constructor, so the comment was skipped and the parameters stayed
//! generic, whatever it said. (The Fresh editor's web client writes 25 of
//! them. With its `PluginPanel`'s `runtime: WidgetRuntime` unread,
//! `this.runtime.host.picture(h)` typed the host's `picture` as a method
//! of the host, and a host built in another module with an arrow for it
//! was rejected: "expected a function that doesn't use `this` … found one
//! that reads `this`". Fresh worked around it by taking `picture` off the
//! host first.)

use inty::frontends::javascript::parse;
use inty::stdlib::initial_env_with_stdlib;
use std::path::Path;

fn check(src: &str) -> Result<(), String> {
    let program = parse(src).map_err(|e| format!("parse error: {}", e))?;
    let (env, mut state) = initial_env_with_stdlib().map_err(|e| format!("stdlib: {}", e))?;
    let result = state.infer_program_with_env(&env, &program);
    let errors = state.take_errors();
    if !errors.is_empty() {
        let msgs: Vec<String> = errors.iter().map(|e| e.to_string()).collect();
        return Err(msgs.join("\n"));
    }
    result.map_err(|e| e.to_string())?;
    state.resolve_constraints().map_err(|e| e.to_string())
}

#[track_caller]
fn clean(src: &str) {
    if let Err(e) = check(src) {
        panic!("expected to type-check, got:\n{e}\n--- source ---\n{src}");
    }
}

#[track_caller]
fn err(src: &str) -> String {
    match check(src) {
        Ok(()) => panic!("expected a type error\n--- source ---\n{src}"),
        Err(e) => e,
    }
}

/// The modules `files` (the first the entry), as the CLI checks them.
fn check_modules(files: &[(&str, &str)]) -> Result<(), String> {
    let dir = std::env::temp_dir().join(format!(
        "inty-ctor-annotation-{}-{}",
        std::process::id(),
        files[0].1.len()
    ));
    std::fs::create_dir_all(&dir).unwrap();
    for (name, text) in files {
        std::fs::write(dir.join(name), text).unwrap();
    }
    let entry = dir.join(files[0].0);
    let result = check_entry(&entry);
    let _ = std::fs::remove_dir_all(&dir);
    result
}

fn check_entry(path: &Path) -> Result<(), String> {
    let path = path.to_path_buf();
    inty::worker::run_with_inference_stack("inty-ctor-annotation", move || {
        let (env, mut state) = initial_env_with_stdlib().map_err(|e| e.to_string())?;
        inty::modules::check_module(&mut state, env, &path).map_err(|e| e.to_string())?;
        let errors = state.take_errors();
        if !errors.is_empty() {
            let msgs: Vec<String> = errors.iter().map(|e| e.to_string()).collect();
            return Err(msgs.join("\n"));
        }
        state.resolve_constraints().map_err(|e| e.to_string())
    })
}

const COUNTER: &str = "class Counter {\n  \
     /** method constructor(start: Number, name: String) => Undefined */\n  \
     constructor(start, name) { this.n = start; this.name = name; }\n  \
     /** method bump() => Number */\n  bump() { this.n = this.n + 1; return this.n; }\n}\n";

#[test]
fn the_annotation_types_the_parameters() {
    clean(&format!("{COUNTER}new Counter(1, \"a\").bump();\n"));
    let e = err(&format!("{COUNTER}new Counter(\"1\", \"a\");\n"));
    assert!(e.contains("Number") && e.contains("\"1\""), "{e}");
    let e = err(&format!("{COUNTER}new Counter(1, 2);\n"));
    assert!(e.contains("String"), "{e}");
    // So the class takes no type arguments for the fields set from them.
    clean(&format!(
        "{COUNTER}/** function f(c: Counter) => Number */\nfunction f(c) {{ return c.bump(); }}\n\
         f(new Counter(0, \"b\"));\n"
    ));
    // And the body is held to it.
    err(
        "class K {\n  /** method constructor(s: String) => Undefined */\n  \
         constructor(s) { this.n = s * 2; }\n}\n",
    );
}

/// One that may be left out (`n?: T`) is an error: `new` passes a
/// class's constructor all its parameters.
#[test]
fn a_parameter_that_may_be_left_out_is_an_error() {
    let e = err(
        "class K {\n  /** method constructor(n?: Number) => Undefined */\n  \
                 constructor(n) { this.n = n ?? 0; }\n}\n",
    );
    assert!(e.contains("declare it `n: Number | Undefined`"), "{e}");
    clean(
        "class K {\n  /** method constructor(n: Number | Undefined) => Undefined */\n  \
         constructor(n) { this.n = n ?? 0; }\n}\nnew K(undefined);\nnew K(2);\n",
    );
    err(
        "class K {\n  /** method constructor(n: Number | Undefined) => Undefined */\n  \
         constructor(n) { this.n = n + 1; }\n}\n",
    );
}

/// The Fresh case: a class naming another, declared after it, as its
/// constructor's parameter type, and an instance built in another module
/// with an arrow for a member the first class calls as a method.
#[test]
fn a_host_built_in_another_module() {
    let widgets = "/** type Host = {picture: (Number) => Number[]} */\n\
        export class Panel {\n  /** method constructor(rt: Runtime) => Undefined */\n  \
        constructor(rt) { this.rt = rt; }\n  \
        /** method draw() => Number */\n  draw() { return this.rt.host.picture(1).length; }\n}\n\
        export class Runtime {\n  /** method constructor(host: Host) => Undefined */\n  \
        constructor(host) { this.host = host; this.panels = new Map(); }\n  \
        open() { const p = new Panel(this); this.panels.set(\"a\", p); return p.draw(); }\n}\n";
    let main = "import { Runtime } from \"./widgets.js\";\n\
        const ed = { pics: [1], picture(h) { return this.pics.map((p) => p + h); } };\n\
        const rt = new Runtime({ picture: (h) => ed.picture(h) });\n\
        rt.open();\n";
    if let Err(e) = check_modules(&[("main.js", main), ("widgets.js", widgets)]) {
        panic!("expected to type-check, got:\n{e}");
    }
    // A host of the wrong type is rejected at the `new`, in the importer.
    let wrong = "import { Runtime } from \"./widgets.js\";\n\
        const rt = new Runtime({ picture: (h) => \"no\" });\n";
    assert!(check_modules(&[("main.js", wrong), ("widgets.js", widgets)]).is_err());
}

#[test]
fn an_annotation_that_does_not_fit_the_constructor_is_an_error() {
    for (src, says) in [
        (
            "class K {\n  /** method constructor(a: Number) => Undefined */\n  \
             constructor(a, b) { this.a = a; this.b = b; }\n}\n",
            "with 1 parameters, for a constructor taking 2",
        ),
        (
            "class K {\n  /** method constructor(b: Number) => Undefined */\n  \
             constructor(a) { this.a = a; }\n}\n",
            "naming the parameter `b` where the constructor has `a`",
        ),
        (
            "class K {\n  /** method constructor(a: Number) => Number */\n  \
             constructor(a) { this.a = a; }\n}\n",
            "a constructor returns `Undefined`",
        ),
    ] {
        let e = err(src);
        assert!(e.contains(says), "{e}\n--- source ---\n{src}");
    }
}

/// The parameter types are the annotation's text, nested brackets,
/// function types and literal types with commas in them included.
#[test]
fn parameter_types_of_every_shape() {
    clean(
        "class K {\n  /** method constructor(\n   *   f: (Number, String) => Boolean,\n   \
         *   m: Map<String, Number[]>,\n   *   r: {a: Number, b: \"x,y\"},\n   \
         *   t: [Number, String],\n   * ) => Undefined */\n  \
         constructor(f, m, r, t) { this.f = f; this.m = m; this.r = r; this.t = t; }\n}\n\
         new K((n, s) => n > s.length, new Map(), {a: 1, b: \"x,y\"}, [1, \"s\"]);\n",
    );
    err(
        "class K {\n  /** method constructor(f: (Number, String) => Boolean) => Undefined */\n  \
         constructor(f) { this.f = f; }\n}\nnew K((n) => \"s\");\n",
    );
}
