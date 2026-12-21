//! A function literal with a default parameter, checked against a type
//! that declares the parameter optional (`opts?: T`), takes the default's
//! type from it: in `(opts = {}) => opts.windowId ?? 1` against
//! `(opts?: {windowId?: Number}) => Number`, `opts` is a `{windowId?:
//! Number}`. It took the default's own type, `{}`, so reading `windowId`
//! was "Property 'windowId' not found in type {}". (The Fresh editor's web
//! client leaves `createTerminal` unchecked for it, `editor_api.members`:
//! "inty does not take `{}` as a record whose fields are all optional, so
//! the default can't be written yet".)
//!
//! And an assignment of an object literal to a variable of a declared
//! record type is checked against that type, as the declaration's value
//! is: `o = {}` to a `{a?: Number}` leaves `a` out of that value, not out
//! of every value `o` holds.

use inty::frontends::javascript::parse;
use inty::stdlib::initial_env_with_stdlib;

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

const API: &str = "/** type Options = {windowId?: Number, cwd?: String} */\n\
     /** const api: {createTerminal: (opts?: Options) => Number} */\n";

#[test]
fn a_default_takes_the_declared_parameter_type() {
    clean(&format!(
        "{API}const api = {{ createTerminal: (opts = {{}}) => opts.windowId ?? 1 }};\n\
         api.createTerminal();\napi.createTerminal({{ cwd: \"/\" }});\n"
    ));
    // With a default that sets a field.
    clean(&format!(
        "{API}const api = {{ createTerminal: (opts = {{ windowId: 0 }}) => \
         (opts.windowId ?? 1) + (opts.cwd ?? \"\").length }};\n"
    ));
    // As an argument.
    clean(
        "/** function run(f: (opts?: {n?: Number}) => Number) => Number */\n\
         function run(f) { return f(); }\nrun((opts = {}) => opts.n ?? 0);\n",
    );
}

#[test]
fn a_default_of_the_wrong_type_is_still_rejected() {
    err(&format!(
        "{API}const api = {{ createTerminal: (opts = 3) => 1 }};\n"
    ));
    err(&format!(
        "{API}const api = {{ createTerminal: (opts = {{ windowId: \"w\" }}) => 1 }};\n"
    ));
    // And the body is held to the declared type.
    err(&format!(
        "{API}const api = {{ createTerminal: (opts = {{}}) => opts.windowId.length }};\n"
    ));
    err(&format!(
        "{API}const api = {{ createTerminal: (opts = {{}}) => opts.other ?? 1 }};\n"
    ));
}

#[test]
fn assigning_a_literal_to_a_declared_record() {
    clean("/** let o: {a?: Number} */\nlet o = {a: 1};\no = {};\no = {a: 2};\n");
    clean("/** let o: {a?: Number, b: String} */\nlet o = {b: \"x\"};\no = {a: 1, b: \"y\"};\n");
    err("/** let o: {a?: Number} */\nlet o = {};\no = {a: \"s\"};\n");
    err("/** let o: {a?: Number, b: String} */\nlet o = {b: \"x\"};\no = {a: 1};\n");
}

// Where the slot's type has `Undefined` in it, a parameter with a default
// (or a rest parameter) takes that type whole: parameters are invariant,
// so the literal fits its slot only so. (Taking the type without its
// `Undefined` rejected these.)
#[test]
fn a_default_where_undefined_is_expected() {
    clean(
        "/** function run(f: (n: Number | Undefined) => String) => String */\n\
         function run(f) { return f(undefined); }\n\
         run((n = 0) => String(n));\n\
         /** function count(f: (x: Number | Undefined) => Number) => Number */\n\
         function count(f) { return f(1); }\n\
         count((...xs) => xs.length);\n",
    );
}
