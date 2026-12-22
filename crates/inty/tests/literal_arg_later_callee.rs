//! An object literal of literals (`{}`, `{n: "a"}`) passed to a callee
//! whose type isn't known at the call is checked against its parameter
//! once that is known, as at a call of a known function: `{}` fits a
//! `Dict<String>` parameter. Typed on its own first, it was a record,
//! which no `Dict` is. The callee is unknown at the call when it is read
//! off a `const` declared further on, in a callback that runs later
//! (`words: (key) => app.t(key, {})` before `const app = new App()`).
//! Found by the Fresh editor's web client, which bound a `Dict<String>`
//! `const noArgs = {}` to pass instead.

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

const APP: &str = "class App {\n\
                   /** method t(key: String, args: Dict<String>) => String */\n\
                   t(key, args) { return key; }\n}\n";

fn later(args: &str) -> String {
    format!(
        "{APP}/** const words: (String) => String */\n\
         const words = (key) => app.t(key, {args});\nconst app = new App();\n"
    )
}

#[test]
fn a_literal_passed_to_a_callee_known_later_is_checked_against_its_parameter() {
    clean(&later("{}"));
    clean(&later("{ n: \"a\", m: \"b\" }"));
}

// Checked, not taken: a value of another type is still an error.
#[test]
fn a_literal_that_doesnt_fit_the_parameter_known_later_is_an_error() {
    let e = err(&later("{ n: 1 }"));
    assert!(e.contains("String"), "{e}");
    err(&later("[\"a\"]"));
}

// A callee known at the call was always checked so.
#[test]
fn a_literal_passed_to_a_known_callee() {
    clean(&format!(
        "{APP}const app = new App();\nexport const w = app.t(\"k\", {{}});\n"
    ));
}

// A callee nothing makes known: the literal is its own type, as before.
#[test]
fn a_literal_passed_to_a_callee_never_known_is_its_own_type() {
    const F: &str = "const f = (o) => o.get({ x: 1 });\n";
    clean(&format!(
        "{F}export const n = f({{ get: (p) => p.x + 1 }});\n"
    ));
    let e = err(&format!(
        "{F}export const bad = f({{ get: (p) => p.y }});\n"
    ));
    assert!(e.contains("'y'"), "{e}");
}

// One that a function's callers make known: settled as the function is
// generalised, against what its body made of the parameter.
#[test]
fn a_literal_passed_to_a_parameters_member() {
    clean(
        "/** function use(t: (String, Dict<String>) => String) => String */\n\
         function use(t) { return t(\"k\", {}); }\n\
         export const r = (o) => o.t(\"k\", {}) + use(o.t);\n",
    );
}
