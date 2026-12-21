//! An object literal where a union of records with optional fields is
//! expected. Found by the Fresh editor's plugin API generator, which wrote
//! every optional field inside a union as `x: T | Undefined` because
//! `{kind: "a", l?: String} | {kind: "b", l?: String}` didn't take
//! `{kind: "a"}`: the arm was chosen by an exact match of the literal's
//! keys, so a literal leaving out an optional field matched no arm and
//! fell to synthesis, which widened its tag to `String`.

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

const R: &str = "/** type R = {kind: \"a\", l?: String} | {kind: \"b\", l?: String} */\n\
                 /** function f(r: R) => R */\n\
                 function f(r) { return r; }\n";

// The generator's own report (`shared-plugin-code-design.md` §7).
#[test]
fn a_literal_may_leave_out_an_arms_optional_field() {
    clean(&format!(
        "{R}/** const x: R */\nconst x = {{ kind: \"a\" }};\n\
         f(x);\nf({{ kind: \"b\" }});\nf({{ kind: \"b\", l: \"s\" }});\n"
    ));
}

// The other union it reported: arms with different fields, one optional.
#[test]
fn a_literal_may_leave_out_the_optional_field_of_one_arm() {
    clean(
        "/** type S = {kind: \"b\", label: String | Null} | {kind: \"c\", label: String | Null} \
         | {kind: \"d\", error?: String} */\n\
         /** function f(s: S) => S */\nfunction f(s) { return s; }\n\
         f({ kind: \"d\" });\nf({ kind: \"d\", error: \"e\" });\nf({ kind: \"b\", label: null });\n",
    );
}

// Named arms (the web client's README: "a union of *named* records with
// optional fields can still trip the union bug").
#[test]
fn named_arms_take_a_literal_leaving_out_an_optional_field() {
    clean(
        "/** type A = {kind: \"a\", l?: String} */\n/** type B = {kind: \"b\", l?: String} */\n\
         /** type R = A | B */\n/** function f(r: R) => R */\nfunction f(r) { return r; }\n\
         /** const x: R */\nconst x = { kind: \"a\" };\n\
         /** const a: A */\nconst a = { kind: \"a\" };\nf(x);\nf(a);\nf({ kind: \"b\" });\n",
    );
}

// The arm whose tag the literal writes, though another arm's keys are
// exactly the literal's.
#[test]
fn the_tag_chooses_between_an_exact_arm_and_one_with_optional_fields() {
    clean(
        "/** type R = {kind: \"a\"} | {kind: \"b\", l?: String} */\n\
         /** const x: R */\nconst x = { kind: \"b\" };\n/** const y: R */\nconst y = { kind: \"a\" };\n",
    );
    // No tag: the arm with exactly the literal's keys.
    clean("/** type Q = {a: Number} | {a: Number, b?: String} */\n/** const q: Q */\nconst q = { a: 1 };\n");
}

// What the literal writes is still checked against the arm.
#[test]
fn a_literal_fitting_no_arm_is_still_rejected() {
    err(&format!("{R}f({{ kind: \"c\" }});\n"));
    err(&format!("{R}f({{ kind: \"a\", l: 1 }});\n"));
    err(&format!("{R}f({{ kind: \"a\", m: \"s\" }});\n"));
    // A required field left out is still missing.
    err("/** type T = {kind: \"a\", l: String} | {kind: \"b\"} */\n/** const t: T */\nconst t = { kind: \"a\" };\n");
}
