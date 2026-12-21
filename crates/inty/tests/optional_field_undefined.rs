//! `x?: T` is a field that may be left out, not one that may hold
//! `undefined` (TypeScript's `exactOptionalPropertyTypes`). It has to be:
//! `{x: 0, ...o}` is typed `{x: T}`, which a written `x: undefined` would
//! make `undefined`. Writing `undefined` there is an error, as it was, but
//! the error now says what `?` means and how to say "may be `undefined`".
//! Found by the Fresh editor's plugin API generator, whose option bags
//! came from TypeScript, where `x?: T` takes `undefined`.

use inty::frontends::javascript::parse;
use inty::stdlib::initial_env_with_stdlib;

/// Each error, with its notes (`{:?}` shows the help text).
fn check(src: &str) -> Result<(), String> {
    let program = parse(src).map_err(|e| format!("parse error: {}", e))?;
    let (env, mut state) = initial_env_with_stdlib().map_err(|e| format!("stdlib: {}", e))?;
    let result = state.infer_program_with_env(&env, &program);
    let errors = state.take_errors();
    if !errors.is_empty() {
        let msgs: Vec<String> = errors.iter().map(|e| format!("{e:?}")).collect();
        return Err(msgs.join("\n"));
    }
    result.map_err(|e| format!("{e:?}"))?;
    state.resolve_constraints().map_err(|e| format!("{e:?}"))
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

const F: &str =
    "/** function f(o: {x?: Number}) => Number */\nfunction f(o) { return o.x ?? 0; }\n";
const HELP: &str = "`x?: Number` is a field that may be left out, not one that may be `undefined`";

#[test]
fn undefined_in_an_optional_field_says_what_the_question_mark_means() {
    for written in [
        "f({ x: undefined });",
        "/** const o: {x?: Number} */\nconst o = { x: undefined };",
        "/** const u: Number | Undefined */\nconst u = Math.random() > 0.5 ? 1 : undefined;\nf({ x: u });",
    ] {
        let e = err(&format!("{F}{written}\n"));
        assert!(e.contains(HELP), "no help for `{written}`:\n{e}");
        assert!(e.contains("`x?: Number | Undefined`"), "{e}");
    }
}

// The way to say it, which the help names.
#[test]
fn an_optional_field_of_a_type_with_undefined_takes_undefined() {
    clean(
        "/** function f(o: {x?: Number | Undefined}) => Number */\n\
         function f(o) { return o.x ?? 0; }\n\
         f({});\nf({ x: 1 });\nf({ x: undefined });\n",
    );
}

// Why `x: undefined` isn't taken: a spread over defaults keeps the
// default's type for a field the spread record may leave out.
#[test]
fn a_spread_over_defaults_relies_on_an_optional_field_being_left_out() {
    clean(&format!(
        "{F}/** function take(n: Number) => Number */\nfunction take(n) {{ return n; }}\n\
         /** function g(o: {{x?: Number}}) => Number */\n\
         function g(o) {{ const d = {{ x: 0, ...o }}; return take(d.x); }}\n"
    ));
}

// The help is only for an optional field, and only when `undefined` is why.
#[test]
fn other_mismatches_have_no_such_help() {
    let required = err(
        "/** function g(o: {x: Number}) => Number */\nfunction g(o) { return o.x; }\n\
         g({ x: undefined });\n",
    );
    assert!(!required.contains("may be left out"), "{required}");
    let wrong = err(&format!("{F}f({{ x: \"s\" }});\n"));
    assert!(!wrong.contains("may be left out"), "{wrong}");
}

// A value that isn't simple (a call) isn't checked again for the help:
// checking a call solves constraints, which a check that is undone
// mustn't (a debug build's `restore_snapshot` asserts it). The error is
// reported as before.
#[test]
fn a_call_in_an_optional_field_is_not_checked_again() {
    let e = err(&format!("{F}f({{ x: String(1) }});\n"));
    assert!(!e.contains("may be left out"), "{e}");
    let e = err(&format!("{F}f({{ x: [1].map((n) => `${{n}}`) }});\n"));
    assert!(!e.contains("may be left out"), "{e}");
}
