//! An optional parameter, `b?: T`, as an optional field: one a caller may
//! leave out, not one it may pass `undefined`. Passing `undefined` (or a
//! `T | Undefined`, such as `xs.at(0)`) is an error, as it was, and the
//! error now says what `?` means and how to say "may be `undefined`".
//! And a binding's annotation keeps its function's optional parameter
//! optional to callers: `/** const t: (k: String, a?: Number) => R */
//! const t = (k, a) => …` is called as `t("k")`. It was taken as the
//! arrow's own required parameter, so `t("k")` was an arity error.
//! Found by the Fresh editor's web client, whose plugin API's
//! `t(key, args?)` passed an empty map for a missing `args`.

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

const T: &str = "/** function t(key: String, args?: Number) => Number */\n\
                 function t(key, args) { return args ?? 0; }\n\
                 /** const xs: Number[] */\nconst xs = [1];\n";
const HELP: &str = "`args` is an optional parameter of type `Number`: it may be left out, but it may not be passed `undefined`";

#[test]
fn undefined_passed_to_an_optional_parameter_says_what_the_question_mark_means() {
    for call in ["t(\"k\", undefined);", "t(\"k\", xs.at(0));"] {
        let e = err(&format!("{T}{call}\n"));
        assert!(e.contains(HELP), "no help for `{call}`:\n{e}");
        assert!(e.contains("`args?: Number | Undefined`"), "{e}");
    }
}

// An argument that wouldn't fit even with `undefined` isn't about `?`.
#[test]
fn the_help_is_only_when_undefined_is_why() {
    for call in [
        "t(\"k\", \"s\");",
        "t(\"k\", xs.at(0) === 1 ? \"s\" : undefined);",
    ] {
        let e = err(&format!("{T}{call}\n"));
        assert!(!e.contains("may be left out"), "help for `{call}`:\n{e}");
    }
}

// The way to say it, which the help names.
#[test]
fn an_optional_parameter_of_a_type_with_undefined_takes_undefined() {
    clean(
        "/** function t(key: String, args?: Number | Undefined) => Number */\n\
         function t(key, args) { return args ?? 0; }\n\
         /** const xs: Number[] */\nconst xs = [1];\n\
         t(\"k\");\nt(\"k\", 1);\nt(\"k\", undefined);\nt(\"k\", xs.at(0));\n",
    );
}

// The arrow a binding's annotation types: its `?` is the callers'.
#[test]
fn an_annotated_bindings_function_may_be_called_without_its_optional_parameter() {
    for kind in ["const", "let"] {
        clean(&format!(
            "/** const t: (key: String, args?: Number) => Number */\n\
             {kind} t = (key, args) => args ?? 0;\n\
             export const r = [t(\"k\"), t(\"k\", 2)];\n"
        ));
    }
    // A generic one, whose annotation is checked with its variables rigid.
    clean(
        "/** const u: <a>(x: a, y?: a) => a */\nconst u = (x, y) => y ?? x;\n\
         export const r = [u(1), u(1, 2)];\nexport const s = u(\"a\", \"b\");\n",
    );
}

// In the body it is `T | Undefined`, as a declared function's is.
#[test]
fn an_annotated_bindings_optional_parameter_may_be_undefined_in_its_body() {
    err("/** const t: (key: String, args?: Number) => Number */\nconst t = (key, args) => args;\n");
    err("/** const u: <a>(x: a, y?: a) => a */\nconst u = (x, y) => y;\n");
}

// And `undefined` passed to it is the same error, with the same help.
#[test]
fn undefined_passed_to_an_annotated_bindings_optional_parameter() {
    let e = err("/** const t: (key: String, args?: Number) => Number */\n\
         const t = (key, args) => args ?? 0;\nt(\"k\", undefined);\n");
    assert!(
        e.contains("may be left out, but it may not be passed `undefined`"),
        "{e}"
    );
    assert!(e.contains("Number | Undefined"), "{e}");
}

// A callback's optional parameter is still one it may be passed: `xs.map`
// passes the index whatever the callback's type says.
#[test]
fn a_callback_given_where_a_parameter_is_optional_is_still_passed_it() {
    clean(
        "/** const xs: Number[] */\nconst xs = [1];\n\
         export const ys = xs.map((x, i) => x + i);\n",
    );
}

// A parameter with a default: `undefined` passed to it is refused as it
// was, and the help is right for it too (leave the argument out; the
// `| Undefined` it offers is only for a parameter without a default).
#[test]
fn undefined_passed_to_a_parameter_with_a_default() {
    let e = err("function f(a, b = 1) { return a + b; }\nexport const r = f(1, undefined);\n");
    assert!(e.contains("Leave the argument out"), "{e}");
    assert!(e.contains("for a parameter without a default"), "{e}");
    clean("function f(a, b = 1) { return a + b; }\nexport const r = f(1);\n");
}
