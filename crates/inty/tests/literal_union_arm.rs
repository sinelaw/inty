//! An array or object literal where a union with one array (dictionary)
//! arm is expected, as the Fresh editor's `Json` (`Null | Boolean |
//! Number | String | Json[] | Dict<Json>`) is: the literal is that arm,
//! its elements checked against `Json`. Synthesised first, `["a"]` was a
//! `String[]`, which fits no arm, as an array is invariant.
//!
//! A `String[]` *variable* still isn't a `Json`: the callee could push a
//! number into it through `Json[]`. Its error now says so (the note an
//! array mismatch gets), and a copy, `[...names]`, is a literal.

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

const JSON: &str = "/** type Json = Null | Boolean | Number | String | Json[] | Dict<Json> */\n\
                    /** function send(j: Json) => String */\nfunction send(j) { return JSON.stringify(j); }\n\
                    /** const names: String[] */\nconst names = [\"a\"];\n";

#[test]
fn an_array_literal_is_the_unions_array_arm() {
    clean(&format!(
        "{JSON}send([\"a\", \"b\"]);\nsend([1, \"a\", null, [true]]);\nsend([]);\n"
    ));
    // A copy of a `String[]` is a literal too.
    clean(&format!("{JSON}send([...names]);\n"));
    // Nested, through the dictionary arm.
    clean(&format!(
        "{JSON}send({{ list: [...names], n: 1, deep: {{ xs: [\"a\"] }} }});\n"
    ));
}

#[test]
fn an_object_literal_is_the_unions_dictionary_arm() {
    clean(&format!("{JSON}send({{ a: \"x\", b: [1, 2] }});\n"));
    // Not when a record arm could be it: the keys choose, as before.
    clean(
        "/** type V = {kind: \"a\", n: Number} | Dict<String> */\n\
         /** const v: V */\nconst v = { kind: \"a\", n: 1 };\n",
    );
}

// The element is still checked against the arm's element type.
#[test]
fn an_element_that_fits_no_arm_is_rejected() {
    err(&format!("{JSON}send([() => 1]);\n"));
    err(&format!("{JSON}send({{ f: () => 1 }});\n"));
}

// A `String[]` variable is not a `Json[]`, and the error says why.
#[test]
fn an_array_variable_is_not_the_wider_array_and_the_error_says_why() {
    let e = err(&format!("{JSON}send(names);\n"));
    assert!(e.contains("an array can be written to"), "{e}");
    let e = err(&format!(
        "{JSON}/** const d: Dict<String> */\nconst d = {{}};\nsend(d);\n"
    ));
    assert!(e.contains("a `Dict` can be written to"), "{e}");
}
