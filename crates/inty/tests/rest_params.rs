//! Rest parameters. inty has no variadic calls: `function f(a, ...xs)` is
//! `a` and eight optional parameters of one type, collected into `xs`.
//! Found converting the Fresh editor's plugins (13 typed rest parameters,
//! `t(key, ...args)`, `pathJoin(...parts)`):
//!
//! - a call passing more than eight was "the function takes 9
//!   arguments, but 10 are passed", with a help about `name?: T` that
//!   said nothing of the rest parameter (0.1.2 said "a rest parameter:
//!   inty has no variadic calls" of the function itself);
//! - an annotation couldn't say one: `(key: String, ...args: String[])`
//!   was "unexpected character '.'";
//! - a type with one printed its eight parameters, and read back (an
//!   annotation `inty` writes, a hover) under names no source can say.

use inty::frontends::javascript::parse;
use inty::stdlib::initial_env_with_stdlib;

/// Each error, with its notes (`{:?}` shows the help text).
fn check(src: &str) -> Result<(), String> {
    let program = parse(src).map_err(|e| format!("parse error: {}", e))?;
    let (env, mut state) = initial_env_with_stdlib().map_err(|e| format!("stdlib: {}", e))?;
    let result = state.infer_program_with_env(&env, &program);
    let errors = state.take_errors();
    if !errors.is_empty() {
        let msgs: Vec<String> = errors
            .iter()
            .map(|e| {
                let mut out = Vec::new();
                inty::diagnostics::write_error(&mut out, "t.js", src, e, false).unwrap();
                String::from_utf8_lossy(&out).into_owned()
            })
            .collect();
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

const JOIN: &str = "function join(sep, ...parts) { return parts.join(sep); }\n";

#[test]
fn up_to_eight_arguments_of_one_type() {
    clean(&format!(
        "{JOIN}join(\",\");\njoin(\",\", \"a\");\njoin(\",\", \"a\", \"b\", \"c\", \"d\", \"e\", \"f\", \"g\", \"h\");\n"
    ));
    err(&format!("{JOIN}join(\",\", \"a\", 1);\n"));
}

#[test]
fn too_many_arguments_name_the_rest_parameter_and_its_limit() {
    let e = err(&format!(
        "{JOIN}join(\",\", \"a\", \"b\", \"c\", \"d\", \"e\", \"f\", \"g\", \"h\", \"i\");\n"
    ));
    assert!(e.contains("(1 and 8 for `...parts`)"), "{e}");
    assert!(e.contains("inty has no variadic calls"), "{e}");
    assert!(!e.contains("name?: T"), "{e}");
    // Too few is about the fixed ones: no word of the rest parameter.
    let e = err("function f(a, b, ...xs) { return a + b + xs.length; }\nf(1);\n");
    assert!(!e.contains("...xs") && !e.contains("variadic"), "{e}");
}

#[test]
fn an_annotation_says_a_rest_parameter() {
    clean(
        "/** function t(key: String, ...args: String[]) => String */\n\
         function t(key, ...args) { return key + args.join(\"\"); }\n\
         t(\"k\");\nt(\"k\", \"a\", \"b\");\n\
         /** const u: (a: Number, ...more: Number[]) => Number */\n\
         const u = (a, ...more) => a + more.length;\nu(1, 2, 3);\n",
    );
    // Its arguments are checked against its element type.
    err(
        "/** function t(key: String, ...args: String[]) => String */\n\
         function t(key, ...args) { return key; }\nt(\"k\", 1);\n",
    );
    // An array type, and last.
    let e = err("/** const f: (...xs: Number) => Number */\nconst f = (...xs) => 1;\n");
    assert!(e.contains("a rest parameter's type is an array"), "{e}");
    let e =
        err("/** const f: (...xs: Number[], y: Number) => Number */\nconst f = (...xs) => 1;\n");
    assert!(e.contains("is the last"), "{e}");
}

#[test]
fn a_type_with_a_rest_parameter_prints_as_one() {
    let e = err("/** const u: (a: Number, ...more: Number[]) => Number */\n\
         const u = (a, ...more) => a + more.length;\n\
         /** const z: (String) => Number */\nconst z = u;\n");
    assert!(e.contains("(Number, ...more: Number[]) => Number"), "{e}");
}
