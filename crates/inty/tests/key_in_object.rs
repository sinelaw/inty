//! `k in o` tests an object for a key: on a primitive or nothing it throws
//! a `TypeError`, so `o` must be an object (`Keyed`). So must the right of
//! `x instanceof C`.

use inty::frontends::javascript::parse;
use inty::stdlib::initial_env_with_stdlib;

fn check(src: &str) -> Result<(), String> {
    let program = parse(src).map_err(|e| format!("parse error: {e}"))?;
    let (env, mut state) = initial_env_with_stdlib().map_err(|e| format!("stdlib: {e}"))?;
    let result = state.infer_program_with_env(&env, &program);
    let errors = state.take_errors();
    if !errors.is_empty() {
        let msgs: Vec<String> = errors.iter().map(|e| e.to_string()).collect();
        return Err(msgs.join("\n"));
    }
    result.map_err(|e| e.to_string())?;
    state.resolve_constraints().map_err(|e| e.to_string())
}

#[test]
fn an_object_can_be_tested_for_a_key() {
    for src in [
        "export const a = \"x\" in { x: 1 };",
        "export const a = \"length\" in [1, 2];",
        "export const a = 0 in [1, 2];",
        "export const a = \"x\" in (() => 1);",
        "export const a = \"x\" in new Map();",
        "/** function f(o: {x: Number} | Null) => Boolean */\n\
         export function f(o) { return o !== null && \"x\" in o; }",
        // Not known here, it is at each call.
        "function has(o) { return \"x\" in o; }\nexport const a = has({ y: 1 });\nexport const b = has([1]);",
        "/** const has: <T> where Keyed T => (o: T) => Boolean */\nconst has = (o) => \"x\" in o;\n\
         export const a = has({ y: 1 });",
    ] {
        if let Err(e) = check(src) {
            panic!("expected to type-check, got:\n{e}\n--- source ---\n{src}");
        }
    }
}

#[test]
fn what_is_not_an_object_cannot() {
    for src in [
        "export const a = \"toString\" in \"abc\";",
        "export const a = \"x\" in 5;",
        "export const a = \"x\" in undefined;",
        "/** function f(o: {x: Number} | Null) => Boolean */\nexport function f(o) { return \"x\" in o; }",
        "function has(o) { return \"x\" in o; }\nexport const a = has(5);",
        // A type parameter may be a number, unless it says it isn't.
        "/** function has<T>(o: T) => Boolean */\nexport function has(o) { return \"x\" in o; }",
        "/** const has: <T> where Keyed T => (o: T) => Boolean */\nconst has = (o) => \"x\" in o;\n\
         export const a = has(\"s\");",
    ] {
        match check(src) {
            Ok(()) => panic!("expected an error\n--- source ---\n{src}"),
            Err(e) => assert!(!e.contains("parse error"), "{e}\n--- source ---\n{src}"),
        }
    }
}

#[test]
fn instanceof_needs_an_object_on_its_right() {
    const A: &str = "class A { }\n";
    for (src, ok) in [
        ("export const a = {} instanceof A;", true),
        ("export const a = {} instanceof Map;", true),
        (
            "function is(x, C) { return x instanceof C; }\nexport const a = is({}, A);",
            true,
        ),
        ("export const a = {} instanceof 3;", false),
        ("export const a = {} instanceof undefined;", false),
        (
            "function is(x, C) { return x instanceof C; }\nexport const a = is({}, \"A\");",
            false,
        ),
        (
            "/** function f(c: Boolean) => Boolean */\n\
             export function f(c) { let C; if (c) { C = A; } return {} instanceof C; }",
            false,
        ),
    ] {
        let result = check(&format!("{A}{src}\n"));
        assert_eq!(result.is_ok(), ok, "{result:?}\n--- source ---\n{src}");
    }
}
