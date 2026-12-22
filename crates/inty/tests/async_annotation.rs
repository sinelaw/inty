//! `/** async function f(…) => Promise<R> */` and `/** async method m(…)
//! => Promise<R> */` are read as `function` and `method` are: the
//! annotation gives the whole type, as TypeScript's does. They were taken
//! for prose doc comments, so the function was inferred as if it had no
//! annotation at all.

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

#[test]
fn an_async_function_annotation_is_read() {
    clean(
        "/** async function f(x: Number) => Promise<Number> */\n\
         async function f(x) { return x + 1; }\n",
    );
    // The body is held to it: these passed when the annotation was taken
    // for prose.
    err("/** async function f(x: Number) => Promise<String> */\n\
         async function f(x) { return x + 1; }\n");
    // Its result is the whole type's, a promise, as for `function`.
    let e = err("/** async function f(x: Number) => Number */\n\
                 async function f(x) { return x; }\n");
    assert!(e.contains("Promise<Number>"), "{e}");
}

#[test]
fn an_async_function_annotation_with_type_parameters() {
    clean(
        "/** async function g<R>(p: Promise<R>) => Promise<R[]> */\n\
         async function g(p) { return [await p]; }\n",
    );
    // Checked with the type parameter rigid.
    let e = err("/** async function g<R>(x: R) => Promise<R[]> */\n\
                 async function g(x) { return [await x]; }\n");
    assert!(e.contains("type parameter may stand for a promise"), "{e}");
}

#[test]
fn exported_and_margin_led_async_annotations_are_read() {
    err(
        "/** export async function f(x: Number) => Promise<String> */\n\
         export async function f(x) { return x + 1; }\n",
    );
    err(
        "/**\n * async function f(x: Number) => Promise<String>\n */\n\
         async function f(x) { return x + 1; }\n",
    );
    // Prose that starts with the words is still prose.
    clean(
        "/**\n * async function wrappers are handy here\n */\n\
           async function f(x) { return x; }\n",
    );
}

#[test]
fn an_async_method_annotation_is_read() {
    clean(
        "class C {\n\
           /** async method m(s: String) => Promise<Number> */\n\
           async m(s) { return s.length; }\n\
         }\n",
    );
    err("class C {\n\
           /** async method m(s: String) => Promise<String> */\n\
           async m(s) { return s.length; }\n\
         }\n");
}
