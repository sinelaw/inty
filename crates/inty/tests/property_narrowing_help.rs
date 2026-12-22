//! A test of a property doesn't narrow it (a record can change between the
//! test and the use, or the property be a getter), and the error for using
//! one that may be `null` or `undefined` says to copy it into a `const`:
//! wherever the value is used, an operator's operand included. The copy it
//! suggests must check. Also what is said of `PromiseLike`. Found by the
//! Fresh editor's web client.

use inty::frontends::javascript::parse;
use inty::stdlib::initial_env_with_stdlib;

/// Each error rendered as the CLI shows it (its help included).
fn check(src: &str) -> Result<(), String> {
    let render = |e: &inty::error::IntyError| {
        let mut out = Vec::new();
        inty::diagnostics::write_error(&mut out, "t.js", src, e, false).unwrap();
        String::from_utf8_lossy(&out).into_owned()
    };
    let program = parse(src).map_err(|e| format!("parse error: {}", e))?;
    let (env, mut state) = initial_env_with_stdlib().map_err(|e| format!("stdlib: {}", e))?;
    let result = state.infer_program_with_env(&env, &program);
    let errors = state.take_errors();
    if !errors.is_empty() {
        let msgs: Vec<String> = errors.iter().map(render).collect();
        return Err(msgs.join("\n"));
    }
    result.map_err(|e| render(&e))?;
    state.resolve_constraints().map_err(|e| render(&e))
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

/// `src` (a body reading `s.n`, of type `ty`) is an error whose help
/// suggests `test`.
#[track_caller]
fn suggests(ty: &str, body: &str, test: &str) {
    let e = err(&format!(
        "/** function f(s: {{n{ty}}}, t: Number) => Number */\nfunction f(s, t) {{ {body} }}"
    ));
    let want = format!("`const n = s.n; if ({test}) …`");
    assert!(e.contains(&want), "{body}: want {want} in\n{e}");
}

#[test]
fn an_operand_read_off_a_property_says_to_copy_it() {
    for body in [
        "return s.n !== null && 3 <= s.n ? 1 : 0;",
        "return s.n !== null && s.n > 3 ? 1 : 0;",
        "return s.n === null ? 0 : s.n + 1;",
        "return s.n === null ? 0 : 1 + s.n;",
        "return s.n === null ? 0 : s.n * 2;",
        "return s.n === null ? 0 : 2 / s.n;",
        "return s.n === null ? 0 : s.n | 0;",
        "return s.n === null ? 0 : -s.n;",
        "return s.n === null ? 0 : ~s.n;",
        "let x = t; if (s.n !== null) { x += s.n; } return x;",
        "let x = t; if (s.n !== null) { x -= s.n; } return x;",
        "let x = t; if (s.n !== null) { x /= s.n; } return x;",
        "let x = t; if (s.n !== null) { x <<= s.n; } return x;",
        "return s.n === null ? 0 : s.n;",
    ] {
        suggests(": Number | Null", body, "n !== null");
    }
}

#[test]
fn the_test_suggested_is_of_the_nothing_the_type_has() {
    let body = "return s.n ? s.n + 1 : 0;";
    suggests(": Number | Null", body, "n !== null");
    suggests("?: Number", body, "n !== undefined");
    suggests("?: Number | Null", body, "n != null");
}

#[test]
fn the_copy_suggested_checks() {
    clean(
        "/** function f(s: {n: Number | Null}) => Boolean */
        function f(s) { const n = s.n; return n !== null && 3 <= n; }
        /** function g(s: {n?: Number | Null}) => Number */
        function g(s) { const n = s.n; if (n != null) { return n + 1; } return 0; }",
    );
}

// No copy makes a `String | Null` a number: the help isn't given.
#[test]
fn no_copy_is_suggested_where_it_would_not_help() {
    let e = err("/** function f(s: {n: String | Null}) => Number */
        function f(s) { return s.n === null ? 0 : s.n * 2; }");
    assert!(!e.contains("Copy it into"), "{e}");
}

#[test]
fn promise_like_says_what_to_write() {
    let e = err(
        "/** function f(h: PromiseLike<String>) => Promise<String> */
        async function f(h) { return await h; }",
    );
    assert!(e.contains("Write `Promise<T>`"), "{e}");
    clean(
        "/** type Handle<T> = {then: <R>(ok: (T) => R) => Promise<R>, cancel: () => Undefined} */
        /** function f(h: Handle<String>) => Promise<Number> */
        async function f(h) { const s = await h; h.cancel(); return s.length; }",
    );
}

// The property's name isn't always one a variable can have.
#[test]
fn the_copy_suggested_has_a_name_it_can_have() {
    let e = err("/** function f(s: {if: Number | Null}) => Number */
        function f(s) { return s.if * 2; }");
    assert!(
        e.contains("`const value = s.if; if (value !== null) …`"),
        "{e}"
    );
    let e = err("/** function f(s: {s: Number | Null}) => Number */
        function f(s) { return s.s * 2; }");
    assert!(
        e.contains("`const value = s.s; if (value !== null) …`"),
        "{e}"
    );
}
