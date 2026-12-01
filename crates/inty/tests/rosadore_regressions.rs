//! Regression tests for the gaps found by checking all of Rosadore's
//! `web/` (its `#platform` layer, workers and worklet) with inty
//! `6d0b393`. Each test is the minimal repro from the report
//! (Rosadore's `docs/inty-notes.md`, "Checking all of `web/`").

use inty::frontends::javascript::parse;
use inty::stdlib::initial_env_with_stdlib;

/// Type-check `src` against the stdlib; `Err` carries every diagnostic.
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
fn ok(src: &str) {
    if let Err(e) = check(src) {
        panic!(
            "expected to type-check, got:\n{}\n--- source ---\n{}",
            e, src
        );
    }
}

#[track_caller]
fn err(src: &str) -> String {
    match check(src) {
        Ok(()) => panic!("expected a type error\n--- source ---\n{}", src),
        Err(e) => e,
    }
}

// Optional fields: reading `f?: T` gives `T | Undefined` and doesn't
// decide whether the field is there, so a caller may still leave it out.
#[test]
fn reading_an_optional_field_leaves_it_optional() {
    ok("
        /** type K = {id: String, at?: Number} */
        /** function f(k: K) => Number */
        function f(k) { const a = k.at; if (a === undefined) return 0; return a; }
        f({id: \"a\"});
        f({id: \"b\", at: 2});
    ");
    // The read may be `undefined`.
    let e = err("
        /** type K = {id: String, at?: Number} */
        /** function g(k: K) => Number */
        function g(k) { return k.at + 1; }
    ");
    assert!(e.contains("Undefined"), "{e}");
    let e = err("
        /** type S = {say?: String} */
        /** function h(s: S) => Number */
        function h(s) { return s.say.length; }
    ");
    assert!(e.contains("undefined"), "{e}");
}

// Storing to an optional field of an annotated record keeps it optional.
#[test]
fn storing_to_an_optional_field() {
    ok("
        /** const cfg: {codec: String, n?: Number} */
        const cfg = {codec: \"x\"};
        cfg.n = 1;
    ");
    let e = err("
        /** const cfg: {codec: String, n?: Number} */
        const cfg = {codec: \"x\"};
        cfg.n = \"one\";
    ");
    assert!(e.contains("String") || e.contains("Number"), "{e}");
}

// A presence conflict names the field, rather than reading as an arity
// error.
#[test]
fn a_presence_conflict_names_the_field() {
    let e = err("
        /** type Opt = {name: String, tag?: String} */
        /** const without: Opt */
        const without = { name: \"a\" };
        /** function need(o: {name: String, tag: String}) => String */
        function need(o) { return o.tag; }
        need(without);
    ");
    assert!(e.contains("'tag'"), "{e}");
    assert!(!e.contains("a function that"), "{e}");
}
