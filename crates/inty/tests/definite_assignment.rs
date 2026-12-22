//! A `let x;` read where it may not have been assigned yet is of its type
//! or `undefined` (`ast::tdz`). Each program that was accepted here, and
//! isn't now, throws a `TypeError` when it is run: the pass took what one
//! path assigns to be assigned on every path.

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

/// A function that assigns `s` by `assign`, and then reads it by `read`.
fn program(assign: &str, read: &str) -> String {
    format!(
        "/** function g() => String */\nfunction g() {{ throw new Error(\"no\"); }}\n\
         /** function f(c: Boolean, xs: String[]) => Number */\n\
         export function f(c, xs) {{\n  void c; void xs;\n  let s;\n  {assign}\n  {read}\n}}\n"
    )
}

#[track_caller]
fn ok(src: &str) {
    if let Err(e) = check(src) {
        panic!("expected to type-check, got:\n{e}\n--- source ---\n{src}");
    }
}

#[track_caller]
fn may_be_undefined(src: &str) {
    match check(src) {
        Ok(()) => panic!("expected an error\n--- source ---\n{src}"),
        Err(e) => assert!(
            e.contains("Property 'length' not found") && e.contains("Undefined"),
            "{e}\n--- source ---\n{src}"
        ),
    }
}

const READ: &str = "return s.length;";

#[test]
fn an_assignment_that_may_not_run_leaves_it_undefined() {
    for assign in [
        "if (c) { s = \"a\"; }",
        "for (const x of xs) { s = x; }",
        "try { g(); s = \"a\"; } catch (e) { void e; }",
        "c && (s = \"a\");",
        "c ? (s = \"a\") : \"\";",
        "const h = () => { if (c) { return; } s = \"a\"; }; h();",
        "switch (xs.length) { case 1: s = \"a\"; break; }",
        "while (c) { s = \"a\"; }",
        "const h = async () => { await Promise.resolve(1); s = \"a\"; }; void h();",
    ] {
        may_be_undefined(&program(assign, READ));
        // Tested, it is a value.
        for read in [
            "if (s === undefined) { return 0; } return s.length;",
            "return s === undefined ? 0 : s.length;",
            "if (s) { return s.length; } return 0;",
            "const t = s; return t === undefined ? 0 : t.length;",
        ] {
            ok(&program(assign, read));
        }
    }
}

#[test]
fn an_assignment_on_every_path_gives_it_a_value() {
    for assign in [
        "if (c) { s = \"a\"; } else { s = \"b\"; }",
        "try { s = g(); } catch (e) { void e; s = \"b\"; }",
        "try { s = g(); } catch (e) { void e; return 0; }",
        "switch (xs.length) { case 1: s = \"a\"; break; default: s = \"b\"; }",
        "for (let i = 0; i < 4; i++) { s = \"a\"; if (c) { break; } }",
        "const h = () => { s = \"a\"; }; h();",
    ] {
        ok(&program(assign, READ));
    }
    // `await` of the call that assigns it.
    ok(
        "let s;\nasync function f() { await Promise.resolve(1); s = \"a\"; }\n\
        async function main() { await f(); void s.length; }\nvoid main();",
    );
}

/// The usual ways to use a variable that starts `undefined`.
#[test]
fn a_test_of_it_narrows_it_in_place() {
    ok("/** function best(xs: Number[]) => Number */\n\
        export function best(xs) {\n  let b;\n  \
        for (const x of xs) { if (b === undefined || x > b) { b = x; } }\n  \
        return b === undefined ? 0 : b;\n}\n");
    ok(
        "let s;\nconst read = () => { if (s === undefined) { return 0; } return s.length; };\n\
        read();\ns = \"a\";\nread();\n",
    );
}

/// It holds `undefined` still when a callback given away before runs, by a
/// call or, for a timer's, because an exception ended the function first.
#[test]
fn a_function_given_away_before_the_assignment_may_read_undefined() {
    const R: &str = "class R {\n  /** constructor(f: () => Number) */\n  \
                     constructor(f) { this.f = f; }\n  run() { return this.f(); }\n}\n";
    for rest in [
        "let s;\nconst r = new R(() => s.length);\nr.run();\ns = \"a\";",
        "const r = new R(() => s.length);\nlet s;\nr.run();\ns = \"a\";",
        "let s;\nconst r = new R(() => f());\nconst f = () => s.length;\nr.run();\ns = \"a\";",
        "/** function g() => Undefined */\nfunction g() { throw new Error(\"no\"); }\n\
         function h() { let s; setTimeout(() => { void s.length; }, 0); g(); s = \"a\"; }\n\
         try { h(); } catch (e) { void e; }\nvoid R;",
    ] {
        may_be_undefined(&format!("{R}{rest}\n"));
    }
    ok(&format!(
        "{R}let s;\ns = \"a\";\nconst r = new R(() => s.length);\nr.run();\n"
    ));
}
