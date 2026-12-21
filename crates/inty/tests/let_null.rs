//! A `let` that starts out `null` (or `undefined`) and is assigned later,
//! the idiom of a value a `try` may not produce:
//!
//! ```js
//! let text = null;
//! try { text = (await rpcIn(win, "fs.read", { path })).text; } catch (_e) { }
//! return text;
//! ```
//!
//! It was typed by its initialiser, `Null`, so any value stored was an
//! error ("expected 'Null', found 'String'"); the Fresh editor's web client
//! annotates each such binding (`/** let text: String | Null */`). It is
//! now `Null | a`, its `a` decided by what is stored, as an unannotated
//! `let x;` holds what is stored in it.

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

const RPC: &str = "/** function rpc(m: String) => Promise<{text: String}> */\n\
                   function rpc(m) { return Promise.resolve({ text: m }); }\n\
                   function rpcIn(w, op) { return rpc(op); }\n";

// Fresh `editor_plugins.js:2661` (`readFile`), without its annotation.
#[test]
fn a_let_starting_null_takes_what_a_try_stores() {
    clean(&format!(
        "{RPC}/** async function read() => Promise<String | Null> */\n\
         async function read() {{\n\
           let text = null;\n\
           try {{ text = (await rpcIn(1, \"fs.read\")).text; }} catch (_e) {{ }}\n\
           return text;\n\
         }}\n"
    ));
}

// Its type, unannotated: `String | Null` (not `"a" | Null`).
#[test]
fn the_stored_values_decide_its_value_type() {
    clean(
        "/** function g(c: Boolean) => String | Null */\n\
         function g(c) { let x = null; if (c) { x = \"a\"; } else { x = \"b\"; } return x; }\n\
         /** function h(c: Boolean) => Number */\n\
         function h(c) { let x = undefined; if (c) x = 1; return x ?? 0; }\n\
         /** function len(c: Boolean) => Number */\n\
         function len(c) { let x = null; if (c) x = \"s\"; const v = x; return v === null ? 0 : v.length; }\n",
    );
}

// It is still a sum, and still of one value type.
#[test]
fn it_is_a_sum_of_one_value_type() {
    let e = err(
        "/** function take(s: String) => String */\nfunction take(s) { return s; }\n\
         function k(c) { let x = null; if (c) x = \"s\"; return take(x); }\n",
    );
    assert!(e.contains("String | Null"), "{e}");
    err("function m() { let x = null; x = 1; x = \"s\"; return x; }\n");
}

// A `const`, or a `let` nothing assigns, is what it holds: `Null`.
#[test]
fn a_binding_never_assigned_is_its_initialiser() {
    err("/** function f() => String */\nfunction f() { const x = null; return x; }\n");
    err("/** function f() => String */\nfunction f() { let x = null; return x; }\n");
}
