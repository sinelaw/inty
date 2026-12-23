//! A function generic at each call can't be a member, a parameter or a
//! result of another type: inty has no type for one (a known gap, see
//! "Functions generic at each call, inside a type" in
//! docs/type-system.md). Writing one is an error that says so, and what
//! to write instead. What is accepted: a member of a record at the top of
//! a declaration, or of a `type` alias, written `<T>`, its `T` chosen
//! once for each use of the declared name or of the alias. Found by the
//! Fresh editor, whose plugin API names a search handle's type for its
//! generic `then`, and splits a generic method.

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

/// The error, whether parsing (an annotation's shape) or checking gives it.
#[track_caller]
fn any_err(src: &str) -> String {
    match parse(src) {
        Ok(_) => err(src),
        Err(e) => format!("{e} {e:?}"),
    }
}

const GAP: &str = "Functions generic at each call, inside a type";

// Issue 5's snippet: a generic member of a record in a function's result.
#[test]
fn a_generic_function_inside_a_function_type_is_an_error_naming_the_gap() {
    let e = err(
        "/** type Api = {search: (q: String) => {then: <R>(ok: (String[]) => R) => Promise<R>, cancel: () => Undefined}} */\n\
         /** function f(api: Api) => Promise<Number> */\n\
         async function f(api) { const r = await api.search(\"x\"); return r.length; }\n",
    );
    assert!(e.contains("generic at each call"), "{e}");
    assert!(e.contains(GAP), "{e}");
    assert!(e.contains("name the record"), "{e}");
    // Naming it, as the help says, checks.
    clean(
        "/** type Handle = {then: <R>(ok: (String[]) => R) => Promise<R>, cancel: () => Undefined} */\n\
         /** type Api = {search: (q: String) => Handle} */\n\
         /** function f(api: Api) => Promise<Number> */\n\
         async function f(api) { const r = await api.search(\"x\"); return r.length; }\n",
    );
    let e = err("/** function useAll(u: { id: <T>(T) => T }) => Number */\nfunction useAll(u) { return 1; }\n");
    assert!(e.contains(GAP), "{e}");
}

// Issue 6's snippet: a method with type parameters.
#[test]
fn a_generic_method_is_an_error_naming_the_gap() {
    let e = any_err(
        "class C {\n  /** method wrap<R>(f: () => R) => R */\n  wrap(f) { return f(); }\n}\n\
         export const c = new C();\n",
    );
    assert!(e.contains("generic at each call"), "{e}");
    assert!(e.contains(GAP), "{e}");
    assert!(e.contains("function wrap<R>(self: C"), "{e}");
}

// What it says to write: a generic function taking the instance.
#[test]
fn a_generic_function_taking_the_instance_is_generic_at_each_call() {
    clean(
        "class C {\n  /** method run(f: () => Number) => Number */\n  run(f) { return f(); }\n}\n\
         /** function wrap<R>(self: C, f: () => R) => R */\nfunction wrap(self, f) { return f(); }\n\
         const c = new C();\nexport const n = wrap(c, () => 1) + 1;\n\
         export const s = wrap(c, () => \"a\").toUpperCase();\n",
    );
}

// A declared record's generic member: chosen at each read of the name.
#[test]
fn a_declared_records_generic_member_is_chosen_at_each_use_of_the_name() {
    clean(
        "/** const editor: {get: <A>(key: String) => A} */\nconst editor;\n\
         /** const n: Number */\nconst n = editor.get(\"a\");\n\
         /** const s: String */\nconst s = editor.get(\"b\");\n",
    );
}

// An alias's: once for each use of the alias, not at each call (the gap).
#[test]
fn an_aliass_generic_member_is_chosen_once_for_each_use_of_the_alias() {
    let alias = "/** type Id = {fn: <T>(x: T) => T} */\n";
    clean(&format!(
        "{alias}/** function g(o: Id) => Number */\nfunction g(o) {{ return o.fn(1); }}\n"
    ));
    err(&format!(
        "{alias}/** function g(o: Id) => String */\nfunction g(o) {{ const n = o.fn(1); return o.fn(\"a\"); }}\n"
    ));
}
