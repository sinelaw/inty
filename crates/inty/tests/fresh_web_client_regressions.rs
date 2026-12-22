//! Regression tests for what inty 0.1.3 (`66d6deb`) newly rejected in the
//! Fresh editor's web client (`crates/fresh-editor/web-client`, Fresh
//! `3e7adda`), which 0.1.2 (`6d0b393`) checked cleanly: 277 errors on
//! unchanged code. Each test is a self-contained repro, then the variants
//! that pin down what was fixed and what is still rejected.

use inty::frontends::javascript::parse;
use inty::stdlib::initial_env_with_stdlib;

/// Type-check `src` against the stdlib: its warnings, or every diagnostic.
fn check(src: &str) -> Result<Vec<String>, String> {
    let program = parse(src).map_err(|e| format!("parse error: {}", e))?;
    let (env, mut state) = initial_env_with_stdlib().map_err(|e| format!("stdlib: {}", e))?;
    let result = state.infer_program_with_env(&env, &program);
    let errors = state.take_errors();
    if !errors.is_empty() {
        let msgs: Vec<String> = errors.iter().map(|e| e.to_string()).collect();
        return Err(msgs.join("\n"));
    }
    result.map_err(|e| e.to_string())?;
    state.resolve_constraints().map_err(|e| e.to_string())?;
    Ok(state.warnings.iter().map(|w| w.message.clone()).collect())
}

/// `src` checks, with one warning: that `name` may be used in its dead
/// zone.
#[track_caller]
fn warns(src: &str, name: &str) {
    match check(src) {
        Ok(w) => assert!(
            matches!(&w[..], [w] if w.contains(MAY) && w.contains(&format!("'{name}'"))),
            "{w:?}\n--- source ---\n{src}"
        ),
        Err(e) => panic!("expected to type-check, got:\n{e}\n--- source ---\n{src}"),
    }
}

/// `src` checks with no error and no warning.
#[track_caller]
fn clean(src: &str) {
    match check(src) {
        Ok(w) if w.is_empty() => {}
        Ok(w) => panic!("expected no warnings, got {w:?}\n--- source ---\n{src}"),
        Err(e) => panic!("expected to type-check, got:\n{e}\n--- source ---\n{src}"),
    }
}

#[track_caller]
fn err(src: &str) -> String {
    match check(src) {
        Ok(_) => panic!("expected a type error\n--- source ---\n{src}"),
        Err(e) => e,
    }
}

const LIST_OF: &str = r#"
/** function listOf<T>(x: T | Null) => T[] */
function listOf(x) { return x === null ? [] : [x]; }
"#;

// ---------------------------------------------------------------------
// Case 1. `null` checked against a generic `T | Null` made `T` `Null`
// (unifying `Null` with `Null | T`), so the other branch of `c ? null :
// s` didn't fit. `null` is a value of `T | Null` whatever `T` is.
// Fresh: `app/js/app.js:3102`, `3103`.

const CASE_1: &str = r#"
/** type B = {doc: String | Null, lineEnding: String} */
/** function f(b: B) => String[] */
export function f(b) {
  return listOf(b.doc === null ? null : b.lineEnding);
}
/** function g(s: String | Null) => String[] */
export function g(s) {
  return listOf(s);
}
"#;

#[test]
fn a_null_branch_into_a_generic_sum_leaves_its_value_free() {
    clean(&format!("{LIST_OF}{CASE_1}"));
}

#[test]
fn a_null_branch_into_a_generic_sum_variants() {
    // Either order, `??`, a bare `null`, and nested.
    clean(&format!(
        r#"{LIST_OF}
/** function a(c: Boolean, s: String) => String[] */
export function a(c, s) {{ return listOf(c ? s : null); }}
/** function b(c: Boolean, s: String) => String[] */
export function b(c, s) {{ return listOf(c ? null : s); }}
/** function d(x: String | Null, c: Boolean) => String[] */
export function d(x, c) {{ return listOf(x ?? (c ? null : "y")); }}
/** function e() => Number[] */
export function e() {{ return listOf(null); }}
/** function h(c: Boolean, k: Boolean, s: String) => String[] */
export function h(c, k, s) {{ return listOf(c ? null : k ? s : null); }}
"#
    ));
}

// The same with `undefined` (Fresh: `app/js/palette.js:453`, `480`,
// "expected 'Undefined', found 'Pickable'").
#[test]
fn an_undefined_branch_into_a_generic_optional_leaves_its_value_free() {
    clean(
        r#"
/** function found<T>(x: T | Undefined) => T[] */
function found(x) { return x === undefined ? [] : [x]; }
/** type P = {label: String} */
/** function f(m: Map<Number, P>, it: Number | Undefined) => P[] */
export function f(m, it) {
  return found(it === undefined ? undefined : m.get(it));
}
"#,
    );
}

#[test]
fn a_branch_of_the_wrong_type_is_still_rejected() {
    // `T` is `String` by the result; the other branch is a number.
    let e = err(&format!(
        r#"{LIST_OF}
/** function f(c: Boolean, n: Number) => String[] */
export function f(c, n) {{ return listOf(c ? null : n); }}
"#
    ));
    assert!(e.contains("Number") && e.contains("String"), "{e}");
    // A plain `Null` slot takes `null` and nothing else.
    let e = err(r#"
/** function only(x: Null) => Number */
function only(x) { return 0; }
/** function f(c: Boolean, s: String) => Number */
export function f(c, s) { return only(c ? null : s); }
"#);
    assert!(e.contains("Null") && e.contains("String"), "{e}");
}

// ---------------------------------------------------------------------
// Case 1b. A `null` return joined with a `Null | b` one (`b` not yet
// known) made `b` `Null`. Fresh: `app/plugins/search.js:124`, `280`,
// `365` ("expected 'Null', found 'LspFold'").

#[test]
fn a_null_return_beside_a_nullable_one_keeps_the_value() {
    clean(
        r#"
/** type R = {start: Number, end: Number} */
/** type Bh = {ranges: () => R[]} */
/** function f(x: Bh | Null) => Number */
export function f(x) {
  const scopeOf = (b) => {
    if (b == null) return null;
    const ranges = b.ranges();
    return ranges.length ? ranges[0] : null;
  };
  const s = scopeOf(x);
  return s === null ? 0 : s.start;
}
"#,
    );
}

// Case 1c. An unknown value injected into `T | Null`, found to be `Null |
// a` only later, made `T` `Null` too. Fresh: `app/plugins/bookmarks.js:68`,
// `71` ("Property 'decorations' / 'length' not found in type Null",
// through `listOf(await fresh.open(...))`, `open` unannotated).

#[test]
fn a_nullable_result_found_late_keeps_its_value() {
    clean(&format!(
        r#"{LIST_OF}
const first = (app) => app.files.map((v) => ({{ size: v.size }})).at(0) ?? null;
export function activate(app) {{
  let n = 0;
  for (const b of listOf(first(app))) n += b.size;
  return n;
}}
"#
    ));
    clean(&format!(
        r#"{LIST_OF}
const handle = (app, b) => ({{ length: () => b.size, id: app.id }});
const open = async (app, path) =>
  (await app.files.open(path)).map((v) => handle(app, v.buf)).at(0) ?? null;
export async function activate(app) {{
  let n = 0;
  for (const b of listOf(await open(app, "p"))) n += b.length();
  return n;
}}
"#
    ));
}

// ---------------------------------------------------------------------
// Case 2. A closure that escapes (stored in an object, passed to a
// function or a constructor) isn't called by escaping: a read in it of a
// binding declared later throws only if something calls it first. It was
// reported as surely throwing. Where the pass follows the calls (a known
// function returning or calling it), it is reported only if it runs
// first. Where it doesn't (a field of an object a callee keeps, a
// constructor's), the read may throw, and is reported so, with the
// rewrite that can't: `let app;` first, a read of it then `undefined`
// until it is assigned, as its type says. (Dropped, a call of it before
// the declaration went unreported.) Fresh: `app/js/main.js:106` onward
// (`new Gallery({ workspaces: () => app.workspaces.list, … })` before
// `const app = new App(…)`), `app/plugins/explorer.js:169`,
// `app/tree/dom.js:270`.

const CASE_2: &str = r#"
/** type Opts = {current: () => Number} */
/** function make(o: Opts) => Opts */
function make(o) { return o; }
/** function f() => Number */
export function f() {
  // The callback is not called until later, after `app` is declared.
  const g = make({ current: () => app.n });
  const app = { n: 1 };
  return g.current();
}
"#;

const MAY: &str = "may be used before its declaration has run";

#[test]
fn an_escaping_closure_is_not_a_use_before_declaration() {
    // It isn't known to run in the dead zone: a warning.
    warns(CASE_2, "app");
    // Written so that it can't, it checks with none.
    clean(
        r#"
/** type Opts = {current: () => Number} */
/** function make(o: Opts) => Opts */
function make(o) { return o; }
/** function f() => Number */
export function f() {
  let app;
  const g = make({ current: () => { const a = app; return a === undefined ? 0 : a.n; } });
  app = { n: 1 };
  return g.current();
}
"#,
    );
}

#[test]
fn an_escaping_closure_variants() {
    // Handed to a constructor, which keeps it: it could call it.
    let gallery = r#"
class Gallery {
  /** constructor(o: {workspaces: () => Number}) */
  constructor(o) { this.o = o; }
  count() { return this.o.workspaces(); }
}
"#;
    warns(
        &format!(
            "{gallery}\n/** function f() => Number */\nexport function f() {{\n  \
             const gallery = new Gallery({{ workspaces: () => app.list.length }});\n  \
             const app = {{ list: [1, 2] }};\n  return gallery.count();\n}}\n"
        ),
        "app",
    );
    clean(&format!(
        "{gallery}\n/** function f() => Number */\nexport function f() {{\n  let app;\n  \
         const gallery = new Gallery({{ workspaces: () => {{ const a = app; \
         return a === undefined ? 0 : a.list.length; }} }});\n  \
         app = {{ list: [1, 2] }};\n  return gallery.count();\n}}\n"
    ));
    // Held by a literal, or its method: each runs where that is used.
    clean(
        r#"
/** function g() => Number */
export function g() {
  const held = [() => later.n];
  const o = { m() { return later.n; } };
  const later = { n: 1 };
  return held[0]() + o.m();
}
"#,
    );
}

const TDZ: &str = "temporal dead zone";

#[test]
fn a_use_that_surely_runs_first_is_still_reported() {
    for src in [
        // A direct use.
        "/** function f() => Number */\nexport function f() {\n  const v = app.n;\n  const app = { n: 1 };\n  return v;\n}",
        // A call of the closure itself.
        "/** function f() => Number */\nexport function f() {\n  const g = () => app.n;\n  const v = g();\n  const app = { n: 1 };\n  return v;\n}",
        // Immediately invoked.
        "/** function f() => Number */\nexport function f() {\n  const v = (() => app.n)();\n  const app = { n: 1 };\n  return v;\n}",
        // An array method that calls its callback before it returns.
        "/** function f() => Number */\nexport function f() {\n  let n = 0;\n  [1].forEach(() => { n += app.n; });\n  const app = { n: 1 };\n  return n;\n}",
    ] {
        let e = err(src);
        assert!(e.contains(TDZ), "{src}\n{e}");
    }
}

#[test]
fn a_callback_given_to_a_function_may_run() {
    // What a function does with its argument isn't followed: `keep` only
    // returns it, `run` calls it.
    for body in ["const g = f; return g();", "return f();", "f; return 1;"] {
        warns(
            &format!(
                "/** function run(f: () => Number) => Number */\nfunction run(f) {{ {body} }}\n\
                 /** function f() => Number */\nexport function f() {{\n  \
                 const v = run(() => app.n);\n  const app = {{ n: 1 }};\n  return v + app.n;\n}}\n"
            ),
            "app",
        );
    }
}

/// `app/js/main.js`, of Fresh `bf7cd9a`: 234 callbacks reading `app`, given
/// to what is made before it. One warning, however many.
#[test]
fn many_callbacks_reading_one_later_binding_are_one_warning() {
    let mut src = String::from(
        "class Runtime {\n  /** constructor(hear: (String) => Undefined) */\n  \
         constructor(hear) { this.hear = hear; }\n}\n\
         class App {\n  /** constructor(name: String) */\n  \
         constructor(name) { this.name = name; }\n}\n",
    );
    for i in 0..20 {
        src += &format!("export const r{i} = new Runtime((s) => {{ void app.name; void s; }});\n");
    }
    src += "/** const app: App<String> */\nconst app = new App(\"x\");\nvoid app;\n";
    warns(&src, "app");
}

// ---------------------------------------------------------------------
// Case 3. A value only read as a string's would be (`k.toLowerCase()`)
// and converted to one (an array's `join`, a template literal) in a
// generic function, instantiated where it isn't generalised (an array of
// plugins' `activate`s): its type was made a record of the fields read at
// the end of the module, with no `toString()`, which then failed
// `Stringable`. Fresh: `app/js/main.js:1:1`, through `plugins/index.js`'s
// `PLUGINS` and `plugins/keybindings.js`'s `r.keys.join(", ")`.

#[test]
fn a_value_converted_to_a_string_is_not_made_a_record() {
    clean(
        r#"
export function activate(m) {
  const ks = m.get(1) ?? [];
  ks.some((k) => k.toLowerCase().includes("q"));
  return ks.join(", ");
}
export const PLUGINS = [activate];
function g(a) { a.toLowerCase(); return `${a}`; }
export const ys = [g];
"#,
    );
}

#[test]
fn a_record_that_does_not_convert_is_still_rejected() {
    let e = err(r#"
function g(a) { a.toLowerCase(); return `${a}`; }
export const s = g({ toLowerCase: () => "x" });
"#);
    assert!(e.contains("Stringable"), "{e}");
}
