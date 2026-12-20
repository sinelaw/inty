//! Regression tests for the gaps found by checking the Fresh editor's web
//! client (`crates/fresh-editor/web-client/app/js`) with inty 0.1.2
//! (`6d0b393`). Each test is the self-contained repro from the report,
//! then the variants that pin down what was fixed.

use inty::frontends::javascript::parse;
use inty::stdlib::initial_env_with_stdlib;

/// Type-check `src` against the stdlib: the number of warnings, or every
/// diagnostic.
fn check(src: &str) -> Result<usize, String> {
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
    Ok(state.warnings.len())
}

/// `src` checks with no error and no warning.
#[track_caller]
fn clean(src: &str) {
    match check(src) {
        Ok(0) => {}
        Ok(n) => panic!("expected no warnings, got {n}\n--- source ---\n{src}"),
        Err(e) => panic!("expected to type-check, got:\n{e}\n--- source ---\n{src}"),
    }
}

#[track_caller]
fn warnings(src: &str) -> usize {
    match check(src) {
        Ok(n) => n,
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

// Case 1. The default in `m.get(k) ?? {…}` is an object literal of the
// shape of the record `m.get(k)` holds, so it is checked against that
// record: its `null` fits the `String | Null` field, and `st` is an `S`
// (synthesised, it was a `{from: Null, …}`, which doesn't join an `S`).
// Fresh's `PanelView.list` (`ui.js`).
const CASE_1: &str = r#"
/** type S = {sel: Number, from: String | Null} */
/** function noS() => Map<String, S> */
function noS() { return new Map(); }
const m = noS();
/** function f(k: String) => Number */
export function f(k) {
  const st = m.get(k) ?? { sel: 0, from: null };
  m.set(k, st);
  st.sel = 1;
  return st.sel;
}
"#;

#[test]
fn a_nullish_default_record_literal_is_checked_against_the_left_value() {
    clean(CASE_1);
}

// Fresh's own shape: a class's map of list states, the default holding
// `[]` and `null` for an array and a `Rows | Null` field.
#[test]
fn fresh_panel_view_list_state() {
    clean(
        r#"
/** type Rows = {n: Number}[] */
/** type ListState = {sel: Number, scroll: Number, height: Number, drop: Number[], dragging: Boolean, from: Rows | Null} */
class PanelView {
  constructor() {
    /** this.lists: Map<String, ListState> */
    this.lists = new Map();
  }
  /** method list(key: String) => Number */
  list(key) {
    const st = this.lists.get(key) ?? { sel: 0, scroll: 0, height: 0, drop: [], dragging: false, from: null };
    this.lists.set(key, st);
    st.sel = 1;
    st.from = [{n: 1}];
    return st.sel + st.drop.length;
  }
}
export { PanelView };
"#,
    );
}

/// Case 1's function with `st` bound to `init`.
fn case_1_with(init: &str) -> String {
    format!(
        r#"
/** type S = {{sel: Number, from: String | Null}} */
/** function noS() => Map<String, S> */
function noS() {{ return new Map(); }}
const m = noS();
/** function f(k: String, b: Boolean, s: S) => Number */
export function f(k, b, s) {{
  const st = {init};
  m.set(k, st);
  st.sel = 1;
  return st.sel;
}}
"#
    )
}

// The same for `||` and for either branch of a conditional, and through a
// chain of `??`.
#[test]
fn a_record_literal_beside_a_record_is_checked_against_it() {
    for init in [
        "m.get(k) || { sel: 0, from: null }",
        "b ? s : { sel: 0, from: null }",
        "b ? { sel: 0, from: null } : s",
        "(m.get(k) ?? null) ?? { sel: 0, from: null }",
        "m.get(k) ?? { from: \"x\", sel: 2 }",
    ] {
        clean(&case_1_with(init));
    }
}

// Checked, the literal must still be an `S`; of another shape it isn't
// one, and `st` isn't either.
#[test]
fn a_record_literal_that_isnt_the_record_is_still_rejected() {
    let e = err(&case_1_with("m.get(k) ?? { sel: 0, from: 5 }"));
    assert!(e.contains("String | Null"), "{e}");
    let e = err(&case_1_with("m.get(k) ?? { sel: 0, from: null, extra: 1 }"));
    assert!(e.contains("extra"), "{e}");
    // Without the store into `m`, a literal of another shape still makes
    // a union, as before.
    clean(
        r#"
/** type S = {sel: Number, from: String | Null} */
/** function f(s: S | Undefined) => Number */
export function f(s) {
  const st = s ?? { sel: 0, from: null, extra: 1 };
  return st.sel;
}
"#,
    );
}

// A literal of the record's shape that doesn't fit it is synthesised and
// joined, as before the rule: a union, accepted where nothing needs more.
#[test]
fn a_record_literal_of_the_shape_that_doesnt_fit_makes_a_union() {
    for src in [
        r#"
/** type S = {sel: Number, from: String | Null} */
/** function f(x: S | Null) => Number | String */
export function f(x) { const st = x ?? { sel: "zero", from: null }; return st.sel; }
"#,
        r#"
/** type S = {sel: Number, from: String | Null} */
/** function f(x: S | Null) => Number | String */
export function f(x) { const st = x || { sel: "zero", from: null }; return st.sel; }
"#,
        r#"
/** function f(s: {kind: "a", v: Number} | Null) => String */
export function f(s) { const r = s ?? { kind: "b", v: 0 }; return r.kind; }
"#,
        r#"
/** function f<T>(x: {a: T} | Null) => Boolean */
export function f(x) { const r = x ?? { a: 1 }; return r !== null; }
"#,
    ] {
        clean(src);
    }
}

// Case 2. A store through a union of records stores to each member's field
// (fixed since 6d0b393): every member has `sel: Number`.
#[test]
fn a_field_write_on_a_union_of_records() {
    clean(
        r#"
/** type S = {sel: Number, from: String} */
/** function noS() => Map<String, S> */
function noS() { return new Map(); }
const m = noS();
/** function f(k: String) => Number */
export function f(k) {
  const st = m.get(k) ?? { sel: 0, from: "", extra: true };
  st.sel = 1;
  return st.sel;
}
"#,
    );
    clean(
        r#"
/** type S = {sel: Number, from: String} */
/** type T = {sel: Number, other: Boolean} */
/** function pick(b: Boolean, s: S, t: T) => S | T */
function pick(b, s, t) { return b ? s : t; }
/** function f(b: Boolean, s: S, t: T) => Number */
export function f(b, s, t) {
  const st = pick(b, s, t);
  st.sel = 1;
  return st.sel;
}
"#,
    );
    // The value stored must fit every member's field.
    err(r#"
/** type S = {sel: Number, from: String} */
/** type T = {sel: Number, other: Boolean} */
/** function pick(b: Boolean, s: S, t: T) => S | T */
function pick(b, s, t) { return b ? s : t; }
/** function f(b: Boolean, s: S, t: T) => Number */
export function f(b, s, t) {
  const st = pick(b, s, t);
  st.sel = "one";
  return 1;
}
"#);
}

// Case 3. The last arm of an `else if` chain over a discriminant may name
// its case, though narrowing leaves no other: not reported as always true.
#[test]
fn the_last_else_if_may_name_the_last_case() {
    clean(
        r#"
/** type News = {kind: "a", n: Number} | {kind: "b", s: String} */
/** function f(news: News) => String */
export function f(news) {
  if (news.kind === "a") return String(news.n);
  else if (news.kind === "b") return news.s;
  return "";
}
"#,
    );
}

// Elsewhere the warnings stay: an arm followed by an `else` (which can't
// run), an arm that isn't the last, and an arm that can't run.
#[test]
fn an_always_true_or_false_arm_elsewhere_still_warns() {
    // `else if (… "b")` then `else`: the `else` can't run.
    assert_eq!(
        warnings(
            r#"
/** type News = {kind: "a", n: Number} | {kind: "b", s: String} */
/** function f(news: News) => String */
export function f(news) {
  if (news.kind === "a") return String(news.n);
  else if (news.kind === "b") return news.s;
  else return "";
}
"#
        ),
        1
    );
    // An arm after the last case: the `"b"` arm is always true, the last
    // always false.
    assert_eq!(
        warnings(
            r#"
/** type News = {kind: "a", n: Number} | {kind: "b", s: String} */
/** function f(news: News) => String */
export function f(news) {
  if (news.kind === "a") return String(news.n);
  else if (news.kind === "b") return news.s;
  else if (news.kind === "a") return "z";
  return "";
}
"#
        ),
        2
    );
    // Two `if`s, not a chain.
    assert_eq!(
        warnings(
            r#"
/** type News = {kind: "a", n: Number} | {kind: "b", s: String} */
/** function f(news: News) => String */
export function f(news) {
  if (news.kind === "a") return String(news.n);
  if (news.kind === "a") return "x";
  return "";
}
"#
        ),
        1
    );
}

// Not spared: a `typeof` test, a last arm comparing another operand than
// the arm before it, and a last arm after an arm that was always true
// (it can't run).
#[test]
fn only_the_last_case_of_one_operand_is_spared() {
    for src in [
        r#"
/** function f(x: String) => Number */
export function f(x) {
  if (x === "a") { return 1; }
  else if (typeof x === "string") { return 2; }
  return 3;
}
"#,
        r#"
/** function f(y: Boolean, x: "a") => Number */
export function f(y, x) {
  if (y) { return 1; }
  else if (x === "a") { return 2; }
  return 3;
}
"#,
    ] {
        assert_eq!(warnings(src), 1, "{src}");
    }
    assert_eq!(
        warnings(
            r#"
/** function f(x: "a" | "b") => Number */
export function f(x) {
  if (x === "a") { return 1; }
  else if (x === "b") { return 2; }
  else if (x === "b") { return 4; }
  return 3;
}
"#
        ),
        2
    );
}

// Case 4. `fetch`'s init takes `keepalive` (and the rest of `RequestInit`
// inty declares) — fixed since 6d0b393. Fresh's `rpc.js` `leave()`.
#[test]
fn fetch_takes_keepalive() {
    clean(
        r#"
/** function g(c: Number) => Undefined */
export function g(c) {
  fetch(`/a?c=${c}`, { method: "POST", keepalive: true, headers: { "Content-Type": "application/json" }, body: "{}" }).then((_r) => {}, (_e) => {});
}
/** function h(c: Number) => Undefined */
export function h(c) {
  fetch(`/a?c=${c}`, { method: "POST", keepalive: true, body: "{}" }).then((_r) => {}, (_e) => {});
}
"#,
    );
}

// A record literal with a key the expected record lacks is rejected for
// that key, and its other fields are still checked against their slots:
// the error doesn't name `headers`, whose value fits.
#[test]
fn an_unknown_key_is_the_one_reported() {
    let e = err(r#"
/** function g(c: Number) => Undefined */
export function g(c) {
  fetch(`/a?c=${c}`, { method: "POST", bogus: true, headers: { "Content-Type": "application/json" }, body: "{}" }).then((_r) => {}, (_e) => {});
}
"#);
    assert!(e.contains("'bogus'"), "{e}");
    assert!(!e.contains("member `headers`"), "{e}");
    let e = err(r#"
/** function take(o: {method?: String, headers?: Dict<String>}) => Number */
function take(o) { return 1; }
take({ method: "POST", zz: true, headers: { "Content-Type": "application/json" } });
"#);
    assert!(e.contains("'zz'"), "{e}");
    assert!(!e.contains("headers`"), "{e}");
    let e = err("/** const s: {a: Number} */ const s = {a: 1, b: 2};");
    assert!(e.contains("'b'"), "{e}");
    // The unknown key's value is checked once, though the literal then
    // goes to synthesis (for the missing `c`): its warning is given once.
    let src = r#"
/** function f(o: {a: Number, c: Number}) => Number */
function f(o) { return o.a; }
/** function g(n: Number) => Number */
export function g(n) {
  return f({bogus: (() => { if (n === "x") { return 1; } return 2; })(), a: 1});
}
"#;
    let program = parse(src).unwrap();
    let (env, mut state) = initial_env_with_stdlib().unwrap();
    let _ = state.infer_program_with_env(&env, &program);
    assert_eq!(state.warnings.len(), 1, "{:?}", state.warnings);
    // A field that doesn't fit is still reported for itself.
    let e = err("/** const s: {a: Number} */ const s = {a: \"x\", b: 2};");
    assert!(e.contains("Number"), "{e}");
}
