//! A program is accepted, or refused, the same whether the type of a value
//! is known where it is used or only later (a parameter, `const g = (app)
//! => { app.on(…); }`, then `g(app)`): the rules for a known type wait for
//! the type rather than being replaced by narrower ones. Each case below is
//! checked both ways. Found by the Fresh editor's web client, whose modules
//! take their `app` as a parameter.

use inty::frontends::javascript::parse;
use inty::infer::InferState;
use inty::stdlib::{initial_env_with_stdlib, load_lib};

const LIB: &str = r#"
/** type Ev = {k: Number} */
/** type V = {buf: Number} */
/** type Op = {t: "ins", pos: Number, text: String} | {t: "del", pos: Number, len: Number} */
/** type Panel = {id: String, count: () => Number, onClose: Null | (() => Undefined)} */
/** type App = {
 *   on: (String, (Ev) => Undefined, opts?: Boolean) => Undefined,
 *   get: ((Ev) => Number) => Undefined,
 *   panel: (Panel) => Undefined,
 *   words: (Dict<String>) => Undefined,
 *   edit: (Op[]) => Undefined,
 *   ops: Op[],
 *   maybe: () => V | Null,
 *   either: () => V | Undefined,
 *   seen: Map<Number, {at: Map<Number, String>}>,
 *   flag: Boolean | Undefined,
 *   last: V | Null,
 *   hook: Null | ((Number) => Undefined),
 *   res: {ok: true, a: Number} | {ok: false, b: String},
 *   both: {ok: Boolean, a: Number} | {ok: false, b: String},
 *   text: String,
 *   dict: Dict<Number>,
 * } */
/** const app: App */
const app;
"#;

fn errors(src: &str) -> Vec<String> {
    let program = parse(src).unwrap_or_else(|e| panic!("parse error: {e}\n{src}"));
    let (env, mut state): (_, InferState) = initial_env_with_stdlib().unwrap();
    let env = load_lib(&mut state, env, LIB).unwrap();
    if state.infer_program_with_env(&env, &program).is_ok() {
        state.report_constraints(&Default::default());
    }
    state.take_errors().iter().map(|e| e.to_string()).collect()
}

/// `body`, of an `a` that is the library's `app`: directly, through a
/// parameter, and through a parameter of a function whose own caller's
/// `app` is a parameter.
fn ways(body: &str) -> [String; 3] {
    [
        format!("const g = () => {{ const a = app; {body} }};\ng();\n"),
        format!("const g = (a) => {{ {body} }};\ng(app);\n"),
        format!("const g = (a) => {{ {body} }};\nconst h = (b) => {{ g(b); }};\nh(app);\n"),
    ]
}

#[track_caller]
fn clean(bodies: &[&str]) {
    for body in bodies {
        for src in ways(body) {
            let found = errors(&src);
            assert!(found.is_empty(), "{found:#?}\n--- source ---\n{src}");
        }
    }
}

#[track_caller]
fn refused(bodies: &[&str]) {
    for body in bodies {
        for src in ways(body) {
            assert!(
                !errors(&src).is_empty(),
                "expected an error\n--- source ---\n{src}"
            );
        }
    }
}

#[test]
fn a_callback_of_fewer_parameters_or_a_discarded_result() {
    clean(&[
        "a.on(\"x\", () => {});",
        "a.on(\"x\", (_e) => 5);",
        "a.on(\"x\", (e) => e.k + 1);",
        "a.on(\"x\", async (_e) => { 1; });",
        "a.on(\"x\", async (e) => { await e.k; });",
        "a.get((e) => e.k);",
        "a.get(() => 1);",
    ]);
    refused(&[
        // A block body's value isn't discarded, and a callback's result
        // that is used must be one.
        "a.on(\"x\", (_e) => { return 5; });",
        "a.on(\"x\", (e) => { e.zz; });",
        "a.on(\"x\", (_e, _f) => {});",
        "a.on(5, () => {});",
        "a.get((_e) => \"s\");",
        "a.get((_e) => {});",
        // Nor that of a function that isn't written there.
        "const f = (_e) => 5; a.on(\"x\", f);",
    ]);
}

#[test]
fn an_optional_parameter_is_left_out_or_given() {
    clean(&["a.on(\"x\", () => {}); a.on(\"x\", () => {}, true);"]);
    refused(&["a.on(\"x\", () => {}, 5);", "a.on(\"x\");"]);
}

#[test]
fn an_object_or_array_literal_is_checked_against_its_parameter() {
    clean(&[
        "a.panel({ id: \"p\", count: () => 1, onClose: null });",
        "a.panel({ id: \"p\", count: () => 1, onClose: () => {} });",
        "const n = 1; a.panel({ id: `p${n}`, count: () => n, onClose: () => n });",
        "a.words({});",
        "a.words({ x: \"y\", z: \"w\" });",
        "a.edit([{ t: \"ins\", pos: 1, text: \"a\" }, { t: \"del\", pos: 1, len: 2 }]);",
        "a.edit([]);",
    ]);
    refused(&[
        "a.panel({ id: \"p\", count: () => \"s\", onClose: null });",
        "a.panel({ id: \"p\", count: () => 1, onClose: 5 });",
        "a.panel({ id: \"p\", count: () => 1 });",
        "a.panel({ id: 5, count: () => 1, onClose: null });",
        "a.panel({ id: \"p\", count: () => 1, onClose: null, more: 1 });",
        "a.words({ x: 1 });",
        "a.edit([{ t: \"ins\", pos: 1, len: 2 }]);",
        "a.edit([{ t: \"zap\", pos: 1, len: 2 }]);",
    ]);
}

// A value kept elsewhere isn't a literal's any more: it is one type in
// both places.
#[test]
fn a_literal_passed_through_a_wrapper() {
    let through = |wrapper: &str, value: &str| {
        errors(&format!(
            "const wrap = {wrapper};\nconst g = (a) => {{ wrap(a, {value}); }};\ng(app);\n"
        ))
    };
    let panel = "{ id: \"p\", count: () => 1, onClose: null }";
    assert_eq!(through("(a, o) => a.panel(o)", panel), Vec::<String>::new());
    assert_eq!(
        through(
            "(a, o) => { a.panel(o); }",
            &panel.replace("null", "() => {}")
        ),
        Vec::<String>::new()
    );
    assert!(!through("(a, o) => { a.panel(o); }", &panel.replace("null", "5")).is_empty());
    assert!(!through("(a, o) => { a.panel(o); o.id.toFixed(1); }", panel).is_empty());
    assert!(!through("(a, o) => { a.last = o; a.panel(o); }", panel).is_empty());
}

#[test]
fn a_test_of_a_value_narrows_it() {
    clean(&[
        "const v = a.maybe(); if (v) v.buf;",
        "const v = a.maybe(); if (v !== null) v.buf;",
        "const v = a.maybe(); if (v != null) v.buf;",
        "const v = a.maybe(); if (v === null) return; v.buf;",
        "const v = a.maybe(); (v ? v.buf : null);",
        "const v = a.either(); if (v !== undefined) v.buf;",
        "const v = a.either(); if (v) v.buf;",
    ]);
    refused(&[
        "a.maybe().buf;",
        "const v = a.maybe(); if (!v) v.buf;",
        "const v = a.maybe(); if (v === null) v.buf;",
        "const v = a.maybe(); if (v !== undefined) v.buf;",
        "const v = a.either(); if (v !== null) v.buf;",
        "const v = a.maybe(); if (v) v.zz;",
    ]);
}

#[test]
fn a_tag_narrows_a_union() {
    clean(&[
        "const o = a.ops[0]; if (o.t === \"ins\") { o.text.length; } else { o.len + 1; }",
        "const o = a.ops[0]; if (o.t !== \"ins\") return; o.text.length;",
        "for (const o of a.ops) { if (o.t === \"del\") o.len + 1; }",
        "a.ops.map((o) => (o.t === \"ins\" ? o.text.length : o.len));",
        "const t = a.ops[0].t; if (t === \"ins\") { t.length; }",
        "const r = a.res; if (r.ok) { r.a.toFixed(1); } else { r.b.length; }",
        "const r = a.res; if (r.ok) return; r.b.length;",
        "const r = a.res; if (!r.ok) { r.b.length; }",
        "const r = a.res; if (!r || r.ok) return; r.b.length;",
    ]);
    refused(&[
        "a.ops[0].text;",
        "const o = a.ops[0]; if (o.t === \"ins\") o.len;",
        "const o = a.ops[0]; if (o.t !== \"ins\") o.text;",
        "const o = a.ops[0]; o.t = 5;",
        "a.ops[0].t * 2;",
        "const r = a.res; if (r.ok) r.b;",
        "const r = a.res; if (!r.ok) r.a;",
        // Its `ok` may be false of either.
        "const r = a.both; if (r.ok) return; r.b;",
    ]);
}

// `x?.t === "ins"` is only so of an `x` that is something, and that is an
// "ins"; an `x` that is nothing has no `t`, `undefined`.
#[test]
fn a_test_of_an_optional_chain_narrows_its_head() {
    clean(&[
        "const o = a.ops.at(0); if (o?.t === \"ins\") o.text.length;",
        "const o = a.ops.at(0); if (o?.t !== \"ins\") return; o.text.length;",
        "const o = a.ops[0]; if (o?.t !== \"ins\") o.len + 1;",
        "const o = a.ops.at(0); if (o?.pos) o.pos + 1;",
        "const o = a.ops.at(0); if (o?.t === undefined) return; o.pos + 1;",
    ]);
    refused(&[
        "const o = a.ops.at(0); if (o?.t !== \"ins\") o.len;",
        "const o = a.ops.at(0); if (!o?.pos) o.pos;",
        "const o = a.ops.at(0); if (o?.t === undefined) o.pos;",
        "const o = a.ops.at(0); if (o?.t === \"ins\") o.len;",
    ]);
}

// (Of a known type only: a `switch` on a value of a type not known yet
// decides it to be its cases'.)
#[test]
fn a_switch_on_an_optional_chain_narrows_its_head() {
    let switch = |default: &str| {
        errors(&format!(
            "const o = app.ops.at(0);\nswitch (o?.t) {{\n\
             case \"ins\": o.text.length; break;\n\
             case \"del\": o.len + 1; break;\ndefault: {default}\n}}\n"
        ))
    };
    assert_eq!(switch(""), Vec::<String>::new());
    assert!(!switch("o.pos;").is_empty());
}

#[test]
fn an_optional_chain_and_a_default() {
    clean(&[
        "const s = a.seen.get(1)?.at.get(2); if (s !== undefined) s.toUpperCase();",
        "const s = a.seen.get(1)?.at.get(2) ?? null; if (s !== null) s.toUpperCase();",
        "const n = a.maybe()?.buf ?? 0; n + 1;",
        "const v = a.maybe() ?? null; if (v) v.buf;",
        "a.last?.buf;",
        "a.maybe()?.buf.toFixed(1);",
        "a?.on(\"x\", (_e) => 5);",
        "a?.panel({ id: \"p\", count: () => 1, onClose: null });",
        "a?.on?.(\"x\", (_e) => {}, true);",
        "a.hook?.(1);",
        "a?.hook?.(1);",
        "const h = a.hook; h?.(1);",
    ]);
    refused(&[
        "a.seen.get(1)?.at.get(2).toUpperCase();",
        "a.seen.get(1).at;",
        "a.maybe()?.buf + 1;",
        "a.maybe()?.zz;",
        "a.maybe()?.buf.toFixed(\"s\");",
        "a?.on(5, () => {});",
        "a?.on?.(5, () => {});",
        "(a.maybe() ?? null).buf;",
        "a.hook?.(\"s\");",
        "a.hook?.();",
        "a.hook(1);",
    ]);
}

// `f?.(x)` checks its arguments as `f(x)` does, literals included.
#[test]
fn an_optional_call_is_checked_as_a_call() {
    let sum = |body: &str| {
        errors(&format!(
            "/** function g(f: Null | (((Number) => Undefined) => Undefined), \
             p: Null | (({{a: Number, b: Number | Null}}) => Undefined), \
             q: Null | ((Dict<String>) => Undefined), \
             s: {{p: Null | (({{a: Number, b: Number | Null}}) => Undefined)}}) => Undefined */\n\
             function g(f, p, q, s) {{ {body} }}\n"
        ))
    };
    for good in [
        "f?.((x) => x);",
        "f?.(() => {});",
        "p?.({ a: 1, b: null });",
        "q?.({});",
        "s.p?.({ a: 1, b: null });",
        "s?.p?.({ a: 1, b: 2 });",
    ] {
        assert_eq!(sum(good), Vec::<String>::new(), "{good}");
    }
    for bad in [
        "f?.(1);",
        "f?.((x) => x.zz);",
        "p?.({ a: 1 });",
        "q?.({ a: 1 });",
        "s.p?.({ a: null, b: null });",
    ] {
        assert!(!sum(bad).is_empty(), "{bad}");
    }
}

// What a callback given to `then` by `?.` returns is what the promise holds.
#[test]
fn an_optional_call_of_then_gives_its_callback_s_value() {
    let then = |src: &str| errors(&format!("const p = Promise.resolve(1);\n{src}"));
    for good in [
        "p.then?.((x) => \"a\").then((s) => s.toUpperCase());",
        "p?.then?.((x) => x + 1)?.then?.((n) => n.toFixed(1));",
    ] {
        assert_eq!(then(good), Vec::<String>::new(), "{good}");
    }
    for bad in [
        "p.then?.((x) => \"a\").then((s) => s.toFixed(1));",
        "p?.then?.((x) => \"a\").then((s) => s.toFixed(1));",
        "p?.then((x) => \"a\")?.then?.((s) => s.toFixed(1));",
    ] {
        assert!(!then(bad).is_empty(), "{bad}");
    }
}

// A method called through `?.` is called on its object (`c.m?.()`), or,
// read first and called alone, on nothing: `f?.()` throws as `f()` does.
#[test]
fn an_optional_call_of_a_method_needs_its_object() {
    let class = "class C { constructor() { this.k = { a: 1 }; } m() { return this.k.a; } }\n\
                 const c = new C();\n";
    for good in ["c.m?.();", "c?.m?.();", "c?.m().toFixed(1);"] {
        assert_eq!(errors(&format!("{class}{good}")), Vec::<String>::new());
    }
    for bad in ["const f = c?.m; f?.();", "const f = c.m; f?.();"] {
        assert!(!errors(&format!("{class}{bad}")).is_empty(), "{bad}");
    }
}

// What a step of a chain gives is as known to the next as it would be to
// a chain begun there.
#[test]
fn a_step_after_a_call_in_a_chain() {
    let src = "/** const n: Number | Null */\nconst n = null;\nconst s = [\"a\"];\n";
    for good in [
        "s?.map((x) => x.trim())[0].length;",
        "s?.map((x) => x.trim())[0]?.length;",
        "s?.map((x) => x.trim()).find((x) => x === \"a\")?.length;",
        "s?.map((x) => n)[0]?.toFixed(1);",
    ] {
        assert_eq!(errors(&format!("{src}{good}")), Vec::<String>::new());
    }
    let bad = "s?.map((x) => n)[0].toFixed(1);";
    assert!(!errors(&format!("{src}{bad}")).is_empty());
}

// Each thing a call's argument lacks is reported, not only the first.
#[test]
fn every_error_of_a_call_is_reported() {
    let found = errors(
        "const full = (u) => u.first.trim() + u.last.trim();\nfull({ id: 1 });\n\
         const twice = (v) => { v.at(0); v.zz; v.yy; };\ntwice(\"s\");\n",
    );
    for name in ["first", "last", "zz", "yy"] {
        assert!(found.iter().any(|e| e.contains(name)), "{name}: {found:#?}");
    }
}

// `?.` stops at a head that is nothing, not at a field read by `.`:
// `o?.last.buf` throws where `last` is `null`.
#[test]
fn a_plain_read_in_an_optional_chain_may_not_read_nothing() {
    clean(&["a?.last?.buf;", "a?.text.length;"]);
    refused(&["a?.last.buf;", "a?.maybe().buf;"]);
}

#[test]
fn operands_that_are_only_tested_need_not_agree() {
    clean(&[
        "if (a.maybe() && a.text) { 1; }",
        "if (a.maybe() && a.text.length > 1 && !a.flag) { 1; }",
        "if (a.maybe() || a.text) { 1; }",
        "if (!(a.maybe() && a.text)) { 1; }",
        "while (a.maybe() && a.text) { break; }",
        "(a.maybe() && a.text ? 1 : 2);",
    ]);
    refused(&[
        "if (a.maybe() && a.text.zz) { 1; }",
        "if (a.zz && a.text) { 1; }",
    ]);
}

#[test]
fn a_store_fits_the_field_it_stores_to() {
    clean(&[
        "a.flag = true;",
        "a.flag = a.flag !== true;",
        "a.flag = undefined;",
        "a.last = null;",
        "a.last = { buf: 1 };",
        "a.dict.x = 1;",
    ]);
    refused(&[
        "a.flag = 5;",
        "a.last = 5;",
        "a.last = undefined;",
        "a.last = { buf: \"s\" };",
        "a.dict.x = undefined;",
        "a.dict.x = \"s\";",
        "a.text.length = 1;",
    ]);
}

// A value read by position, iterated and asked its length is an array or
// a string: which, its callers say (it was taken for a record).
#[test]
fn a_value_read_by_position_and_iterated_waits_for_its_callers() {
    let read =
        |body: &str, call: &str| errors(&format!("const f = (xs) => {{ {body} }};\nf({call});\n"));
    let all = "if (xs.length === 0) return 0; let n = xs[0]; for (const x of xs) n = x; return 1;";
    for call in ["[1, 2]", "\"abc\""] {
        assert_eq!(read(all, call), Vec::<String>::new(), "{call}");
    }
    for call in ["{ length: 3 }", "5", "null"] {
        assert!(!read(all, call).is_empty(), "{call}");
    }
    // In a class, whose method a later one calls.
    let class = |arg: &str| {
        errors(&format!(
            "class A {{ constructor(q) {{ this.q = q; }}\n\
             m(s) {{ this.q.has(s); s.toUpperCase(); s[0]; }}\n\
             n(s) {{ this.m(s); }} }}\nnew A(new Set([\"a\"])).n({arg});\n"
        ))
    };
    assert_eq!(class("\"b\""), Vec::<String>::new());
    assert!(!class("5").is_empty());
}

// A declaration file says what the module's types ask for, and reads back
// as the same constraints.
#[test]
fn a_declaration_reads_back_with_its_constraints() {
    let dir = std::env::temp_dir().join(format!("inty-known-later-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("m.js");
    std::fs::write(
        &path,
        "export const kind = (o) => (o.t === \"a\" ? o.a.length : o.b);\n\
         export const some = (x) => { if (x) { return x.a; } return 0; };\n\
         export const some2 = (x) => { if (x !== null) { return x.a; } return 0; };\n\
         export const read = (x) => x?.a ?? null;\n\
         export const set = (o, k) => { o.k = k; };\n\
         export const on = (o) => { o.on({ f: () => 1, xs: [1, 2] }); };\n\
         export const call = (f, x) => f?.(x);\n\
         export const tag = (r) => { if (r.ok) return 0; return r.b.length; };\n",
    )
    .unwrap();
    let (env, mut state) = initial_env_with_stdlib().unwrap();
    let (env, exports) = inty::modules::check_module(&mut state, env, &path).unwrap();
    let _ = std::fs::remove_dir_all(&dir);
    assert!(state.take_errors().is_empty());
    let module = inty::declarations::CheckedModule::new(env, exports);
    let lib = inty::declarations::emit_declarations(&module);

    let with = |src: &str| {
        let program = parse(src).unwrap();
        let (env, mut state) = initial_env_with_stdlib().unwrap();
        let env = load_lib(&mut state, env, &lib).unwrap_or_else(|e| panic!("{e}\n{lib}"));
        if state.infer_program_with_env(&env, &program).is_ok() {
            state.report_constraints(&Default::default());
        }
        state.take_errors().len()
    };
    let stores = "/** const d: Dict<Number> */\nconst d = {};\n\
                  /** const o: {k?: Number} */\nconst o = {};\n\
                  /** const n: {k: Number | Null} */\nconst n = {k: null};\n\
                  /** const u: Number | Undefined */\nconst u = undefined;\n\
                  /** const r: {ok: true, a: Number} | {ok: false, b: String} */\n\
                  const r = {ok: true, a: 1};\n";
    let with = |src: &str| with(&format!("{stores}{src}"));
    for good in [
        "set(d, 1); set(o, 1); set(n, 1); set(n, null);",
        "call((x) => x + 1, 2).toFixed(1);",
        "tag(r);",
        "kind({ t: \"a\", a: \"s\", b: 2 });",
        "some({ a: 1 });",
        "some2({ a: 1 });",
        "read({ a: 1 });",
        "set({ k: 1 }, 2);",
        "on({ on: (_x) => 1 });",
        "on({ on: (x) => x.f() });",
    ] {
        assert_eq!(with(good), 0, "{good}\n{lib}");
    }
    for bad in [
        "set(d, u);",
        "set(o, u);",
        "set(n, u);",
        "call((x) => x + 1, \"s\");",
        "tag({ ok: false, a: 1 });",
        "kind({ t: \"a\" });",
        "some({ b: 1 });",
        "some2({ b: 1 });",
        "read(5);",
        "set({ k: 1 }, \"s\");",
        "on({ on: (x) => x.zz });",
        "on({});",
    ] {
        assert_ne!(with(bad), 0, "{bad}\n{lib}");
    }
}
