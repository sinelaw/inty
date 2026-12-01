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

// Storing to an optional field decides that it is there, and stores a
// `T`, not `undefined`. (Keeping the field optional across a store isn't
// sound: a function storing to its parameter's optional field is
// instantiated afresh at each call, so a caller could pass a closed record
// without the field and read it later at another type.)
#[test]
fn storing_to_an_optional_field() {
    let e = err("
        /** const cfg: {codec: String, n?: Number} */
        const cfg = {codec: \"x\"};
        cfg.n = 1;
    ");
    assert!(e.contains("'n'"), "{e}");
    ok("
        /** const cfg: {codec: String, n?: Number} */
        const cfg = {codec: \"x\", n: 2};
        cfg.n = 3;
    ");
    err("
        /** const cfg: {codec: String, n?: Number} */
        const cfg = {codec: \"x\", n: 2};
        cfg.n = undefined;
    ");
    err("
        /** function f(k: {id: String, at?: Number}) => Number */
        function f(k) { k.at = 3; return 1; }
        /** function g(k: {id: String, at?: String}) => String */
        function g(k) { const a = k.at; if (a === undefined) return \"\"; return a.toUpperCase(); }
        const o = {id: \"x\"};
        f(o);
        g(o);
    ");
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

// A parameter with a default (`b = 2`) may be left out by a caller; in
// the body it is the default's type.
#[test]
fn a_default_parameter_is_optional() {
    ok("function g(a, b = 2) { return a + b; } g(1); g(1, 5);");
    ok("const k = (x, y = \"s\") => y + x; k(\"a\"); k(\"a\", \"b\");");
    ok("function h({a} = {a: 1}) { return a; } h(); h({a: 2});");
    err("function g(a, b = 2) { return a + b; } g(1, \"x\");");
}

// An annotated optional parameter (`b?: T`) may be left out by a caller,
// and reads as `T | Undefined` in the body (unless it has a default).
#[test]
fn an_annotated_optional_parameter() {
    ok("
        /** function f(a: Number, b?: Number) => Number */
        function f(a, b) { return b === undefined ? a : a + b; }
        f(1); f(1, 2);
    ");
    ok("
        /** function f(a: Number, b?: Number) => Number */
        function f(a, b = 3) { return a + b; }
        f(1); f(1, 2);
    ");
    let e = err("
        /** function f(a: Number, b?: Number) => Number */
        function f(a, b) { return a + b; }
    ");
    assert!(e.contains("Undefined"), "{e}");
}

// A record's function field with an optional parameter, filled by a
// literal taking both, may still be called without it.
#[test]
fn a_record_fields_optional_parameter_stays_optional() {
    ok("
        /** const r: {f: (n: Number, m?: Number) => Number} */
        const r = {f: (n, m) => m === undefined ? n : n + m};
        r.f(1);
        r.f(1, 2);
    ");
    err("
        /** const r: {f: (n: Number, m?: Number) => Number} */
        const r = {f: (n, m) => n + m};
    ");
    // A callback's optional index is passed: it is a `Number`.
    ok("[1, 2].forEach((x, i) => { const k = i + x; });");
}

// Two copies of a union of records told apart by a discriminant, one with
// an optional field, unify member by member.
#[test]
fn a_union_of_three_records_with_an_optional_field_unifies_with_itself() {
    ok("
        /** type M = {t: \"a\", g?: Number} | {t: \"b\"} | {t: \"c\"} */
        /** function mk<I>() => (I) => Undefined */
        function mk() { return (m) => undefined; }
        /** const b: (M) => Undefined */
        const b = mk();
    ");
    ok("
        /** type S<N, K> = {tag: N, put: (key?: K) => K} */
        /** type Box<T> = {v: (T) => Undefined} */
        /** function mk<I>() => Box<I> */
        function mk() { return {v: (x) => undefined}; }
        /** const b: Box<S<\"a\", Number> | S<\"b\", String>> */
        const b = mk();
        /** const c: Box<S<\"a\", Number> | S<\"b\", String>> */
        const c = b;
    ");
}

// An async function's returns are checked against the `T` of its declared
// `Promise<T>`, as a synchronous function's are against its result.
#[test]
fn async_returns_fit_the_annotated_union() {
    ok("
        /** function a(x: Number) => Promise<Number | Null> */
        async function a(x) { if (x < 0) return null; return x; }
    ");
    ok("
        /** const o: {m: (x: Number) => Promise<Number | Null>} */
        const o = {m: async (x) => { if (x < 0) return null; return x; }};
    ");
    err("
        /** function a(x: Number) => Promise<Number | Null> */
        async function a(x) { if (x < 0) return \"no\"; return x; }
    ");
}

// `new Promise` where a `Promise<T>` is expected resolves a `T`.
#[test]
fn new_promise_takes_the_expected_type() {
    ok("
        /** function a() => Promise<Number | Null> */
        function a() { return new Promise((r) => { r(1); r(null); }); }
    ");
    err("
        /** function a() => Promise<Number | Null> */
        function a() { return new Promise((r) => { r(\"s\"); }); }
    ");
}

// `e instanceof Error` (or `TypeError`, …) narrows a caught value to the
// standard library's `Error`; every caught value has one type, so two
// handlers can pass theirs to one `reject`, and a promise's `.catch`
// callback gets the same.
#[test]
fn instanceof_error_narrows_a_caught_value() {
    ok("
        /** function f(g: () => Number) => String */
        function f(g) {
          try { g(); return \"ok\"; } catch (e) {
            if (e instanceof Error) return e.message;
            return String(e);
          }
        }
    ");
    // Narrowed, a caught error has the library's `Error` fields and
    // possibly more (a subclass's, a host's): it goes to a function that
    // reads fields, a generic `reject`, a `throw`, but not where the closed
    // `Error` record is declared, which says it has no others.
    ok("
        function describe(e) { return e.name + \": \" + e.message; }
        /** function run(g: () => Number) => Promise<Number> */
        function run(g) {
          return new Promise((resolve, reject) => {
            try { resolve(g()); }
            catch (e) { if (e instanceof TypeError) { describe(e); reject(e); } else throw e; }
          });
        }
    ");
    err("
        /** function h(g: () => Number, rej: (Error) => Undefined) => Undefined */
        function h(g, rej) {
          try { g(); } catch (e) { if (e instanceof TypeError) rej(e); }
        }
    ");
    ok("
        function two(g, rej) {
          try { g(); } catch (e) { rej(e); }
          try { g(); } catch (e) { rej(e); }
        }
    ");
    ok("const p = Promise.resolve(1).catch((e) => (e instanceof Error ? e.message.length : 0));");
    // Untested, it is opaque, in a `catch` clause and a `.catch` alike.
    err("try { f(); } catch (e) { e.message; } function f() {}");
    err("const p = Promise.resolve(1).catch((e) => e.message.length);");
    // A local `Error` isn't the library's.
    err("
        function Error() { return {message: 1}; }
        try { } catch (e) { if (e instanceof Error) e.message.length; }
    ");
}

// A rest parameter collects the arguments after the others into an array
// (of one type; up to `REST_PARAMS` of them).
#[test]
fn rest_parameters() {
    ok("
        function sum(first, ...rest) { let t = first; for (const x of rest) t += x; return t; }
        const a = sum(1);
        const b = sum(1, 2, 3);
        const log = (...args) => args.length;
        log(); log(\"a\", \"b\");
    ");
    err("
        function sum(first, ...rest) { let t = first; for (const x of rest) t += x; return t; }
        sum(1, \"x\");
    ");
    // Too many arguments.
    err("const f = (...xs) => xs.length; f(1, 2, 3, 4, 5, 6, 7, 8, 9);");
    // Printed as written.
    let program = parse("function f(a, ...xs) { return xs.length + a; }").unwrap();
    let printed = inty::ast::pretty::print_program(&program);
    assert!(printed.contains("function f(a, ...xs)"), "{printed}");
    assert!(!printed.contains("rest"), "{printed}");
}

// `/** extend const window: {…} */ const window;` adds fields to the
// standard library's `window` (or any earlier record declaration) instead
// of redeclaring it whole (two libs' extensions compose).
#[test]
fn extend_const_adds_fields_to_a_declared_global() {
    ok("
        /** type Splash = {hide: () => Undefined} */
        /** extend const window: {splash: Splash | Undefined, build: String} */
        const window;
        /** extend const navigator: {webdriver: Boolean} */
        const navigator;
        const s = window.splash;
        if (s) s.hide();
        const n = window.build.length + window.innerWidth;
        const w = navigator.webdriver;
    ");
    err("
        /** extend const window: {splash: Number} */
        const window;
        window.nope;
    ");
    // A field it has keeps its type.
    err("
        /** extend const window: {innerWidth: String} */
        const window;
    ");
    // There must be a record to extend.
    err("
        /** extend const nothing: {a: Number} */
        const nothing;
    ");
}

// Standard library additions the report asked for.
#[test]
fn stdlib_promise_math_and_push() {
    ok("
        const xs = [1]; xs.push(2, 3, 4); xs.push(5);
        const m = Math.max(1, 2, 3) + Math.min(4) + Math.hypot(3, 4, 5);
        const p = Promise.resolve(1).then((n) => n + 1, (e) => 0);
        const q = Promise.resolve(2).finally(() => 1);
    ");
    // `Promise.resolve()` would be a `Promise<T>` of any `T`.
    err("Promise.resolve().then((s) => s.toUpperCase());");
    err("[1].push(2, \"x\");");
}

#[test]
fn stdlib_element_window_document_and_fetch() {
    ok("
        const el = document.getElementById(\"x\");
        if (el) {
          el.classList.add(\"a\", \"b\"); el.classList.remove(\"a\"); el.classList.toggle(\"c\", true);
          const t = el.innerText.length + el.childElementCount;
          el.scrollIntoView({block: \"nearest\"}); el.scrollIntoView();
          const v = el.checkVisibility() && el.isContentEditable;
          el.setRangeText(\"x\", 0, 1, \"end\");
        }
        const ok = document.execCommand(\"copy\");
        const w = window.open(\"about:blank\");
        if (w !== null) w.focus();
        const c = new AbortController();
        fetch(\"/x\", {signal: c.signal, cache: \"no-store\", credentials: \"include\"});
    ");
}

// `/** let x: T */ let x;` is a variable, `undefined` until stored to:
// `T | Undefined`, and assignable (it was a constant).
#[test]
fn an_annotated_let_without_initialiser_is_a_variable() {
    ok("
        /** let x: Number */
        let x;
        x = 3;
        function later() { x = 4; }
        /** function use() => Number */
        function use() { return x ?? 0; }
    ");
    err("/** let x: Number */ let x; const y = x + 1;");
    err("/** let x: Number */ let x; x = \"s\";");
}

/// The warnings checking `src` gives.
fn warnings(src: &str) -> usize {
    let program = parse(src).unwrap();
    let (env, mut state) = initial_env_with_stdlib().unwrap();
    state.infer_program_with_env(&env, &program).unwrap();
    state.resolve_constraints().unwrap();
    state.warnings.len()
}

// `typeof o.m !== "function"` on a declared method is feature detection,
// not reported as always false; on a binding it still is.
#[test]
fn typeof_of_a_member_is_feature_detection() {
    assert_eq!(
        warnings("
            /** function f(o: {m: () => Undefined}) => Undefined */
            function f(o) { if (typeof o.m !== \"function\") return undefined; o.m(); return undefined; }
        "),
        0
    );
    assert_eq!(
        warnings("
            /** function f(m: () => Undefined) => Undefined */
            function f(m) { if (typeof m !== \"function\") return undefined; m(); return undefined; }
        "),
        1
    );
}

// A store through a union stores to each arm's field.
#[test]
fn a_field_write_through_a_union() {
    ok("
        /** type A = {onmessage: (Number) => Undefined, a: Number} */
        /** type B = {onmessage: (Number) => Undefined, b: String} */
        /** function f(p: A | B) => Undefined */
        function f(p) { p.onmessage = (n) => undefined; return undefined; }
    ");
    err("
        /** type A = {onmessage: (Number) => Undefined, a: Number} */
        /** type B = {onmessage: (Number) => Undefined, b: String} */
        /** function f(p: A | B) => Undefined */
        function f(p) { p.onmessage = 3; return undefined; }
    ");
    err("
        /** type A = {n: Number} */
        /** type B = {n: String} */
        /** function f(p: A | B) => Undefined */
        function f(p) { p.n = 3; return undefined; }
    ");
}

// `Array.isArray(x)` narrows a union to its array members (and, false, to
// the rest).
#[test]
fn array_is_array_narrows() {
    ok("
        /** function f(x: String[] | Number) => Number */
        function f(x) { if (Array.isArray(x)) return x.length; return x; }
        /** function g(x: Number[] | Undefined) => Number */
        function g(x) { if (Array.isArray(x)) return x.length; return 0; }
        /** function h(x: {a: Number} | String[]) => Number */
        function h(x) { return Array.isArray(x) ? x.length : x.a; }
    ");
    err("
        /** function f(x: String[] | Number) => Number */
        function f(x) { if (Array.isArray(x)) return x; return 0; }
    ");
}

// A function's type parameters are in scope in annotations in its body.
#[test]
fn type_parameters_are_in_scope_in_the_body() {
    ok("
        /** function f<T>(xs: T[]) => T[] */
        function f(xs) { /** const ys: T[] */ const ys = xs.slice(); return ys; }
    ");
    err("
        /** function g<T>(x: T) => Number */
        function g(x) { /** const n: T */ const n = 3; return 1; }
    ");
    // Not outside it.
    err("
        /** function f<T>(xs: T[]) => T[] */
        function f(xs) { return xs; }
        /** const z: T */ const z = 1;
    ");
}

// `builtin:node` declares Node's global `process`, with `env`.
#[test]
fn builtin_node_declares_process() {
    let src =
        "const port = process.env.PORT ?? \"80\"; const n = process.argv.length + port.length;";
    let program = parse(src).unwrap();
    let (env, mut state) = initial_env_with_stdlib().unwrap();
    let lib = inty::stdlib::builtin_lib("node").expect("builtin:node");
    let env = inty::stdlib::load_lib(&mut state, env, lib).unwrap();
    state.infer_program_with_env(&env, &program).unwrap();
    state.resolve_constraints().unwrap();
    assert!(state.take_errors().is_empty());
    // Without it, there is no `process`.
    assert!(check(src).is_err());
}

// A program's own function with an optional, default or rest parameter
// can't stand for one of fewer parameters: a slot taking fewer arguments
// may still pass that one (`replace` passes the offset), at another type.
// Called directly, the argument may still be left out.
#[test]
fn an_optional_parameter_is_never_decided_absent() {
    err("
        function f(s, flag = \"x\") { return s + flag.toUpperCase(); }
        \"abc\".replace(\"b\", f);
    ");
    err("
        function f(s, flag = \"x\") { return s + flag.toUpperCase(); }
        /** function apply(h: (String, Number) => String) => String */
        function apply(h) { return h(\"a\", 1); }
        /** function one(h: (String) => String) => String */
        function one(h) { return apply(h); }
        one(f);
    ");
    err("
        /** function f(s: String, flag?: String) => String */
        function f(s, flag) { return flag === undefined ? s : s + flag; }
        /** function one(h: (String) => String) => String */
        function one(h) { return h(\"a\"); }
        one(f);
    ");
    err("
        const out = \"abc\".replace(\"b\", (...xs) => {
          const y = xs[1];
          if (y === undefined) return \"\";
          return y.toUpperCase();
        });
    ");
    ok("function f(s, flag = \"x\") { return s + flag; } f(\"a\"); f(\"a\", \"b\");");
}

// A store through a union of records whose field is optional stores a
// `T`, not `undefined`.
#[test]
fn a_store_through_a_union_to_an_optional_field() {
    err("
        /** type A = {a?: Number, k: \"p\"} */
        /** type B = {a?: Number, k: \"q\"} */
        /** function f(x: A | B) => Undefined */
        function f(x) { x.a = undefined; }
    ");
}

// A nested annotation's own `<T>` isn't the enclosing function's `T`.
#[test]
fn a_nested_annotations_type_parameter_is_its_own() {
    ok("
        /** function outer<T>(x: T) => T */
        function outer(x) {
          /** function inner<T>(y: T) => T */
          function inner(y) { return y; }
          const n = inner(5);
          const s = inner(\"s\");
          return x;
        }
    ");
}

// `window.open` gives a window proxy, not an element.
#[test]
fn window_open_is_not_an_element() {
    err("const w = window.open(\"u\"); if (w !== null) w.classList.add(\"x\");");
}

// `class C extends B { … }` with a body, for a base declared without one
// (a library's constructor, an external class): sugar for extension. The
// instance has the base's members and the class's; `super(…)` is checked
// against the base's constructor; the methods see `this` as that record;
// a member the class redeclares keeps the base's type.
#[test]
fn a_class_with_a_body_extends_an_external_base() {
    ok("
        class Failure extends Error {
          constructor(message, near) {
            super(message);
            this.near = near;
          }
          where() { return this.message + \" near \" + this.near; }
        }
        const f = new Failure(\"bad\", \"x\");
        const s = f.where() + f.stack;
        const k = f.message.length;
    ");
    ok("
        /** class Base { size: Number, grow: (n: Number) => Number } */
        class Base;
        class Big extends Base {
          constructor(label) { super(); this.label = label; this.first = this.size; }
          describe() { return this.label + String(this.grow(2)); }
        }
        const b = new Big(\"L\");
        const n = b.size + b.describe().length + b.first;
    ");
    // No constructor: the implicit one calls `super()`.
    ok("class F extends Error {} const e = new F(); const t = e.message.length;");
    // A class-body field reads a base field after `super(…)` set it.
    ok("class F extends Error { len = this.message.length; } const n = new F().len;");
    // (The implicit constructor takes no arguments: one that forwards them
    // is written out.)
    err("class F extends Error {} const e = new F(\"m\");");
    ok("class F extends Error { constructor(m) { super(m); } } const e = new F(\"m\");");
}

#[test]
fn class_extends_soundness() {
    // A checked base: its methods would run on the subclass's instance.
    let e = err("
        class A { constructor() { this.x = 1; } m() { return this.x; } }
        class B extends A { constructor() { super(); this.y = \"s\"; } }
    ");
    assert!(e.contains("declared without a body"), "{e}");
    let e = err("
        function A() { return {x: 1}; }
        class B extends A {}
    ");
    assert!(e.contains("declared without a body"), "{e}");
    // A checked class shadowing a library's external one of the same name.
    let e = err("
        /** class B { a: Number } */
        class B;
        function f() {
          class B { constructor() { this.a = 1; } }
          class C extends B {}
          return new C();
        }
    ");
    assert!(e.contains("declared without a body"), "{e}");
    // `this` before `super(…)` (a ReferenceError), and no `super(…)`.
    err("class F extends Error { constructor(m) { this.k = 1; super(m); } }");
    err("class F extends Error { constructor(m) { const k = this; super(m); } }");
    err("class F extends Error { constructor(m) { this.k = 1; } }");
    err("class F extends Error { constructor() { } }");
    // `super(…)` elsewhere.
    err("class F extends Error { constructor(m) { super(m); super(m); } }");
    err("class F extends Error { constructor(m) { super(m); } m() { super(1); } }");
    err("class F extends Error { constructor(m) { super(m); } m() { return super.message; } }");
    // `super(…)` is checked against the base's constructor.
    err("class F extends Error { constructor(m) { super(m, 2, 3); } }");
    err("class F extends Error { constructor(m) { super(1); } }");
    // A redeclared member keeps the base's type.
    err("class F extends Error { constructor(m) { super(m); this.message = 3; } }");
    err("class F extends Error { stack() { return 1; } }");
    // A base field it doesn't have.
    err("class F extends Error { constructor(m) { super(m); this.k = this.nope; } }");
    // Extension, not subtyping: a subclass's instance isn't the base's.
    err("
        class F extends Error { constructor(m) { super(m); this.near = 1; } }
        /** function take(e: Error) => String */
        function take(e) { return e.message; }
        take(new F(\"m\"));
    ");
}

// Findings of the review of `class C extends B`: each was accepted, and
// throws (or reads a value of another type) in JavaScript.
#[test]
fn class_extends_review_findings() {
    // `this` in `super(…)`'s arguments.
    err("class E extends Error { constructor() { super(String(this)); } }");
    err("class E extends Error { constructor() { super(typeof this); } }");
    // A redeclared member of another kind than the base's: a field set
    // over the base's getter, a base accessor made an own field (which a
    // spread then copies), a base field made a getter.
    err("
        /** class B { proto readonly area: Number, w: Number } */
        class B;
        class C extends B { constructor() { super(); this.area = 3; } }
    ");
    err("
        /** class B { proto a: Number } */
        class B;
        class C extends B { constructor() { super(); this.a = 3; } }
        const s = {...new C()}; const t = s.a.toFixed();
    ");
    err("
        /** class B { a: Number } */
        class B;
        class C extends B { get a() { return 1; } }
    ");
    // The constructor reading a getter the class overrides, which runs on
    // the incomplete instance.
    err("
        /** class B { proto readonly a: Number } */
        class B;
        class C extends B {
            constructor() { super(); this.k = this.a; this.s = \"hi\"; }
            get a() { return this.s.length; }
        }
    ");
    // A function declared without a body needn't be a class.
    err("class C extends structuredClone { constructor() { super({a: 1}); } }");
    err("class C extends Proxy { constructor() { super({a: 1}, {}); } }");
    err("
        /** const mk: () => {a: Number} */
        const mk;
        class C extends mk {}
    ");
    // A constructor parameter or declaration named like the base.
    err("
        /** class B { w: Number } */
        class B;
        class C extends B { constructor(B) { super(); } }
    ");
    err("
        /** class B { w: Number } */
        class B;
        class C extends B { constructor() { const B = 5; super(); } }
    ");
    // Overriding a base method isn't taken (the base's code may call it
    // before the class's fields are set: see the second review's tests).
    err("
        /** class B { run: (n: Number) => Number } */
        class B;
        class C extends B { constructor() { super(); this.k = 2; } run(n) { return n * this.k; } }
        const r = new C().run(3);
    ");
}

// Second review of `class C extends B`.
#[test]
fn class_extends_second_review_findings() {
    // A thrown subclass instance, narrowed by `instanceof Error`, isn't the
    // closed `Error` record: a spread doesn't take its other fields to be
    // absent.
    err("
        class Coded extends Error { constructor(m) { super(m); this.code = \"E42\"; } }
        function f() {
          try { throw new Coded(\"x\"); }
          catch (e) { if (e instanceof Error) { const o = {code: 5, ...e}; return o.code.toFixed(1); } return \"\"; }
        }
    ");
    err("
        class Coded extends Error { constructor(m) { super(m); this.code = \"E42\"; } }
        const p = Promise.reject(new Coded(\"m\"))
            .catch((e) => (e instanceof Error ? {code: 5, ...e}.code.toFixed(1) : \"\"));
    ");
    // A base's method or getter isn't overridden: the base's own code (its
    // constructor) may call it before the class's fields are set.
    err("
        /** class Widget { html: String, render: () => String } */
        class Widget;
        class Label extends Widget {
          constructor(text) { super(); this.text = text; }
          render() { return \"<b>\" + this.text.toUpperCase() + \"</b>\"; }
        }
    ");
    // `AudioWorkletProcessor`'s `port` is a read-only accessor.
    let e = check_with_audioworklet(
        "class P extends AudioWorkletProcessor {
          constructor() { super(); const ch = new MessageChannel(); this.port = ch.port1; }
          process(inputs, outputs) { return true; }
        }",
    )
    .unwrap_err();
    assert!(e.contains("port"), "{e}");
    check_with_audioworklet(
        "class Gain extends AudioWorkletProcessor {
          constructor() { super(); this.gain = 1; this.port.postMessage(this.gain); }
          process(inputs, outputs) { this.port.postMessage(this.gain); return this.gain > 0; }
        }
        registerProcessor(\"gain\", Gain);",
    )
    .unwrap();
    // A base field set to a value that fits its type, which it keeps.
    ok("
        /** class B { cur: Number | Null } */
        class B;
        class C extends B {
          constructor() { super(); this.cur = null; }
          set1() { this.cur = 3; return this.cur ?? 0; }
        }
        const c = new C(); const n = c.set1() + (c.cur ?? 1);
    ");
    err("
        /** class B { cur: Number | Null } */
        class B;
        class C extends B { constructor() { super(); this.cur = \"s\"; } }
    ");
}

/// Check `src` with the AudioWorklet global scope loaded.
fn check_with_audioworklet(src: &str) -> Result<(), String> {
    let program = parse(src).map_err(|e| format!("parse error: {}", e))?;
    let (env, mut state) = initial_env_with_stdlib().map_err(|e| format!("stdlib: {}", e))?;
    let env = inty::stdlib::load_lib(&mut state, env, inty::stdlib::AUDIO_WORKLET)
        .map_err(|e| e.to_string())?;
    let result = state.infer_program_with_env(&env, &program);
    let errors = state.take_errors();
    if !errors.is_empty() {
        return Err(errors
            .iter()
            .map(|e| e.to_string())
            .collect::<Vec<_>>()
            .join("\n"));
    }
    result.map_err(|e| e.to_string())?;
    state.resolve_constraints().map_err(|e| e.to_string())
}
