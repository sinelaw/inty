//! JavaScript the parser and stdlib take: `export class`, the
//! contextual keywords `from` / `of` / `as` as names, array-pattern
//! holes, default and destructuring parameters on class methods and
//! constructors, constructor statements other than `this.f = …`, static
//! members, assignment patterns that store to places, generators that
//! return a value, `.5 / x`, and the builtins `new Promise(executor)`, `EventSource`, the full
//! `XMLHttpRequest.open` and a regex's writable `lastIndex`.

use inty::frontends::javascript::parse;
use inty::stdlib::initial_env_with_stdlib;

/// Type-check `src`; return Ok(()) if it checks, or the formatted error.
fn check(src: &str) -> Result<(), String> {
    let program = parse(src).map_err(|e| format!("parse error: {:?}", e))?;
    let (env, mut state) =
        initial_env_with_stdlib().map_err(|e| format!("stdlib error: {:?}", e))?;
    state
        .infer_program_with_env(&env, &program)
        .map_err(|e| format!("type error: {:?}", e))?;
    state
        .resolve_constraints()
        .map_err(|e| format!("constraint error: {:?}", e))?;
    let errs = state.take_errors();
    if errs.is_empty() {
        Ok(())
    } else {
        Err(format!("{:?}", errs))
    }
}

fn ok(src: &str) {
    let r = check(src);
    assert!(r.is_ok(), "should check: {:?}\n{}", r, src);
}

fn fails(src: &str, needle: &str) {
    let r = check(src);
    match r {
        Err(e) => assert!(e.contains(needle), "expected {:?} in {}", needle, e),
        Ok(()) => panic!("should not check:\n{}", src),
    }
}

#[test]
fn export_class() {
    ok(
        "export class A { constructor(n) { this.n = n; } twice() { return this.n * 2; } }\n\
        const x = new A(3).twice() + 1;\n",
    );
}

#[test]
fn contextual_keywords_are_names() {
    ok(
        "const from = 1;\nconst as = from + 1;\nconst of = [from, as];\n\
        for (const x of of) { const y = x + 1; }\n",
    );
}

#[test]
fn array_pattern_holes() {
    ok(
        "const t = [1, 2, 3];\nconst [a, , c] = t;\nconst [, b] = t;\n\
        let u = 0, v = 0;\n[u, , v] = t;\nconst s = a + b + c + u + v;\n",
    );
}

#[test]
fn method_default_and_destructuring_parameters() {
    ok(
        "class A { m(x, opts = {k: 1}) { return x + opts.k; } n({a, b}) { return a + b; } }\n\
        const r = new A().m(1, {k: 2}) + new A().n({a: 1, b: 2});\n",
    );
}

#[test]
fn whole_parameter_pattern_default() {
    ok("function f(x, {scale} = {scale: 1}) { return x * scale; }\nconst r = f(1, {scale: 2});\n");
}

#[test]
fn constructor_statements_run_between_fields() {
    ok("class A {\n\
          constructor(n) {\n\
            const m = n + 1;\n\
            this.n = m;\n\
            let k = this.n * 2;\n\
            if (k > 10) k = 10;\n\
            for (const x of [1, 2]) k += x;\n\
            this.k = k;\n\
          }\n\
        }\n\
        const t = new A(1).k + 1;\n");
}

#[test]
fn constructor_keeps_its_limits() {
    fails(
        "class B { constructor(n) { if (n) { this.x = n; } } }",
        "a field of class `B` first set inside another statement",
    );
    fails(
        "class B { constructor(n) { if (n) { this.x = n; } this.y = 1; } }",
        "storing to a field of `this` inside an expression",
    );
    fails(
        "class C { constructor(n) { return; } }",
        "`return` in the constructor",
    );
    fails(
        "class D { constructor(n) { const q = 1; this.q = q; } read() { return q; } }",
        "which the constructor also declares",
    );
}

#[test]
fn promise_constructor() {
    ok("const p = new Promise((resolve) => resolve(1));\nconst q = p.then((n) => n + 1);\n\
        const r = new Promise((resolve, reject) => { if (Math.random() > 0.5) resolve(\"a\"); else reject(\"e\"); });\n");
}

#[test]
fn event_source_and_xhr_open() {
    ok("const es = new EventSource(\"/events\");\n\
        es.onmessage = (e) => { const n = e.data.length; };\n\
        es.addEventListener(\"ping\", (e) => e.lastEventId.length);\nes.close();\n\
        const x = new XMLHttpRequest();\nx.open(\"POST\", \"/api\", false);\n");
}

#[test]
fn regex_last_index_is_writable() {
    ok("const re = /b/g;\nre.lastIndex = 0;\nconst n = re.lastIndex + 1;\n");
    fails("const re = /b/g;\nre.lastIndex = \"x\";\n", "Number");
    fails("const re = /b/g;\nre.source = \"y\";\n", "FieldWrite");
}

#[test]
fn async_methods_keep_this() {
    ok("class A {\n\
          constructor(n) { this.n = n; }\n\
          async load(x) { const y = await Promise.resolve(x); return y + this.n; }\n\
        }\n\
        const q = new A(1).load(2).then((v) => v * 2);\n\
        const o = { k: 1, async f(x) { return x + this.k; } };\n\
        const r = o.f(1).then((v) => v + 1);\n");
    fails(
        "class A { async constructor() {} }",
        "a getter, setter or constructor can't be async",
    );
}

#[test]
fn keyword_and_async_named_members() {
    ok("class A { delete(k) { return k + 1; } default() { return \"d\"; } async() { return 1; } }\n\
        const a = new A();\nconst n = a.delete(1) + a.async() + a.default().length;\n\
        const o = { delete(k) { return k; }, async: 1 };\nconst m = o.delete(1) + o.async;\n");
}

#[test]
fn a_number_that_starts_with_its_point_is_divided() {
    ok("const x = 3;\nconst y = .012 / x, z = 1 / y;\nconst n = y + z;\n");
}

#[test]
fn an_assignment_s_pattern_stores_to_places() {
    ok("const a = [1, 2];\n[a[0], a[1]] = [a[1], a[0]];\n");
    ok("const o = { x: 1, y: [\"a\"] };\n[o.x] = [2];\n\
        ({ p: o.x, q: o.y[0] } = { p: 3, q: \"c\" });\n");
    fails(
        "const o = { x: 1 };\n({ p: o.x } = { p: \"s\" });\n",
        "Number",
    );
    // A declaration's binds names.
    assert!(parse("const o = { x: 1 };\nconst [o.x] = [2];\n").is_err());
}

#[test]
fn a_constructor_uses_its_complete_instance() {
    ok("class Car {\n\
          constructor(xs) {\n\
            this.xs = xs;\n\
            const n = this.n = xs.length;\n\
            this.a = this.b = n * 2;\n\
            for (const x of xs) this.a += x;\n\
            this.reset();\n\
          }\n\
          reset() { this.b = 0; }\n\
        }\n\
        const k = new Car([1, 2]).a + new Car([]).b;\n");
    // Not before the last field is set.
    fails(
        "class C { constructor() { this.a = 1; this.m(); this.b = 2; } m() { return this.b; } }",
        "calling a method of `this`",
    );
    fails(
        "class C { constructor() { this.a = 1; this.a = this.m(); } m() { return 1; } }",
        "calling a method of `this`",
    );
    fails(
        "class C { constructor() { this.a = 1; this.m(\"s\"); } m(k) { this.a = k * 2; } }",
        "Number",
    );
}

#[test]
fn static_members_are_the_class_s_own() {
    ok("class Hull {\n\
          constructor(w) { this.w = w; }\n\
          static area(h) { return h.w * 2; }\n\
          static twice(h) { return Hull.area(h) * 2; }\n\
          static of(w) { return new Hull(w); }\n\
          static get unit() { return 1; }\n\
          size() { return Hull.area(this); }\n\
        }\n\
        const n = Hull.twice(Hull.of(3)) + Hull.unit + new Hull(1).size();\n");
    // Two classes that use each other's.
    ok(
        "class P { static zero() { return 0; } static q() { return Q.one(); } }\n\
        class Q { static one() { return P.zero() + 1; } }\nconst n = P.q() + 1;\n",
    );
    fails(
        "class C { static f(n) { return n * 2; } static g() { return C.f(\"s\"); } }",
        "Number",
    );
    fails(
        "class C { static f() { return 1; } }\nnew C().f();\n",
        "PropertyNotFound { prop: \"f\"",
    );
    fails(
        "class C { static f() { return 1; } }\nC.g();\n",
        "PropertyNotFound { prop: \"g\"",
    );
    fails("class C { static n = 1; }", "a static field");
    fails(
        "class C { static f() { return this.g(); } static g() { return 1; } }",
        "`this` in the static member",
    );
    fails("class C { static { f(); } }", "block in class");
}

#[test]
fn a_generator_s_return_value_is_its_last_next_s() {
    ok("function* g() { yield 1; return \"end\"; }\n\
        const v = g().next().value;\n\
        const s = typeof v === \"string\" ? v.length : 0;\n\
        let sum = 0;\nfor (const x of g()) sum += x;\n\
        function* h() { const r = yield* g(); yield r.length; }\n");
    fails(
        "function* g() { yield 1; return \"end\"; }\ng().next().value.toFixed(1);\n",
        "toFixed",
    );
}

#[test]
fn a_pattern_storing_to_places_is_a_statement() {
    ok("const o = { x: 1, y: 2 };\n([o.x, o.y] = [o.y, o.x]);\nif (o.x) [o.x] = [3];\n");
    let needle = "inside an expression: write it as a";
    fails(
        "const o = { get x() { return 1; } };\nconst t = [o.x] = [2];\n",
        needle,
    );
    fails(
        "const o = { get x() { return 1; } };\nconst f = () => [o.x] = [2];\n",
        needle,
    );
    assert!(parse("const o = { x: 1 };\n[o.x] = [2], o.x = 3;\n").is_err());
    assert!(parse("const o = { x: 1 };\nfor ([o.x] of [[1]]) {}\n").is_err());
    fails(
        "const k = 1;\nconst t = [k] = [2];\n",
        "AssignmentToConstant",
    );
}

#[test]
fn a_nested_class_has_its_own_statics_and_instance() {
    // Not the enclosing function's or class's.
    let nested = "switch (k) { case 1: class B { static f() { return 1; } } B.f(); } return 2;";
    ok(&format!("function outer(k) {{ {nested} }}\nouter(1);\n"));
    fails(
        &format!("function outer(k) {{ {nested} }}\nouter.f();\n"),
        "PropertyNotFound { prop: \"f\"",
    );
    ok(&format!(
        "class A {{ static g() {{ return \"s\"; }} m(k) {{ {nested} }} }}\nA.g().length + new A().m(1);\n"
    ));
    ok("class C { constructor() { this.a = 1; this.m();\n\
          class D { constructor() { this.q = 1; this.q += 1; } }\n\
          this.a += new D().q; } m() {} }\nnew C();\n");
    // A static that makes an object whose methods use `this`.
    ok(
        "class C { static make() { return { n: 1, inc() { this.n += 1; return this; } }; } }\n\
        const n = C.make().inc().n + 1;\n",
    );
}

#[test]
fn a_class_is_called_by_new_alone_in_its_own_body() {
    for src in [
        "class C { constructor() { this.a = 1; } static make() { return C(); } }",
        "class C { constructor() { this.a = 1; } make() { return C(); } }",
    ] {
        assert!(check(src).is_err(), "{src}");
    }
    ok(
        "class A { b() { return new B(); } }\nclass B { a() { return new A(); } }\n\
        new A().b().a().b();\n",
    );
}

#[test]
fn a_constructor_s_names_are_its_own() {
    fails(
        "class C { constructor(n) { this.n = n; for (var i = 0; i < 1; i++) this.n += i; } m() { return i; } }",
        "which the constructor also declares",
    );
    // The parser's own local isn't a name the source uses.
    ok("const $instance$ = 5, $instance$0 = 6, $field$1 = 7;\n\
        class C { constructor() { this.a = 1; this.m(); }\n\
          m() { this.a += $instance$ + $instance$0 + $field$1; } }\nnew C();\n");
    // The class body's fields are set first, wherever they are written.
    ok("class C { constructor() { this.a = 1; this.m(); } b = 2; m() { return this.b; } }");
}

#[test]
fn a_copy_of_an_instance_has_no_prototype() {
    for src in [
        "class V { constructor(x) { this.x = x; } s(k) { this.x *= k; } static of(x) { return new V(x); } }\n\
         const v = { ...V.of(2) };\nv.s(3);\n",
        "class C { static m() { return 1; } static k() { return 1; } }\nconst { m, ...r } = C;\nr.k();\n",
        "class C { constructor() { this.a = 1; const { a, ...r } = this; r.m(); } m() { return 1; } }",
    ] {
        assert!(check(src).is_err(), "{src}");
    }
    ok("const { x, ...q } = { x: 1, y: 2, f() { return 1; } };\nconst n = q.f() + q.y;\n");
}

#[test]
fn yield_star_gives_what_a_new_generator_returns() {
    let g = "function* g() { yield 1; return \"s\"; }\n";
    ok(&format!(
        "{g}function* b() {{ const r = yield* g(); yield r.length; }}\n"
    ));
    // One that already ended gives `undefined`.
    for b in [
        "function* b() { const it = g(); yield* it; const r = yield* it; r.length; }",
        "const it = g(); g = () => it;\nfunction* b() { const r = yield* g(); r.length; }",
    ] {
        fails(&format!("{g}{b}\n"), "length");
    }
    ok("function* f(n) { if (n < 1) return 1; yield n; const r = yield* f(n - 1); return r * n; }");
    ok(
        "function* walk(n) { yield n; n > 0 && (yield* walk(n - 1)); }\n\
        for (const x of walk(3)) x.toFixed(1);\n",
    );
    ok("function* some(it, c) { c > 0 && (yield* it); }\n\
        for (const x of some([1], 1)) x.toFixed(1);\n");
}
