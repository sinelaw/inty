//! A function kept in a class's field and called as `this.f(…)`: the call
//! doesn't make it a method of the class. A function that uses no `this`
//! can be kept and called so by several classes.

use inty::frontends::javascript::parse;
use inty::stdlib::initial_env_with_stdlib;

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

#[test]
fn shared_callback_does_not_unify_two_classes() {
    let r = check(
        "class Term {\n  constructor(app) { this.app = app; this.t = 1; }\n  \
         go() { return this.app().name; }\n}\n\
         class Panel {\n  constructor(app) { this.app = app; this.selected = []; }\n  \
         status() { return this.app().name.length + this.selected.length; }\n}\n\
         export function main() {\n  const getApp = () => ({ name: \"x\" });\n  \
         const p = new Panel(getApp);\n  const t = new Term(getApp);\n  \
         return p.status() + t.go().length;\n}\n",
    );
    assert!(r.is_ok(), "{:?}", r);
}

#[test]
fn callback_passed_from_one_class_to_another() {
    let r = check(
        "class Term {\n  constructor(key) { this.key = key; }\n  go(e) { return this.key(e); }\n}\n\
         class Panel {\n  constructor(port) { this.say = port.say; this.key = port.key; }\n  \
         add() { const t = new Term(this.key); return t.go(1); }\n  \
         fail() { this.say(\"x\"); }\n}\n\
         const port = { say: (t) => { console.log(t); }, key: (e) => e > 0 };\n\
         export const p = new Panel(port);\n",
    );
    assert!(r.is_ok(), "{:?}", r);
}

#[test]
fn declared_record_of_functions_in_a_field() {
    let r = check(
        "/** type Port = {say: (String) => Undefined} */\n\
         /** function mkPort() => Port */\n\
         function mkPort() { return { say: (t) => { console.log(t); } }; }\n\
         class Panel {\n  constructor() { this.port = mkPort(); }\n  \
         hello() { this.port.say(\"x\"); }\n}\n\
         export const p = new Panel();\n",
    );
    assert!(r.is_ok(), "{:?}", r);
}

#[test]
fn sibling_method_reading_this_is_still_a_method() {
    let r = check(
        "class A {\n  constructor() { this.n = 2; }\n  a() { return this.b() + 1; }\n  \
         b() { return this.n; }\n}\nexport const r = new A().a();\n",
    );
    assert!(r.is_ok(), "{:?}", r);
}

#[test]
fn another_objects_method_is_not_a_callback() {
    // `o.m` reads `this` as `o`; `Term` calls it on a `Term`.
    let r = check(
        "class Term {\n  constructor(key) { this.key = key; }\n  go(e) { return this.key(e); }\n}\n\
         const o = { y: 2, m(e) { return this.y + e; } };\n\
         export const t = new Term(o.m);\n",
    );
    assert!(r.is_err(), "a method of another object must be rejected");
}

#[test]
fn callback_reading_the_instance_as_this_is_rejected() {
    // A callback whose `this` is the class's instance isn't typed: the
    // class's field holds a function that uses no `this`.
    let r = check(
        "class Term {\n  constructor(key) { this.key = key; this.x = 1; }\n  \
         go(e) { return this.key(e); }\n}\n\
         export const t = new Term(function (e) { return this.x + e; });\n",
    );
    assert!(r.is_err(), "a callback reading `this` must be rejected");
}

/// Whether a callee met before it was known reads `this` is decided by
/// its body (it mentions `this`), not by when the checker meets it: the
/// result is the same whatever the order of the declarations or an
/// unrelated `const` in between (review of #115).
#[test]
fn method_called_before_its_body_is_checked() {
    for src in [
        "function a() { const o = {n: 1, run: b}; return o.run(); }\n\
         function b() { if (false) { a(); } const k = 1; return this.n; }\nconst x = a();\n",
        "function a() { const o = {n: 1, run: b}; return o.run().n; }\n\
         function b() { if (false) { a(); } return this; }\nconst x = a();\n",
        "function b() { if (false) { a(); } return this; }\n\
         function a() { const o = {n: 1, run: b}; return o.run().n; }\nconst x = a();\n",
    ] {
        let r = check(src);
        assert!(r.is_ok(), "{src}: {:?}", r);
    }
    let detached = "function a() { const o = {n: 1, run: b}; return o.run(); }\n\
                    function b() { if (false) { a(); } return this.n; }\nconst bad = b();\n";
    assert!(
        check(detached).is_err(),
        "b reads `this`: calling it detached is rejected"
    );
}

/// A callee called detached whose `this` is still unknown where it is
/// generalised (a callback parameter) uses no `this`, by the rule that a
/// function type whose body isn't seen uses none: an arrow function can
/// then be stored where it is expected. It was pinned to `Undefined`, so
/// an arrow in a record field was rejected ("found one that reads `this`
/// (a method of Undefined)"). A function whose body reads `this` is
/// still rejected there.
#[test]
fn detached_callback_uses_no_this() {
    let ok = "const wrap = (f) => (arg) => f(arg);\n\
              const reg = (app, spec) => { app.set(1, wrap(spec.run)); };\n\
              export function go(app) { reg(app, { run: (x) => x }); }\n";
    assert!(check(ok).is_ok(), "{:?}", check(ok));
    let bad = "const call = (f) => f(1);\nconst o = { n: 1, m(x) { return this.n + x; } };\n\
               export const r = call(o.m);\n";
    assert!(
        check(bad).is_err(),
        "a method that reads `this` can't be called detached"
    );
}

/// A method that reads `this` gives the class no type parameter: its
/// `this` is the instance (a cycle the class's row is written out
/// through), not a type the class leaves open. `A` is then named without
/// arguments, whether or not the method throws.
#[test]
fn a_method_reading_this_leaves_the_class_without_parameters() {
    for body in [
        "if (i < 0) throw new Error(\"negative\");\n    return this.n + i;",
        "return this.n + i;",
        "if (i < 0) { return 0; }\n    return this.n;",
    ] {
        let src = format!(
            "class A {{\n  constructor(n) {{\n    this.n = n + 0;\n  }}\n  \
             /** method get(i: Number) => Number */\n  get(i) {{\n    {body}\n  }}\n}}\n\
             /** function f(a: A) => Number */\n\
             function f(a) {{ return a.get(1); }}\n\
             const x = f(new A(2));\n"
        );
        let r = check(&src);
        assert!(r.is_ok(), "{:?}\n{}", r, src);
    }
    // A class whose method does leave a type open still takes it.
    let r = check(
        "class B { constructor() { this.n = 0; }\n  pick(x) { return x; } }\n\
         /** function g(b: B) => Number */ function g(b) { return b.n; }",
    );
    assert!(r.is_err(), "B's `pick` is generic");
}

/// A class that does leave a type open (here the type of `buf`) keeps
/// its methods' receivers as parameters: an instance kept by another
/// class still calls its methods. (Dropping them made Fresh's `View`'s
/// methods expect the class's original row.)
#[test]
fn a_generic_class_s_methods_read_their_own_instance() {
    let r = check(
        "class V {\n  constructor(buf) { this.buf = buf; this.block = []; this.top = 0; }\n  \
         shift(op) { this.top = this.top + op; }\n  \
         setTop(t) { this.top = t; this.block = []; }\n}\n\
         class Split {\n  constructor() { this.views = []; }\n  \
         track(v) { v.buf.follow((op) => { v.shift(op); }); }\n  \
         open(buf) {\n    const v = this.views.find((x) => x.buf === buf) ?? new V(buf);\n    \
         this.views.push(v);\n    this.track(v);\n    v.setTop(1);\n    return v;\n  }\n}\n\
         const v = new Split().open({ follow: (f) => { f(1); } });\n",
    );
    assert!(r.is_ok(), "{:?}", r);
}

/// `/** method m(…) => R */` is a method's annotation, as the `function`
/// form is: it was read as a prose comment, so the method's parameters
/// were left generic (a parameter only compared, `code !== 0`, made the
/// class take a type argument).
#[test]
fn a_method_annotation_types_the_method() {
    let r = check(
        "class W {\n  /** method constructor(n: Number) => Undefined */\n  constructor(n) {\n    \
         /** this.n: Number */\n    this.n = n;\n  }\n  \
         /** method failed() => Error */\n  failed() { return new Error(\"x\"); }\n  \
         /** method check(code: Number) => Undefined */\n  \
         check(code) { if (code !== 0) throw this.failed(); }\n}\n\
         /** function f(w: W) => Undefined */\nfunction f(w) { w.check(1); }\n",
    );
    assert!(r.is_ok(), "{:?}", r);
    // What it says is held to.
    for src in [
        "class W {\n  constructor() { this.n = 1; }\n  \
         /** method check(code: Number) => Undefined */\n  check(code) { if (code !== 0) return; }\n}\n\
         new W().check(\"s\");\n",
        "class W {\n  constructor() { this.n = 1; }\n  \
         /** method get() => String */\n  get() { return this.n; }\n}\n",
        "const o = {\n  /** method twice(x: Number) => Number */\n  twice(x) { return x * 2; }\n};\n\
         o.twice(\"s\");\n",
    ] {
        assert!(check(src).is_err(), "{src}");
    }
}

/// A function passed to a member of `this` in a method, before the
/// object has its members, fits the member's parameter as at any call: a
/// callback may take fewer parameters than the member passes. (It fixed
/// the member's type to the callback's, and the method failed to fit it:
/// "expected '{(this: …, () => Boolean) => …}'", making the class
/// unusable.)
#[test]
fn a_callback_to_a_member_of_this_may_take_fewer_parameters() {
    for src in [
        "class C {\n  constructor() { this.n = 0; }\n  go() { this.m(() => true); }\n  \
         /** method m(f: (Number) => Boolean) => Undefined */\n  m(f) { f(this.n); }\n}\n\
         /** function g(c: C) => Undefined */ function g(c) { c.go(); }\n",
        "class C {\n  constructor() { this.n = 0; }\n  go() { this.m((x) => x > 1); }\n  \
         m(f) { return f(this.n); }\n}\n",
        "const o = { n: 0, go() { this.m(() => true); }, m(f) { f(this.n); } };\n",
    ] {
        assert!(check(src).is_ok(), "{:?}\n{src}", check(src));
    }
    for src in [
        // More parameters than the member passes.
        "class C {\n  constructor() { this.n = 0; }\n  go() { this.m((x, y) => x > y); }\n  \
         /** method m(f: (Number) => Boolean) => Undefined */\n  m(f) { f(this.n); }\n}\n",
        // What it is passed, it must take.
        "class C {\n  constructor() { this.n = 0; }\n  go() { this.m((x) => x.length > 1); }\n  \
         /** method m(f: (Number) => Boolean) => Undefined */\n  m(f) { f(this.n); }\n}\n",
        // What it gives back, the member must take.
        "class C {\n  constructor() { this.n = 0; }\n  go() { this.m(() => \"s\"); }\n  \
         /** method m(f: (Number) => Boolean) => Undefined */\n  m(f) { f(this.n); }\n}\n",
    ] {
        assert!(check(src).is_err(), "{src}");
    }
}

/// A class's arity message names the member each of its type parameters
/// is in. A method's receiver, bound to the instance, is no parameter of
/// its own: unrolling the class at its arguments copies it with the rest
/// of what reaches them (`unroll_named`), so each instance's methods have
/// their own.
#[test]
fn the_class_arity_message_names_each_parameter_s_member() {
    let r = check(
        "class B { constructor(v) { this.v = v; } get() { return this.v; } }\n\
         /** function f(b: B) => Number */ function f(b) { return 1; }\n",
    );
    let err = r.unwrap_err();
    assert!(
        err.contains("class 'B' takes 1 type argument (the type of field 'v')"),
        "{err}"
    );
}

/// A literal (an object, an array) passed to a member of `this` in a
/// method, before the object has its members, is checked against the
/// member's parameter as at a call of a known method: `props: {}` fits
/// the annotation's `Dict<String>`. (It fixed the parameter to the
/// literal's own type, which the annotation then didn't fit.)
#[test]
fn a_literal_passed_to_a_member_of_this_is_checked_against_its_parameter() {
    let opts = "/** type Opts = {name: String, props: Dict<String>, keep?: Boolean} */\n";
    for src in [
        "class A {\n  constructor() { this.n = 0; }\n  \
         go() { return this.make({ name: \"x\", props: {} }); }\n  \
         /** method make(o: Opts) => Number */\n  make(o) { return o.name.length; }\n}\n",
        "class A {\n  constructor() { this.n = 0; }\n  go() { return this.sum([]); }\n  \
         /** method sum(xs: Number[]) => Number */\n  sum(xs) { return xs.length; }\n}\n",
    ] {
        let src = format!("{opts}{src}");
        assert!(check(&src).is_ok(), "{:?}\n{src}", check(&src));
    }
    let bad = format!(
        "{opts}class A {{\n  constructor() {{ this.n = 0; }}\n  \
         go() {{ return this.make({{ name: 1, props: {{}} }}); }}\n  \
         /** method make(o: Opts) => Number */\n  make(o) {{ return o.name.length; }}\n}}\n"
    );
    assert!(check(&bad).is_err(), "{bad}");
}

/// Inside a class, while it is inferred, its own type (named in an
/// annotation) is the instance being inferred: `this` is one. A function
/// whose annotations name a class is inferred after it (and a class
/// before the functions of its group), so its type is defined there.
#[test]
fn a_class_s_own_type_inside_it_is_its_instance() {
    for src in [
        "class V {\n  constructor(pane) {\n    /** this.pane: P */\n    this.pane = pane;\n  }\n}\n\
         class P {\n  constructor() {\n    /** this.views: V[] */\n    this.views = [];\n  }\n  \
         /** method rowAt(n: Number) => Number */\n  rowAt(n) { return this.base(n); }\n  \
         /** method base(n: Number) => Number */\n  base(n) { return n + this.views.length; }\n  \
         /** method add() => V */\n  add() { const v = new V(this); this.views.push(v); return v; }\n}\n\
         const p = new P();\np.add();\n",
        "class P {\n  constructor() { this.n = 0; }\n  /** method self() => P */\n  self() { return this; }\n}\n",
        "/** function keep(p: P) => Number */ function keep(p) { return p.n; }\n\
         class P {\n  constructor() { this.n = 0; }\n  go() { return keep(this); }\n}\n",
        "class V {\n  constructor(pane) {\n    /** this.pane: P */\n    this.pane = pane;\n  }\n}\n\
         function copy(to) { const nv = new V(to); to.track(nv); }\n\
         class P {\n  constructor() { /** this.views: V[] */ this.views = []; }\n  \
         track(v) { this.views.push(v); }\n}\n",
    ] {
        assert!(check(src).is_ok(), "{:?}\n{src}", check(src));
    }
    for src in [
        // Still a member it has.
        "class V {\n  constructor(pane) {\n    /** this.pane: P */\n    this.pane = pane;\n  }\n}\n\
         function copy(to) { const nv = new V(to); to.trak(nv); }\n\
         class P {\n  constructor() { /** this.views: V[] */ this.views = []; }\n  \
         track(v) { this.views.push(v); }\n}\n",
        // Another record isn't one.
        "class Q {\n  constructor() { this.n = 0; }\n  /** method self() => Q */\n  \
         self() { return { n: 1 }; }\n}\n",
        // And once branded, a record isn't one anywhere.
        "class A { constructor() { this.n = 0; } }\n\
         /** function f(a: A) => Number */ function f(a) { return a.n; }\nconst k = f({ n: 1 });\n",
    ] {
        assert!(check(src).is_err(), "{src}");
    }
}

/// A method that uses no `this`, called through `this` more than once
/// before it is known (`this.g(this.g(v))`, Fresh's
/// `this.textRowAt(…, this.rowOf(…), …)`), stays one that uses none: the
/// second call found the first's call shape and decided its `this`, which
/// the first had left waiting, was the receiver.
#[test]
fn a_method_using_no_this_called_twice_through_this() {
    for go in [
        "go(v) { const k = this.g(v, 1); return this.g(k, 2); }",
        "go(v) { this.g(v, 1); return this.g(v, 2); }",
        "go(v) { return this.g(this.g(v, 1), 2); }",
    ] {
        let src = format!(
            "class P {{\n  constructor() {{ this.n = 0; }}\n  {go}\n  g(v, p) {{ return v + p; }}\n}}\n\
             const p = new P();\nconst f = p.g;\nconst r = f(1, 2);\n"
        );
        assert!(check(&src).is_ok(), "{:?}\n{src}", check(&src));
    }
    // One that reads `this` still does: called detached, it is refused.
    let src = "class P {\n  constructor() { this.n = 0; }\n  \
               go(v) { return this.g(this.g(v, 1), 2); }\n  \
               g(v, p) { return v + p + this.n; }\n}\n\
               const p = new P();\nconst f = p.g;\nf(1, 2);\n";
    assert!(check(src).is_err(), "{src}");
}

/// An annotated method is its annotation's type from the start: a call of
/// it through `this` in another method, before its own body is checked,
/// is checked against it. (The first call gave its parameters the
/// arguments' types: `this.run("a", undefined)` made `arg` an `Undefined`,
/// and a later `this.run("t", k)` with `k: String` was refused.)
#[test]
fn an_annotated_method_s_type_is_known_to_calls_through_this() {
    let arg = "/** type Arg = String | Undefined */\n";
    for src in [
        "class App {\n  constructor() { /** this.n: Number */ this.n = 0; }\n  \
         /** method go() => Undefined */\n  go() { this.run(\"a\", undefined); }\n  \
         /** method run(id: String, arg: Arg) => Promise<Undefined> */\n  \
         run(id, arg) { return Promise.resolve(undefined); }\n  \
         /** method theme(k: String) => Promise<Undefined> */\n  \
         async theme(k) { await this.run(\"t\", k); }\n}\n",
        // A result narrower than the annotation's still fits it.
        "class App {\n  constructor() { this.n = 0; }\n  go() { return this.run(\"a\").length; }\n  \
         /** method run(id: String) => String */\n  run(id) { return \"x\"; }\n}\n",
        "const o = { n: 1, go() { return this.twice(2); },\n  \
         /** method twice(x: Number) => Number */ twice(x) { return x * 2; } };\n\
         const k = o.go() + 1;\n",
    ] {
        let src = format!("{arg}{src}");
        assert!(check(&src).is_ok(), "{:?}\n{src}", check(&src));
    }
    for src in [
        // A call through `this` is held to the annotation.
        "class App {\n  constructor() { this.n = 0; }\n  go() { this.run(\"a\", 1); }\n  \
         /** method run(id: String, arg: Arg) => Number */\n  run(id, arg) { return 1; }\n}\n",
        // And so is the body.
        "class App {\n  constructor() { this.n = 0; }\n  go() { return this.run(\"a\") + 1; }\n  \
         /** method run(id: String) => Number */\n  run(id) { return id; }\n}\n",
        // One that reads `this` is still a method of it.
        "class App {\n  constructor() { this.n = 0; }\n  go() { return this.run(\"a\") + 1; }\n  \
         /** method run(id: String) => Number */\n  run(id) { return this.n + id.length; }\n}\n\
         const f = new App().run;\nconst k = f(\"x\");\n",
    ] {
        let src = format!("{arg}{src}");
        assert!(check(&src).is_err(), "{src}");
    }
}
