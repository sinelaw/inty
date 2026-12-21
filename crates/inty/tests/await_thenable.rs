//! `await` of a thenable: a record whose `then` takes a callback of a
//! `T`, as `PromiseLike<T>`'s does, gives the `T`. The Fresh editor's
//! plugin API returns such handles (`ProcessHandle<T> extends
//! PromiseLike<T>`, with `kill` and `processId`, from `spawnProcess`,
//! `spawnHostProcess`, `runOnTarget`, `httpFetch`, …); its generator left
//! them all out, as `await` took only a `Promise`.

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

const HANDLE: &str = "/** type ProcessHandle<T> = {then: <U>(f: (r: T) => U, g?: (e: Error) => U) => Promise<U>, \
                      kill: () => Promise<Boolean>, processId: Number} */\n\
                      /** type SpawnResult = {stdout: String, exit_code: Number} */\n\
                      /** function spawnProcess(cmd: String, args: String[]) => ProcessHandle<SpawnResult> */\n\
                      function spawnProcess(cmd, args) { return spawnProcess(cmd, args); }\n";

#[test]
fn awaiting_a_thenable_gives_what_it_resolves_to() {
    clean(&format!(
        "{HANDLE}/** function out() => Promise<String> */\n\
         async function out() {{\n\
           const h = spawnProcess(\"git\", [\"status\"]);\n\
           const id = h.processId;\n\
           h.kill();\n\
           const r = await h;\n\
           return `${{id}}: ${{r.stdout}}`;\n\
         }}\n\
         /** function code() => Promise<Number> */\n\
         async function code() {{ return (await spawnProcess(\"ls\", [])).exit_code; }}\n"
    ));
    // Written out, not through an alias.
    clean(
        "/** function h() => {then: (f: (n: Number) => Number) => Promise<Number>} */\nfunction h() { return h(); }\n\
         /** function f() => Promise<Number> */\nasync function f() { return (await h()) + 1; }\n",
    );
}

// What it resolves to is checked as any value is.
#[test]
fn what_a_thenable_resolves_to_is_checked() {
    let e = err(&format!(
        "{HANDLE}/** function bad() => Promise<String> */\n\
         async function bad() {{ const r = await spawnProcess(\"git\", []); return r.code; }}\n"
    ));
    assert!(e.contains("code"), "{e}");
}

// Awaiting any other value gives it, as JavaScript does: a record whose
// `then` isn't a function of a callback is no thenable, and is the value.
#[test]
fn awaiting_any_other_value_gives_it() {
    clean(
        "/** function f() => Promise<Number> */\nasync function f() { return (await 5) + 1; }\n\
         /** function g() => Promise<Boolean> */\nasync function g() { return (await { done: true }).done; }\n\
         /** function h() => Promise<Number> */\nasync function h() { return (await { then: 1 }).then; }\n\
         /** function k() => Promise<Number> */\n\
         async function k() { return (await Promise.resolve(1)) + 1; }\n",
    );
    let e = err("async function f() { return (await 5).length; }\n");
    assert!(e.contains("length"), "{e}");
}

// A thenable resolving to a promise or another thenable is awaited
// through it, as JavaScript does: `await` gives the innermost value, not
// a promise of it (which a `.then(…)` on it would then take for one).
#[test]
fn a_thenable_of_a_promise_gives_what_the_promise_holds() {
    let of_promise =
        "/** type H = {then: (f: (r: Promise<Number>) => Undefined) => Undefined} */\n\
         /** const h: H */\nconst h = { then: (f) => { f(Promise.resolve(1)); } };\n";
    clean(&format!(
        "{of_promise}/** function g() => Promise<Number> */\n\
         async function g() {{ const v = await h; return v + 1; }}\n"
    ));
    err(&format!(
        "{of_promise}async function g() {{ const v = await h; return v.then((n) => n + 1); }}\n"
    ));
    clean(
        "/** type In = {then: (f: (r: String) => Undefined) => Undefined} */\n\
         /** type Out = {then: (f: (r: In) => Undefined) => Undefined} */\n\
         /** function out() => Out */\nfunction out() { return out(); }\n\
         /** function g() => Promise<Number> */\n\
         async function g() { const s = await out(); return s.length; }\n",
    );
}

// What a promise holds is never a promise: JavaScript resolves a promise
// with a promise by waiting for it. So a promise of a promise is the
// promise, and `await` of it gives the innermost value. (A
// `Promise<Promise<Number>>` was a type of its own: `(await p).then(…)`
// checked, and failed at run time on the number.)
#[test]
fn a_promise_of_a_promise_is_the_promise() {
    for src in [
        "const p = Promise.resolve(Promise.resolve(1));\n\
         async function g() { const v = await p; return v.then((n) => n + 1); }\n",
        "const p = new Promise((ok) => ok(Promise.resolve(1)));\n\
         async function g() { const v = await p; return v.then((n) => n + 1); }\n",
        "/** const p: Promise<Promise<Number>> */\nconst p = Promise.resolve(Promise.resolve(1));\n\
         async function g() { const v = await p; return v.then((n) => n + 1); }\n",
    ] {
        let e = err(src);
        assert!(e.contains("'then' not found") && e.contains("Number"), "{e}\n--- source ---\n{src}");
    }
    clean(
        "const p = Promise.resolve(Promise.resolve(1));\n\
         /** function g() => Promise<Number> */\nasync function g() { return (await p) + 1; }\n\
         const q = new Promise((ok) => ok(Promise.resolve(\"s\")));\n\
         /** function h() => Promise<Number> */\nasync function h() { return (await q).length; }\n\
         /** const pp: Promise<Promise<Number>> */\nconst pp = Promise.resolve(3);\n\
         /** function k() => Promise<Number> */\nasync function k() { return (await pp) + 1; }\n\
         /** function w() => Promise<Number> */\n\
         async function w() { return Promise.resolve(Promise.resolve(2)); }\n",
    );
}

// What an `await` gives, used as a promise where its type wasn't known
// at the `await`, is an error there.
#[test]
fn an_awaited_value_used_as_a_promise_is_an_error() {
    let e = err(
        "async function g(p) {\n  const v = await p;\n  /** const q: Promise<Number> */\n  const q = v;\n  return q;\n}\n",
    );
    assert!(e.contains("never a promise"), "{e}");
    // Used as a value, it is fine.
    clean(
        "/** function g(p: Promise<Number>) => Promise<Number> */\n\
         async function g(p) { const v = await p; return v + 1; }\n\
         async function h(p) { const v = await p; return v; }\n\
         /** function k() => Promise<Number> */\nasync function k() { return h(Promise.resolve(1)); }\n",
    );
}

// A `then` or `catch` callback's result is awaited as `await` awaits:
// the promise the call returns holds the value, whether the callback
// returns it, a promise of it or a thenable of it.
#[test]
fn a_callback_result_is_awaited() {
    clean(&format!(
        "{HANDLE}const p = Promise.resolve(1);\n\
         /** const a: Promise<Number> */\nconst a = p.then((n) => n + 1);\n\
         /** const b: Promise<String> */\nconst b = p.then((n) => Promise.resolve(`${{n}}`));\n\
         /** const c: Promise<String> */\nconst c = p.then(() => spawnProcess(\"ls\", [])).then((r) => r.stdout);\n\
         /** const d: Promise<Number> */\nconst d = p.catch(() => Promise.resolve(0));\n\
         /** const e: Promise<Number> */\nconst e = p.then((n) => n, () => Promise.resolve(0));\n"
    ));
    let e = err("const p = Promise.resolve(1);\n\
         const q = p.then((n) => Promise.resolve(n)).then((v) => v.then((m) => m));\n");
    assert!(
        e.contains("'then' not found") && e.contains("Number"),
        "{e}"
    );
}

// A function generic in what it awaits carries `Await` in its type, and
// each call decides it: a promise passed in gives what it holds, any other
// value itself.
#[test]
fn awaiting_a_parameter_is_decided_at_each_call() {
    clean(
        "async function g(p) { return await p; }\n\
         /** function a() => Promise<Number> */\nasync function a() { return (await g(Promise.resolve(1))) + 1; }\n\
         /** function b() => Promise<Number> */\nasync function b() { return (await g(\"s\")).length; }\n\
         function then(p, k) { return p.then(k); }\n\
         /** function c() => Promise<Number> */\n\
         async function c() { return (await then(Promise.resolve(1), (n) => Promise.resolve(`${n}`))).length; }\n",
    );
    let e = err("async function g(p) { return await p; }\n\
         async function a() { return (await g(Promise.resolve(1))).then((n) => n); }\n");
    assert!(
        e.contains("'then' not found") && e.contains("Number"),
        "{e}"
    );
}

// `Await` can be written: a declared function awaits as it says.
#[test]
fn await_in_an_annotation() {
    clean(
        "/** const settle: <A, T> where Await A T => (A) => Promise<T> */\n\
         const settle = (a) => Promise.resolve(a);\n\
         /** const n: Promise<Number> */\nconst n = settle(Promise.resolve(1));\n\
         /** const s: Promise<String> */\nconst s = settle(\"s\");\n",
    );
    err(
        "/** const settle: <A, T> where Await A T => (A) => Promise<T> */\n\
         const settle = (a) => Promise.resolve(a);\n\
         /** const n: Promise<String> */\nconst n = settle(Promise.resolve(1));\n",
    );
}

// A promise made of a type parameter's value (`return x`, `Promise.resolve(x)`,
// a callback's result) is a `Promise<R>`, which holds the same whether or not
// `R` is a promise. The `Await`s that a use of one `Promise` member brings
// with the others' (the executor's, `then`'s `onRejected` left out) are
// decided by nothing, and reach none of its types: they made each of these
// "not polymorphic enough". (Fresh's `asCommand`, `inOrder`, `pickAmong`.)
#[test]
fn a_type_parameter_is_awaited_as_a_value() {
    clean(
        "/** function a<R>(x: R) => Promise<R> */\nfunction a(x) { return Promise.resolve(x); }\n\
         /** function b<R>(f: () => R) => (Number) => Promise<Undefined> */\n\
         function b(f) { return (_n) => Promise.resolve(f()).then((_r) => undefined); }\n\
         /** function c<R>(f: () => Promise<R>) => Promise<R> */\n\
         function c(f) { return Promise.resolve(1).then(f); }\n\
         /** function d<R>() => Promise<R> */\nfunction d() { return Promise.reject(new Error(\"x\")); }\n\
         /** function e<R>(x: R) => Promise<R> */\nfunction e(x) { return new Promise((ok) => ok(x)); }\n\
         /** function f<R>(x: R) => Promise<R[]> */\nfunction f(x) { return Promise.all([Promise.resolve(x)]); }\n\
         /** function g<R>(x: R) => Promise<R> */\nasync function g(x) { return x; }\n\
         /** function h<R>(p: Promise<R>) => Promise<R[]> */\nasync function h(p) { return [await p]; }\n",
    );
}

// But `await` of a type parameter's value is an error: the parameter may
// stand for a promise, and `await` would give its value in the parameter's
// place (`[await x]` an `R[]`, holding numbers for an `R` of
// `Promise<Number>`).
#[test]
fn awaiting_a_type_parameter_is_an_error() {
    for src in [
        "/** function f<R>(x: R) => Promise<R[]> */\nasync function f(x) { return [await x]; }\n",
        "/** function g<R>(x: R) => Promise<R> */\nasync function g(x) { return await x; }\n",
        "/** const k: <R>(x: R | Null) => Promise<Boolean> */\nconst k = async (x) => (await x) === null;\n",
    ] {
        let e = err(src);
        assert!(e.contains("type parameter may stand for a promise"), "{e}\n--- source ---\n{src}");
    }
}

// What a promise holds is never a promise: a type parameter a `Promise<R>`
// holds can't be made one at a call (`Await R R`), where it would hold,
// at run time, that promise's value in the `R`'s place. A substitution
// doesn't flatten a promise of a promise (only a written one is).
#[test]
fn a_promised_type_parameter_is_no_promise() {
    let e = err(
        "/** function wrap<R>(x: R) => Promise<R> */\nfunction wrap(x) { return Promise.resolve(x); }\n\
         const w = wrap(Promise.resolve(1));\n",
    );
    assert!(e.contains("never a promise"), "{e}");
    err(
        "/** function h<R>(r: R, p: Promise<R>) => R */\nfunction h(r, p) { return r; }\n\
         const q = Promise.resolve(1);\nh(q, q);\n",
    );
    clean(
        "/** function wrap<R>(x: R) => Promise<R> */\nfunction wrap(x) { return Promise.resolve(x); }\n\
         /** const n: Promise<Number> */\nconst n = wrap(1);\n\
         /** const all: Promise<Number[]> */\nconst all = Promise.all([wrap(1), Promise.resolve(2)]);\n",
    );
}

// A class's instance with a `then` method is a thenable; a record whose
// `then` may be left out, or isn't known, can't be told from one.
#[test]
fn a_class_with_then_is_a_thenable() {
    clean(
        "class Later { then(resolve) { resolve(42); } }\n\
         /** function f() => Promise<Number> */\n\
         async function f() { const v = await new Later(); return v + 1; }\n",
    );
    let e = err("class Later { then(resolve) { resolve(42); } }\n\
         async function f() { const v = await new Later(); return v.then((x) => x); }\n");
    assert!(
        e.contains("'then' not found") && e.contains("Number"),
        "{e}"
    );
    for src in [
        "async function g(t) { return await {then: t}; }\n",
        "/** function g(o: {then?: (f: (n: Number) => Undefined) => Undefined}) => Promise<Number> */\n\
         async function g(o) { return await o; }\n",
    ] {
        let e = err(src);
        assert!(e.contains("can't be told"), "{e}\n--- source ---\n{src}");
    }
}
