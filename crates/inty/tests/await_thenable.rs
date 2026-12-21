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
        "{HANDLE}/** async function out() => Promise<String> */\n\
         async function out() {{\n\
           const h = spawnProcess(\"git\", [\"status\"]);\n\
           const id = h.processId;\n\
           h.kill();\n\
           const r = await h;\n\
           return `${{id}}: ${{r.stdout}}`;\n\
         }}\n\
         /** async function code() => Promise<Number> */\n\
         async function code() {{ return (await spawnProcess(\"ls\", [])).exit_code; }}\n"
    ));
    // Written out, not through an alias.
    clean(
        "/** function h() => {then: (f: (n: Number) => Number) => Promise<Number>} */\nfunction h() { return h(); }\n\
         /** async function f() => Promise<Number> */\nasync function f() { return (await h()) + 1; }\n",
    );
}

// What it resolves to is checked as any value is.
#[test]
fn what_a_thenable_resolves_to_is_checked() {
    let e = err(&format!(
        "{HANDLE}/** async function bad() => Promise<String> */\n\
         async function bad() {{ const r = await spawnProcess(\"git\", []); return r.code; }}\n"
    ));
    assert!(e.contains("code"), "{e}");
}

// A record whose `then` isn't a function of a callback is no thenable.
#[test]
fn a_record_without_such_a_then_is_not_awaitable() {
    err("async function f() { return await { then: 1 }; }\n");
    err("async function f() { return await { done: true }; }\n");
    // A promise still is.
    clean(
        "/** async function f() => Promise<Number> */\n\
         async function f() { return (await Promise.resolve(1)) + 1; }\n",
    );
}

// A thenable resolving to a promise or another thenable is awaited
// through it, as JavaScript does: `await` gives the innermost value, not
// a promise of it (which a `.then(…)` on it would then take for one).
#[test]
fn a_thenable_of_a_promise_gives_what_the_promise_holds() {
    let of_promise = "/** type H = {then: (f: (r: Promise<Number>) => Undefined) => Undefined} */\n\
         /** const h: H */\nconst h = { then: (f) => { f(Promise.resolve(1)); } };\n";
    clean(&format!(
        "{of_promise}/** async function g() => Promise<Number> */\n\
         async function g() {{ const v = await h; return v + 1; }}\n"
    ));
    err(&format!(
        "{of_promise}async function g() {{ const v = await h; return v.then((n) => n + 1); }}\n"
    ));
    clean(
        "/** type In = {then: (f: (r: String) => Undefined) => Undefined} */\n\
         /** type Out = {then: (f: (r: In) => Undefined) => Undefined} */\n\
         /** function out() => Out */\nfunction out() { return out(); }\n\
         /** async function g() => Promise<Number> */\n\
         async function g() { const s = await out(); return s.length; }\n",
    );
}
