//! The use-before-initialisation pass (`ast::tdz`) stays fast on the
//! shape that ran inty out of memory on the Fresh editor's web client
//! (`app.js`, inty 0.1.3): functions passed as values, each walked where it
//! escapes, with locals of their own. A chain of 60 such functions would be
//! walked 2^60 times; it must check in well under a second.

use inty::frontends::javascript::parse;
use inty::stdlib::initial_env_with_stdlib;
use std::sync::mpsc;
use std::time::Duration;

/// A chain of functions each handing the next a closure of the callback it
/// was given, twice: each closure is a new function instance, so the next
/// function's walk with it would be new each time.
fn callback_chain(n: usize) -> String {
    let mut src = String::new();
    for i in 0..n {
        if i + 1 < n {
            let next = i + 1;
            src += &format!(
                "function f{i}(cb) {{ f{next}(() => cb()); f{next}(() => cb()); return 0; }}\n"
            );
        } else {
            src += &format!("function f{i}(cb) {{ return cb(); }}\n");
        }
    }
    src + "export const r = f0(() => 1);\n"
}

/// As `callback_chain`, with the closures returned (followed where the
/// result is called).
fn returned_chain(n: usize) -> String {
    let mut src = String::new();
    for i in 0..n {
        if i + 1 < n {
            let next = i + 1;
            src += &format!(
                "function f{i}(cb) {{ const k = f{next}(cb); f{next}(k); return () => k(); }}\n"
            );
        } else {
            src += &format!("function f{i}(cb) {{ return () => cb(); }}\n");
        }
    }
    src + "export const r = f0(() => 1)();\n"
}

fn escaping_chain(n: usize, arrows: bool) -> String {
    let mut src = String::from("function use(f) { return 0; }\n");
    for i in 0..n {
        let next = if i + 1 < n {
            format!("f{}", i + 1)
        } else {
            "use".into()
        };
        let body = format!("{{ const a{i} = 1; use({next}); use({next}); return a{i}; }}");
        if arrows {
            src += &format!("const f{i} = () => {body};\n");
        } else {
            src += &format!("function f{i}() {body}\n");
        }
    }
    src + "export const r = f0();\n"
}

/// Check `src` on another thread: whether it type-checks, or `None` if it
/// took longer than `limit` (the thread is left to run: the test fails).
fn check_within(src: String, limit: Duration) -> Option<Result<(), String>> {
    let (tx, rx) = mpsc::channel();
    std::thread::spawn(move || {
        let program = parse(&src).expect("parses");
        let (env, mut state) = initial_env_with_stdlib().expect("stdlib");
        let result = state
            .infer_program_with_env(&env, &program)
            .map(|_| ())
            .map_err(|e| e.to_string());
        let _ = tx.send(result);
    });
    rx.recv_timeout(limit).ok()
}

#[test]
fn a_chain_of_escaping_functions_checks_quickly() {
    for arrows in [false, true] {
        match check_within(escaping_chain(60, arrows), Duration::from_secs(20)) {
            Some(Ok(())) => {}
            Some(Err(e)) => panic!("arrows: {arrows}: {e}"),
            None => panic!("arrows: {arrows}: still checking after 20s (the TDZ pass re-walking)"),
        }
    }
}

#[test]
fn a_chain_of_callbacks_checks_quickly() {
    for (name, src) in [
        ("handed on", callback_chain(60)),
        ("returned", returned_chain(60)),
    ] {
        match check_within(src, Duration::from_secs(20)) {
            Some(Ok(())) => {}
            Some(Err(e)) => panic!("{name}: {e}"),
            None => panic!("{name}: still checking after 20s (the TDZ pass re-walking)"),
        }
    }
}
