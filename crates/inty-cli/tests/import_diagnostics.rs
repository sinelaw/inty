//! Diagnostic-location tests for multi-file programs.
//!
//! Every other test in the workspace stops at "an error was raised"
//! (`is_err()` / non-empty `state.errors`). None check *where* the error
//! is reported. This is the missing layer: when the entry file imports a
//! module that itself contains an error, the diagnostic must point at the
//! *imported* file and the offending line — not at the importer.
//!
//! These drive the real `inty` binary so they exercise the same
//! diagnostic-rendering path a user sees.

use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU32, Ordering};

static COUNTER: AtomicU32 = AtomicU32::new(0);

fn tmp_dir() -> PathBuf {
    let n = COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("inty_cli_diag_{}_{}", std::process::id(), n));
    std::fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn write(dir: &Path, rel: &str, contents: &str) {
    std::fs::write(dir.join(rel), contents).expect("write fixture");
}

/// Run the `inty` binary on `entry` (with colour disabled) and return the
/// combined stdout+stderr.
fn run_inty(entry: &Path) -> String {
    let out = Command::new(env!("CARGO_BIN_EXE_inty"))
        .arg("--no-color")
        .arg(entry)
        .output()
        .expect("spawn inty");
    let mut combined = String::from_utf8_lossy(&out.stdout).into_owned();
    combined.push_str(&String::from_utf8_lossy(&out.stderr));
    combined
}

#[test]
fn type_error_in_imported_module_points_at_that_module() {
    // `helpers.py` has a type error on line 3 (`oops = 1 + "x"`). The
    // entry only imports the healthy `double`. The diagnostic must name
    // the imported file and its line — not blame the importer.
    let dir = tmp_dir();
    write(
        &dir,
        "helpers.py",
        "def double(x):\n    return x + x\noops = 1 + \"x\"\n",
    );
    write(
        &dir,
        "main.py",
        "from helpers import double\nr = double(21)\nr\n",
    );

    let output = run_inty(&dir.join("main.py"));
    assert!(
        output.contains("helpers.py:3"),
        "diagnostic for a type error inside helpers.py must point at that file/line, got:\n{output}"
    );
    assert!(
        !output.contains("main.py"),
        "the type error lives in helpers.py, so the importer must not be blamed, got:\n{output}"
    );
}

#[test]
fn parse_error_in_imported_module_points_at_that_module() {
    // A parse error inside the imported module must likewise be located
    // in that file, not at the importer's `import` statement.
    let dir = tmp_dir();
    write(&dir, "helpers.py", "class Dog(Animal):\n    pass\n");
    write(&dir, "main.py", "from helpers import Dog\n");

    let output = run_inty(&dir.join("main.py"));
    assert!(
        output.contains("helpers.py:1"),
        "diagnostic for a parse error inside helpers.py must point at that file/line, got:\n{output}"
    );
    assert!(
        !output.contains("main.py"),
        "the parse error lives in helpers.py, so the importer must not be blamed, got:\n{output}"
    );
}

/// Run the `inty` binary with `args` (colour disabled) in `dir`; returns
/// (success, stdout, stderr).
fn run_inty_args(dir: &Path, args: &[&str]) -> (bool, String, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_inty"))
        .current_dir(dir)
        .arg("--no-color")
        .args(args)
        .output()
        .expect("spawn inty");
    (
        out.status.success(),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

#[test]
fn several_files_share_the_modules_they_import() {
    let dir = tmp_dir();
    write(&dir, "store.js", "export const state = { n: 0 };\n");
    write(
        &dir,
        "a.js",
        "import { state } from \"./store.js\";\nexport function a() { state.n = state.n + 1; }\n",
    );
    write(
        &dir,
        "b.js",
        "import { state } from \"./store.js\";\nimport { a } from \"./a.js\";\nexport function b() { a(); return state.n; }\n",
    );
    let (ok, stdout, stderr) = run_inty_args(&dir, &["store.js", "a.js", "b.js"]);
    assert!(ok, "{stdout}{stderr}");
    assert!(
        stdout.contains("All checks passed: 3 files (3 modules checked"),
        "{stdout}"
    );
    // A conflicting use in another file is reported in that file.
    write(
        &dir,
        "c.js",
        "import { state } from \"./store.js\";\nstate.n = \"many\";\n",
    );
    let (ok, stdout, stderr) = run_inty_args(&dir, &["a.js", "b.js", "c.js"]);
    assert!(!ok, "{stdout}{stderr}");
    assert!(stderr.contains("c.js:2"), "{stderr}");
}

// A module checked before the file that decides what is in its box: the
// check of what it reads was dropped, in this order only.
#[test]
fn the_order_of_the_files_changes_no_error() {
    let dir = tmp_dir();
    write(
        &dir,
        "box.js",
        "const box = [];\nexport const put = (x) => { box.push(x); };\n\
         export const go = () => { for (const i of box) i.name.toUpperCase(); };\n",
    );
    let main = |value: &str| {
        let text = format!("import {{ put, go }} from \"./box.js\";\nput({value});\ngo();\n");
        write(&dir, "main.js", &text);
    };
    let orders: [&[&str]; 3] = [&["box.js", "main.js"], &["main.js", "box.js"], &["main.js"]];
    main("{ name: 5 }");
    for order in orders {
        let (ok, stdout, stderr) = run_inty_args(&dir, order);
        assert!(!ok, "{order:?}: {stdout}{stderr}");
        assert!(stderr.contains("toUpperCase"), "{order:?}: {stderr}");
        assert!(stderr.contains("box.js:3"), "{order:?}: {stderr}");
    }
    main("{ name: \"a\" }");
    for order in orders {
        let (ok, stdout, stderr) = run_inty_args(&dir, order);
        assert!(ok, "{order:?}: {stdout}{stderr}");
    }
}

#[test]
fn timings_report_modules_and_declarations() {
    let dir = tmp_dir();
    write(
        &dir,
        "lib.js",
        "export function double(x) { return x * 2; }\n",
    );
    write(
        &dir,
        "main.js",
        "import { double } from \"./lib.js\";\nfunction twice(n) { return double(double(n)); }\nconst r = twice(3);\n",
    );
    let (ok, _stdout, stderr) = run_inty_args(&dir, &["--timings", "main.js"]);
    assert!(ok, "{stderr}");
    assert!(stderr.contains("Timings"), "{stderr}");
    assert!(stderr.contains("lib.js"), "{stderr}");
    assert!(stderr.contains("function twice  (main.js:2)"), "{stderr}");
    assert!(stderr.contains("const r  (main.js:3)"), "{stderr}");
}

/// A project's `inty.json` is found from the file however it is named: a
/// path relative to the working directory (`inty js/a.js`, run in a
/// directory below the project's root) reaches the config above it.
#[test]
fn a_relative_entry_path_finds_the_project_config_above_it() {
    let dir = tmp_dir();
    std::fs::create_dir_all(dir.join("types")).unwrap();
    std::fs::create_dir_all(dir.join("web/js")).unwrap();
    write(
        &dir,
        "types/app.d.js",
        "/** type Op = {t: String, pos: Number} */\n",
    );
    write(&dir, "inty.json", r#"{ "libs": ["./types/app.d.js"] }"#);
    write(
        &dir,
        "web/js/a.js",
        "/** function at(pos: Number) => Op */\nfunction at(pos) { return { t: \"ins\", pos }; }\n",
    );
    for args in [&["js/a.js"][..], &["js/a.js", "js/a.js"][..]] {
        let out = Command::new(env!("CARGO_BIN_EXE_inty"))
            .arg("--no-color")
            .args(args)
            .current_dir(dir.join("web"))
            .output()
            .expect("spawn inty");
        let text = String::from_utf8_lossy(&out.stdout).into_owned()
            + &String::from_utf8_lossy(&out.stderr);
        assert!(out.status.success(), "inty {args:?}:\n{text}");
    }
}

/// A class that fails to check (an error in a method) is unknown to the
/// modules that import it, not a type that fits nothing: an annotation
/// naming it there gives no error of its own.
#[test]
fn a_class_that_failed_to_check_is_unknown_elsewhere() {
    let dir = tmp_dir();
    write(
        &dir,
        "h.js",
        "/** type M = {kind: \"a\"} | {kind: \"b\"} */\n\
         /** function send(m: M) => Undefined */\nfunction send(m) {}\n\
         export class H {\n  constructor() { this.g = [1]; }\n  \
         bad() { send({ kind: \"c\" }); return this.g.length; }\n}\n",
    );
    write(
        &dir,
        "g.js",
        "/** import type { H } from \"./h.js\" */\nexport class G {\n  constructor(h) {\n    /** this.h: Promise<H> */\n    this.h = h;\n  }\n  \
         go() { return this.h.then((x) => x.g.length + x.bad()); }\n}\n",
    );
    let (ok, stdout, stderr) = run_inty_args(&dir, &["h.js", "g.js"]);
    assert!(!ok, "{stdout}{stderr}");
    let all = format!("{stdout}{stderr}");
    assert!(all.contains("h.js:6:"), "{all}");
    assert!(!all.contains("g.js:"), "no error in g.js:\n{all}");
}

/// A worker's `scope.postMessage(msg, [])` was refused ("the function
/// takes 2 arguments, but 2 are passed") after another module called a
/// `Worker`'s `postMessage(msg)`: the type aliases' optional parameters
/// shared presence variables, so deciding one decided the other. (Cut
/// down from Fresh's grammars.js and grammar-worker.js; their other
/// errors are beside the point.)
#[test]
fn an_optional_parameter_of_one_alias_is_not_decided_by_another() {
    let dir = tmp_dir();
    write(
        &dir,
        "grammars.js",
        r#"export class Grammars {
  constructor(highlighting) {
    this.turn = Promise.resolve(undefined);
  }
  register(language, source, extensions) {
    const run = this.turn.then(async () => {
    });
  }
  build(hl, set) {
    const worker = this.workerFor(hl);
    return new Promise((resolve, reject) => {
      worker.postMessage(buildMsg(id, set.map((g) => ({ name: g.language, source: g.source }))));
    });
  }
  workerFor(hl) {
    const w = new Worker("/js/grammar-worker.js", { type: "module" });
    w.onmessage = (e) => {
      for (const b of found(this.builds.get(m.id))) {
      }
    };
    w.onerror = (e) => {
    };
    return w;
  }
}
"#,
    );
    write(
        &dir,
        "grammar-worker.js",
        r#"function build(wasm, packdump, grammars) {
}
const scope = self;
scope.onmessage = (e) => {
  if (m.kind === "start") {
  }
  for (const s of started) {
    s.then((w) => {
    }).catch((err) => { scope.postMessage(failedMsg(id, err instanceof Error ? err.message : String(err)), []); });
  }
  scope.postMessage(failedMsg(id, "the grammar worker was not started"), []);
};
"#,
    );
    let (_, stdout, stderr) = run_inty_args(
        &dir,
        &[
            "--lib",
            "builtin:worker",
            "grammars.js",
            "grammar-worker.js",
        ],
    );
    let all = format!("{stdout}{stderr}");
    assert!(!all.contains("Arity mismatch"), "{all}");
}

/// A class that failed to check (an error in a method) is unknown where
/// it is named, not a class generic in everything ("takes 1 type
/// argument (types its constructor and methods leave generic)").
#[test]
fn a_class_whose_method_fails_is_unknown_where_named() {
    let dir = tmp_dir();
    write(
        &dir,
        "h.js",
        "export class H {\n  constructor() { this.g = [1]; }\n  bad() { return this.g + 1; }\n}\n",
    );
    write(
        &dir,
        "g.js",
        "/** import type { H } from \"./h.js\" */\n/** function f(h: H) => Number */\nexport function f(h) { return h.g.length; }\n",
    );
    let (ok, stdout, stderr) = run_inty_args(&dir, &["h.js", "g.js"]);
    assert!(!ok, "{stdout}{stderr}");
    let all = format!("{stdout}{stderr}");
    assert!(all.contains("h.js:3:"), "{all}");
    assert!(!all.contains("g.js:"), "no error in g.js:\n{all}");
}

/// Run `inty` with `args` in `dir`: whether it succeeded, and its output.
fn run_in(dir: &Path, args: &[&str]) -> (bool, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_inty"))
        .current_dir(dir)
        .args(args)
        .output()
        .expect("spawn inty");
    let mut text = String::from_utf8_lossy(&out.stdout).into_owned();
    text.push_str(&String::from_utf8_lossy(&out.stderr));
    (out.status.success(), text)
}

// `inty main.js` never looked at what the file re-exports.
#[test]
fn a_file_checked_alone_reports_what_it_re_exports() {
    let dir = tmp_dir();
    write(&dir, "bad.js", "export const y = nope + 1;");
    write(&dir, "main.js", "export * from \"./bad.js\";");
    for args in [
        &["--no-color", "main.js"][..],
        &["--no-color", "main.js", "bad.js"],
    ] {
        let (ok, out) = run_in(&dir, args);
        assert!(!ok, "{args:?}: {out}");
        assert_eq!(out.matches("Error:").count(), 1, "{args:?}: {out}");
        assert!(out.contains("bad.js:1:18"), "{args:?}: {out}");
    }
}

// Both looked only at an error that stopped the check: they wrote their
// output, and succeeded, on a module with type errors.
#[test]
fn bundle_and_declarations_report_every_error() {
    let dir = tmp_dir();
    write(
        &dir,
        "main.js",
        "import { y } from \"./bad.js\";\n/** const s: String */\nexport const s = 1;\nexport { y };",
    );
    write(&dir, "bad.js", "export const y = nope + 1;");
    for command in ["bundle", "declarations"] {
        let (ok, out) = run_in(&dir, &[command, "main.js"]);
        assert!(!ok, "{command}: {out}");
        assert_eq!(out.matches("Error").count(), 2, "{command}: {out}");
        assert!(out.contains("bad.js:1:18"), "{command}: {out}");
        assert!(out.contains("main.js:3:18"), "{command}: {out}");
    }
}
