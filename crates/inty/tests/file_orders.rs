//! Checking several files in one run (`inty a.js b.js …`) finds the same
//! errors wherever a module is given, before or after what imports it, and
//! those the importer checked by itself finds. (Two importers that disagree
//! about a shared type are as two statements that do: the first decides.) A
//! module that is both an entry and imported used to be closed when it was
//! checked as an entry: what its importers had yet to decide (the type of
//! what they `put` in its box) was taken as undecided, and the checks that
//! waited for it were dropped, so a run that named the module before its
//! importers missed errors. Found by the Fresh editor's web client, checked
//! as `js/*.js`.

use inty::error::LocatedError;
use inty::infer::{InferState, TypeEnv};
use inty::stdlib::initial_env_with_stdlib;
use std::path::PathBuf;
use std::sync::atomic::{AtomicUsize, Ordering};

struct Project(PathBuf);

impl Drop for Project {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn project(files: &[(&str, &str)]) -> Project {
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let n = NEXT.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("inty-orders-{}-{n}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    for (name, text) in files {
        std::fs::write(dir.join(name), text).unwrap();
    }
    Project(dir)
}

/// The errors of one run over `entries`, in this order: the file each is
/// reported in, and its message; sorted.
fn run(dir: &Project, entries: &[&str]) -> Vec<(String, String)> {
    let (env, mut state): (TypeEnv, InferState) = initial_env_with_stdlib().unwrap();
    let mut out = Vec::new();
    let mut take = |state: &mut InferState, entry: &str| {
        for LocatedError { error, source } in state.take_located_errors() {
            let path = source.map(|s| s.path).unwrap_or(entry.to_string());
            let file = path.rsplit('/').next().unwrap_or_default().to_string();
            out.push((file, error.to_string()));
        }
        state.set_current_source(None);
    };
    for entry in entries {
        let _ = inty::modules::check_entry(&mut state, env.clone(), &dir.0.join(entry));
        take(&mut state, entry);
    }
    inty::modules::finish_entries(&mut state);
    take(&mut state, "<end>");
    out.sort();
    out
}

fn orders<'a>(files: &[&'a str]) -> Vec<Vec<&'a str>> {
    if files.len() < 2 {
        return vec![files.to_vec()];
    }
    let mut all = Vec::new();
    for i in 0..files.len() {
        let mut rest = files.to_vec();
        let first = rest.remove(i);
        for mut order in orders(&rest) {
            order.insert(0, first);
            all.push(order);
        }
    }
    all
}

/// The errors of `files`, the same whichever order they are checked in,
/// and with only the first, `main`, given (which imports the others).
#[track_caller]
fn check(files: &[(&str, &str)]) -> Vec<(String, String)> {
    let dir = project(files);
    let names: Vec<&str> = files.iter().map(|(name, _)| *name).collect();
    let found = run(&dir, &names[..1]);
    for order in orders(&names) {
        assert_eq!(run(&dir, &order), found, "checked as {order:?}");
    }
    found
}

/// A module that keeps what it is given, and does `body` with each.
fn boxed(body: &str) -> String {
    format!(
        "const box = [];\n\
         export const put = (x) => {{ box.push(x); }};\n\
         export const go = () => {{ for (const i of box) {{ {body} }} }};\n"
    )
}

/// The errors where another module puts `value` in the box.
#[track_caller]
fn put(body: &str, value: &str) -> Vec<(String, String)> {
    let main = format!("import {{ put, go }} from \"./app.js\";\nput({value});\ngo();\n");
    check(&[("main.js", &main), ("app.js", &boxed(body))])
}

#[test]
fn a_check_waiting_for_an_importer_is_made_in_every_order() {
    for (body, value, expected) in [
        (
            "i.get(1); i.get(\"x\");",
            "{ get: (n) => n.toFixed(1) }",
            "String",
        ),
        (
            "i.v.toFixed(1); i.v.toUpperCase();",
            "{ v: 5 }",
            "toUpperCase",
        ),
        (
            "i.map((x) => x + 1); i.map((x) => x.toUpperCase());",
            "[1, 2]",
            "toUpperCase",
        ),
        (
            "for (const x of i) x.toUpperCase();",
            "[1, 2]",
            "toUpperCase",
        ),
        ("for (const x of i) x;", "5", "Number"),
        ("i[0].toUpperCase();", "[1, 2]", "toUpperCase"),
        ("i[0].toUpperCase();", "5", "Number"),
        ("`${i}`;", "{ v: 1 }", "String"),
        ("({ ...i }).v.toFixed(1);", "{ v: \"s\" }", "toFixed"),
        ("i[0] = 1;", "\"abc\"", "String"),
        ("if (i != null) { i.v; }", "{ w: 1 }", "'v'"),
        ("i?.v.toFixed(1);", "{ v: null }", "toFixed"),
        (
            "if (i.t === \"a\") { i.v.toFixed(1); }",
            "{ t: \"a\", v: \"s\" }",
            "toFixed",
        ),
        ("i.v = 1;", "{ v: \"s\" }", "'v'|`v`"),
    ] {
        let found = put(body, value);
        assert!(!found.is_empty(), "`{body}` of `{value}` is an error");
        assert!(
            found
                .iter()
                .any(|(_, e)| expected.split('|').any(|x| e.contains(x))),
            "`{body}` of `{value}`: {found:#?}"
        );
    }
}

#[test]
fn a_check_an_importer_s_value_meets_is_no_error_in_any_order() {
    for (body, value) in [
        ("i.get(1); i.get(2);", "{ get: (n) => n.toFixed(1) }"),
        ("i.v.toFixed(1); i.v + 1;", "{ v: 5 }"),
        ("i.map((x) => x + 1);", "[1, 2]"),
        ("for (const x of i) x.toUpperCase();", "[\"a\"]"),
        ("i[0].toUpperCase();", "[\"a\"]"),
        ("i[0].toUpperCase();", "\"abc\""),
        ("`${i}`;", "1"),
        ("({ ...i }).v.toFixed(1);", "{ v: 1 }"),
        ("i[0] = 1;", "[1, 2]"),
        ("if (i != null) { i.v; }", "{ v: 1 }"),
        ("i?.v.toFixed(1);", "{ v: 1 }"),
        ("i.on((x) => 1);", "{ on: (f) => { f(1); } }"),
    ] {
        assert_eq!(put(body, value), vec![], "`{body}` of `{value}`");
    }
}

// What decides the box's type is the importer's `put`: that is the call to
// look at (the message shows the read it doesn't fit, too).
#[test]
fn an_error_is_reported_at_the_value_that_doesn_t_fit() {
    let found = put("i.v.toFixed(1); i.v.toUpperCase();", "{ v: 5 }");
    assert_eq!(found.len(), 1, "{found:#?}");
    assert_eq!(found[0].0, "main.js", "{found:#?}");
}

#[test]
fn a_module_nothing_decides_has_no_error() {
    let app = boxed("i.get(1); i.get(\"x\"); for (const x of i.xs) x.y;");
    assert_eq!(check(&[("app.js", &app)]), vec![]);
}

// Three files: the module, the one that decides its box, and one that
// uses it, each given as an entry too.
#[test]
fn two_importers_decide_together() {
    let app = "const app = { ui: null, saved: [] };\n\
               export const shared = { items: [] };\n\
               export const add = (x) => { shared.items.push(x); };\n\
               export const first = () => app.saved;\n";
    let user = "import { shared } from \"./app.js\";\n\
                export const shout = () => shared.items.map((s) => s.toUpperCase());\n";
    let bad = "import { add } from \"./app.js\";\nimport { shout } from \"./user.js\";\n\
               add(1);\nshout();\n";
    let found = check(&[("main.js", bad), ("app.js", app), ("user.js", user)]);
    assert!(
        found
            .iter()
            .any(|(_, e)| e.contains("toUpperCase") || e.contains("Number")),
        "{found:#?}"
    );
    let good = bad.replace("add(1)", "add(\"a\")");
    assert_eq!(
        check(&[("main.js", &good), ("app.js", app), ("user.js", user)]),
        vec![]
    );
}

// One value that doesn't fit fails several files' checks: each is
// reported, whichever is made first.
#[test]
fn every_check_a_value_fails_is_reported_in_every_order() {
    let app = "export const xs = [];\nfor (const v of xs) { v.last = 1; }\n";
    let up = "import { xs } from \"./app.js\";\nfor (const v of xs) { v.toUpperCase(); }\n";
    let main = "import { xs } from \"./app.js\";\nimport \"./up.js\";\nxs.push({ k: 1 });\n";
    let found = check(&[("main.js", main), ("app.js", app), ("up.js", up)]);
    for (file, says) in [("app.js", "last"), ("up.js", "toUpperCase")] {
        assert!(
            found.iter().any(|(f, e)| f == file && e.contains(says)),
            "{file}: {found:#?}"
        );
    }
}

// An optional parameter one entry leaves out and the other gives.
#[test]
fn an_optional_parameter_is_settled_after_the_last_file() {
    let lib = "/** const say: (String, loud?: Boolean) => String */\n\
               export const say = (s, loud) => (loud === true ? s.toUpperCase() : s);\n\
               export const both = (f) => { f.say(\"a\"); f.say(\"a\", true); };\n";
    let main = "import { say, both } from \"./lib.js\";\n\
                import { twice } from \"./other.js\";\nboth({ say });\ntwice({ say });\n";
    let other = "export const twice = (f) => f.say(\"a\") + f.say(\"b\", true);\n";
    assert_eq!(
        check(&[("main.js", main), ("lib.js", lib), ("other.js", other)]),
        vec![]
    );
    let bad = other.replace("true", "5");
    let found = check(&[("main.js", main), ("lib.js", lib), ("other.js", &bad)]);
    assert!(
        found.iter().any(|(_, e)| e.contains("Boolean")),
        "{found:#?}"
    );
}
