//! A module's scope is its own: neither the values nor the type names
//! (aliases, classes) of another reach it unless it imports them, but for
//! a type name exactly one module declares; one that several do is an
//! error to name without saying which, whatever order they are checked in.
//! Found asking how the Fresh editor's aliases cross its imports.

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
    let dir = std::env::temp_dir().join(format!("inty-scopes-{}-{n}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    for (name, text) in files {
        std::fs::write(dir.join(name), text).unwrap();
    }
    Project(dir)
}

/// Check `entries` in one run, as `inty a.js b.js` does: each error, as
/// the file it is in and its message.
fn check(files: &[(&str, &str)], entries: &[&str]) -> Vec<(String, String)> {
    let dir = project(files);
    let (env, mut state): (TypeEnv, InferState) = initial_env_with_stdlib().unwrap();
    let mut out = Vec::new();
    for entry in entries {
        let _ = inty::modules::check_entry(&mut state, env.clone(), &dir.0.join(entry));
        for LocatedError { error, source } in state.take_located_errors() {
            let path = source.map(|s| s.path).unwrap_or_default();
            let file = path.rsplit('/').next().unwrap_or_default().to_string();
            out.push((file, error.to_string()));
        }
        state.set_current_source(None);
    }
    out
}

#[track_caller]
fn clean(files: &[(&str, &str)], entries: &[&str]) {
    let errors = check(files, entries);
    assert!(errors.is_empty(), "{entries:?}: {errors:#?}");
}

/// One error, in `file`, whose message has each of `wants`.
#[track_caller]
fn one_error(files: &[(&str, &str)], entries: &[&str], file: &str, wants: &[&str]) {
    let errors = check(files, entries);
    let [(at, message)] = errors.as_slice() else {
        panic!("{entries:?}: want one error, got {errors:#?}");
    };
    assert_eq!(at, file, "{message}");
    for want in wants {
        assert!(message.contains(want), "want {want} in {message}");
    }
}

const ROW_A: (&str, &str) = ("a.js", "/** type Row = {a: Number} */\nexport const t = 1;");
const ROW_B: (&str, &str) = ("b.js", "/** type Row = {b: Number} */\nexport const u = 1;");
const AMBIGUOUS: &[&str] = &["'Row' is ambiguous", "a.js", "b.js"];

// It got the alias loaded last: `y.js`'s import, which it doesn't import.
#[test]
fn an_imported_modules_alias_is_the_one_meant() {
    clean(
        &[
            ROW_A,
            ROW_B,
            ("y.js", "import { u } from \"./b.js\"; export const y = u;"),
            (
                "main.js",
                "import { t } from \"./a.js\"; import { y } from \"./y.js\";\n\
                 /** const r: Row */\nconst r = { a: t + y };\nexport { r };",
            ),
        ],
        &["main.js"],
    );
}

#[test]
fn an_alias_two_imports_declare_is_ambiguous() {
    one_error(
        &[
            ROW_A,
            ROW_B,
            (
                "main.js",
                "import { t } from \"./a.js\"; import { u } from \"./b.js\";\n\
                 /** const r: Row */\nconst r = { a: t };\nexport { r, u };",
            ),
        ],
        &["main.js"],
        "main.js",
        AMBIGUOUS,
    );
    // Its own is the one meant, and a name not used is no matter.
    clean(
        &[
            ROW_A,
            ROW_B,
            (
                "own.js",
                "import { t } from \"./a.js\"; import { u } from \"./b.js\";\n\
                 /** type Row = {c: Number} */\n\
                 /** const r: Row */\nconst r = { c: t };\nexport { r, u };",
            ),
            (
                "none.js",
                "import { t } from \"./a.js\"; import { u } from \"./b.js\"; export { t, u };",
            ),
        ],
        &["own.js", "none.js"],
    );
}

// A module may name a type of one it doesn't import, checked before it;
// if two declare it, that is an error at the use, in any order.
#[test]
fn the_order_modules_are_checked_in_never_picks_a_type() {
    let user = (
        "m.js",
        "/** const r: Row */\nconst r = { a: 1 };\nexport { r };",
    );
    clean(&[ROW_A, user], &["a.js", "m.js"]);
    let files = [ROW_A, ROW_B, user];
    for order in [
        ["a.js", "b.js", "m.js"],
        ["b.js", "a.js", "m.js"],
        ["a.js", "m.js", "b.js"],
    ] {
        one_error(&files, &order, "m.js", AMBIGUOUS);
    }
}

const CLASS_A: (&str, &str) = (
    "a.js",
    "export class Row { constructor() { this.a = 1; } }\nexport const t = 1;",
);
const CLASS_B: (&str, &str) = (
    "b.js",
    "export class Row { constructor() { this.b = \"s\"; } }\nexport const u = 1;",
);

// "expected 'Row', found 'Row'": the second class's name was the first's.
#[test]
fn a_class_is_its_own_modules_type_whatever_else_has_its_name() {
    clean(
        &[
            CLASS_B,
            (
                "main.js",
                "import { u } from \"./b.js\";\n\
                 class Row { constructor() { this.a = u; } }\n\
                 /** function f(r: Row) => Number */\nfunction f(r) { return r.a; }\n\
                 export const n = f(new Row());",
            ),
            // A library's name too.
            (
                "event.js",
                "class Event { constructor() { this.a = 1; } }\n\
                 /** function f(r: Event) => Number */\nfunction f(r) { return r.a; }\n\
                 export const n = f(new Event());",
            ),
            // And a function that has a class's name is no class.
            (
                "factory.js",
                "import { u } from \"./b.js\";\n\
                 function Row() { return { a: u }; }\n\
                 /** const q: {a: Number} */\nconst q = Row();\nexport { q };",
            ),
        ],
        &["main.js", "event.js", "factory.js"],
    );
}

#[test]
fn importing_a_class_by_name_says_which_is_meant() {
    clean(
        &[
            CLASS_A,
            CLASS_B,
            (
                "main.js",
                "import { Row } from \"./a.js\"; import { u } from \"./b.js\";\n\
                 /** function f(r: Row) => Number */\nfunction f(r) { return r.a + u; }\n\
                 export const n = f(new Row());",
            ),
            (
                "both.js",
                "import { Row } from \"./a.js\"; import { Row as Other } from \"./b.js\";\n\
                 /** function f(r: Row, o: Other) => Number */\n\
                 function f(r, o) { return r.a + o.b.length; }\n\
                 export const n = f(new Row(), new Other());",
            ),
        ],
        &["main.js", "both.js"],
    );
}

#[test]
fn a_re_exported_type_is_its_re_exporters() {
    let user = "/** function f(r: Row) => Number */\nfunction f(r) { return r.a; }\n\
                export const n = f(new Row());";
    clean(
        &[
            CLASS_A,
            CLASS_B,
            ("other.js", "import \"./b.js\"; export const o = 1;"),
            ("star.js", "export * from \"./a.js\";"),
            ("named.js", "export { Row } from \"./a.js\";"),
            (
                "main.js",
                &format!("import \"./other.js\"; import {{ Row }} from \"./star.js\";\n{user}"),
            ),
            (
                "main2.js",
                &format!("import \"./other.js\"; import {{ Row }} from \"./named.js\";\n{user}"),
            ),
        ],
        &["main.js", "main2.js"],
    );
}

// A module's own alias doesn't stand in for a library's in another.
#[test]
fn a_librarys_type_is_not_another_modules() {
    clean(
        &[
            (
                "a.js",
                "/** type Blob = {mine: Number} */\nexport const t = 1;",
            ),
            (
                "main.js",
                "import { y } from \"./y.js\";\n\
                 /** function f(e: Blob) => Number */\n\
                 function f(e) { return e.size; }\nexport { f, y };",
            ),
            ("y.js", "import { t } from \"./a.js\"; export const y = t;"),
        ],
        &["main.js"],
    );
}

// It passed, and throws `ReferenceError: x is not defined`.
#[test]
fn an_importers_bindings_are_not_in_scope_in_what_it_imports() {
    let files = [
        ("a.js", "export const x = 1;"),
        ("b.js", "export const y = x + 1;"),
        (
            "main.js",
            "import { x } from \"./a.js\"; import { y } from \"./b.js\"; export const z = x + y;",
        ),
        (
            "star.js",
            "import { x } from \"./a.js\"; export * from \"./b.js\"; export const w = x;",
        ),
    ];
    for entry in ["main.js", "star.js", "b.js"] {
        one_error(&files, &[entry], "b.js", &["Undefined variable 'x'"]);
    }
}

#[test]
fn a_bare_import_binds_nothing_but_says_whose_types_are_meant() {
    one_error(
        &[
            ("a.js", "export const x = 1;"),
            ("main.js", "import \"./a.js\"; export const z = x;"),
        ],
        &["main.js"],
        "main.js",
        &["Undefined variable 'x'"],
    );
    clean(
        &[
            ROW_A,
            ROW_B,
            (
                "main.js",
                "import \"./a.js\";\n/** const r: Row */\nconst r = { a: 1 };\nexport { r };",
            ),
        ],
        &["b.js", "main.js"],
    );
}

// Errors are kept once each, told apart by where they are; an
// annotation's was where it is in its file, the same in both of these.
#[test]
fn the_same_mistake_in_two_modules_is_two_errors() {
    let wrong = "/** const r: Foo */\nconst r = { a: 1 };\nexport { r };";
    let errors = check(
        &[
            ("a.js", wrong),
            ("b.js", wrong),
            (
                "main.js",
                "import { r } from \"./a.js\"; import { r as q } from \"./b.js\"; export { r, q };",
            ),
        ],
        &["main.js"],
    );
    let files: Vec<&str> = errors.iter().map(|(f, _)| f.as_str()).collect();
    assert_eq!(files, ["a.js", "b.js"], "{errors:#?}");
}
