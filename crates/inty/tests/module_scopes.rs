//! A module's scope is its own: neither the values nor the type names
//! (aliases, classes) of another reach it unless it imports them, whatever
//! else is checked in the run; a type name two modules it imports declare
//! is an error to use without saying which (`import type`).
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
    let mut take = |state: &mut InferState| {
        for LocatedError { error, source } in state.take_located_errors() {
            let path = source.map(|s| s.path).unwrap_or_default();
            let file = path.rsplit('/').next().unwrap_or_default().to_string();
            out.push((file, error.to_string()));
        }
        state.set_current_source(None);
    };
    for entry in entries {
        let _ = inty::modules::check_entry(&mut state, env.clone(), &dir.0.join(entry));
        take(&mut state);
    }
    inty::modules::finish_entries(&mut state);
    take(&mut state);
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

// What a file's type names mean was asked of the whole run: with `a.js`
// checked before it, this passed.
#[test]
fn a_type_of_a_module_not_imported_is_unknown_whatever_is_checked() {
    let user = (
        "m.js",
        "/** const r: Row */\nconst r = { a: 1 };\nexport { r };",
    );
    let files = [ROW_A, ROW_B, user];
    for order in [
        &["m.js"][..],
        &["a.js", "m.js"],
        &["m.js", "a.js"],
        &["a.js", "b.js", "m.js"],
    ] {
        one_error(
            &files,
            order,
            "m.js",
            &["unknown type 'Row'", "import type"],
        );
    }
}

/// Uses `Row` as `a.js` declares it.
const USE_ROW: &str = "/** const r: Row */\nconst r = { a: 1 };\nexport { r };";

#[test]
fn a_type_is_imported_by_name() {
    for import in [
        "/** import type { Row } from \"./a.js\" */",
        "/** import type {Row,} from './a.js'; */",
        "/**\n * import type {\n *   Row, // the row\n * } from \"./a.js\"\n */",
        // Through what re-exports it, and twice.
        "/** import type { Row } from \"./star.js\" */",
        "/** import type { Row } from \"./a.js\" */\n/** import type { Row } from \"./star.js\" */",
        // Over what a module imported for its values declares.
        "/** import type { Row } from \"./a.js\" */\nimport { u } from \"./b.js\"; void u;",
    ] {
        let main = format!("{import}\n{USE_ROW}");
        let files = [
            ROW_A,
            ROW_B,
            ("star.js", "export * from \"./a.js\";"),
            ("main.js", &main),
        ];
        clean(&files, &["main.js"]);
        clean(&files, &["b.js", "main.js"]);
        assert_eq!(check_alone(&files, "main.js"), Vec::<String>::new());
    }
}

// Two aliases of one name couldn't both be named.
#[test]
fn an_imported_type_can_be_renamed() {
    let main = "/** import type { Row } from \"./a.js\" */\n\
                /** import type { Row as Other } from \"./b.js\" */\n\
                /** function f(r: Row, o: Other) => Number */\n\
                function f(r, o) { return r.a + o.b; }\n\
                export const n = f({ a: 1 }, { b: 2 });";
    clean(&[ROW_A, ROW_B, ("main.js", main)], &["main.js"]);
}

#[test]
fn every_kind_of_type_is_imported() {
    clean(
        &[
            (
                "a.js",
                "/** type Pair<A, B> = {l: A, r: B} */\n\
                 /** type Tree = {kids: Tree[]} */\n\
                 /** nominal type Id = Number */\n\
                 class Foo { constructor() { this.a = 1; } }\n\
                 export const id = Id(1); export const foo = new Foo();\n\
                 export { Foo as Bar }; export default Foo;",
            ),
            (
                "main.js",
                "/** import type { Pair as P, Tree, Id, Foo, Bar, default as D } from \"./a.js\" */\n\
                 /** import type E from \"./a.js\" */\n\
                 import { id, foo } from \"./a.js\";\n\
                 /** function f(p: P<Id, String>, t: Tree) => String */\n\
                 function f(p, t) { return t.kids.length > 0 ? p.r : \"\"; }\n\
                 /** function g(a: Foo, b: Bar, c: D, d: E) => Number */\n\
                 function g(a, b, c, d) { return a.a + b.a + c.a + d.a; }\n\
                 export const s = f({ l: id, r: \"s\" }, { kids: [] });\n\
                 export const n = g(foo, foo, foo, foo);",
            ),
        ],
        &["main.js"],
    );
}

// It binds the types it names, and nothing else.
#[test]
fn a_type_import_binds_no_value_and_no_other_type() {
    let files = [
        CLASS_A,
        (
            "two.js",
            "/** type One = {a: Number} */\n/** type Two = {b: One} */\nexport const x = 1;",
        ),
        (
            "value.js",
            "/** import type { Row } from \"./a.js\" */\nexport const r = new Row();",
        ),
        (
            "wrong.js",
            "/** import type { Row } from \"./a.js\" */\n/** const r: Row */\nexport const r = { b: 1 };",
        ),
        (
            "other.js",
            "/** import type { Two } from \"./two.js\" */\n\
             /** const t: Two */\nconst t = { b: { a: 1 } };\n\
             /** const o: One */\nconst o = { a: 1 };\nexport { t, o };",
        ),
    ];
    for (entry, want) in [
        ("value.js", "Undefined variable 'Row'"),
        ("wrong.js", "expected Row, found {b: Number}"),
        ("other.js", "unknown type 'One'"),
    ] {
        one_error_each_way(&files, entry, entry, &[want]);
    }
}

#[test]
fn a_type_import_that_means_nothing_or_two_things_is_an_error() {
    let files = [
        ROW_A,
        ROW_B,
        CLASS_C,
        (
            "star.js",
            "export * from \"./a.js\";\nexport * from \"./b.js\";",
        ),
    ];
    for (main, want) in [
        (
            "/** import type { Nope } from \"./a.js\" */\n/** const x: Nope */\nexport const x = 1;",
            "module \"./a.js\" has no type named 'Nope'",
        ),
        (
            // A value's name isn't a type's.
            "/** import type { t } from \"./a.js\" */",
            "no type named 't'",
        ),
        (
            "/** import type { Row } from \"./gone.js\" */\n/** const x: Row */\nexport const x = 1;",
            "cannot resolve type import",
        ),
        (
            "/** import type { Row } from \"./star.js\" */",
            "'Row' is ambiguous: ",
        ),
        (
            "/** import type { Row } from \"./a.js\" */\n/** type Row = {z: Number} */",
            "declared in this module too",
        ),
        (
            "/** import type { Row } from \"./a.js\" */\nclass Row { constructor() { this.z = 1; } }\nvoid Row;",
            "declared in this module too",
        ),
        (
            "/** import type { Row } from \"./a.js\" */\n/** import type { Row } from \"./b.js\" */",
            "two types are imported as 'Row'",
        ),
        (
            "/** import type { Row } from \"./a.js\" */\nimport { Row } from \"./c.js\"; void Row;",
            "two types are imported as 'Row'",
        ),
        (
            "/** import type { X } from \"./main.js\" */",
            "circular type import",
        ),
    ] {
        let mut files = files.to_vec();
        files.push(("main.js", main));
        one_error_each_way(&files, "main.js", "main.js", &[want]);
    }
}

// A module is checked after those it imports the types of, too.
#[test]
fn a_cycle_through_a_type_import_is_an_error_from_either_end() {
    let files = [
        (
            "x.js",
            "/** import type { Y } from \"./y.js\" */\n/** const x: Y */\nexport const x = { a: 1 };",
        ),
        (
            "y.js",
            "import { x } from \"./x.js\";\n/** type Y = {a: Number} */\nexport const y = x;",
        ),
    ];
    one_error_each_way(
        &files,
        "x.js",
        "y.js",
        &["circular import", "whether values or types"],
    );
    one_error_each_way(&files, "y.js", "x.js", &["circular type import"]);
}

const CLASS_C: (&str, &str) = ("c.js", "export class Row { constructor() { this.c = 1; } }");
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

/// Check `entry` alone, as `inty main.js` and the language server do: the
/// errors' messages.
fn check_alone(files: &[(&str, &str)], entry: &str) -> Vec<String> {
    use inty::frontends::{finish_program, parse, program_env, Language::JavaScript};
    let dir = project(files);
    let path = dir.0.join(entry);
    let program = parse(JavaScript, &std::fs::read_to_string(&path).unwrap()).unwrap();
    let (base, mut state) = initial_env_with_stdlib().unwrap();
    let env = program_env(&mut state, base.clone(), &program, JavaScript, Some(&path)).unwrap();
    let left = match state.infer_program_with_env(&env, &program) {
        Ok((_, left)) => left,
        Err(_) => state.take_env_after_errors().unwrap(),
    };
    finish_program(&mut state, base, &program, &left, JavaScript, Some(&path));
    state.take_errors().iter().map(|e| e.to_string()).collect()
}

/// One error, however `entry` is checked.
#[track_caller]
fn one_error_each_way(files: &[(&str, &str)], entry: &str, file: &str, wants: &[&str]) {
    one_error(files, &[entry], file, wants);
    let errors = check_alone(files, entry);
    let [message] = errors.as_slice() else {
        panic!("alone: want one error, got {errors:#?}");
    };
    for want in wants {
        assert!(message.contains(want), "want {want} in {message}");
    }
}

// Checked alone, a file's re-exports weren't looked at: it passed, and
// throws.
#[test]
fn what_an_entry_re_exports_is_checked() {
    let files = [
        ("b.js", "export const y = x + 1;"),
        ("ok.js", "export const k = 1;"),
        ("star.js", "export * from \"./b.js\";"),
        ("name.js", "export { nope } from \"./ok.js\";"),
        ("missing.js", "export * from \"./gone.js\";"),
        ("itself.js", "export * from \"./itself.js\";"),
    ];
    one_error_each_way(&files, "star.js", "b.js", &["Undefined variable 'x'"]);
    one_error_each_way(&files, "name.js", "name.js", &["no export named \"nope\""]);
    one_error_each_way(
        &files,
        "missing.js",
        "missing.js",
        &["cannot resolve re-export"],
    );
    one_error_each_way(&files, "itself.js", "itself.js", &["circular re-export"]);
    // Each is reported, not the first alone.
    let all = check(
        &[
            ("ok.js", "export const k = 1;"),
            (
                "main.js",
                "export { a } from \"./ok.js\";\nexport * from \"./gone.js\";\n\
                 export { c } from \"./ok.js\";",
            ),
        ],
        &["main.js"],
    );
    assert_eq!(all.len(), 3, "{all:#?}");
}

// A module's types don't reach those it imports, however it is checked.
#[test]
fn an_importers_types_are_not_in_scope_in_what_it_imports() {
    one_error_each_way(
        &[
            (
                "m.js",
                "/** const r: Row */\nconst r = { a: 1 };\nexport { r };",
            ),
            (
                "main.js",
                "import { r } from \"./m.js\";\n\
                 /** type Row = {a: Number} */\n\
                 /** const own: Row */\nconst own = { a: 1 };\nexport { own, r };",
            ),
        ],
        "main.js",
        "m.js",
        &["unknown type 'Row'"],
    );
}

// The first `export` to give the name won: `x` was `a.js`'s number, and
// `x.toFixed` throws.
#[test]
fn a_modules_own_export_wins_over_a_stars() {
    let files = [
        ("a.js", "export const x = 1; export const z = 1;"),
        ("b.js", "export const x = \"s\";"),
        (
            "own.js",
            "export * from \"./a.js\";\nexport const x = \"s\";",
        ),
        (
            "named.js",
            "export * from \"./a.js\";\nexport { x } from \"./b.js\";",
        ),
        (
            "main.js",
            "import { x, z } from \"./own.js\"; import { x as y } from \"./named.js\";\n\
             export const n = x.length + y.length + z;",
        ),
    ];
    clean(&files, &["main.js"]);
}

// Two that differ give neither, as in JavaScript (a `SyntaxError`); two of
// the same binding give it.
#[test]
fn stars_that_conflict_give_neither() {
    let files = [
        ("a.js", "export const x = 1;"),
        ("b.js", "export const x = \"s\"; export const y = 1;"),
        ("c.js", "import { x } from \"./a.js\"; export { x };"),
        (
            "both.js",
            "export * from \"./a.js\";\nexport * from \"./b.js\";",
        ),
        (
            "same.js",
            "export * from \"./a.js\";\nexport * from \"./c.js\";",
        ),
        (
            "over.js",
            "export * from \"./both.js\";\nexport * from \"./a.js\";",
        ),
        (
            "ok.js",
            "import { y } from \"./both.js\"; import { x } from \"./same.js\"; export const n = x + y;",
        ),
        ("main.js", "import { x } from \"./both.js\"; export { x };"),
        ("main2.js", "import { x } from \"./over.js\"; export { x };"),
    ];
    clean(&files, &["ok.js"]);
    one_error(&files, &["main.js"], "main.js", &["a.js and b.js"]);
    one_error(&files, &["main2.js"], "main2.js", &["a.js and b.js"]);
}

// It was the first star's, whichever that was.
#[test]
fn types_two_stars_give_are_ambiguous_in_either_order() {
    for star in [
        "export * from \"./a.js\";\nexport * from \"./b.js\";",
        "export * from \"./b.js\";\nexport * from \"./a.js\";",
    ] {
        one_error(
            &[
                ROW_A,
                ROW_B,
                ("star.js", star),
                (
                    "main.js",
                    "import { t } from \"./star.js\";\n\
                     /** const r: Row */\nconst r = { a: t };\nexport { r };",
                ),
            ],
            &["main.js"],
            "main.js",
            AMBIGUOUS,
        );
    }
}

/// What a module importing the class of `a.js` as `Row`, and something of
/// `b.js`, which has another `Row`, does with it.
fn uses_row(import: &str) -> String {
    format!(
        "{import} import {{ u }} from \"./b.js\";\n\
         /** function f(r: Row) => Number */\nfunction f(r) {{ return r.a + u; }}\n\
         export const n = f(new Row());"
    )
}

// The type an import names is the class it binds, whatever it is called
// in between.
#[test]
fn a_classs_type_goes_with_its_export() {
    let foo = "class Foo { constructor() { this.a = 1; } }\n";
    let private = "class Row { constructor() { this.no = 1; } }\n";
    for (a, index, import) in [
        // An import exported again.
        (
            format!("{foo}export {{ Foo as Row }};"),
            "import { Row } from \"./a.js\"; export { Row };",
            "import { Row } from \"./index.js\";",
        ),
        // Under another name than its own.
        (
            format!("{foo}export {{ Foo as Row }};"),
            "",
            "import { Row } from \"./a.js\";",
        ),
        // The default, beside a class of the name that isn't exported.
        (
            format!("{private}{foo}void Row;\nexport default Foo;"),
            "",
            "import Row from \"./a.js\";",
        ),
        (
            format!("{foo}export default Foo;"),
            "export { default as Row } from \"./a.js\";",
            "import { Row } from \"./index.js\";",
        ),
        (
            "export default class { constructor() { this.a = 1; } }".to_string(),
            "",
            "import Row from \"./a.js\";",
        ),
        // Twice from one module.
        (
            format!("{foo}export {{ Foo }};"),
            "export { Foo as Other, Foo as Row } from \"./a.js\";",
            "import { Row } from \"./index.js\";",
        ),
    ] {
        clean(
            &[
                CLASS_B,
                ("a.js", &a),
                ("index.js", index),
                ("main.js", &uses_row(import)),
            ],
            &["b.js", "main.js"],
        );
    }
}

// A class in a function had the module's type of its name.
#[test]
fn a_class_in_a_function_leaves_the_modules_type_names() {
    let nested = "function mk() { class Row { constructor() { this.zz = 1; } } \
                  return new Row().zz; }\nexport { mk };\n";
    clean(
        &[
            CLASS_A,
            (
                "main.js",
                &format!(
                    "import {{ Row }} from \"./a.js\";\n{nested}\
                     /** function f(r: Row) => Number */\nfunction f(r) {{ return r.a; }}\n\
                     export const n = f(new Row());"
                ),
            ),
            (
                "lib.js",
                &format!(
                    "{}\
                     /** function f(e: Blob) => Number */\n\
                     function f(e) {{ return e.size; }}\nexport {{ f }};",
                    nested.replace("Row", "Blob")
                ),
            ),
        ],
        &["main.js", "lib.js"],
    );
}

// A module that failed was checked again by each re-export of it, said to
// import itself, and its types to clash with themselves.
#[test]
fn a_failed_module_is_reported_once() {
    let bad =
        "/** type Row = {a: Number} */\nexport const t = 1;\nexport { nope } from \"./b.js\";";
    let files = [
        ("b.js", "export const u = 1;"),
        ("x.js", bad),
        ("e1.js", "export * from \"./x.js\";"),
        ("e2.js", "import { t } from \"./x.js\"; export const k = t;"),
        ("m.js", "/** import type { Row } from \"./x.js\" */\n/** const r: Row */\nexport const r = { a: 1 };"),
        (
            "both.js",
            "import { t } from \"./e1.js\"; import { t as s } from \"./x.js\"; export const q = t + s;",
        ),
        ("parse.js", "/** type Row = {b: Number} */\nexport const p = ;"),
        ("s1.js", "export * from \"./parse.js\";"),
        ("s2.js", "import { p } from \"./s1.js\"; export const k = p;"),
        // Its types aren't known: nothing more is said of them.
        (
            "s3.js",
            "import { p } from \"./parse.js\";\n/** import type { Row } from \"./s1.js\" */\n/** const r: Row */\nconst r = { b: p };\nexport { r };",
        ),
    ];
    let nope = &["no export named \"nope\""];
    one_error(&files, &["e1.js", "e2.js", "m.js"], "x.js", nope);
    one_error(&files, &["both.js"], "x.js", nope);
    let errors = check(&files, &["x.js", "s1.js", "s2.js", "s3.js"]);
    let of: Vec<&str> = errors.iter().map(|(f, _)| f.as_str()).collect();
    assert_eq!(of, ["x.js", "parse.js"], "{errors:#?}");
}

#[test]
fn a_default_export_that_fails_is_exported() {
    one_error(
        &[
            ("a.js", "export default nope;"),
            ("main.js", "import d from \"./a.js\"; export const x = d;"),
        ],
        &["main.js"],
        "a.js",
        &["Undefined variable 'nope'"],
    );
}

// What is known of a library's binding was asked of its name: both passed,
// and throw.
#[test]
fn an_import_that_has_a_librarys_name_is_not_the_librarys() {
    one_error(
        &[
            ("my.js", "export const Array = { from: (x) => 5 };"),
            (
                "main.js",
                "import { Array } from \"./my.js\";\n\
                 const xs = Array.from([1, 2]);\nexport const ys = xs.map((x) => x + 1);",
            ),
        ],
        &["main.js"],
        "main.js",
        &["Property 'map' not found"],
    );
    let errors = check(
        &[(
            "main.js",
            "class Row { constructor() { this.a = 1; } }\n\
             function isinstance(x, C) { return true; }\n\
             /** function f(v: Row | String) => Number */\n\
             function f(v) { if (isinstance(v, Row)) { return v.a; } return 0; }\n\
             export { f };",
        )],
        &["main.js"],
    );
    assert_eq!(errors.len(), 1, "{errors:#?}");
}
