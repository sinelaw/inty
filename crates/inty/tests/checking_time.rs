//! Checking time stays proportional to a program's size where annotations
//! name record types with many function fields (Rosaclef's `Ctx`, with
//! about 25 canvas methods, `Ev`, `Builder`).
//!
//! Since 74c2460 every such field was a method whose `this` was the
//! record itself, so each annotation built and unified fresh recursive
//! rows: Rosaclef's `tree/memory.js` went from 15 ms to 5 s and the whole
//! frontend ran out of memory. A function type in an object type now uses
//! no `this` (a method says its `this`: `m: (this: T) => R`), and the
//! program below checks in a fifth of a second in a release build (10 s
//! at cb4bfca).

use std::time::{Duration, Instant};

/// A program whose functions take the three record types, each call
/// reading their function fields.
fn program(n_methods: usize, n_funcs: usize) -> String {
    let ctx: Vec<String> = (0..n_methods)
        .map(|i| format!("m{i}: (Number, Number) => Undefined"))
        .collect();
    let mut src = vec![
        format!("/** type Ctx = {{ {}, width: Number }} */", ctx.join(", ")),
        "/** type Ev = { preventDefault: () => Undefined, stopPropagation: () => Undefined, \
         x: Number } */"
            .to_string(),
        "/** type Builder = { add: (String) => Undefined, done: () => String, ctx: Ctx } */"
            .to_string(),
    ];
    for k in 0..n_funcs {
        let body: Vec<String> = (0..6)
            .map(|i| format!("c.m{}(e.x, {i});", (k + i) % n_methods))
            .collect();
        src.push(format!(
            "/** function f{k}(c: Ctx, e: Ev, b: Builder) => Number */"
        ));
        src.push(format!(
            "function f{k}(c, e, b) {{ e.preventDefault(); {} b.add(\"x\"); \
             b.ctx.m0(1, 2); return c.width + {k}; }}",
            body.join(" ")
        ));
    }
    let methods: Vec<String> = (0..n_methods)
        .map(|i| format!("m{i}: (a, b) => undefined"))
        .collect();
    src.push("/** function make() => Builder */".to_string());
    src.push(format!(
        "function make() {{ /** const parts: String[] */ const parts = []; \
         /** const c: Ctx */ const c = {{ {}, width: 1 }}; \
         return {{ add: (s) => {{ parts.push(s); }}, done: () => parts.join(\"\"), ctx: c }}; }}",
        methods.join(", ")
    ));
    src.join("\n")
}

#[test]
fn records_of_functions_check_quickly() {
    let src = program(25, 60);
    let program = inty::frontends::javascript::parse_source(&src).expect("parses");
    let start = Instant::now();
    let errors = inty::worker::run_with_inference_stack("inty-checking-time", move || {
        let (env, mut state) = inty::stdlib::initial_env_with_stdlib().expect("stdlib");
        let result = state.infer_program_with_env(&env, &program).map(|_| ());
        let mut errors: Vec<String> = state.take_errors().iter().map(|e| e.to_string()).collect();
        if let Err(e) = result.and_then(|()| state.resolve_constraints()) {
            errors.push(e.to_string());
        }
        errors
    });
    let elapsed = start.elapsed();
    assert!(errors.is_empty(), "{errors:?}");
    // A debug build takes about a second (and checking time grows with the
    // number of functions); cb4bfca's grew faster, to about half a minute.
    assert!(
        elapsed < Duration::from_secs(10),
        "checking took {elapsed:?}: records of functions are expensive again"
    );
}

/// A class method building nested elements with `appendChild`, the
/// result handed to a field of unknown type: the field's `appendChild`
/// waits as a constraint whose argument is the element tree, and
/// generalising the class wrote that constraint out in full — elements
/// mention each other in cycles, so it came to about 16 million nodes
/// (20 s, and out of memory on a real client). Such a constraint now
/// counts towards "too large to generalise", as the type does.
#[test]
fn nested_elements_in_a_class_check_quickly() {
    check_quickly(&nested_elements_class());
}

/// A method of an object literal testing a field that holds an element
/// tree (`if (this.el)`): the test asks only whether the value may be a
/// function or a promise, which its head says. Resolving the whole type to
/// ask wrote the tree out (out of memory on a real client, once fields
/// were typed before methods made `this.el` known at the test).
#[test]
fn testing_an_element_field_checks_quickly() {
    let mut src = vec!["export function mk(parent) {".to_string()];
    src.push("  const root = document.createElement('div');".to_string());
    let mut prev = "root".to_string();
    for i in 1..5 {
        src.push(format!(
            "  const d{i} = document.createElement('span'); d{i}.textContent = 'x'; \
             {prev}.appendChild(d{i});"
        ));
        prev = format!("d{i}");
    }
    src.push("  parent.appendChild(root);".to_string());
    src.push(
        "  const o = { el: root, parent, m() { if (this.el) { return 1; } \
         if (this.parent) { return 2; } return 0; } };\n  return o;\n}"
            .to_string(),
    );
    check_quickly(&src.join("\n"));
}

/// A test narrowing a binding that holds an element (`const p =
/// this.el.parentElement; if (p !== null)`, `const el = this.el; if
/// (el)`): narrowing looks at the binding's head and a union's members,
/// and resolving its whole type to do so wrote the element tree out (out
/// of memory on a real client).
#[test]
fn narrowing_an_element_binding_checks_quickly() {
    for method in [
        "m() { const el = this.el; if (el) { return 1; } const p = this.parent; if (p) return 2; return 0; }",
        "m() { const p = this.el.parentElement; if (p !== null) { return 1; } return 0; }",
        "m(x) { if (x === this.el) { return 1; } return 0; }",
    ] {
        let mut src = vec!["export function mk(parent) {".to_string()];
        src.push("  const root = document.createElement('div');".to_string());
        let mut prev = "root".to_string();
        for i in 1..5 {
            src.push(format!(
                "  const d{i} = document.createElement('span'); d{i}.textContent = 'x'; \
                 {prev}.appendChild(d{i});"
            ));
            prev = format!("d{i}");
        }
        src.push("  parent.appendChild(root);".to_string());
        src.push(format!("  const o = {{ el: root, parent, {method} }};\n  return o;\n}}"));
        check_quickly(&src.join("\n"));
    }
}

/// A class whose constructor builds elements, one field set from a
/// conditional (`HTMLDivElement | Null`), copied to a `const` and tested,
/// then `new` of the class (reduced from a real client, which ran out of
/// memory): `new` asked whether the constructor's result is an object by
/// resolving the whole instance type.
#[test]
fn constructing_a_class_of_elements_checks_quickly() {
    check_quickly(
        "class Panel {
  constructor(place) {
    this.el = document.createElement(\"div\");
    this.body = document.createElement(\"div\");
    this.backdrop = place === \"dialog\" ? document.createElement(\"div\") : null;
    this.el.appendChild(this.body);
    const backdrop = this.backdrop;
    if (backdrop) {
      backdrop.className = \"backdrop\";
      backdrop.appendChild(this.el);
      document.body.appendChild(backdrop);
    }
  }
}
export const p = new Panel(\"dialog\");
",
    );
}

/// An array of elements chained through `appendChild`: each element
/// joined into the array's element type compared the chain again, field
/// by field, for every element, since two variables shown equal were
/// left apart (6.9 s for four elements, twenty times more per element).
#[test]
fn array_of_chained_elements_checks_quickly() {
    let n = 10;
    let mut src = vec![
        "export function mk() {".to_string(),
        "  const d0 = document.createElement('span');".to_string(),
    ];
    for i in 1..n {
        src.push(format!(
            "  const d{i} = document.createElement('span'); d{}.appendChild(d{i});",
            i - 1
        ));
    }
    let all: Vec<String> = (0..n).map(|i| format!("d{i}")).collect();
    src.push(format!("  return [{}];\n}}", all.join(", ")));
    check_quickly(&src.join("\n"));
}

fn nested_elements_class() -> String {
    let mut src = vec![
        "export class V {".to_string(),
        "  constructor(root) { this.root = root; }".to_string(),
        "  build() {".to_string(),
        "    const d0 = document.createElement('div');".to_string(),
    ];
    for i in 1..10 {
        src.push(format!(
            "    const d{i} = document.createElement('span'); d{i}.textContent = 'x'; \
             d{}.appendChild(d{i});",
            i % std::cmp::max(1, i / 2)
        ));
    }
    src.push("    this.root.appendChild(d0);\n  }\n}".to_string());
    src.join("\n")
}

/// Check `src` (it must have no errors) within the time bound.
fn check_quickly(src: &str) {
    let program = inty::frontends::javascript::parse_source(&src).expect("parses");
    let start = Instant::now();
    let errors = inty::worker::run_with_inference_stack("inty-checking-time", move || {
        let (env, mut state) = inty::stdlib::initial_env_with_stdlib().expect("stdlib");
        let result = state.infer_program_with_env(&env, &program).map(|_| ());
        let mut errors: Vec<String> = state.take_errors().iter().map(|e| e.to_string()).collect();
        if let Err(e) = result.and_then(|()| state.resolve_constraints()) {
            errors.push(e.to_string());
        }
        errors
    });
    let elapsed = start.elapsed();
    assert!(errors.is_empty(), "{errors:?}");
    assert!(
        elapsed < Duration::from_secs(10),
        "checking took {elapsed:?}: an element tree is written out in full again"
    );
}

/// A module whose exports hold element trees, imported by another: the
/// importer's checking wrote each export's type out in full (a real
/// client's entry module ran out of memory importing its editor).
#[test]
fn importing_a_module_of_element_trees_checks_quickly() {
    let dir = std::env::temp_dir().join(format!("inty-checking-time-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let mut lib = vec![
        "export function mk() {".to_string(),
        "  const d0 = document.createElement('span');".to_string(),
    ];
    for i in 1..10 {
        lib.push(format!(
            "  const d{i} = document.createElement('span'); d{}.appendChild(d{i});",
            i - 1
        ));
    }
    lib.push(
        "  return { root: d0, leaf: d9, all: [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9] };\n}"
            .to_string(),
    );
    std::fs::write(dir.join("lib.js"), lib.join("\n")).unwrap();
    std::fs::write(
        dir.join("main.js"),
        "import { mk } from \"./lib.js\";\nconst t = mk();\nt.root.appendChild(t.leaf);\n",
    )
    .unwrap();
    let main = dir.join("main.js");
    let start = Instant::now();
    let errors = inty::worker::run_with_inference_stack("inty-checking-time", move || {
        let (env, mut state) = inty::stdlib::initial_env_with_stdlib().expect("stdlib");
        let mut errors: Vec<String> = Vec::new();
        if let Err(e) = inty::modules::check_module(&mut state, env, &main) {
            errors.push(format!("{e:?}"));
        }
        errors.extend(state.take_errors().iter().map(|e| e.to_string()));
        errors
    });
    let elapsed = start.elapsed();
    let _ = std::fs::remove_dir_all(&dir);
    assert!(errors.is_empty(), "{errors:?}");
    assert!(
        elapsed < Duration::from_secs(10),
        "checking took {elapsed:?}: an import writes an element tree out in full again"
    );
}

/// The time `src` takes to check, without errors.
fn checking(src: String) -> Duration {
    let start = Instant::now();
    let errors = inty::worker::run_with_inference_stack("inty-checking-time", move || {
        let program = inty::frontends::javascript::parse(&src).expect("parses");
        let (env, mut state) = inty::stdlib::initial_env_with_stdlib().expect("stdlib");
        let _ = state.infer_program_with_env(&env, &program);
        state.report_constraints(&Default::default());
        let errors = state.take_errors();
        errors.iter().map(|e| e.to_string()).collect::<Vec<_>>()
    });
    assert!(errors.is_empty(), "{errors:?}");
    start.elapsed()
}

/// Each operand of a long `&&` runs where those before it held, which is
/// said once: said again for every operand, the narrowings of a parameter
/// grew with the square of the length, and the checking time faster.
#[test]
fn a_long_condition_on_a_parameter_checks_quickly() {
    let fields: Vec<String> = (0..200).map(|i| format!("a.k{i}")).collect();
    let took = checking(format!(
        "const f = (a) => {{ if ({}) {{ 1; }} }};\nconst g = (a) => {{ if (!({})) return; a.k0; }};\n",
        fields.join(" && "),
        fields.join(" && ")
    ));
    assert!(took < Duration::from_secs(10), "checking took {took:?}");
}

/// Literals passed to a method of a parameter are held until its type is
/// known; a wrapper of a wrapper holds twice as many.
#[test]
fn literals_held_through_wrappers_check_quickly() {
    let mut src = vec!["const f0 = (a) => { a.on(\"x\", {cb: () => 1, z: null}); };".to_string()];
    for i in 1..10 {
        let j = i - 1;
        src.push(format!("const f{i} = (a) => {{ f{j}(a); f{j}(a); }};"));
    }
    let took = checking(src.join("\n"));
    assert!(took < Duration::from_secs(10), "checking took {took:?}");
}
