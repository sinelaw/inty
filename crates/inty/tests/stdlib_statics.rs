//! Library statics the Fresh editor's plugin conversion listed as
//! missing. `Math.trunc` was there already; `Object.is` and
//! `Number.isSafeInteger` are added. (`BigInt` is not: it is a primitive
//! of its own, with literals `10n`, arithmetic only with itself and
//! `typeof` `"bigint"`, and typing it takes a primitive type of its own,
//! which every check of what is a primitive sees; declared as an opaque
//! record, it could have its properties assigned and be `in`'s right
//! operand, which throw. A gap: see "BigInt" in docs/design-notes.md.)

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

const BOOL: &str = "/** function yes(b: Boolean) => Boolean */\nfunction yes(b) { return b; }\n";

#[test]
fn object_is_compares_two_values_of_one_type() {
    clean(&format!(
        "{BOOL}yes(Object.is(0, -0));\nyes(Object.is(\"a\", \"b\"));\nyes(Object.is(NaN, 1));\n\
         const o = {{ a: 1 }};\nyes(Object.is(o, o));\n"
    ));
    // Of two types it is always false, as `===` of them is.
    err("const x = Object.is(1, \"a\");\n");
}

#[test]
fn number_is_safe_integer_takes_a_number() {
    clean(&format!(
        "{BOOL}yes(Number.isSafeInteger(3));\nyes(Number.isSafeInteger(2 ** 53));\n"
    ));
    err("const x = Number.isSafeInteger(\"3\");\n");
}

#[test]
fn math_trunc_was_there() {
    clean("/** function n(x: Number) => Number */\nfunction n(x) { return x; }\nn(Math.trunc(-3.5));\n");
}

// An operator a nominal type lacks: the error names the type (it showed
// an internal name, `μ1`).
#[test]
fn an_operator_a_nominal_type_lacks_names_it() {
    let e = err(
        "/** function f(a: WebAssemblyModule, b: WebAssemblyModule) => Undefined */\n\
         function f(a, b) { const c = a + b; }\n",
    );
    assert!(e.contains("'WebAssemblyModule'"), "{e}");
    assert!(!e.contains('μ'), "{e}");
}
