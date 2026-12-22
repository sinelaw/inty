//! Library statics the Fresh editor's plugin conversion listed as
//! missing. `Math.trunc` was there already; `Object.is` and
//! `Number.isSafeInteger` are added. `BigInt` is added opaque: it is a
//! primitive of its own, with literals `10n`, arithmetic only with itself
//! and `typeof` `"bigint"`, none of which inty types; what it has is
//! `BigInt(n)` and `toString(radix?)`, which the Fresh client's number
//! fields use to write out a whole double of any size.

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

const STR: &str = "/** function str(s: String) => String */\nfunction str(s) { return s; }\n";

#[test]
fn a_bigint_is_made_and_written_out() {
    clean(&format!(
        "{STR}str(BigInt(2 ** 70).toString());\nstr(BigInt(\"123\").toString(16));\n\
         str(BigInt(true).toLocaleString());\nstr(`${{BigInt(3)}}`);\n\
         str(BigInt.asUintN(64, BigInt(-1)).toString());\n\
         str(BigInt.asIntN(8, BigInt(255)).toString());\n\
         export const all = [1, 2].map(BigInt).map((b) => b.toString());\n\
         export const same = BigInt(1) === BigInt(1);\n"
    ));
}

// What it converts is what `Number(v)` converts.
#[test]
fn a_bigint_is_made_of_what_converts_to_a_primitive() {
    err("export const b = BigInt({});\n");
    err("export const b = BigInt(() => 1);\n");
}

// It is no number: none of a number's operators or functions take it, and
// it takes no other value. (Its own arithmetic isn't typed: none is
// allowed rather than some wrongly.)
#[test]
fn a_bigint_is_not_a_number() {
    for e in [
        "BigInt(3) + 1",
        "BigInt(3) + BigInt(2)",
        "BigInt(3) * BigInt(2)",
        "-BigInt(3)",
        "BigInt(3) < 2",
        "Math.max(BigInt(3), 1)",
        "BigInt(3).toFixed(0)",
    ] {
        err(&format!("export const x = {e};\n"));
    }
    err("/** const b: BigInt */\nconst b = { toString: (r) => \"1\", toLocaleString: () => \"1\" };\n");
    // The error names it.
    let e = err("export const x = BigInt(3) + BigInt(2);\n");
    assert!(e.contains("'BigInt'"), "{e}");
}

// A primitive: `new BigInt(1)` throws.
#[test]
fn a_bigint_is_not_constructed() {
    let e = err("export const b = new BigInt(1);\n");
    assert!(e.contains("a function returning `BigInt`"), "{e}");
}
