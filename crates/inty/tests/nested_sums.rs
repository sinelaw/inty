//! A sum of both nothings, `T | Null | Undefined`, made by an optional
//! parameter or field of a nullable type (`i?: Number | Null`). Found
//! checking the Fresh editor's web client on inty 0.1.3, where an optional
//! read became `T | Undefined` (4354c93): `??` stripped only the outer
//! nothing (`selectedIndex ?? 0` was a `Number | Null`), and the sum, with
//! its `Undefined` outside, didn't match an annotation's `T | Null |
//! Undefined` (`orNull(dir)` made `T` a `String | Null`).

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

const TAKE: &str = "/** function take(n: Number) => Number */\nfunction take(n) { return n; }\n";

// Fresh `editor_plugins.js:4130` (`selectedIndex ?? 0`) and `:4154`
// (`column ?? 1`): an optional parameter of a nullable type.
#[test]
fn nullish_default_strips_both_nothings_of_an_optional_parameter() {
    clean(&format!(
        "{TAKE}/** const api: {{f: (i?: Number | Null) => Number}} */\n\
         export const api = {{ f: (i) => take(i ?? 0) }};\n"
    ));
}

#[test]
fn nullish_default_strips_both_nothings_of_an_optional_field() {
    clean(&format!(
        "{TAKE}/** function g(o: {{i?: Number | Null}}) => Number */\n\
         export function g(o) {{ return take(o.i ?? 0); }}\n"
    ));
    // Written out, either order.
    clean(&format!(
        "{TAKE}/** function g(i: Number | Undefined | Null) => Number */\n\
         export function g(i) {{ return take(i ?? 0); }}\n\
         /** function h(i: Null | Undefined | Number) => Number */\n\
         export function h(i) {{ return take(i ?? 0); }}\n"
    ));
}

// Fresh `editor_plugins.js:3170`: `orNull(directory)` with `directory?:
// String | Null`.
#[test]
fn an_optional_nullable_parameter_fits_a_generic_sum_of_both() {
    clean(
        r#"
/** function orNull<T>(x: T | Null | Undefined) => T | Null */
function orNull(x) { return x === undefined ? null : x; }
/** function take(s: String | Null) => Number */
function take(s) { return 0; }
/** const api: {pick: (dir?: String | Null) => Number} */
export const api = { pick: (dir) => take(orNull(dir)) };
/** function g(o: {dir?: String | Null}) => Number */
export function g(o) { return take(orNull(o.dir)); }
"#,
    );
}

#[test]
fn what_is_left_after_both_nothings_is_still_checked() {
    // The default isn't a number.
    let e = err(&format!(
        "{TAKE}/** function g(o: {{i?: Number | Null}}) => Number */\n\
         export function g(o) {{ return take(o.i ?? \"s\"); }}\n"
    ));
    assert!(e.contains("String") || e.contains("Number"), "{e}");
    // Defaulting to `null` keeps the `Null`.
    let e = err(&format!(
        "{TAKE}/** function g(o: {{i?: Number | Null}}) => Number */\n\
         export function g(o) {{ return take(o.i ?? null); }}\n"
    ));
    assert!(e.contains("Null"), "{e}");
}
