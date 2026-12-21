//! A call whose array result is checked against an expected array type:
//! the element type is decided first, so a callback's result is checked
//! against it rather than synthesised and then compared. Found by the
//! Fresh editor's plugin API generator ("no widening through generic
//! callbacks"): a record built in a `.map(...)` callback got the
//! callback's narrower field types (`Undefined | RemoteBackendInfo`) and
//! then failed against the declared `RemoteBackendInfo | Null |
//! Undefined`.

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

const INFO: &str = "/** type Info = {backend: String | Null | Undefined} */\n\
                    /** function names() => String[] */\nfunction names() { return [\"\", \"a\"]; }\n";

// The generator's report.
#[test]
fn a_mapped_record_is_checked_against_the_returned_element_type() {
    clean(&format!(
        "{INFO}/** function infos() => Info[] */\n\
         function infos() {{ return names().map((n) => ({{ backend: n === \"\" ? undefined : n }})); }}\n"
    ));
}

// Wherever an array is expected: an annotated binding, an argument.
#[test]
fn an_annotated_binding_or_a_parameter_decides_the_element_type_too() {
    clean(&format!(
        "{INFO}/** const xs: Info[] */\n\
         const xs = names().map((n) => ({{ backend: n === \"\" ? null : n }}));\n"
    ));
    clean(&format!(
        "{INFO}/** function count(xs: Info[]) => Number */\nfunction count(xs) {{ return xs.length; }}\n\
         count(names().map((n) => ({{ backend: n === \"\" ? undefined : n }})));\n"
    ));
    // `filter`'s result is the array's own type, which is decided already.
    clean(
        "/** function pick(xs: (String | Null)[]) => (String | Null)[] */\n\
         function pick(xs) { return xs.filter((x) => x !== \"\"); }\n",
    );
}

// What the callback gives is still checked against the element type.
#[test]
fn a_callback_result_that_does_not_fit_is_still_rejected() {
    err(&format!(
        "{INFO}/** function infos() => Info[] */\n\
         function infos() {{ return names().map((n) => ({{ backend: 1 }})); }}\n"
    ));
    err(&format!(
        "{INFO}/** function infos() => Info[] */\n\
         function infos() {{ return names().map((n) => ({{ backend: n, more: 1 }})); }}\n"
    ));
    // An array of its own type is not made another's: it can be written
    // to (`xs` is `{backend: String | Undefined}[]`).
    err(&format!(
        "{INFO}/** function infos() => Info[] */\n\
         function infos() {{ const xs = names().map((n) => ({{ backend: n === \"\" ? undefined : n }})); return xs; }}\n"
    ));
}
