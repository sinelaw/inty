//! A function's parameter names, which a keyword argument is looked up
//! by, survive unifying it with a function whose parameters are named
//! otherwise. Names aren't part of a function's type (`(x) => T` and
//! `(y) => T` unify), so unification may not make the two one binding:
//! one side would then read the other's names.

use inty::frontends::{parse, Language};
use inty::stdlib::initial_env_with_stdlib;

/// `true` iff `src` parses and type-checks with no errors, as the CLI
/// accepts a program.
fn checks(src: &str) -> bool {
    let Ok(program) = parse(Language::Python, src) else {
        return false;
    };
    let Ok((env, mut state)) = initial_env_with_stdlib() else {
        return false;
    };
    if state.infer_program_with_env(&env, &program).is_err() {
        return false;
    }
    if state.resolve_constraints().is_err() {
        return false;
    }
    state.errors.is_empty()
}

/// `f` and `g` meet as list elements: each keeps its own names.
fn program(pairs: &str, call: &str) -> String {
    format!(
        "def f(x):\n    return x\n\
         def g(y):\n    return y\n\
         def outer():\n    fs = [f]\n    gs = [g]\n    both = {pairs}\n    \
         for h in fs:\n        {call}\n    return 0\n"
    )
}

/// Where nothing else in the unification differs.
#[test]
fn names_kept_through_an_exact_unification() {
    let pairs = "[(gs, 1), (fs, 2)]";
    assert!(
        checks(&program(pairs, "h(x=1)")),
        "`f` is called by its own name"
    );
    assert!(!checks(&program(pairs, "h(y=1)")), "`g`'s name isn't `f`'s");
}

/// Where another part of the same unification is inexact (a function
/// without `this` meets one with it): each pair unified is judged on
/// its own.
#[test]
fn names_kept_beside_an_inexact_arm() {
    let pairs = "[(fs, \"a\".upper), (gs, lambda: \"b\")]";
    assert!(
        checks(&program(pairs, "h(x=1)")),
        "`f` is called by its own name"
    );
    assert!(!checks(&program(pairs, "h(y=1)")), "`g`'s name isn't `f`'s");
}
