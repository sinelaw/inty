//! The Lean model on inty's own programs (ground rule 4 of
//! `lean/ROADMAP.md`): every program inty's unit tests check that lies in
//! the model's fragment, written in the wire format by `inty::model_wire`,
//! is checked and run by both, and by a JavaScript engine, and:
//!
//! - inty and the model must agree on accepting it, but for the
//!   disagreements `tests/model_corpus/known.txt` lists: each a program's
//!   wire line, after `#` lines giving the reason;
//! - where both accept it, at the same type (its head, as the model prints
//!   it);
//! - neither interpreter (the model's, inty's `dynamics`) gets stuck on a
//!   program its checker accepts, and the engine raises no error of its
//!   own (a `TypeError`, say) on one the model accepts;
//! - where the model accepts it at a type other than `undefined`, the
//!   model's interpreter, `dynamics` and the engine agree on its value where
//!   they finish.
//!
//! The corpus is made from what the unit tests check: with
//! `INTY_CORPUS_OUT` set, they write each program they scan to that file
//! (one record per program; records end in a line holding `\x1e`), and
//! this test, given that file as `INTY_CORPUS_RAW`, keeps the programs in
//! the fragment. It isn't checked in; CI makes it each run. The property
//! tests generate programs at random, so CI fixes their seed, and runs
//! ten times their usual cases for a wider corpus:
//!
//! ```text
//! PROPTEST_RNG_SEED=1 PROPTEST_CASES=2560 INTY_CORPUS_OUT=/tmp/raw.txt cargo test -p inty --lib
//! INTY_CORPUS_RAW=/tmp/raw.txt cargo test -p inty --test model_corpus
//! ```
//!
//! A `known.txt` entry this corpus hasn't (one another seed's programs
//! had) is reported, not failed; `INTY_CORPUS_PRUNE` drops such entries.
//!
//! Without `INTY_CORPUS_RAW` the test is skipped, unless
//! `INTY_REQUIRE_MODEL` is set, which fails it instead.
//!
//! The model is `lean/.lake/build/bin/inty-model` (`cd lean && lake build`),
//! or `INTY_LEAN_MODEL`; without it the test is skipped, unless
//! `INTY_REQUIRE_MODEL` is set (as CI does), which fails it instead. The
//! engine is `node` (or `INTY_NODE`), as in `tests/differential.rs`.

use inty::builtins::initial_env;
use inty::infer::InferState;
use inty::types::Type;
use std::path::PathBuf;
use std::process::Command;

mod oracle;
use oracle::*;

const SEPARATOR: &str = "\n\x1e\n";

fn corpus_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/model_corpus")
}

fn records(text: &str) -> Vec<String> {
    text.split(SEPARATOR)
        .map(|s| s.trim_end_matches('\n').to_string())
        .filter(|s| !s.trim().is_empty())
        .collect()
}

/// The program in the wire format, if it parses and is in the fragment.
fn lower(source: &str) -> Result<String, String> {
    let program = inty::frontends::javascript::parse_source(source).map_err(|e| e.to_string())?;
    inty::model_wire::lower_program(&program)
}

/// Everything that keeps the program out of the model; `None` if it
/// doesn't parse.
fn blockers(source: &str) -> Option<Vec<String>> {
    let program = inty::frontends::javascript::parse_source(source).ok()?;
    Some(inty::model_wire::blockers(&program))
}

/// inty's verdict on a program: whether it accepts it, as the CLI checks it,
/// at what type (the head of the type of its completion value, as the model
/// prints it), and what its interpreter (`dynamics`) makes of it.
/// A program the model runs with its builtins (`Math`'s functions,
/// `Boolean`) is checked with the standard library, which declares them, as
/// the CLI checks it.
fn inty_verdict(source: &str, builtins: bool) -> (Typing, Run) {
    let source = source.to_string();
    inty::worker::run_with_inference_stack("inty-corpus", move || {
        let Ok(program) = inty::frontends::javascript::parse_source(&source) else {
            return (Typing::Reject, Run::Unsupported);
        };
        let (env, mut state) = if builtins {
            inty::stdlib::initial_env_with_stdlib().expect("the standard library loads")
        } else {
            (initial_env(), InferState::new())
        };
        let typing = match state.infer_program(&env, &program) {
            Ok(ty) if state.take_errors().is_empty() && state.resolve_constraints().is_ok() => {
                // A recursive type, by its unfolding, as the model prints it.
                let mut ty = state.apply_subst(&ty);
                if let Type::Named(id, args) = &ty {
                    if let Some(unrolled) = state.unroll_named(*id, args) {
                        ty = unrolled;
                    }
                }
                Typing::Type(core_type(&ty))
            }
            _ => Typing::Reject,
        };
        let optional_reads = std::mem::take(&mut state.optional_reads);
        (typing, inty_run(&program, optional_reads))
    })
}

/// Whether a program is a module that exports.
fn exports(source: &str) -> bool {
    inty::frontends::javascript::parse_source(source).is_ok_and(|p| {
        p.statements
            .iter()
            .any(|s| matches!(s, inty::ast::Stmt::Export { .. }))
    })
}

/// `known.txt` without the disagreements not in the corpus (`wires`), nor
/// the reasons left with none.
fn prune_known(text: &str, wires: &[String]) -> String {
    let mut out = String::new();
    // A reason's comment lines, held until one of its entries is kept.
    let mut reason = String::new();
    for line in text.lines() {
        if line.starts_with('#') {
            reason.push_str(line);
            reason.push('\n');
        } else if line.trim().is_empty() {
            if reason.is_empty() && !out.ends_with("\n\n") && !out.is_empty() {
                out.push('\n');
            }
        } else if wires.iter().any(|w| w == line) {
            if !reason.is_empty() {
                if !out.is_empty() && !out.ends_with("\n\n") {
                    out.push('\n');
                }
                out.push_str(&reason);
                reason.clear();
            }
            out.push_str(line);
            out.push('\n');
        }
    }
    // (The file's own header, two lines before the first reason, is kept
    // whatever happens to that reason.)
    out
}

/// The model's verdicts (its inference's and its interpreter's), in one
/// process.
fn model_verdicts(model: &PathBuf, wires: &[String]) -> Vec<(Typing, Run)> {
    let input: String = wires.iter().map(|w| format!("{w}\n")).collect();
    run_lines(Command::new(model), "inty-model", input, wires.len())
        .iter()
        .map(|l| parse_model_line(l))
        .collect()
}

/// What fails the test beside a disagreement on accepting a program: the
/// soundness of each interpreter on what its checker accepts, the types,
/// and the values where they are compared.
const FAILING: [&str; 7] = [
    "type differs",
    "model accepts, its interpreter gets stuck",
    "inty accepts, dynamics gets stuck",
    "model accepts, the engine raises an error",
    "value differs from dynamics",
    "value differs from the engine",
    "an interpreter disagrees on getting stuck",
];

/// The programs in the fragment that the model can't check in reasonable
/// time and memory, from `tests/model_corpus/too_big.txt`: each a
/// program's wire line, after `#` lines giving the reason. The model
/// writes types out as trees where inty shares them, so a type that
/// doubles at each step (`pair(pair(…))`) is exponential in the model
/// alone. Regenerating the corpus leaves them out.
fn too_big() -> Vec<String> {
    std::fs::read_to_string(corpus_dir().join("too_big.txt"))
        .unwrap_or_default()
        .lines()
        .filter(|l| !l.starts_with('#') && !l.trim().is_empty())
        .map(str::to_string)
        .collect()
}

#[test]
fn the_model_agrees_with_inty_on_its_own_programs() {
    let Some(raw) = std::env::var_os("INTY_CORPUS_RAW") else {
        assert!(
            std::env::var_os("INTY_REQUIRE_MODEL").is_none(),
            "no corpus (INTY_CORPUS_RAW), and INTY_REQUIRE_MODEL is set"
        );
        eprintln!(
            "skipping: no corpus (INTY_CORPUS_OUT=/tmp/raw.txt cargo test -p inty --lib, \
             then INTY_CORPUS_RAW=/tmp/raw.txt)"
        );
        return;
    };
    let Some(model) = model_path() else {
        assert!(
            std::env::var_os("INTY_REQUIRE_MODEL").is_none(),
            "no inty-model, and INTY_REQUIRE_MODEL is set"
        );
        eprintln!("skipping: no inty-model (cd lean && lake build)");
        return;
    };
    // The programs the unit tests checked, each once, kept if in the
    // fragment, with their wire lines.
    let mut seen = std::collections::BTreeSet::new();
    // Each reason: the programs it keeps out, and those it alone keeps
    // out (what handling it would bring in).
    let mut why_not: std::collections::BTreeMap<String, (usize, usize)> = Default::default();
    let mut left_out = 0;
    let too_big = too_big();
    let mut programs = Vec::new();
    let mut wires = Vec::new();
    for s in records(&std::fs::read_to_string(raw).unwrap()) {
        if !seen.insert(s.clone()) {
            continue;
        }
        let reasons = match lower(&s) {
            Ok(wire) if too_big.contains(&wire) => vec!["too big for the model".into()],
            Ok(wire) => {
                programs.push(s);
                wires.push(wire);
                continue;
            }
            Err(why) => blockers(&s).unwrap_or_else(|| vec![why]),
        };
        // (Names and labels apart.)
        let reasons: std::collections::BTreeSet<String> = reasons
            .iter()
            .map(|why| why.split('`').step_by(2).collect::<Vec<_>>().join("`…`"))
            .collect();
        left_out += 1;
        for why in &reasons {
            let e = why_not.entry(why.clone()).or_default();
            e.0 += 1;
            if reasons.len() == 1 {
                e.1 += 1;
            }
        }
    }
    let mut why_not: Vec<_> = why_not.into_iter().collect();
    why_not.sort_by_key(|(_, (n, _))| std::cmp::Reverse(*n));
    eprintln!(
        "{left_out} programs left out of the fragment; for each reason, the programs it \
         keeps out, and those it alone keeps out (a reason that stops the lowering hides \
         any after it, `inty::model_wire::blockers`):"
    );
    for (why, (n, alone)) in why_not.iter().take(40) {
        eprintln!("  {n:5}  {alone:5}  {why}");
    }
    let known_text = std::fs::read_to_string(corpus_dir().join("known.txt")).unwrap_or_default();
    let known: Vec<&str> = known_text
        .lines()
        .filter(|l| !l.starts_with('#') && !l.trim().is_empty())
        .collect();
    let model = model_verdicts(&model, &wires);
    let inty: Vec<(Typing, Run)> = programs
        .iter()
        .zip(&wires)
        .map(|(s, w)| {
            let (typing, run) = inty_verdict(s, w.starts_with("(builtins "));
            // `dynamics` runs an `async` function's body at once and has no
            // promises: the model and the engine run its jobs.
            (
                typing,
                if w.contains("(async ") {
                    Run::Unsupported
                } else {
                    run
                },
            )
        })
        .collect();
    let engine = run_engine(&programs);
    let mut agree = 0;
    let mut excused = 0;
    let mut failures = Vec::new();
    let mut counts: std::collections::BTreeMap<&str, usize> = Default::default();
    let mut mismatches = Vec::new();
    // A known disagreement must still be one.
    let mut stale: Vec<&str> = known.clone();
    for (n, ((source, wire), (mt, mr))) in programs.iter().zip(&wires).zip(&model).enumerate() {
        let (it, ir) = &inty[n];
        let i = *it != Typing::Reject;
        let m = *mt != Typing::Reject;
        // (The engine runs each program as a script, where an `export` is a
        // syntax error; a module has no completion value to compare.)
        let er = engine.as_ref().map(|e| &e[n]).filter(|_| !exports(source));
        let mut note = |what: &'static str| {
            *counts.entry(what).or_default() += 1;
            if FAILING.iter().any(|f| what == *f) {
                mismatches.push(format!(
                    "{what}: the model {mt:?}, {mr:?}; inty {it:?}, {ir:?}; the engine {er:?}\n  js:   {source}\n  wire: {wire}"
                ));
            }
        };
        if let (Typing::Type(a), Typing::Type(b)) = (it, mt) {
            note(if a == b { "same type" } else { "type differs" });
        }
        if m && matches!(mr, Run::Stuck(_)) {
            note("model accepts, its interpreter gets stuck");
        }
        // A program with declared globals (`(declared …)`): the model checks
        // it without running it; `dynamics`, and the engine where it isn't a
        // browser, may lack the global (`JSON`, `document`).
        let declared = wire.contains("(declared ");
        let lacks_global =
            |r: &Run| matches!(r, Run::Stuck(s) if s == "undefinedVariable") && declared;
        if i && lacks_global(ir) {
            note("dynamics lacks a declared global");
        } else if i && matches!(ir, Run::Stuck(_)) {
            note("inty accepts, dynamics gets stuck");
        }
        // The values are compared where the program has a type other than
        // `undefined`: the front end writes a program that ends in a
        // statement as the statement then `undefined`, where JavaScript's
        // completion value is the statement's.
        let valued = matches!(mt, Typing::Type(t) if t != "undefined");
        match (mr, ir) {
            (Run::Value(a), Run::Value(b)) if valued => note(if a == b {
                "same value as dynamics"
            } else {
                "value differs from dynamics"
            }),
            (Run::Stuck(_), Run::Stuck(_)) => note("both stuck"),
            (Run::Stuck(_), Run::Value(_)) | (Run::Value(_), Run::Stuck(_)) if valued => {
                note("an interpreter disagrees on getting stuck")
            }
            _ => note("runs not compared with dynamics"),
        }
        if let Some(er) = er {
            if declared && matches!(er, Run::NativeError(e) if e == "ReferenceError") {
                note("the engine lacks a declared global");
            } else if m && matches!(er, Run::NativeError(_)) {
                note("model accepts, the engine raises an error");
            }
            match (mr, er) {
                (Run::Value(a), Run::Value(b)) if valued => note(if a == b {
                    "same value as the engine"
                } else {
                    "value differs from the engine"
                }),
                _ => note("runs not compared with the engine"),
            }
        }
        if i == m {
            agree += 1;
        } else if known.contains(&wire.as_str()) {
            stale.retain(|k| *k != wire.as_str());
            excused += 1;
        } else {
            failures.push(format!(
                "inty {}, the model {}:\n  js:   {source}\n  wire: {wire}",
                if i { "accepts" } else { "rejects" },
                if m { "accepts" } else { "rejects" },
            ));
        }
    }
    eprintln!(
        "{} programs: {agree} agree, {excused} known disagreements, {} new",
        programs.len(),
        failures.len()
    );
    for (what, n) in &counts {
        eprintln!("  {n:5}  {what}");
    }
    failures.extend(mismatches);
    // (One the unit tests didn't check this time, as some generate their
    // programs at random, isn't stale.)
    let absent = stale
        .iter()
        .filter(|k| !wires.iter().any(|w| w == *k))
        .count();
    if absent > 0 {
        eprintln!("  {absent:5}  known disagreements not in this corpus");
        // `INTY_CORPUS_PRUNE`: drop them from known.txt, and each reason
        // left with none.
        if std::env::var_os("INTY_CORPUS_PRUNE").is_some() {
            std::fs::write(
                corpus_dir().join("known.txt"),
                prune_known(&known_text, &wires),
            )
            .unwrap();
        }
    }
    for k in stale.into_iter().filter(|k| wires.iter().any(|w| w == k)) {
        failures.push(format!(
            "known.txt lists a program inty and the model now agree on:\n  wire: {k}"
        ));
    }
    assert!(
        failures.is_empty(),
        "{} disagreements:\n\n{}",
        failures.len(),
        failures.join("\n\n")
    );
}
