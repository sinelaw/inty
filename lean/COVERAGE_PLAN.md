# Plan: covering more of inty in the Lean model

This plan comes from an audit that trusted none of the existing docs. It
rebuilt the model, checked the proofs independently, ran the differential
tests on fresh seeds, and measured which of inty's own programs the model
can't express. The measurements are below, with how to reproduce them.
[ROADMAP.md](ROADMAP.md) lists features. This plan ranks them by what
they cost and what they unlock.

## Where things stand (audited)

What holds:

- `lake build` checks all 59 modules, with warnings as errors.
- There is no `sorry`, `axiom`, `admit`, `native_decide` or
  `implemented_by` in the proofs. `partial def` appears only in the wire
  parser (`Wire.lean`) and `Main.lean`.
- An independent `#print axioms` shows the headline theorems use only
  `propext`, `Classical.choice` and `Quot.sound`.
- The proofs depend on the semantics. Making `minus` get stuck on
  `a > 1000` breaks `Soundness.lean` at line 1093.
- The theorems are about the model, not about inty's Rust checker or
  JavaScript. The link to those is the differential tests and nothing else.

What doesn't hold:

1. **CI's random differential test uses one fixed seed.** It passes with
   3,000 programs on the default seed. Two fresh runs of 30,000 programs
   (seeds `424242` and `987654321`) each fail, with 8 and 7 unexplained
   accept/reject disagreements between inty and the model. None is a
   soundness failure. Note that `INTY_DIFF_SEED` is parsed as decimal: a
   hex value falls back to the default seed without saying so.
2. **The corpus can't be regenerated.** The documented
   `INTY_CORPUS_RAW` procedure panics in `model_wire.rs:659`
   (`assertion failed: n <= later`) on four of the current unit-test
   programs.
3. **The model covers about half of inty's own test programs.** Of 4,554
   distinct programs the unit tests check, 2,334 lower into the model's
   fragment, 28 don't parse on their own and 4 panic the lowering.
4. **Out-of-bounds reads.** inty and the model stop with a "fault".
   JavaScript reads `undefined` and goes on, and can then throw: a
   generated program the model accepts raises a `TypeError` in Node, and
   the harness excuses it. "Never stuck" is a guarantee up to faults.
5. **Strings are sequences of Unicode characters**, not UTF-16 code units,
   so `length`, indexing, `indexOf` and `charCodeAt` differ from
   JavaScript outside the Basic Multilingual Plane.

A soundness bug found while measuring, in a feature the model leaves out:

```js
let s;
const n = s.length;   // inty: `n: Number`, "All checks passed"
s = "abc";
```

Node throws `TypeError: Cannot read properties of undefined (reading
'length')`. inty types `let x;` by its later assignments and doesn't check
that a read comes after one.

## The goal, and the plan toward it

The goal is machine-checked proofs for the whole of inty's language, not
wider testing. Steps 0 and Tier 1 below widened what the model is
*tested* against; from here on, each step adds theory to the Lean
model: a typing rule, its semantics, and its cases in soundness and
inference.

inty's language stays as it is. Measured on Rosadore (123 source files)
and Fresh (93), JavaScript that inty is meant to check uses forward
references and `let x;` throughout: a function using one declared
further down, past other statements (37% and 13% of files), a function
reading a `let`/`const` declared below it (17%, 18%), and `let x;`,
mostly assigned in a `try` (12%, 10%). A rule of "declared before used"
would reject them, so the model grows to cover them in steps instead,
cheapest first.

1. **Source-order blocks, the strict rule** (next). The model takes
   the programs that keep to "declared before used, `let` initialised",
   and leaves the rest out, measured by the blocker tally; inty itself
   is unchanged.
   - A binding is read only after its declaration, as the model's
     scoping already is.
   - A run of adjacent function declarations is one recursive group:
     a `letrec` typing rule, monomorphic inside the group and generalised
     after, as in Hindley–Milner. Its closures are made together, before
     any code runs, so the semantics gains no new state and the heap
     invariant is unchanged. It replaces model_wire's encoding of a group
     as a function returning a record of its members, an unverified
     rewrite.
   - `let x;` stays out: modelling it needs cells that can be
     uninitialised.
   - Its soundness case, its inference case proved sound and complete,
     pinned statements, the differential generator and the corpus.
   - Done, part 1: the rule and its soundness. `Expr.letrec fs e`: the
     functions `fs` (each a `func`), then `e`, with `var j` the group's
     function `j` in each and in `e`. `run` makes the closures at once,
     each over all of their cells (`recEnv`, `recClosure`), so the heap
     never holds a cell that isn't a value. `HasTypeS.letrec` types the
     functions where the group is monomorphic (its schemes `ss` opened at
     fresh variables, cofinitely) and `e` where it has `ss`; the schemes
     quantify the same variables under the same constraints, and a group
     that generalises anything is never assigned to. Soundness: a
     function's closure has its scheme at each instance
     (`letrec_closure_sound`): the instance's typing, substituted from the
     opened one, is moved to the context where the group is generalised
     (`HasTypeS.weaken`, now for any system, since soundness is proved in
     the wide one), which is the context the group's cells have in the
     world, and `closure_sound` does the rest. The rule's cases in
     substitution, rigid substitution, label weakening, weakening, the
     cut, the wide translation and `noClock` are proved.
   - Done, part 2: inference, proved sound. Each function's type is a
     fresh variable the functions see; they are inferred together
     (`inferArgs`), each unified with its variable, the constraints on
     known types decided, and the group generalised as one
     (`groupSchemes`: the variables of all its types at once, each
     scheme over the same variables and constraints), unless something
     assigns to a function of it (`Expr.groupGeneralises`). Each must be
     a function expression (`Expr.isFunc`). Soundness renames the
     generalised variables to a fresh block, as for `let`; the freshness
     invariants (`InferInv`) hold.
   - Done, part 3: completeness. The typing's functions are typed at the
     group's schemes opened at fresh variables, which inference's fresh
     block stands for (`Subst.block`); inference finds the functions'
     types (`inferArgs_complete`), unifies each with its variable and
     decides the constraints it can. A group's schemes are its tuple's
     (`tupleScheme`, `groupSchemes_letScheme`), generalised as a `let` of
     the tuple is, so `letScheme_complete` (now for any choice of whether
     to generalise, `letScheme_complete_gen`) shows the tuple at least as
     general as the typing's, and so each scheme is (`Generalizes.tuple`);
     the rest's typing moves to them. Completeness (`infer_complete`,
     `Expr.monoAnn`; `infer_complete_polyOK`) now covers programs with
     groups.
   - Done, part 4: model_wire writes a group of mutually recursive
     function declarations as the model's `letrec` (`(letrec f₀ … e)` on
     the wire), not as a function returning a record of them; a function
     of a group may now use `this`, as any function may. The differential
     generator makes groups (`Core::LetRec`), printed as function
     declarations, typed (each function at one type, now and then calling
     one of the group's) and not; over six seeds of 3,000 programs, 15 to
     32 programs with a group are accepted by both and none disagree but
     for known reasons. Nine corpus programs lower to a group; all agree.
   - Done: `for … of` over an array, a construct of the model's
     (`Expr.forOf`), its soundness, inference, inference's soundness and
     completeness proved. `ofLoop` runs the body once per element, the
     element in a new cell each time (a closure in the body sees its own),
     reading the array afresh at each step as JavaScript's array iterator
     does, a tick per iteration as `while` takes; the rule types the
     iterated value as an array whose element the body sees. The
     interpreter iterates a string by code points too, but the rules type
     only an array (an `Iterable` constraint is a gap, GAPS.md).
     model_wire writes `for (const x of e)` and `for (let x of e)`; the
     differential generator makes such loops. The regenerated corpus has
     9,040 programs (2,193 more), all agreeing but two string loops. Found
     with it, and fixed in inty: an array literal where an iterable is
     expected didn't fix the parameter, so a call's result went unchecked
     (a soundness bug), and `dynamics` iterated a copy of the array.
   - Done: `Math`'s functions of numbers as builtins (`Num1`: `abs`,
     `floor`, `ceil`, `round`, `trunc`, `sign`, `sqrt`; `Num2`: `max`,
     `min` of two arguments) and `Math.PI` as a literal, each typed number
     to number, its case in the logical relation proved
     (`Prim.num1_sound`, `Prim.num2_sound`). `round`, `sign`, `max` and
     `min` follow ECMAScript on NaN and ±0; 16,667 cases agree with Node.
     `Math.pow` stays out: V8's differs from C's in the last bit. The
     `dynamics` interpreter gained `Math` and `Boolean`, and the corpus
     types a program using builtins with inty's standard library. The
     regenerated corpus has 15,297 programs, all agreeing but for known
     reasons.
   - Done: template literals. A template literal is its parts joined in
     turn by a new operator, `strcat`, of a string and a value of a type
     in a new class, `Stringable` (a primitive's type; inty's also takes
     arrays and objects declaring a `toString()`, GAPS.md). Its soundness,
     inference, inference's soundness and completeness are proved. A
     number is written as JavaScript writes it (`Float.jsToString`: the
     shortest decimal that reads back as it, exact, from its bits), which
     agrees with Node on 30,000 numbers. model_wire lowers template
     literals; the differential generator makes them. Found on the way and
     fixed in inty: a value converted to a string wasn't required to
     convert (`` `${{ toString: 1 }}` `` passed and threw a `TypeError`: the
     new `Stringable` class), a substitution holding braces (`` `${ {a:
     1}.a }` ``) didn't parse, and `dynamics` wrote an object in a template
     as `<object @1>`. The regenerated corpus has 17,420 programs, all
     agreeing but for known reasons.
   - Done: definitions out of order. A run of definitions, consecutive
     statements that make a function and run nothing (a function
     declaration, or a `const` of a function literal), is lowered in the
     order of what its functions mention, a group that mention each other
     as the model's `letrec`: ML's `let rec` over function values, in
     Haskell's dependency order, as inty generalises a block's strongly
     connected components. No proof changes. Moving a definition within its
     run can't be seen in JavaScript: nothing runs there, so nothing reads
     the names before they're made, and a function's creation runs no
     code. A use that something runs before the definition (`f(); const g
     = …;` with `f` calling `g`, a `ReferenceError`) leaves no order, and
     stays out, as inty rejects it. The argument is in the lowering, not
     yet in Lean: proving the move needs the uninitialised cells of `let
     x;`. "Used before its declaration" keeps 25 programs out, from 198;
     the regenerated corpus has 19,696, all agreeing but for known reasons,
     its runs compared with Node.
   - Done: declared globals. A global the program uses that inty's
     standard library declares (`core.d.js`, `dom.d.js`) and the model
     has no definition of is a typed assumption of its declared type, the
     wire's `(declared k (n T)… e)`, past the builtins: the program is
     typed, not run. `inferIn_declared_never_stuck` (pinned) says what
     holds: the program never gets stuck in any environment whose values
     have the declared types, so the guarantee holds as far as the library
     does what its declarations say, which is what inty trusts too. A
     method of a declared object (`JSON.parse(s)`) is an assumption of its
     own, the function bound to the object, as JavaScript calls it (its
     `this` is the object), so no declaration needs a `this` type. No new
     proof: `run_sound` is already over any context. The model's natives
     (`Math`, the iteration builtins) stay, as evidence that those
     declarations are right and for running programs against Node; no more
     are planned. Only 14 corpus programs use a declared global (most
     unbound names are inty's tests of an undefined variable). What keeps
     the rest out was the declarations' type forms: a scheme with a
     constraint (`String` and `Number`'s `where Stringable T`), a callable
     record (`String`, `Array`), optional parameters (`Math.min`).
   - Done: declared calls. A declared scheme carries its constraints (the
     wire's `(n T (where (stringable T)))`). A call of a declared global,
     `String(x)`, a method of a declared object, and `new` of a declared
     constructor are each a typed assumption of their own, the call at its
     number of arguments, of the declared signature at that arity (the
     optional parameters it passes required, the others dropped, as
     JavaScript passes nothing for them). So neither callable records nor
     optional parameters are needed in the model for the library; a
     declared callable used as a value, not called, still is. What the
     model's types lack keeps the rest out: typed arrays (9 programs),
     promises, and `Array.from`'s `Iterable` constraint. The corpus has
     26,194 programs, all agreeing but for known reasons.
   - Done: `let x;`, soundly. inty typed it as its assignments' type and
     took a read in a function run later to follow an assignment, which
     an importer can break (`let s; export function init() { s = "a"; }
     export function get() { return s.length; }` passed and threw). Now
     a read that may come before an assignment has the binding's type or
     `undefined`, and one on paths that all assign first has the
     binding's type: an assignment stores one, so it never holds
     `undefined` again, whatever runs in between. In the model, `let x;`
     is a cell of an optional type `τ?` holding `undefined` (`letOpt`),
     and an assignment to it stores a `τ` where a `τ?` is held
     (`assignOpt`): soundness, inference, and inference's soundness and
     completeness proved; no uninitialised cells were needed, as the cell
     always holds a value of its type. The lowering writes a read that
     surely follows an assignment as a test that can't fail (`unwrap`).
     The one-way argument (once a `τ`, always a `τ`) is what makes the
     narrowing sound; it is in the pass, not yet proved in Lean. The
     corpus has 34,870 programs, all agreeing but for known reasons.
   - Done: optional fields, `{x?: T}`, proved. inty gives an optional
     field a presence variable, which an annotated function's callers
     decide (present, or absent: `f({})` and `f({x: 1})` both pass), and
     reads one whose presence is still a variable as `T | Undefined`. The
     model has the same: an annotation quantifies the presence (a
     variable, rigid in the function), and `getOpt e l` reads a field at
     any presence, `OptProp l τ p σ`, as `σ?`, giving `undefined` where
     the object hasn't the property. The read needs its own form because
     its instance must hold at every presence (a rigid one is instantiated
     to `pre` or `abs` in the soundness proof), and one rule giving both
     `σ` and `σ?` at `pre` would cost principal types. A second change was
     needed for `f({})`: a literal's missing labels were absent at one
     type, `undefined`, which a `{x?: Number}` can't meet; inty ignores
     an absent field's type. Now a literal's absent labels are absent at
     any types (`objSlotsF`; inference gives each a fresh variable), for
     checked literals too. Soundness, inference, and inference's
     soundness and completeness are proved; no sorry. model_wire writes
     the presence as the annotation's last quantified variables, and
     writes a read as `getopt` where inty's inference read the field at a
     variable presence (`InferState::optional_reads`, which `dynamics`
     also follows, giving `undefined` there as JavaScript does). The
     differential test generates such functions and calls; the 12 corpus
     programs the optional field kept out now agree. The corpus has
     37,022 programs, all agreeing but for known reasons.
   - Done: optional parameters (defaults), proved. inty's own rule
     depends on order (a call with fewer arguments of a callee whose type
     isn't known yet fails there), so the model's is a call that knows the
     callee's arity: `appOpt r n f args`, of a function of `n` parameters
     the last `n - r` optional, each a `σ?`; a parameter left out gets
     `undefined`, as in JavaScript, and the body's default takes it apart.
     No new types or closures were needed. Soundness, inference, and
     inference's soundness and completeness are proved; no sorry.
     model_wire writes a function's default (which inty's parser keeps as
     a dead `if (false) { b = d; }`, there only to type `b`) as `b` taken
     apart with `d` for nothing, and a call by the function's name as
     `appopt`; the function as a value, which inty takes at any number of
     arguments, stays out. `dynamics` now applies defaults as JavaScript
     does (it never ran them). The differential test generates such
     functions and calls; the corpus has few (4 of 26,818 programs).
   - Done, classes step 1 (lowering only): a class, which inty's parser
     makes a factory function of (its fields set into locals, then an
     object literal of them and its methods), is lowered to the model's
     constructor of its instance, `(ctor n (class …))`, already proved:
     fields in order, each seeing the ones before it (an annotated one
     checked against its annotation), arrow fields, and methods and
     getters on the prototype. Called without `new` it is rejected, as
     JavaScript throws. A class keeps its place (inty types it where it
     stands), so hoisting leaves it. Left out: a constructor doing more
     than set fields, a field set twice, `extends`, and TypeScript's
     syntax (`private`, `x: T` in a class body), which the parser now
     records (`Program::typescript_syntax`) as no engine runs it. 22 of the
     corpus's 54 class programs are in; inty's nominal classes make
     `[new A(), new B()]` a known disagreement, and a class whose instance
     type contains itself is too big for the model's structural inference.
     Step 2 is a brand type in the model; step 3, `extends` of a declared
     base.
   - Done, classes step 2, without a brand type. Looking closer, the
     model needs none. Soundness doesn't: a nominal type only rejects more
     than its record, which the model proves sound. Recursion doesn't: the
     model's types are equi-recursive, and its inference already solves a
     type containing itself (`(x) => x(x)` types, and so does a class
     whose instance holds a function giving a new one). So model_wire gives
     each class's instance a method only that class has, on its prototype,
     which makes its record no other class's, nor a record type's or a
     literal's, as inty's brand does (`[new A(), new B()]`, an instance
     where `{n: Number}` is expected, and an array of an instance and a
     literal are rejected by both), while a function reading `o.n` takes
     either, and a spread, copying no prototype member, isn't an instance.
     The differential test's classes get the same method. One recursive
     class stays in too_big.txt: each use of its type costs the model's
     unifier, which compares recursive types by their subterm graphs,
     several times the last.
   - Done: destructuring and array spread. inty's parser desugars
     destructuring into reads the model already has (object patterns,
     array patterns, parameters' patterns, defaults); what was left out
     was the rest element, `const [h, ...rest] = xs`, now `xs.slice(1)`
     (the model's native), and array spread, `[a, ...b, c]`, now the
     elements joined left to right by a new native, an array's `concat`
     of an array (`Prim.arrConcat`, its type `(τ[]) → τ[]`, proved: a new
     cell of the receiver's cell's type holding both's elements). A
     leading spread joins onto `[]`, so spreading a string (an iterable
     inty takes) has no array type in the model (known.txt). The object
     rest pattern stays out (an object less some keys). The differential
     test generates array spreads; its seed shift found a debug-only panic
     in inty (a link check not taking `Null | Null` as `Null`, after the
     `Null | a` fix of this branch), fixed.
   - Not done, on purpose: tuples. For soundness they are records with
     integer labels (inty takes only literal-index reads and writes of
     them), so lowering would add no theory, and neither codebase measured
     annotates one (lean/GAPS.md).
   - Not done, on purpose: classes step 3, a checked class extending a
     base declared without a body. JavaScript adds the subclass's members
     to the object the base's constructor made, a change of that cell's
     type the model's growing worlds can't state (a strong update); a copy
     would be another object. One corpus program and no code in the two
     codebases measured has one (lean/GAPS.md). Of the 7 corpus programs
     with `extends`, 4 have it only in a declaration (`/** class Sub
     extends Base { … } */ class Sub;`); a program's own declarations as
     typed assumptions, as the standard library's are, would bring those
     in, without a typing rule of their own.
   - The corpus is no longer checked in (it had grown to 5 MB, most of a
     pull request's diff). CI makes it each run from the programs the unit
     tests check, with the property tests' seed fixed so it is the same
     each run, at ten times their usual cases: 20,348 programs in the
     fragment, all agreeing but for known reasons. The 37,022 of the
     checked-in file were many random runs added up; `known.txt` keeps
     the entries this corpus has.
2. **Dependency-ordered generalisation**: a block's bindings generalised
   in the order of their strongly connected components, as inty does
   (`docs/scc-inference.md`), so a function may use one declared further
   down. This is where the cost is: typing order then differs from
   evaluation order, and inference completeness must cover it. With it,
   uninitialised cells (reading one a documented fault, as an
   out-of-bounds read is) for a function reading a later `let`/`const`,
   and for `let x;`.
3. **The remaining gaps**, each a model change, ordered by the programs
   they bring in: builtins whose methods take a function (`map`,
   `filter`); an `Inject` instance from a case's record into a tagged
   variant (deferred: it costs inference completeness until a decision can
   wait on a record's tag; recorded in GAPS.md); an object literal checked against `T | Null` (found with
   recursive aliases, below); nominal classes; iteration.
   - Done: recursive aliases. The wire format has `(mu i T₀ …)` and
     `(self j)`, parsed into the model's `Ty.mu` (no proof changed: the
     model had recursive types). model_wire writes a recursive alias as a
     system with an equation for each alias instance it reaches, each the
     alias's body at its arguments as inty unrolls it
     (`unroll_named_literal`), and sees through it to a variant or a sum
     for a test. No recursive alias keeps a program out now, but a
     quantified variable through one (the model's would be free, not the
     scheme's). Found with them: an object literal checked against
     `T | Null` isn't checked field by field, so `next: {v: 2, next:
     null}` against `next: L | Null` is rejected, recursion or not (`const
     o: {v: Number, w: Number | Null} | Null = {v: 1, w: null}`).
   - Done: an object literal checked against `T | Null` (or `T |
     Undefined`). `ObjCase`, what a literal is checked against, has two
     more rules, `maybeSelf` and `maybeVariant`: in `σ | z`, `σ` itself or
     the case of the variant `σ` the literal's tag picks, as inty checks
     a literal against such an annotation. Each comes with its cases in
     soundness (`V_objCase`, by `V_maybe`), in substitution, rigid
     substitution and label weakening, in inference (`objTarget` looks
     through the sum, proved sound) and in completeness (an injection of
     a record into `σ | z` is `injectSome`, so the record is `σ`:
     `EntailsS.inject_maybe`). The pinned statements restate both rules.
     `const o: {v: Number, w: Number | Null} | Null = {v: 1, w: null}` and
     a recursive list's `next: {v: 2, next: null}` are typed; a literal
     with a field of the wrong type is still rejected.
   - Done: `map`, the first builtin that calls back. Its native
     (`Prim.arrMap`) is run by `call` through `mapLoop`, in the
     interpreter's recursion, a tick per callback, with the clock lemmas
     extended. It is a builtin, `map : <a, b>(a[], (a) => b) => b[]` in
     `builtinCtx`, proved sound by `Prim.arrMap_sound` (the callback's own
     `V_fn` carried through the elements, the result a new array cell), so
     typing and inference are unchanged and `inferIn_builtins_never_stuck`
     covers programs using it. model_wire writes `xs.map(f)` as the
     builtin applied to `xs` and `f`, and such a program `(builtins …)`, the
     only kind the wire verdict checks and runs with the builtins in
     scope; it leaves out a callback of other than one parameter and a
     program with a `map` of its own. inty's `dynamics` gained `map` too,
     which the corpus test runs.
   - Done: `filter`, `find`, `some`, `every`, `forEach`. `Prim.arrMap`
     became `Prim.arrIter k`, an iteration of the kind `k`, run by one
     loop, `iterLoop`: the kind says where it stops (`find` and `some` at
     the first truthy result, `every` at the first falsy one, as
     JavaScript does), what it keeps, and what it gives. One proof,
     `Prim.arrIter_sound`, covers the six, at the types inty gives them
     (the tests' callbacks give a `Boolean`, `forEach`'s `undefined`).
     They are builtins 2 to 7; inty's `dynamics` has them too.
4. **Linking the proofs to inty itself** (a separate track): the proofs
   are about the model, which inty's checker and model_wire are only
   tested against. A first link: inty runs the proved-sound Lean
   inference on each program it accepts in the fragment, so that program
   carries a machine-checked guarantee; model_wire and Lean's compiler
   stay trusted.

Throughout, soundness comes first, and a feature's inference
completeness may follow it, recorded in GAPS.md until it lands.

## What keeps programs out

2,261 of the programs inty's unit tests check are outside the model's
fragment. `inty::model_wire::blockers` lists every reason a program is
out, not just the first, so each row gives two counts: the programs the
reason keeps out, and the programs it alone keeps out, which handling it
would bring in. A reason that stops the lowering (an import, `switch`,
`for…of`, …) hides any after it, so for those the first count is a
lower bound.

| Blocker | Keeps out | Alone | Tier |
|---|---|---|---|
| A type alias | 795 | 736 | 1 (2 for recursive aliases' wire syntax) |
| A property read that no object of the program defines | 533 | 371 | 1 for labels nothing has (most of them); 2/3 for builtin methods |
| A builtin name (`Math`, `JSON`, `Array`, `Int32Array`, declared globals) | 259 | 135 | 2/3 |
| A name used before its declaration | 220 | 165 | 3 |
| An annotated function | 144 | 63 | 1 |
| A declaration without an initialiser | 128 | 56 | 3 |
| An import | 117 | 111 | 1 (harness) |
| `return` or `this` outside a function | 68 | 53 | 1 (harness) |
| `for…of`, `switch`, `do…while`, `for…in`, `?.` | 51 | 31 | 1/2 |
| A class | 46 | 7 | 3 |
| Bitwise and shift operators, `++`/`--`, unary `+`, `==`/`!=` | ~85 | ~45 | 2 |
| Template literals, regexes, array spread, optional parameters | ~40 | ~30 | 2 |

### Reproducing the counts

```sh
cd lean && lake build && cd ..
# Every program the unit tests check, one record per program, at the
# seed and the number of property-test cases CI uses:
PROPTEST_RNG_SEED=1 PROPTEST_CASES=2560 INTY_CORPUS_OUT=/tmp/raw.txt cargo test -p inty --lib
# The corpus test on them; prints the tally above:
INTY_CORPUS_RAW=/tmp/raw.txt cargo test -p inty --test model_corpus -- --nocapture
```

## Step 0: the harness, before any new feature

Coverage is only worth adding if the tests can show whether it agrees with
inty and Node.

1. Fix the panic at `model_wire.rs:659`, and regenerate the corpus from
   the current unit tests.
2. Run the random differential test on fresh seeds: a scheduled CI job
   seeded from the run number, which prints the seed on failure. Parse
   `INTY_DIFF_SEED` as hex too, or reject what it can't parse. Triage the
   15 disagreements above: each is a fix in inty, a fix in the model, or
   a documented entry in `known_divergence`.
3. Make `model_wire` report every blocker of a program, not just the
   first, and check in the tally script. Then rank features by the
   programs they would actually unlock.
4. With each feature, extend the generator in `tests/differential.rs`. A
   feature the generator never produces is proved about the model but
   never compared with inty or Node.

### Progress

- Done: the lowering panic is fixed and the corpus regenerated (5,749
  programs). One program, a type that doubles at each call, is too big
  for the model, which writes types out as trees; `too_big.txt` lists it.
  Ten new disagreements went into `known.txt`, all the model being
  stricter.
- Done: `INTY_DIFF_SEED` takes hex, and a `fresh-seed` CI job runs
  nightly.
- Done: the 15 disagreements are triaged. Each now has a reason in
  `known_divergence`, and both seeds pass:
  - 8: a function that reads `this`, given a plain function type through
    an object's field. This is an existing reason that the classifier
    missed, because inty's error there doesn't mention `this` (`expected
    '() => Undefined', found '() => a'`), a poor message in its own right.
  - 3: **an inty bug.** A branch of exactly `null` makes an optional of
    the other branch's type. Where that type is still a variable,
    `Null | a` doesn't unify with `Null`, so inty rejects correct programs:
    `function f(a) { const x = false ? a : null; /** const y: Null */
    const y = x; return y; }`.
  - 2: **a model weakness.** `[][0]` has a type variable nothing fixes.
    The model leaves `Testable a` on it, and `a` injected into a function
    type, which no type meets together, and accepts the program as it
    does any constraint on a variable. Only the out-of-bounds fault keeps
    this sound. Node runs on with `undefined`, and one of the two raises a
    `TypeError`. A fix: reject a variable's constraints when no type meets
    them all.
  - 2: a truthiness test of a nullable or optional function. The model
    can express it only as an `unwrap` and then a test of the function,
    which `Testable` rejects. A fix: a `Testable` instance for an optional
    of a function.
- Done: `model_wire::blockers` lists every reason a program is out, and
  regenerating the corpus prints the tally above. The table now counts
  every blocker, where it first counted only the first.
- Ongoing, with each feature: extend the differential test's generator.
- Done (Tier 1): type aliases. `model_wire` reads a module's aliases with
  inty's own alias table and inlines them as inty does. 665 programs came
  into the corpus, now 6,414, and the model agrees with inty on all of
  them. Still out: recursive aliases (7 programs, which need `mu` in the
  wire format), nominal types, and the 78 programs whose alias inty
  rejects, which are tests of alias errors. The differential test now
  writes every second monomorphic annotation through an alias.
- Done (Tier 1): properties no object has. The model's records already
  have a slot for every label a program reads, so only a builtin's
  property (`xs.map`, `n.toFixed`, by inty's own method tables) keeps a
  program out now. 334 programs came in, 6,748 in all, all agreeing.
- Done (Tier 1): annotated function declarations. `/** function f(x: T)
  => U */` is an annotated binding of the function, `letpoly` when
  generic, and each parameter holds the sum its type declares, so a test
  of it narrows. 77 programs came in, 6,825 in all. The model rejects 41
  of them, all recorded in `known.txt`:
  - 6: **the model doesn't check a call's arguments against the
    parameters.** `f("a")` with `f(s: String | Null)` is rejected: a
    call synthesises its arguments, so one case can't go where the sum is
    expected. inty checks arguments everywhere. This is the most useful
    next model change (Tier 2): an `app` rule that checks the arguments
    against a known function type, with its soundness and inference
    cases.
  - 22: a binding whose sum comes from inference (`const q = p(1); if (q
    !== null) …`). model_wire takes apart only bindings an annotation
    declares a sum, and the model's plain test doesn't narrow.
  - 6: tests model_wire doesn't take apart (`typeof x === "undefined"`,
    `||` of tag tests, `&&` in a loop's test).
  - 3: a function literal with fewer parameters than its expected type;
    1: a plain function type's field called as a method; 1: a test of a
    tag no case has.
- Looked at, left (Tier 1): `return` or `this` outside a function (53
  programs) are the parser's property-test inputs (`return ~" ";`), not
  programs, and stay out. Imports (111) are inty's multi-file tests: the
  corpus records one source per program, so covering them means
  recording each test's files too; `model_modules` already tests the
  lowering of modules on programs of its own.
- Done: a call of an annotated function checks its arguments. Done in
  the lowering, not as a model rule: a rule that checks an argument
  wherever the parameter's type is known costs inference its
  completeness (`let g = [][0]; g("a"); g = h;`, with `h`'s parameter a
  sum, is typable that way but not by inference, which meets `g` before
  its type is known). model_wire knows which callees are annotated, and
  writes such an argument `let x: T = a; x`, the same value, which the
  model's proven annotation rules check, injecting a case into its sum.
  5 of the 6 programs and the tagged-unions example now agree. The sixth
  passes a *variable* of a variant's case (`area(c)`): the model's
  `Inject` has no instance from a case's record into a tagged variant
  (`injectArm` covers `typeof` sums only). Adding one is a model change
  (the instance, its decision, and its cases in the value relation,
  label weakening and inference), recorded in known.txt for now.
- Done (inty): `let x;` read before it is assigned is an error. inty's
  use-before-initialisation pass (`ast/tdz.rs`) took `let x;` out of the
  dead zone at its declaration, though inty types `x` by its assignments.
  It is now unassigned until assigned, as a `var` is, with one
  difference: a read in a function only referenced (run later) is taken
  to follow an assignment, as the pass takes such a function to follow
  every initialisation. (Since then the pass is a definite-assignment
  analysis: such a read is typed `T | Undefined`, an assignment in one
  branch isn't one on every path, and a read in a function given away
  before the assignment may come before it.)
- Left (Tier 3, Lean): `let x;` in the model. A cell would have to hold
  `undefined` before its first assignment, outside the heap invariant
  (every cell holds a value of its type), with a check like inty's
  proved to keep reads after assignments. It stays out of the fragment.
- Done (inty): the `Null | a` bug. `unify` rejected a sum `Null | a`, made
  by `c ? x : null` with `x` not yet known, met by `Null`. It now makes
  `a` `Null` (or takes a sum whose value is its own nothing, as a
  generator's `T | Undefined` with `T` `Undefined` is), and `Type::maybe`
  makes `Null | Null` `Null` wherever a substitution is applied. The
  differential test's excuse for it is gone, and both seeds that found it
  pass without it.

## Tier 1: lowering only

No new typing rule or proof case. The theory these need is already in the
model.

- **Type aliases (781).** inty's aliases are structural and substituted
  at use (`docs/type-system.md`, "Type aliases"), so `model_wire` can
  expand non-recursive and generic aliases itself. A recursive alias is an
  equi-recursive type, which the model has (`Ty.mu`, `Equi.lean`). It
  needs only wire syntax for `mu` in `Wire.lean`'s `parseTy`.
- **Labels only read (270 of 364).** Most are generated programs, which
  inty should reject, that read `.first` on something that isn't a
  record. The model's records have a slot per label of the program. Add
  labels that are only read to `L`: `HasType.extLabels` already shows extra
  labels don't change what is typable. These programs then test that the
  model rejects them too.
- **Annotated functions (115).** Lower `/** … */ function f…` to an
  annotated binding (`letann`). The model has monomorphic and polymorphic
  annotations (`PolyAnn.lean`). Check that inty checks the body against
  the annotation as the model's `letPoly` does.
- **Imports (111).** Multi-module lowering exists (`lower_entry`). The
  corpus harness lowers each unit-test source on its own, without the
  files it imports. Give the harness the tests' virtual file systems.
- **`for…of` over an array, `do…while`.** Lower to `while`. The general
  `for…of` waits for the `Iterable` class (ROADMAP phase 7).

Caveat: a desugaring done in Rust is unverified, and it becomes part of
what the guarantee trusts. Keep each one simple, and give each a
generator arm so Node checks it.

## Tier 2: routine model additions

Each follows the recipe in [README.md](README.md): a typing rule, an
operator or interpreter arm, an inference arm, one case in each of
soundness, inference soundness and completeness, and pins in
`Statements.lean`.

- **Bitwise and shift operators, `**`.** Typing is number to number. The
  work is modelling ToInt32 and ToUint32 exactly on `Float`, as
  `Float.jsRem` does for `%`.
- **`++`/`--` whose value is used, unary `+` on numbers, `==`/`!=`.** Fix
  `==`'s semantics to the cases inty accepts first.
- **Builtin methods that don't take a function** (`toFixed`,
  `toUpperCase`, `trim`, `at`, `push`) and builtin namespaces (`Math`,
  `JSON`). Follow `Builtins.lean`: a `Prim` arm, its type in
  `builtinCtx`, its case in the logical relation.
- **Regex literals, `switch` with fall-through, destructuring, optional
  parameters.** Each needs its semantics decided, then follows the recipe.

## Tier 3: new theory

This is where the model is most useful: the bug above is in one of these.

- **`let x;` without an initialiser (109).** Either give `x` the type
  `T | undefined` until it is assigned, with narrowing, or add a
  definite-assignment analysis to the typing rules and prove reads come
  after an assignment. Do this first. The rule the proof forces is the fix
  for inty's bug.
- **Use before declaration, hoisting, mutual recursion (196).** Add
  recursive binding groups (Hindley–Milner `letrec`: monomorphic within
  the group, generalised after). inty rejects a read in the temporal dead
  zone with a separate analysis (`ast/tdz.rs`). Either prove an analysis
  like it sound, or treat a TDZ read as a fault, as out-of-bounds is. The
  fault is cheaper but weakens "never stuck", so choose deliberately.
  (inty has: a read that may run in the dead zone is a fault, which it
  warns of; `dynamics` reports it as `Stuck::DeadZone`.)
- **Builtin methods that take a function** (`map`, `filter`, `find`,
  `Array.from`). `Prim.apply` must call closures, so natives join the
  interpreter's recursion, the clock and the logical relation. ROADMAP
  marks these as not planned. They unlock most of the array API.
- **Classes (45).** The model lowers classes to factories with `new`.
  inty brands them nominally (`program.class_brands`), so the model needs
  named types.
- **Iteration, `Map`/`Set`, generators, `Promise`/`async`.** These are
  large, `async` most of all, since it needs a semantics for the event loop.

## What is left, and what is left out

Of what inty has and the model lacks, measured in Rosadore and Fresh
(their JavaScript outside vendored bundles):

- `async`/`await` and `Promise` (in 77 of 252 files): new theory, a type
  and a semantics that suspends. Next, below.
- `Iterable` (`for … of` over a string, a `Map`, a `Set`; `new Map(e)`):
  a constraint class like `Strip`, with an instance per container. After
  `async`.
- Left out on purpose, each a row of [GAPS.md](GAPS.md): `?.` (36 uses:
  it is `unwrap`, a read and an injection, each proved), generators (4),
  object rest patterns (4), `for … in` and `do … while` (none).

## `async`, `await` and promises

JavaScript's, exceptions included:

- An `async` function's call runs its body until the first `await`, then
  gives its caller a pending promise; the rest runs later, from the job
  queue. A `throw` out of the body rejects the promise (the caller sees no
  exception), and a value returned, or the body's value, fulfils it; a
  promise returned is adopted.
- `await p` always suspends, even on a settled `p`. When `p` is
  fulfilled the function resumes with its value; when rejected, with a
  `throw` of its reason at the `await`, which a `try` around it catches
  and which runs a `finally`.

The model's interpreter is big-step, so suspending can't keep the rest of
the function on Lean's stack. Instead:

- `run` has one more outcome, `awaiting p fs`: the promise awaited and the
  rest of the function as a list of frames, first-order data (an
  expression, the environment it runs in, a loop's position): the rest of
  a sequence (`seq`), a loop to go on with (`while`, `for … of`), a
  handler (`catch`), a `finally`. A construct whose part awaited adds its
  frame on the way out; `resume` runs the frames, each doing what `run`
  does after that part.
- The `await` is a statement, `const x = await e; body` (`Expr.await_`),
  in an `async` function's statements: a sequence, a loop's body, a
  `try`'s parts, a branch, a binding's body. model_wire writes an `await`
  inside an expression as one of these before it, in the order JavaScript
  evaluates it (`f(a(), await b)` is `const t₀ = f; const t₁ = a(); const
  t₂ = await b; t₀(t₁, t₂)`).
- A promise is a cell: its state (pending, fulfilled with a value,
  rejected with a reason) and the continuations waiting on it, each the
  frames of an `async` function's call and that call's own promise. A
  scheduler takes any settled promise with a continuation waiting, runs
  the continuation with its value or its reason, and settles the call's
  promise with the outcome. Soundness is for every choice it makes, so
  for every order JavaScript's queue can run jobs in.

Types: `Promise τ` (`Con.promise`), its values the promise cells the
world gives `Promise τ`, a fulfilled one holding a `τ`, a rejected one
anything (as a caught value is `unknown`). A continuation waiting on a
`Promise σ` is typed as a function from `σ` is: each frame's expression
well-typed in the context its environment has in the world. Since a
cell's type never changes, only its contents, the worlds still only grow.

Typing: `async (x…) => body` has `(τs) => Promise ρ`, its body typed with
the return context marked `async ρ`, where `return e` takes a `ρ` or a
`Promise ρ` (`Awaited`, the class inty decides by the head, waiting on a
variable) and `const x = await e` takes an `e` of `Promise σ`, `x` a `σ`.

Steps, each pushed: (1) syntax, semantics, types and typing rules;
(2) soundness, scheduler included; (3) inference and its soundness, with
completeness after, recorded in GAPS.md until then; (4) wire, model_wire
(with the statement form), differential generator and corpus.

## Keeping the cost down

Inference completeness is the expensive proof: `InferComplete.lean` is
about 4,800 lines, against about 3,800 in `Soundness.lean`. A feature can
go into the typing rules, the interpreter and the soundness proof first,
with inference proved sound but completeness left for later, as
`polyGap_separates` already does for one case. That keeps the guarantee
that matters most, and the test oracle, at a fraction of the cost. Record
each such feature in [GAPS.md](GAPS.md) until its completeness case lands.

## Order

1. Step 0: fix the lowering panic, test on fresh seeds, report all
   blockers, triage the 15 disagreements.
2. Tier 1: type aliases, labels only read, imports, annotated functions.
   This is most of the measured gap, for little Lean.
3. `let x;` without an initialiser, together with the fix to inty's
   checker.
4. Hoisting, mutual recursion and the TDZ.
5. Tier 2 operators and builtins, as the all-blocker tally ranks them.
6. Builtin methods that take a function, then classes.

Rank by risk as well as by count: the features left out are where inty's
bugs are.
