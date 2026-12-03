# Intentional gaps between the model and inty

The model is meant to cover what inty implements ([ROADMAP.md](ROADMAP.md)).
A few things inty has are left out of it on purpose. This file lists them,
with why. They are not work to do: each is a decision, and changing it is a
change to this list.

The other differences are not here:

- Features the model doesn't cover *yet* are in the roadmap's phases.
- Disagreements to fix, in inty or the model, are in the divergence table
  of [README.md](README.md) ("Differential testing") and in
  `crates/inty/tests/model_corpus/known.txt`.
- Where the model's interpreter, like inty's `dynamics`, differs from
  JavaScript is in [README.md](README.md) ("Where the interpreter isn't
  JavaScript").

| inty has | the model | why |
|---|---|---|
| Optional chaining, `o?.l`, `o?.[i]`, `f?.(…)`: of `σ \| Undefined` when `o` is a nullable sum and its member is a `σ` | Not in the model: a program with one is left out | It is `const t = o; t == null ? undefined : t.l`, a test the model has (`unwrap`), a read and an undefined injected into `σ?`, each proved; it adds no theory. inty decides from `o`'s type as it is when it meets the chain, which a rule would have to follow as it does optional reads (`getOpt`). The two codebases measured (rosadore, fresh) use it 36 times in 15 of 252 files; written as the test, the model types the same programs. |
| An `async` function whose returned type is a sum (`T \| undefined`) or `unknown` (`Awaited` on it) | `Awaited` is decided on the type's head: `Promise<ρ>` gives `ρ`, and a head that can't hold a promise (a primitive, a record, an array, a function) gives the type itself | Deciding it under a sum means asking whether a type variable inside could be a promise, which inference can't settle when it sees the head; the model rejects such functions rather than leave a constraint inference might never discharge. Wrapping the result in a record, or returning `Promise.resolve(x)`, is accepted. |
| Generators (`function*`, `yield`, `yield*`) | Not in the model | A generator suspends at each `yield` as an `async` function does at `await`, so it would reuse that machinery (frames kept in a cell), with an iterator's protocol over it; the two codebases measured have four, in 4 of 252 files. |
| Object rest patterns, `const {a, ...r} = o` (`infer_rest_row`) | Not in the model | `r` has `o`'s row less `a`, a constraint like the spread's (`Merge`), run as a copy of the own properties but `a`. Four uses in the two codebases measured; a spread of `o` into a literal typed with the fields wanted does the same in the model. |
| `for … in` and `do … while` | Not in the model | Neither codebase measured has one. `do body while (c)` is `while (true) { body; if (!c) break; }` but for a `continue`, which the model's `while` already proves; `for (k in o)` binds `k` to a `String`, a loop like `for … of` over the object's keys. |
| Tuples, `[A, B]` (an annotation's type, an array literal checked against one, a literal index's read and write of its component, a variable index's read of the union of its components) | Not in the model: a program with one is left out | For soundness a tuple is a record with the labels `"0"`…`"n-1"`: inty takes on it only reads and writes at a literal index (no `length`, no array methods), which are field reads and writes, already proved; the array it is at run time can't show through them. Its variable-index read (a union of the components) is the one operation the model would lack. Neither codebase measured (rosadore, fresh) annotates a tuple, so it is left out until one does. |
| A checked class extending a base declared without a body (`class D extends C { … }`, `C` an external class or `Error`): `super(args)` makes the base's object, and the class's fields and methods are added to that same object | Not in the model: model_wire leaves such a class out (`extends`) | JavaScript adds the subclass's members to the very object the base's constructor made, which the platform may hold (an `AudioWorkletProcessor`, on which it calls the subclass's methods). The model's soundness rests on a heap cell keeping its type once made (its worlds only grow), and this changes one: it needs a strong update of a cell's type, new theory. A copy of the base's object instead would be another object, wrong exactly where identity matters. inty's own test programs have one such class and the two codebases measured (rosadore, fresh) none outside vendored bundles. |
| Nominal classes: a class's instance type is a brand of its own (`Type::Named`), which another class's instance, or a record type, doesn't meet; reading a member sees through it | No brand type: model_wire gives each class's instance a method only that class has (on its prototype, never read, called or copied), so its record type is no other class's, nor a literal's or an annotation's record; members read as before | Soundness needs no brand: a nominal type only rejects more programs than its record would, and the record is what the model proves sound. The extra member makes the model reject the same programs inty does. Recursive class types need none either: the model's types are equi-recursive, and its inference solves a type containing itself. |
| A read of an optional field (`x?: T`) is of `T \| Undefined` while its presence is still a variable when inty reads it, and of `T` once an earlier use has made it present (`read_field_entry`) | Two reads, each principal: `get`, which needs the field present, and `getOpt`, which takes any presence and is of `T?`; the lowering writes the one inty chose (`InferState::optional_reads`) | inty's choice depends on the order in which it meets the uses, which no typing rule can say without giving up principal types. Both reads are proved sound, so whichever inty chose, the model's guarantee covers it. |
| A read of a `let x;` after an assignment that surely comes before it is of `T` (inty's use-before-initialisation pass, `ast::tdz::analyse`, finds such reads by following the program's order, with escapes and functions run later) | `let x;` is an optional cell (`letOpt`, `assignOpt`) and a read of it is of `τ?`; the lowering writes a read inty finds assigned as a test that can't fail (`unwrap x (throw undefined) x'`), so the model's guarantee covers the program with the test, and that the test can't fail rests on inty's pass | The argument is that an assignment stores a `T`, so once assigned the cell never holds `undefined` again, whatever runs in between. Proving it needs that fact in the logical relation's worlds (a marker added at the first assignment), `let x;` cells told apart in the context so a plain assignment can't store `undefined` in one, and a typing form for the code an assignment dominates; and inty's pass narrowed to that dominance, which is what such a form can follow. Planned, not started. |
| Number literal types: `/** const n: 1 \| 2 */`, `g(4)` rejected for a `1 \| 2 \| 3` parameter | no number literal types | Rarely used, and enums are written with strings. A number's literal type would need a payload with decidable equality, which Lean's `Float` doesn't have. |
| Boolean literal types as types of their own: `/** const t: true */` used where a `Boolean` is expected, `true \| false` | a boolean literal type (`Con.boolLit`), made by checking `true` or `false` against it, for a variant's tag: `{ok: true, value: T} \| {ok: false, error: E}`, built by a tagged object literal and taken apart by `x.ok === true`. A value of one isn't injected into `Boolean` (a `"s"` is into `String`), and there are no unions of them | Tagging a result by a boolean is the one use real programs have. |
| Widening a literal type where it synthesises a type: an unannotated binding, an operand, a call argument, the join of `c ? t : "b"` with `t: "a"` | no widening: a literal synthesises its base type; a string literal type is made only by checking against it, and goes where a `String` does by injection in check mode; branches have one type unless an annotation is pushed into them | Widening is a function on types that doesn't commute with substitution: inty accepts `app1(k, "a")` and rejects `app2("a", k)` with `function app1(f, x) { return f(x); }`, `function app2(x, f) { return f(x); }` and `k` taking `"a"`. The model stays independent of the order of inference. |
| Reading a field every arm of a discriminated union has, without a test of the tag: `v.id` on `{kind: "a", id: Number} \| {kind: "b", id: Number}`, the union named by a recursive alias too (`type Node = {kind: "leaf", id: Number} \| {kind: "pair", id: Number, l: Node, r: Node}`) | a variant's fields are read once a test of its tag takes it apart | An instance of `HasProp` on a variant would have to look inside each case for the field, and a case can be a type variable that a substitution later makes a record. Deciding the constraint would then have to wait on a known first argument, which only `Merge` does, with machinery of its own; deciding without waiting loses completeness of inference. A program tests the tag first. |
| A value of one case of a tagged variant going where the variant is expected, other than an object literal: `area(c)` with `c: {kind: "circle", r: Number}` and `area` taking `{kind: "circle", …} \| {kind: "square", …}` | an object literal goes into a variant by its tag (`ObjCase`); a value of another expression only if its type is the variant's (`Inject` has `injectArm` for a sum told apart by `typeof`, by the value's head, but none for a field tag) | Which case a record goes into is its tag field's type, which can be a type variable when inference decides the `Inject` (`{kind: k, r: 1}`), unlike a head. Deciding then rejects programs a later substitution would type, and waiting leaves a constraint on a record, not on a variable, at the end; either way inference loses completeness, as for reading a variant's field above. It needs the decision to wait on the tag, as the implication constraints planned below would let it. Annotating the value with the variant's type, or writing the literal at the call, types the same programs. |
| `for … of` over a string, a `Map` or a `Set` (an `Iterable` constraint, decided where the iterated type is known) | `for … of` over an array (`HasTypeS.forOf`); the interpreter iterates a string by its code points too, but the rules type only an array | Typing every iterable needs a constraint relating a type to its elements, `Iterable t e`, whose instances are the iterable types; inference would pose it on a variable and decide it on a known type, as `Plus`. It is a class like the others, and planned; until then, `[...s]` (a spread inty types) or an array of the string's parts types the same loops. |
| A template literal of an array, or of an object whose type declares a `toString()` or `valueOf()` returning a primitive (inty's `Stringable` takes them), and a caught value converted to a string (inty requires what is thrown to convert) | A template literal of primitives (`BinOp.strcat`, `Cls.stringable`), a number written exactly as JavaScript writes it (`Float.jsToString`) | An array's instance needs the class to reduce to its element's (`Stringable τ[]` to `Stringable τ`), which inference's decision procedure, deciding a constraint on its head, doesn't yet do; an object's needs the method's result type. The model's `throw` takes any value, so a caught one can't convert. Both are planned with the class; until then, `.join()` and a field read convert them in ways the model types. |
| The value of a program: its last expression statement is typed, but not one inside a `try` block | the program's value is typed throughout, a `try` block's last expression included | Programs don't use their completion value. The differential test puts the difference down to a `try` ending the program. |
| Joining types the branches don't share: a sum with one of its cases (`c ? v : 1` with `v: Number \| String`, or `Number \| Null`), and `a && b` or `a \|\| b` of two types (`"s" && []`, `false \|\| "s"`), typed as their union | branches have one type; a value of a case goes where its sum is expected only where an annotation pushes the sum into it | A join is a constraint that waits until both sides are known, and its answer depends on what they turn out to be. It doesn't commute with substitution, for the reason widening doesn't, and would cost the principal types of Algorithm W. Annotating the sum, or giving both operands one type, types the same programs. |
| The bitwise operators `&`, `\|`, `^`, `~`, `<<`, `>>`, `>>>`, of numbers | none | They convert a number to a 32-bit integer (`ToInt32`) first, which Lean's `Float` can't state without a bit-level model of 64-bit floating point. Their typing is that of `-` (numbers in, a number out), which the model already proves sound, so leaving them out loses nothing about the type system. |
| Keyword arguments in calls (`infer_keyword_call`) | none | Python only. The model types the shared AST of the JavaScript fragment. |
| Lowering from Python and Lua onto the shared AST | none | The model types the AST after lowering. Lowering is tested by running lowered programs against CPython and Lua instead ([ROADMAP.md](ROADMAP.md), "Frontends"). |
| Narrowing a binding written once after its initialiser (`let x = m.get(k); if (!x) { x = []; } x.push(1)`, the `exec` loop; [docs/flow-narrowing-safe.md](../docs/flow-narrowing-safe.md), "Extension: bindings written once") | narrowing is `unwrap`, of a value bound once; a variable that is assigned is never narrowed | Its soundness is an invariant of the store over time (the binding holds its first value, then only values of the one write), not a property of one expression's typing: stating it would need the model's typing to follow the order statements run in and which closures can run when. inty decides it syntactically (`Resolution::sole_write_at`), and the programs it accepts are those a `const` copy at each use makes the model accept. |
| The Go backend's integer analysis (`crates/inty-go/src/kinds.rs`) | none | It is outside the type system: it can't reject a program, and only chooses how a number is represented. |

## Planned: implication constraints

A known place where the model's inference rejects programs, which should
be closed later. It is not a decision like the rows above, but work to do.

A polymorphic annotation (`/** const f: <a>(a) => a */`) checks its
initialiser with `a` as a fixed, unknown type. The model's inference is
complete there except for one case: a constraint left over from the
initialiser that mentions `a` (`RigidStays`, `Expr.PolyOK` in
`Inty/InferComplete.lean`). Inference then rejects the program. Two kinds
of program fall there:

- a constraint on a local type nothing will ever fix: `polyGap` in
  `Inty/PolyAnn.lean`, where `o.l` has type `a` for a parameter `o` of an
  unused function. The rules type it (`polyGap_separates`); inty rejects
  it too (an escaped skolem).
- a constraint on a type of the enclosing code that is fixed only later:

  ```
  const g = (x) => {
    /** const f: <a>(a) => a */
    const f = (y) => { const z = {...x, l: y}; return y; };
    return 1;
  };
  g({});
  ```

  The spread's constraint waits on `x`'s type and mentions `a`. The model
  rejects it; inty accepts it, as it defers the spread's constraint, and
  still rejects what would go wrong later (`h("s").toFixed(1)` with
  `f`'s result returned, or a write `x.l = y`).

Accepting these needs a constraint that holds "for every `a`", kept until
the types it waits on are known: an implication constraint, `∀a. (Q ⇒ C)`,
as GHC's OutsideIn(X) has. What would change is inference, its constraint
language and the completeness proof; the typing rules stay as they are.
Until then, the theorems state the boundary exactly
(`infer_complete_polyOK`, and `polyGap_separates` for a program past it).
In a program, an annotation on the local function, or one that fixes `x`'s
type, avoids it.
