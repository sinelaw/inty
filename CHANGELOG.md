# Changelog

## Unreleased

### Arrays, typed arrays and `Object.assign`

- **Added.** An array's `entries()` and `keys()`.
- **Added.** A typed array's `map`, `filter`, `forEach`, `some`, `every`,
  `find`, `findIndex`, `reduce`, `indexOf`, `includes` and `copyWithin`;
  `fill`'s start and end; `set` of a `Number[]`; and `Float32Array.from(it,
  f)`, for each kind.
- **Added.** `Object.assign(target, source)` of a record gives the source's
  fields too (docs/type-system.md, `Object.assign`, says when, and its limit).
- **Fixed (soundness).** `Object.assign` checks that a source's field fits
  the target's field that it is stored over, when both types are known; and
  refuses to store a function's `name` or `length`.
- **Fixed (soundness).** A typed array's method taken off its array
  (`const f = a.slice`) can't be called.
- **Added.** A function's `toString()`.
- **Added.** Annotations inside a `const f: <a>(x: a) => …` function may name
  its type parameters.
- **Fixed.** `history.pushState` and `replaceState` may leave out the URL.
- **Fixed.** An inline annotation on an arrow's parameter, on a parameter
  with a default and on a destructured one (`(p /*: T */) => …`) is read.
- **Fixed.** `const {a = 1} = o` of an optional `a?: Number` binds a
  `Number`.
- **Fixed.** `{ get, set }` and `{ set, … }`: shorthand properties named as an
  accessor's keyword.
- **Fixed.** Checking two records spread from records that they also hold no
  longer runs forever.

### More of the browser

- **Added.** The window's members by their bare names: `innerWidth`,
  `innerHeight`, `devicePixelRatio`, `scrollX`, `scrollY`, `scrollTo`,
  `scrollBy`, `matchMedia`, `addEventListener` and `removeEventListener`. And
  `new Image()`, `new ImageData(w, h)`, `insertAdjacentHTML`, `createImageData`, `getContext`'s
  options, `document.fonts.load`, `navigator.hardwareConcurrency`,
  `getGamepads()` and `wakeLock`.
- **Added.** Web Audio's filter, delay, stereo panner, compressor, wave
  shaper, convolver, constant source and script processor nodes.
- **Added.** An event's `matches` and `media` (a media query's `change`) and
  `gamepad`, and a media query's `media` and `onchange`.

### Class expressions, and functions in constructors

- **Added.** Class expressions: `api.Sound = class { … }`, `const P = class {
  … }`, `return class { … }`. (Not in a parameter's default, the head of a
  `for` or a `case`.)
- **Added.** An arrow function in a constructor may read `this.f` before the
  last field is set (`this.b = xs.map(i => this.n * i)`), where `f` is set
  before it and by no later line. (Not in a class that extends a base; `inty
  bundle` and `inty-go` don't take a class with one.)
- **Added.** A class declared in a constructor, whose methods use their own
  `this`.
- **Fixed (soundness).** A class's own name can't be assigned to inside the
  class.

### Classes, generators and swaps as programs write them

- **Added.** `static` methods and getters: members of the class itself, which
  its own methods use by its name. (Static fields and blocks, and `this` in a
  static method, are still refused, and `inty bundle` and `inty-go` don't
  take a class with static members.)
- **Added.** A constructor's statements after its last field is set may use
  the whole instance (`this.reset()`, `this.n += 1`), and `this.a = this.b =
  e` and `const n = this.n = e` set fields.
- **Added.** An assignment's pattern stores to places: `[a[0], a[1]] = [a[1],
  a[0]]`, `({ p: o.x } = v)`.
- **Added.** `return e` in a generator, which then gives a `Generator<T, R>`:
  its last `next()` gives the `R`, as does `yield*` of a new one.
- **Fixed.** `.012 / x` was read as the start of a regex.
- **Fixed (soundness).** A spread of an instance made by its class's own
  method (`{ ...a.copy() }`), and a rest pattern of any instance or class
  (`const { a, ...r } = new C()`), kept the methods of the prototype, which
  the copy doesn't have. A class called without `new` in its own body, a
  `var` of a block in the constructor read by a method, and `const k = 1;
  f([k] = [2])` were accepted.
- **Fixed.** Fields written in a class's body after its constructor were set
  after it ran, and `for (this.f of xs)` in a constructor was bundled as an
  assignment to a constant.

### Checks wait for the files, and the types, that decide them

- **Fixed (soundness).** `inty a.js b.js …` missed errors when a module was
  given before a file that imports it: the checks waiting for what its
  importers decide (the type of what they add to its array) were dropped.
  Where a module is given no longer matters. (The order of two files that
  share a module still does, as that of two statements in a file does: the
  first to add to its array decides the element's type, and the other is
  where the error is. `{k: 1}` added before a `{k: Number | Null}` is one;
  after it, it isn't.)
- **Fixed (soundness).** A method read by `?.` and called alone (`const f =
  o?.m; f?.()`) was accepted, though it reads `this`, which is `undefined`.
- **Fixed (soundness).** `o?.a.b` was accepted where `a` may be `null`: only
  the read written `?.` stops at nothing.
- **Fixed.** Of several errors found at once, at a call (an argument without
  two of the properties the function reads) or at the end of a file, only
  the first was reported.
- **Fixed.** Programs refused only because a type was known later (the
  parameter `app` of `(app) => { app.on("x", () => 5); }`), and accepted with
  the type written there: a callback of fewer parameters, or whose value is
  discarded (an `async` one too); an optional parameter left out; an object
  or array literal with a callback, a `null` or a computed value; the tests
  `if (v)`, `v !== null`, `v !== undefined`, `v.kind === "row"` and `if (v.ok)`; `v?.a`,
  `v ?? null`, `if (a && b)`; and a store to a field declared `T | Null`.
- **Fixed.** A parameter whose `length` is read and that is indexed and
  iterated was taken for a record, and refused arrays and strings.
- **Fixed.** `x?.m(1)` was refused where `m` takes a `Number`, and `f?.({a: 1,
  b: null})` where `b` may be a number: a call by `?.` is now checked as any
  other.
- **Added.** `x?.kind === "row"` narrows `x`, as TypeScript's does.
- **Fixed.** A declaration (`.d.js`) with a `Strip` constraint couldn't be
  read back, and one of a function that stores (`o.last = v`) took a
  `Number | Undefined` for a `Dict<Number>`: it now says what is stored,
  `FieldWrite a "last" b`.
- **Existing code this rejects:** what the first two found. The inferred type
  of a function that tests a parameter may now say so (`<a> where Testable a,
  Truthy a String => (a) => String` for a `(String) => String`): it takes a
  `String | Null` too.

### A module's scope, and its exports, are its own

- **Fixed (soundness).** An imported module saw what its importer had
  imported before it: with `import { x } from "./a.js"; import { y } from
  "./b.js"`, a `b.js` that uses `x` without importing it checked, and throws
  a `ReferenceError`. And `import "./a.js"` put what `a.js` exports in
  scope; it binds nothing.
- **Fixed (soundness).** Checked alone (`inty main.js`, and in an editor), a
  file's `export … from`s weren't looked at: errors in what it re-exports, a
  name that isn't there, a missing file. With several files, only the first
  was reported.
- **Fixed (soundness).** Exports are resolved as JavaScript does: a module's
  own export, or one it re-exports by name, wins over an `export *`'s, and
  two `export *` that give a name different bindings give neither (importing
  it is a `SyntaxError`, and an error here). The first written won.
- **Fixed (soundness).** An import with the name of a library's (`import {
  Array } from "./my.js"`) was typed as the library's in `Array.from(…)` and
  `instanceof Error`; and a program's own function named `isinstance`
  narrowed in JavaScript, as Python's does.
- **Fixed.** `inty bundle` and `inty declarations` wrote their output, and
  succeeded, on modules with type errors.
- **Added.** `/** import type { Row, Pair as Two } from "./rows.js" */`
  imports types by name, as TypeScript's does: aliases and classes, with no
  value and nothing loaded at run time. Two modules' types of one name can
  both be used, one renamed.
- **Fixed.** Type names were the whole run's, the last declared winning: a
  module that imported a type's module could get another's type of that
  name, from a module it doesn't import. Two modules each with a `class
  Row` were an error ("expected 'Row', found 'Row'"), as was a function
  with the name of another module's class, and a class with the name of a
  library's type. A name is now the module's own or one it imports with
  `import type`, else the class it is imported as, else a type of what it
  imports, else a library's.
- **Existing code this rejects**, besides what throws:
  - A type of a module that isn't imported, known before when that module
    was checked earlier in the run (so not in an editor, or in another
    order), is unknown. Import it: `/** import type { Row } from "./a.js"
    */`.
  - A type name that two modules declare, in a module that imports both, is
    ambiguous, where the last one loaded was taken. `import type` says
    which.

  `docs/type-system.md`, "Which module's type a name is".
- **Fixed.** The same wrong annotation at the same place in two imported
  modules was reported for the first only. A module that failed was reported
  again by each module that re-exports it, and could be said to import
  itself.

Tests in `tests/module_scopes.rs`; `inty-cli`'s `tests/import_diagnostics.rs`.

### Errors that say how to narrow a property, and what `PromiseLike` is

- The help for a property that may be `null` or `undefined` ("a test of a
  property doesn't narrow it … Copy it into a `const`") was given only
  where the value was passed or returned. It is now given for an
  operator's operand too (`s.min !== null && 3 <= s.min`, `-s.n`,
  `t += s.n`; not where both of `+`'s or a comparison's may be), and for one that may be both `null` and `undefined`. The
  test it suggests compares with the nothing the type has (`if (min !==
  null)`), where it was `if (min)`, which skips `0` and `""`.
- A generic member of a record inside a type: the help says that naming
  the record (a `type` alias) is accepted, and what its `<R>` then means.
- `PromiseLike` is still no type, and the error says what to write for a
  value that is awaited. `docs/type-system.md`, "Awaiting a record with a
  `then`".

Tests in `tests/property_narrowing_help.rs`, `tests/generic_member_gap.rs`.

### A function generic at each call, inside a type: the error says it is a gap

A generic function type as a parameter, a result, or a member of a record
in one of those (`then: <R>(…) => Promise<R>` in a function's result), and
a method with type parameters, stay errors: inty has no type for a
function generic at each call inside another type. The errors now say so
(the first read "Rank-1 restriction: type parameters not allowed in
nested position", and its help said a record field can't be generic,
which one at the top of a declaration or an alias can), what to write
instead, and where the gap is recorded: "Functions generic at each call,
inside a type" in `docs/type-system.md`, which also says what an accepted
member `<T>` means (chosen once for each use of the declared name or the
alias, not at each call), and `docs/design-notes.md` ("Polymorphic record
fields"), what fixing it would take. Tests in
`tests/generic_member_gap.rs`.

### A literal passed to a callee known only later

An object literal of literals (`{}`, `{n: "a"}`) passed to a callee whose
type isn't known at the call is checked against its parameter once that
is known, as at a call of a known function: `app.t(key, {})` in a
callback written before `const app = new App()`, with `t` taking a
`Dict<String>`, checks. Typed on its own first, the `{}` was a record,
which no `Dict` is ("expected '{}', found 'Dict<String>'"). One whose
parameter is still unknown where it would be generalised, or at the end,
is checked then, against the parameter as it is (its own type, as
before). Only a literal of literals waits: inferring one makes no type
variable, so it is typed the same whenever it is checked; one holding a
read (`{n: key}`) is typed at the call, as before. Tests in
`tests/literal_arg_later_callee.rs`.

### `class … extends` of a checked class: the factory it is written as

By design, as before (a base's methods are checked with its own instance
as `this`, and a subclass's has more). `docs/type-system.md` ("Classes")
now shows the factory to write instead, which holds the base's object,
and `examples/spa/gaps.md` points there; its list of what is out of
scope no longer lists private fields, `instanceof` narrowing and detached
method calls, which are checked.

### Use before assignment: a definite-assignment analysis

The use-before-declaration pass (`ast/tdz.rs`) is rewritten as Java's
definite-assignment analysis (JLS chapter 16), with one summary for each
function. It walked calls and escaping functions one by one, with the
functions passed to them, which grew exponentially, and took what any path
assigned to be assigned.

- **Fixed (soundness).** A `let x;` or `var` assigned on one path only was
  taken as assigned after it: in an `if` with no `else`, a loop, a `try`, a
  `switch`, the right of `&&`, one arm of `?:`, a function that returns
  early, or an `async` function after its `await`. `let s; if (c) { s =
  "a"; } s.length` passed, and throws. It is now read as `String |
  Undefined`. So is one read by a function given away before it is
  declared, or by a timer's callback, which runs even if an exception ended
  the code before the assignment.
- **Existing code this rejects.** An assignment inside a loop, or by a
  callback, may not have run, even where a reader can see it has:
  `let last; xs.forEach((x) => { last = x; }); last + 1`. Give the variable
  a first value, or test it (`tests/mandelbrot.js` needed `c0 = 0`). An
  `async` function's assignments count where its call is awaited (`await
  f()`), not through a promise kept in a variable or `Promise.all`.
- An exported `let` that may still be unassigned when its module has run is
  `T | Undefined` to importers.
- A test of such a variable where it stands narrows it (`if (s ===
  undefined) return 0; return s.length;`, `typeof s === "string" ? s.length
  : 0`, `best === undefined || x > best`): it asked for a copy in a `const`.
- `Undefined | (Undefined | T)` is `Undefined | T`, whichever is known first.
- **New dead zones found**: a parameter's default reading a later one
  (`function f(a = b, b = 1)`), `for (const x of x)`, and a call of an
  `export default function f` before what it reads is declared.
- **A use that may run in the dead zone is a warning**, and one for each
  variable: `new Gallery({ list: () => app.list })` before `const app` throws
  only if `Gallery` calls it by then. It is a fault, as an index out of
  bounds is, not a value of the wrong type ("Faults" in
  `docs/type-system.md`; `Stuck::DeadZone` in `dynamics`). A use that surely
  runs there stays an error. (Unreleased, both were errors: 269 on the Fresh
  editor's web client, for 14 variables.)
- What a function does with a function it is given is no longer followed:
  `now(() => x)` before `const x`, with `now` calling its argument, was an
  error and is a warning.
- Functions an importer may call (`export const api = { run }`, `export { k
  }`) are checked after the program, each on its own: one's assignments
  aren't another's. An export list isn't a read.
- The model's wire reads which `let x;` reads may be `undefined` off the
  module as written, its exports included, as inty does.

Unit tests in `ast/tdz.rs`; `tests/definite_assignment.rs`,
`tests/tdz_scaling.rs`, `tests/fresh_web_client_regressions.rs`.

### `k in o` needs an object

`"x" in "abc"` and `"x" in null` passed, and throw a `TypeError`. What
JavaScript's `in` tests must now be an object (`Keyed`): a record, an array,
a function, an instance. A generic function says so in its type (`<a> where
Keyed a => (a) => Boolean`), and an annotation can (`where Keyed T`). The
right of `x instanceof C` must be one too: `x instanceof undefined` throws.
Tests in `tests/key_in_object.rs`.

### `/** async function … */` annotations are read

- `/** async function f(x: T) => Promise<R> */` and `/** async method
  m(…) => Promise<R> */` were taken for prose doc comments, so the
  function was inferred as if it had no annotation: its body wasn't held
  to it and its callers didn't see it. They are now read as `function`
  and `method` are. The annotation gives the whole type, so the result
  is written `Promise<R>`, as in TypeScript. `tests/async_annotation.rs`.
### An optional parameter of an annotated binding's function

`/** const t: (key: String, args?: Number) => Number */ const t = (key,
args) => …` is called as `t("k")`: the annotation's `?` is the
callers', as a record field's `f: (…, m?: T) => R` was. It was taken as
the arrow's own required parameter, so `t("k")` was an arity error. And
`undefined` passed to an optional parameter, an error as it is to an
optional field (`?` means "may be left out"), now says so: "`args` is
an optional parameter of type `Number`: it may be left out, but it may
not be passed `undefined`. Leave the argument out; or, for a parameter
without a default, declare it `args?: Number | Undefined` to take
`undefined`". Documented under "Function types" in
`docs/type-system.md`. Tests in `tests/optional_param_undefined.rs`.
### The error for an operator a nominal type lacks names the type

`Type 'WebAssemblyModule' is not an instance of Plus`, where it showed an
internal name (`Type 'μ1' …`).

### The use-before-declaration pass ran out of memory

- The use-before-initialisation pass re-walked a function's body each time
  it escaped (was passed or stored) after *any* binding anywhere had been
  initialised, a walked function's own `const`s included, so each walk
  made the next one new: a chain of functions each passing the next one
  twice was walked 2^n times. The Fresh editor's web client (`app.js`)
  ran inty out of memory (above 13 GB; 0.1.2 checked it in 2.9 s). A
  body is now walked again only when a binding of a scope it was made in
  (or one an argument function was made in) has been initialised since.
  Regressed in 0.1.3 (4354c93); `tests/tdz_scaling.rs`.

### A sum of both nothings (`T | Null | Undefined`)

An optional parameter or field of a nullable type (`i?: Number | Null`)
is read as `Number | Null | Undefined`, with its `Undefined` outside.
- `??` strips both: `selectedIndex ?? 0` was a `Number | Null`.
- The sum matches one written in the other order: `orNull(dir)`, with
  `orNull<T>(x: T | Null | Undefined)` and `dir?: String | Null`, made
  `T` a `String | Null`.

Tests in `tests/nested_sums.rs`.

### An object literal where a union of records with optional fields is expected

A literal leaving out an arm's optional field is of that arm: `{kind:
"a"}` where `{kind: "a", l?: String} | {kind: "b", l?: String}` is
expected, with the arms written out or named. The arm was chosen by an
exact match of the literal's keys, so no arm matched, and synthesis
widened the tag to `String` ("expected 'R', found '{kind: String}'").
Where several arms fit, the tag chooses, and with no tag the arm with
exactly the literal's keys. Tests in `tests/union_optional_fields.rs`.

### `undefined` written in an optional field

`x?: T` is a field that may be left out, not one that may hold
`undefined`, as with TypeScript's `exactOptionalPropertyTypes`. It has to
be: `{x: 0, ...o}` is typed `{x: T}`. Writing `{x: undefined}` stays an
error. The error now says so, and names the type to declare instead:
"`x?: Number` is a field that may be left out, not one that may be
`undefined`: leave `x` out, or declare it `x?: Number | Undefined`".
Documented under "Optional fields" in `docs/type-system.md`. Tests in
`tests/optional_field_undefined.rs`.

### A call where an array is expected

A call checked against `E[]` (a function annotated `=> E[]` returning it,
an annotated binding, an argument), whose result is an array `U[]`,
decides `U` as `E` before its arguments are checked. An array is
invariant, so `U` had to be `E` anyway. A callback's result is then
checked against `E`: `names.map((n) => ({backend: n === "" ? undefined :
n}))` is an `Info[]` with `backend: String | Null | Undefined`. Before,
the callback's narrower record (`{backend: String | Undefined}`) made the
array, which then didn't fit. An array bound first (`const xs =
names.map(…); return xs;`) is still of its own type. Tests in
`tests/call_expected_array.rs`.

### A `let` that starts out `null` and is assigned later

`let text = null; try { text = (await rpc(…)).text; } catch (_e) {}`
types `text` as `String | Null`: a `let` (or `var`) initialised with `null`
(`undefined`) and assigned later holds nothing or a value the
assignments decide, as an unannotated `let x;` does. It was `Null`, so
every value stored was an error ("expected 'Null', found 'String'"). A
`const`, or a `let` nothing assigns, is still its initialiser's type.
Tests in `tests/let_null.rs`.

### A literal where a union with one array or `Dict` arm is expected

`["a"]` where a `Json` (`Null | Boolean | Number | String | Json[] |
Dict<Json>`) is expected is a `Json[]`, its elements checked against
`Json`. So is a copy (`[...names]`), and an object literal is the
`Dict<Json>` when no record arm could be it. Synthesised first, it was a
`String[]`, which fits no arm. A `String[]` variable still isn't a `Json`:
a function taking the `Json` could push a number into it. Its error now
has the note an array mismatch gets ("an array can be written to …"),
and a `Dict` mismatch has one of its own. Tests in
`tests/literal_union_arm.rs`.

### `Object.is`, `Number.isSafeInteger`

Declared in the core library: `Object.is: (a, a) => Boolean` and
`Number.isSafeInteger: (Number) => Boolean`. Tests in
`tests/stdlib_statics.rs`.

### Rest parameters

- A call passing more than a rest parameter's eight arguments says so:
  "the function takes at most 9 arguments (1 and 8 for `...parts`), but
  10 are passed". The help says that inty has no variadic calls, and to
  pass an array. It was "the function takes 9 arguments", with a help
  about `name?: T`.
- An annotation writes a rest parameter, last, as an array:
  `/** function t(key: String, ...args: String[]) => String */`. It was
  a parse error.
- A type with one prints `(Number, ...more: Number[]) => Number`, not
  its eight optional parameters. Read back, it was under names no source
  can say.

Tests in `tests/rest_params.rs`.

### `await` of a thenable; awaiting is one rule

`await h`, with `h` a record whose `then` takes a callback of a `T` (as
TypeScript's `PromiseLike<T>`'s does), gives the `T`. Fresh's
`ProcessHandle<T>` is `{then: <U>(f: (r: T) => U) => Promise<U>, kill:
…, processId: Number}`. It was an error ("expected '{then: …}', found
'Promise<a>'").

Awaiting is now one constraint, `Await τ σ`: `σ` is what awaiting a `τ`
gives, as JavaScript resolves it (TypeScript's `Awaited<T>`). A promise
or a thenable gives what awaiting its value gives, a sum or a union its
nothing or each arm awaited, any other value itself, and a variable
waits. `await`, an `async` function's `return`, a `then` / `catch`
callback's result, an executor's `resolve` and `Promise.resolve` all pose
it, in place of a rule each. A function generic in what it awaits carries
it in its type (`<a, b> where Await a b => (a) => Promise<b>`), and each
call decides it: `g(Promise.resolve(1))` awaits to a `Number`, `g("s")` to
a `String`. It can be written in an annotation. `await` of a value that is
no promise (`await 5`, `await {done: true}`) gives the value, as in
JavaScript; it was an error. A class's instance with a `then` method is
a thenable too. An object whose `then` may be left out (`then?:`), or
isn't known yet, is an error: whether awaiting it calls `then` can't be
told. `await` of an annotation's type parameter's value is an error, as
it was: the parameter may stand for a promise, whose value `await` would
give in its place. (`return x` or `Promise.resolve(x)` of one is a
`Promise<R>`, which holds the same either way.) `then`'s callback is
passed the promise's value awaited, and `Promise.all` awaits each element
(a value, a promise or a thenable).

What a promise holds is never a promise: JavaScript resolves a promise
with a promise by waiting for it. A `Promise<Promise<T>>` was a type of
its own, which `Promise.resolve(Promise.resolve(1))` and `new
Promise((ok) => ok(p))` made, so `(await p).then(…)` checked and failed at
run time on the number. Each of them now awaits what it is given, a
written `Promise<Promise<T>>` is `Promise<T>`, and an awaited value that
turns out to be a promise is an error. A type variable a `Promise<R>`
holds can't be made a promise at a call (`Await R R`): `wrap(p)` with
`wrap<R>(x: R) => Promise<R>` and `p` a promise is an error, since the
body takes the value the promise holds to be an `R` (declare it
`<A, R> where Await A R => (x: A) => Promise<R>`). Tests in
`tests/await_thenable.rs`.

### A default parameter takes the declared type

- A function literal with a default, checked against a type that
  declares the parameter optional, takes the parameter's type from it:
  `(opts = {}) => opts.windowId ?? 1` against `(opts?: {windowId?:
  Number}) => Number` reads `opts` as a `{windowId?: Number}`. It took
  the default's own type, `{}`, and reading `windowId` failed. The default
  is still checked against the declared type.
- An object literal assigned to a variable of a declared record (or sum,
  `Dict`, class) type is checked against that type, as the declaration's
  value is. `o = {}` to a `{a?: Number}` fixed `a` as absent in every
  value `o` holds, so a later `o = {a: 2}` failed.

Tests in `tests/default_param_expected.rs`.

### A class constructor's annotation types its parameters

`/** method constructor(rt: Runtime, id: Number) => Undefined */` was
skipped: the parser read a method's annotation above every method but
the constructor, so the parameters stayed generic, whatever it said.
Now it types them (it may name a class declared later), and one that
doesn't fit the constructor (another count or name, a return other than
`Undefined`, `x?:`) is an error. The Fresh editor's web client has 25 of
them. With its `PluginPanel`'s `runtime: WidgetRuntime` unread,
`this.runtime.host.picture(h)` typed the host's `picture` as a method of
the host, and the host built in `main.js` with an arrow for it was
rejected ("expected a function that doesn't use `this` … found one that
reads `this`"). Tests in `tests/constructor_annotation.rs`.

### Regressions in 0.1.3 on the Fresh editor's web client

The web client, clean on 0.1.2, had 277 errors on 0.1.3; it is clean
again. Each case is in `tests/fresh_web_client_regressions.rs`.

- A use-before-declaration (temporal dead zone) error is reported only
  for a use the pass shows runs first: a direct use, a call of the
  closure it sees, an immediately-invoked function, a known function
  calling the parameter it is passed (`run(() => app.n)` with `function
  run(f) { return f(); }`), and an array method that calls its callback,
  on an array literal (`[1].forEach(…)`). A closure stored in an object,
  passed to a function that doesn't call it, or handed to a constructor
  isn't called by that, and was reported as throwing (`new Gallery({ list:
  () => app.list })` before `const app = …`). Such a closure's reads of a
  `let x;` that may be unassigned are still typed `T | Undefined`.
- `null` (`undefined`) fits `T | Null` (`T | Undefined`) without making `T`
  `Null`: `listOf(c ? null : s)` with `listOf<T>(x: T | Null)` took `T =
  Null` from the `null` branch, then rejected `s`. The same through a
  value injected into the sum later (`listOf(await open(…))`, `open`
  unannotated, ending `?? null`).
- A `null` return beside a `Null | b` one (`b` not yet known) joins to
  `Null | b`; it made `b` `Null` (`if (!x) return null; return a.length ?
  a[0] : null;`).
- A value converted to a string (`${k}`, an array's `join`) and read as a
  string (`k.toLowerCase()`), whose type nothing else fixes, isn't made a
  record of the fields read at the end of the module, which then had no
  `toString()` and failed `Stringable` (reported at 1:1 of an importing
  module). Its reads stay on the variable, as a `+` operand's do.

### Gaps found checking the Fresh editor's web client

- An object literal of the shape of the record beside it (each field the
  record must have, and no other) is checked against that record, as if
  annotated: the default in `m.get(k) ?? {sel: 0, from: null}`, in `a ||
  {…}`, and a branch of `c ? s : {…}`. Its `null` now fits a `String |
  Null` field, and the result is the record (it was a union with a
  `{from: Null, …}` record, which a later `m.set(k, st)` rejected). A
  literal of another shape, one that doesn't fit the record (`s ?? {kind:
  "b", v: 0}` beside a `{kind: "a", …}`), and one whose values aren't
  simple (literals, names, member reads, literals of these) are
  synthesised and joined as before.
- The last arm of an `if … else if (t)` chain with no `else` isn't
  reported as always true when `t` and the arm before it compare the same
  name or member path with a literal (`else if (news.kind === "b")`,
  naming the case left): it says which case it is, and still does when a
  case is added. An always-false arm, an arm followed by an `else`, an arm
  that isn't the last, one after an always-true arm, and a `typeof` test
  still warn.
- A record literal with a key the expected record lacks is rejected for
  that key (`Field 'bogus' is present in … but missing from …`, at the
  key); its other fields are still checked against their slots, where
  the error used to name another field whose value synthesis typed
  differently (`headers: {…}` where a `Dict<String>` is expected).

### Classes extending an external base

- `class C extends B { … }` with a body is taken when `B` is declared
  without one (`Error`, `AudioWorkletProcessor`, an external class): the
  instance is `B`'s record, prototype members included, extended by the
  class's members, with a redeclared member keeping `B`'s type;
  `super(args)`, the constructor's leading statement, is checked as `new
  B(args)`; the methods see `this` as that record, and a field the class
  hasn't set reads the base's. A checked base is still rejected (its
  methods would run on the subclass's instance). A `C` isn't a `B`.
  `this` before `super(…)`, a constructor without it, `super(…)`
  elsewhere and `super.m()` are errors; `inty bundle` refuses such a
  class. Only a class declared without a body may be a base (`/** class
  B … */`, or the library's `Error` family and `AudioWorkletProcessor`),
  not any function declared so; a redeclared member must be of the base
  member's kind (own or prototype, writable or not); `this` in `super(…)`'s
  arguments, and a constructor parameter or declaration named like the
  base, are errors. `Map` and `Set` aren't bases yet (their methods'
  `this` is the library's type).
- A class with a body doesn't override a method or getter of its base's
  prototype (the base's constructor could call it on the incomplete
  instance); it may set a base field to a value of the field's type.
  `AudioWorkletProcessor` is declared as an external class whose `port` is
  a read-only accessor (a store to it throws).
- `e instanceof Error` narrows a caught value to `Error`'s fields and
  possibly others (a subclass's, a host's), not to the closed `Error`
  record: a spread of it no longer takes its other fields to be absent.
  Such a value doesn't fit a parameter declared `Error`; a function
  reading its fields, a generic `reject` and `throw` take it.
- The language server doesn't rename, or show hints for, the parser's
  synthetic local of a derived class, and edits a repeated use once.
- Whether a base is declared without a body is now the binding's, kept
  through imports, not its name's: a checked class imported under the
  name of an external class some other module declared was taken as
  external (by `/** class C extends B … */` declarations too).

### Fixes from the Lean model's audit

- A `let` declared without an initialiser and read before it is assigned
  is an error: `let s; const n = s.length; s = "abc";` passed, with `n:
  Number`, and threw a `TypeError` when run. Such a `let` holds
  `undefined` until something assigns it, as a `var` does, so a read
  where it runs ("'s' is read before it is assigned"), or in a function
  called before the assignment, is reported. A read in a function only
  referenced, which runs later, is taken to follow an assignment, as
  before (`let h; function attach(v) { h = v; } function use() { return
  h.k; }`).
- `c ? a : null` with `a`'s type not yet known no longer fails where it
  meets `Null`: `function f(a) { const x = c ? a : null; /** const y:
  Null */ const y = x; }` gave "expected 'Null', found 'Null | a'", and
  `true ? [null] : [c ? xs[0] : null]` "Branches have different types". A
  sum whose value is still unknown, or is its own nothing, is that nothing
  where it meets it (`Null | Null` is `Null`).
- A read of a `let x;` (or of a `var`) that may run before it is assigned
  has the binding's type or `undefined` (soundness): it holds `undefined`
  until then, so a use that needs a value is an error, and one that tests
  it first (`const v = x; if (v !== undefined) …`) passes. Where every
  path assigns it first, a read has the binding's type: an assignment
  stores one, so it never holds `undefined` again, whatever runs in
  between. A function that runs after the program (an export, called by
  an importer) sees what the program assigned, not what another such
  function assigns, as an importer calls them in any order: `let s;
  export function init() { s = "a"; } export function get() { return
  s.length; }` passed and threw when `get` ran first. Such a read was an
  error, or, in a function run later, taken to be assigned.
- A function that escapes is checked where it escapes for what it reads
  before that is set (soundness). A callback passed to a call, a function
  stored in an object or array, an alias: from there on, the code it went
  to may call it at once. They were taken to run after the whole program,
  so `let s; const g = () => s.length; [1].map(g); s = "abc";`, `const o
  = { run: f }; o.run();` and `const h = g; h();` passed and threw, and
  so did a `const` read too early the same way (a `ReferenceError`). A
  function stored in a declaration's object or array literal escapes
  where that binding is used (`function helper() { return lib.foo; }
  const lib = { run: helper };` still passes). A callback given to
  `setTimeout`, `setInterval`, `requestAnimationFrame`,
  `requestIdleCallback` or `queueMicrotask` runs after the script, as the
  host never calls it at once; one given to `addEventListener` doesn't
  (`dispatchEvent` runs it at once). Code that hands a function on before
  what it reads is set, and relies on its not being called until later,
  is now an error: declare and set what it reads first.
- A template literal's substitution may hold braces of its own: `` `${ {
  a: 1 }.a }` `` and `` `${xs.map((x) => { return x; })}` `` didn't parse,
  the substitution ending at the first `}`.
- A value converted to a string or a number must convert without throwing
  (`Stringable`): `` `${o}` ``, `String(o)`, `Number(o)` and `[o].join()`
  passed with `o = { toString: 1 }`, or a `toString` returning an object,
  and threw a `TypeError`. An object converts only through a `toString()`
  or `valueOf()` its type declares, returning a primitive (a class's
  `toString()` method, an `Error`'s): one whose type doesn't declare it
  may still have one of its own, as a record holds more than its type
  says. A function or a promise doesn't convert either (a forgotten call
  or `await`). What is thrown or rejected must convert, so a caught
  exception does (`String(e)`). A generic function that converts its
  parameter says so: `<a> where Stringable a => (a) => String`, and an
  annotation's type parameter writes it the same way (`/** function
  show<T> where Stringable T => (x: T) => String */`). A constraint left
  pending on an annotation's type parameter is now decided, with its
  reason, rather than reported as an escaped skolem.
- An array literal passed where an iterable is expected now fixes the
  parameter to that array: with `function f(o) { for (const x of o) { x +
  1; } return o.find((y) => y > 5); }`, `const r = f([1, 2]);
  r.toFixed(1)` passed and threw a `TypeError`, as `r`'s type was a
  variable nothing checked; it is `Number | Undefined`, and the read is
  an error.
- A function's truthiness is tested through a recursive type too: `function
  g(a, b) { b = g; return b ? 1 : 0; }` passed, though a function is
  always truthy; it is now rejected, as a test of `g` is.
- `dynamics` writes a number as JavaScript does where it makes a string of
  it (a template literal, `n.toString()`): `1e21` is `1e+21`, `-0` is `0`,
  `1 / 0` is `Infinity`, and a tie between two shortest digit strings
  takes the even one (it wrote Rust's forms: `1000000000000000000000`,
  `-0`, `inf`). Checked against Node on 20,000 random numbers.
- `dynamics`, the reference interpreter, iterates an array in `for … of`
  as JavaScript does, reading it at each step: elements the body appends
  are iterated too (it iterated a copy).
- `dynamics` knows `Math` (`PI` and its functions of numbers, `round`,
  `sign`, `max` and `min` as ECMAScript defines them on NaN and ±0) and
  `Boolean(x)`, which it lacked.
- `dynamics` converts a value in a template literal as JavaScript does: an
  object through its own `toString` (then `valueOf`), else as `[object
  Object]`; an array as its elements joined. It wrote `<object @1>`.
- A debug build of inty no longer panics ("linking two types that aren't
  equal: Null and Null") where two function types whose results are
  `Null | a` and `Null` meet (`[function (x) { return true ? null : x; },
  function (a) { return null; }]`): its check of a link now takes
  `Null | Null` as `Null`, as the types are made. Found by the Lean model's
  differential test.
- `dynamics` applies a parameter's default as JavaScript does: a call may
  leave out a parameter with a default, which then gets the default (or
  keeps an argument other than `undefined`). It stopped with an arity
  error on `f(1)` for `function f(a, b = 10)`, and never ran the default,
  so `f(1, undefined)` was `NaN`.
- `dynamics` reads a field that may be left out (`x?: T`, which inty types
  `T | Undefined`) as `undefined` where the object hasn't it, as
  JavaScript does; it got stuck.

### Fixes from checking all of Rosadore's `web/`

- Reading an optional field (`f?: T`) gives `T | Undefined` and no longer
  decides that the field is there: a function reading `k.at` with `k: {id:
  String, at?: Number}` can be called with `{id: "a"}` ("missing field
  'at'" before), and `s.say.length` on an optional `say` is an error
  (it passed). Storing `o.f = v` still decides the field is there, and
  now stores a `T` (`o.f = undefined` is rejected). A presence conflict
  names the field ("a record with the field 'tag'") instead of reading as
  an arity error.
- Optional and default parameters are optional to callers: `function
  g(a, b = 2) {…} g(1)` and `/** function f(a: Number, b?: Number) */ …
  f(1)` no longer give "takes 2 arguments, but 1 is passed". In the body
  an annotated `b?: T` without a default is `T | Undefined` (it was `T`).
  A literal filling a record's `f: (n, m?) => R` keeps `m` optional
  instead of taking the literal's arity. A printed annotation writes an
  optional parameter `name?: T` (`T?` read back as `T | Undefined`), so a
  function with a default now gets one.
  An optional parameter of the program's own function (default, `?` or
  rest) is never decided absent: such a function can't be passed where a
  function of fewer parameters is expected, since that slot may still pass
  the argument at another type.
- Two copies of a union of records with the same field names, told apart
  by a discriminant (`{t: "a", g?: Number} | {t: "b"} | {t: "c"}`), unify
  member by member, matched by the discriminant: "expected '(M) =>
  Undefined', found '(M) => Undefined'" is gone.
- An `async` function's returns are checked against the `T` of its
  declared `Promise<T>`, as a synchronous function's are against its
  result: `async function a(x) { if (x < 0) return null; return x; }`
  declared `=> Promise<Number | Null>` passes ("Branches have different
  types" before). `new Promise(executor)` where a `Promise<T>` is expected
  resolves a `T`, so `r(1); r(null)` fits `Promise<Number | Null>`.
- `e instanceof Error` (and `TypeError`, `RangeError`, …, when the name
  is the standard library's) narrows `e` to the library's `Error`: a
  caught value's `e.message` reads after the test. Every caught value has
  one opaque type, so two `catch (e)` clauses can pass theirs to one
  `reject`, and a promise's `.catch((e) => …)` callback gets the same type
  (it was a fresh variable, so `e.message` passed untested).
- Rest parameters: `function f(a, ...xs)` (and an arrow's, a method's)
  is lowered to eight optional parameters collected into `xs: T[]` at the
  start of the body, so `f(1)`, `f(1, 2, 3)` check and `xs` is an array of
  one type. A call passing more than eight is an arity error, and such a
  function can't be a callback of a slot taking fewer. Printed as
  written. (It was a parse error.)
- `import("x")` is a `Promise` of `x`'s namespace record, resolved as the
  static `import * as ns from "x"` is (`inty.json` paths included); it
  was a parse error. Only a string literal is taken. `inty bundle` leaves
  it a dynamic import and doesn't bundle the module.
- `/** extend const window: {splash: Splash | Undefined} */ const window;`
  in a declaration file adds fields to the record an earlier declaration
  gives (the standard library's `window`, `navigator`, `document`),
  instead of copying it whole; libraries' extensions compose rather than
  the last loaded winning.
- A relative import reads a declaration file beside the module it names
  when there is one (`./vendor/x.mjs.d.js` for `./vendor/x.mjs`,
  `./x.d.js` for `./x.js`), as a package import does: a vendored module
  inty can't parse no longer needs an import-map name.
- `inty declarations` takes `--lib <path>` (repeatable, `builtin:NAME`
  too), loaded before the module as `inty --lib` loads it.
- Standard library: a promise's `then(onFulfilled, onRejected?)` takes a
  rejection callback, and `finally`'s callback may return anything. `Math.min`/`max`/`hypot` and an
  array's `push` take up to eight arguments. An element's `innerText`,
  `isContentEditable`, `childElementCount`, `checkVisibility`,
  `setSelectionRange`, `setRangeText`, `scrollIntoView(options)`;
  `classList.add`/`remove` take up to five classes and `toggle` a
  `force`; `window.open` (a window proxy: `closed`, `close`, `focus`), `document.execCommand`; `fetch`'s `signal`,
  `cache`, `credentials`, `mode` and `keepalive`.
- `/** let x: T */ let x;` is a variable, `T | Undefined` until a value is
  stored (it read as a constant declaration: "Cannot assign to constant
  'x'"). A `const` or `var` declared so is still an external declaration.
- A `typeof` test of a member (`typeof o.m !== "function"`) is no longer
  reported as always false when the type declares the member: it is
  feature detection. A test of a binding still is.
- A store to a field through a union (`p.onmessage = f`, `p: Worker<…> |
  MessagePort<…>`) stores to each arm's field, of one type ("not an
  instance of FieldWrite" before).
- `Array.isArray(x)` narrows `x` to its union's array members (and, when
  false, to the others): `S[] | R` and `T[] | Undefined`.
- A polymorphic function annotation's type parameters are in scope in the
  annotations inside its body (`/** const ys: T[] */`), as the body's
  rigid types ("unknown type 'T'" before); a nested annotation's own
  `<T>` is its own.
- `--lib builtin:node` declares Node's global `process` (`argv`, `env`,
  `exit`, `stdout`, `stderr`); `node:process` exports `env` too.

### Starlark, and Python lowerings

- A Starlark frontend (`.star`, `.bzl`, `.sky`), a mode of the Python
  one. It rejects what Starlark leaves out of Python (`class`, `try`,
  `raise`, `while`, `import`, `global`, `with`, decorators, `is`, `**`,
  f-strings) and checks Starlark's static rules: no `if`/`for` at the top
  level, a global is bound once, and no recursion. `load("//pkg:f.bzl",
  "name", local = "name")` loads typed names from another file, resolving
  the label against the workspace root (`MODULE.bazel`, `WORKSPACE`,
  `.buckconfig`, …) or the loading file's package; a label in another
  repository (`@repo//…`) binds its names unchecked. `fail(…)` is a
  `throw`, and `struct(a = 1)` a record. A `.bzl` file sees Bazel's
  globals (`rule`, `attr`, `native`, `provider`, `depset`, …), accepted
  without checking until they are declared. The CLI and the language
  server pick it from the extension.
- Python: list comprehensions (several `for`/`if` clauses, tuple
  targets), and a generator expression as the sole argument of a call that
  iterates it (`any`, `all`, `sum`, `sorted`, `join`, …).
- Python: slices `xs[a:b:c]` of lists and strings.
- Python: keyword-only parameters (`def f(a, *, b)`).
- Python: PEP 484 type comments, `x = []  # type: list[str]` and
  `# type: (int, str) -> bool` after a `def` header (a method's may leave
  out `self`).
- Python: a `dict[str, V]`'s methods (`get`, `keys`, `values`, `items`,
  `pop`, `popitem`, `setdefault`, `update`, `clear`, `copy`), and
  iterating it gives its keys. `d.get(k)` is `V | None`; `d.get(k, default)`
  is `V` when `d` is known to be a dict at the call.
- Python: `str.partition`, `str.rpartition` and `str.isascii`.
- Starlark is its own language to inference (`SourceLanguage::Starlark`,
  typed by the Python rules): a string isn't iterable (`s.elems()` is),
  and `str`, `list` and `dict` have Starlark's methods, not Python-only
  ones such as `zfill`, `sort` or `copy`.
- Python and Starlark: record types, `{name: str, pid: int}`, in
  annotations and type comments, and alias comments `# type Name = T` to
  name them (Starlark has no alias or annotation syntax). A record type is
  exact: no missing or extra fields. A Python type alias may now name one
  declared after it, or itself.
- Python and Starlark: `r.get("key", default?)` on a record with a literal
  key gives the field's type (a key the record lacks is an error), when `r`
  is known to be a record at the call.
- Python and Starlark: a name in a type alias that names nothing (not an
  alias, not in scope, not bound by the program) is reported, instead of
  leaving what it types unchecked.
- Python: a name read only in a keyword argument's value
  (`f(xs = [o])`) was reported as undefined; scope resolution, and the
  language server's walks, now visit keyword arguments.

### Diagnostics

- An array met by a record of reads (`o.xs.map(f)` while `o` isn't known,
  later given an array) has every field the record needs, of the type a
  read of it has: only `length` was known, so any method read failed
  ("Property 'map' not found on type …[]").
- A member's flags not agreeing (assigned against read-only, own against
  on the prototype) is a mismatch in that member: the error named neither
  member nor types.
- Writing out a type for a diagnostic stays within its budget: a part
  written before (memoised) or stored in place was written whole, which
  for a type sharing its parts (elements chained through `appendChild`)
  ran out of memory.
- A failure inside a member of two records (or a class instance and a
  record) that isn't a plain mismatch (a property an array lacks, an
  arity, an infinite type) names the innermost member it is in and shows
  that member's two types, with the failure as the reason: ``Type mismatch
  in member `view.pane.rows`: expected '{size: Number}', found
  'Number[]'`` (help: `Property 'size' not found on type Number[]`). It
  used to show the two whole types only. Unrolling a recursive or nominal
  type keeps the two sides' order, so such a member's expected and found
  aren't swapped.
- A function that doesn't use `this` met by one that reads it, deep in two
  types compared as a whole (a class's instance against what its uses
  expect), names the member they are (`editor.say`) and shows both
  function types; the error was reported at the whole class with
  neither.
- A type mismatch inside two records (an object passed to a constructor
  or function whose parameter type is a large record) names the member
  that doesn't fit and shows that member's two types: ``Type mismatch in
  member `ask`: expected '(String) => String', found '(Number) =>
  Number'``, with the two whole records, trimmed to that member, in a note
  (and the note on record invariance when that is the cause). The error
  used to show the two whole records. A mismatch in a member's function
  parameters or array elements is that member's (`cb`, not `cb.x`).
- Type errors hold the types they compare and are rendered once, when
  reported, instead of when raised: a speculative attempt's error costs
  no rendering (and keeps no types where it can't be seen), so `subsume`
  can keep it, which is what lets it name the member.
- A mismatch between two types says where each side's part came from,
  as labels in the files they are in: for a function that reads `this`
  against one that doesn't, the call that made it a method (`o.ask(…)`,
  which passed its object as `this`) and the field of the object literal
  that is a plain function (or a method); for a member mismatch, the
  call or property read that gave the inferred side its type and the
  field of the object literal (passed directly, or by the `const` bound
  to it) that gave the other. A function's `this` bound to its object
  makes a recursive type: the type remembers the calls, so they are
  found after the class is generalised and used from another module.

### Browser APIs

- Typed arrays: `Int8Array`, `Uint8ClampedArray`, `Int16Array`,
  `Uint16Array` and `Uint32Array` join `Int32Array`, `Uint8Array`,
  `Float32Array` and `Float64Array` (each with `BYTES_PER_ELEMENT`; the Go
  backend stores into them as JavaScript does, a `Uint8ClampedArray`
  clamping). `new T(…)` is typed by its first argument's type: a length
  (or nothing), a view of an `ArrayBuffer`, `new Uint32Array(buffer,
  byteOffset?, length?)`, or a copy of a `Number[]` or another typed
  array. A buffer view no longer needs a declaration of its own.
- `TextEncoder.encode` gives a `Uint8Array`, and `encodeInto(string,
  bytes)` gives `{read, written}`; `TextDecoder(label?, options?)`'s
  `decode` takes a `Uint8Array` and `{stream}`.
- WebAssembly: a compiled module is its own type, `WebAssemblyModule`,
  and an instance `WebAssemblyInstance<E>` (`{exports: E}`).
  `WebAssembly.instantiate(bytes, imports?)` resolves to `{instance,
  module}`, `instantiate(module, imports?)` to the instance; `compile`,
  `new WebAssembly.Module(bytes)` and `new WebAssembly.Instance(module,
  imports?)`. What reads bytes takes a `BufferSource` (an `ArrayBuffer`
  or any typed array).
- `Error` is a type name (`(Error) => Undefined`); the error
  constructors take an optional message.
- `Worker<I, O>` (`new Worker(url, {type: "module"})`) and
  `MessageChannel<M>`; a worker's own scope, `self` (a
  `WorkerScope<I, O>`) and `postMessage`, with `--lib builtin:worker`.

### Weak references

- `FinalizationRegistry<T>` (`new FinalizationRegistry(cleanup)`,
  `register(target, held: T, token?)` with a target of any type,
  `unregister(token)`) and `WeakRef<T>` (`deref()` gives `T` or
  `undefined`).

### Generators

- `function*` declarations, expressions and `export`s, and `*m() { … }`
  methods of classes and object literals; `yield e`, `yield* it`, a bare
  `yield`, and `return` in them. A generator gives an `Iterator<T>` of
  what it yields (`{next: () => {done: Boolean, value: T},
  [Symbol.iterator]: T}`, in the stdlib), which `for … of`, a spread and
  `Array.from` iterate; an annotation `=> Iterator<T>` checks each
  `yield` against `T`. The printed program writes them as written.
  `async function*` isn't taken.

### DOM declarations

- `el.focus({preventScroll, focusVisible})`; an event's `detail` (a
  click's count); `append`, `prepend`, `before`, `after` and
  `replaceChildren` take several nodes (up to eight; inty has no variadic
  function type). Strings, which JavaScript also takes, aren't declared
  yet: a `T | String` parameter doesn't take an element whose node type a
  call hasn't pinned down.
- Nodes: `firstChild`, `lastChild`, `nextSibling`, `previousSibling`,
  `childNodes`, `nodeType`, `nodeValue`, `isConnected`; elements also
  `parentNode`, `offsetParent`, `getClientRects()` and
  `replaceChildren(...nodes)`.
- `document.createTextNode`, `createRange`, `getSelection`,
  `elementFromPoint`, `caretPositionFromPoint`, `caretRangeFromPoint`,
  `hidden`, `visibilityState` and `fonts.ready`.
- New types `DOMRect`, `Range<T>`, `Selection<T>` and
  `CSSStyleDeclaration`: an element's `style` and `getComputedStyle(el)`
  give the common properties as strings (`display`, `left`, `fontSize`,
  `cssText`, …) besides `getPropertyValue`/`setProperty`.

### JavaScript the parser and stdlib take

- `export class Name { … }` (and `export class Name;` for an external
  class).
- `from`, `of` and `as` are contextual keywords, names everywhere else:
  `const from = 1` is a binding.
- Array patterns take holes: `const [a, , c] = t`, `[, b] = t`.
- `async` methods, in classes and object literals; an async function's
  body keeps its `this` (the `Promise.resolve` lifting now uses an arrow).
- A class member may be named by a keyword (`delete(k)`, `default()`),
  as an object literal's may.
- Class methods and constructors take default and destructuring
  parameters, as plain functions do; a whole destructured parameter takes
  a default (`function f({a} = {a: 1})`).
- A constructor may run statements besides `this.f = …`: each runs where
  it stands, between the fields set before and after it, and may read
  those set before as `this.f`. A field is still set only by a
  `this.f = …` line of the constructor's own; a `return`, and a name the
  constructor declares that a method also reads, are rejected.
- Stdlib: `new Promise((resolve, reject) => …)`; `EventSource`;
  `XMLHttpRequest.open(method, url, async?, user?, password?)`; a regex's
  `lastIndex` takes a store (`re.lastIndex = 0`).

### Fixes from moving Rosaclef to 276dd1f

- An object-literal field's `/** @type {T} */` annotation checks its
  initialiser, as a `const`'s does: `/** @type {() => Undefined} */ mark:
  null` is an error ("expected '() => Undefined', found 'Null'"), where it
  was accepted and `hooks.mark()` threw. A field that starts as `null` is
  declared `T | Null`. (The `null` / `undefined` placeholder rule is gone.)
- An importer of a module that failed no longer reports errors in its own,
  correct code ("Property 'bank' not found in type Boolean", "expected
  'Boolean | Undefined', found '{pattern: …}'"). The failed module's names
  are typed `Error`; a type variable that met one stayed free and was
  pinned by its first use. It is now `Error` too: unifying with `Error`,
  indexing an `Error` value, a constraint on one and a spread of one all
  give `Error`.
- A binding written once after its initialiser, by a plain `x = e` in its
  own function, is narrowed after that write: the get-or-create idiom
  (`let x = m.get(k); if (!x) { x = []; m.set(k, x); } x.push(1);`) and
  the `exec` loop (`while (m) { …m[1]…; m = re.exec(s); }`) type-check
  without a `const` copy. See
  [docs/flow-narrowing-safe.md](docs/flow-narrowing-safe.md), "Extension:
  bindings written once".
- A tested property read again (`if (o.f) o.f()`) is still not narrowed:
  a getter can give a different value to each read, and a type doesn't say
  which fields are getters. Copy it into a `const` and test that.

### Multi-line annotations

Long type annotations can be written across lines, nicely laid out, and mean
exactly what they mean on one line (see
[docs/type-system.md](docs/type-system.md#long-annotations-across-lines)):

```javascript
/** type ScoreView = {
 *   id: String,
 *   fitWidth: Number,  // the width the page is laid out for
 *   engraveMs: Number, // how long the last engraving took
 * } */

/** function sideView(
 *   b: Builder,
 *   v: ScoreView,
 * ) => Undefined */
```

- A JSDoc `*` margin at the start of each line after the first is ignored, in
  `type`, `function`, `const`/`let`/`var` and `class` annotations, with the
  keyword on the first line or on the line after `/**`. With the keyword
  after a margin, the comment is an annotation only if its type parses;
  otherwise it is prose (`/**\n * function foo(bar) is deprecated …`), as
  before.
- `//` comments to the end of a line are allowed inside an annotation and
  ignored by the checker.
- Trailing commas are accepted after the last parameter of a function type,
  type argument, type parameter and tuple element (object fields already
  accepted one), and a union may start with `|`.
- Errors inside an annotation are reported at the offending name or
  character, on its own line, instead of across the whole comment. This
  moves the reported position of existing annotation errors (unknown type,
  wrong number of type arguments, rank-1 restriction, required parameter
  after an optional one) from the comment's start to the culprit.
- New `inty fmt [--check] [--width=N] <file | dir>...`: rewrites each one-line
  annotation longer than the width (default 100) one field, parameter or
  union member per line, with a `*` margin and a trailing comma. Short and
  already multi-line annotations, and all code, are left as they are, so it
  is idempotent. A rewrite is kept only if it parses to the same types as
  the original.

One-line annotations check exactly as before. Two edge cases of malformed
annotations change: a doc comment that starts like an annotation but stops
early (`/** const a: A, (b) */`) is now skipped whole instead of having its
leftover text read as code, and an unterminated `/** type …` is now an
unterminated-comment error.

### Fixes

- Classes that refer to each other (one names the other in an annotation,
  the other makes an instance of the first) are each their class's type
  wherever they meet: an instance made in a peer was the class's record,
  which a later use of the class refused ("expected '{buf, pane}', found
  'View'").
- An annotated method's type is its annotation's before any member is
  checked: a call of it through `this` in an earlier method is checked
  against the annotation, rather than giving its parameters the
  arguments' types.
- Checking Fresh's web client exhausted memory, two ways: a call
  argument's parameter was resolved whole to tell a `BufferSource`
  (exponential for a record whose methods' receivers are itself), and a
  long row chain (an object's fields added a few at a time) was unified a
  row at a time, without end when it ended in a recursive type. The
  first compares heads; the second compares the chain as one row once
  the unification is deep, and a unification nesting past 2000 levels is
  reported rather than recursed into.
- A method that uses no `this`, called through `this` twice before it is
  known (`this.g(this.g(v))`), no longer becomes one that reads `this`.
- A `for` loop's test narrows, in its body and update, a binding written
  only by the update (`for (let o = first(); o !== null; o = next(o))`).
- `a ?? b` of two types that don't join is their union, as `||`'s result
  is: `xs.at(0) ?? null` is `T | Null`.
- An object literal that leaves out an optional field of the record it is
  checked against is checked field by field (`props: {}` fits a
  `Dict<String>` field beside an absent `keep?`).
- A literal passed to a member of `this` in a method, before the object
  has its members, is checked against the member's parameter as at a
  call of a known method.
- Inside a class, its own type (named in an annotation in it) is its
  instance: `this` is one. A declaration whose annotations name a class
  is inferred after it.
- The printed program keeps a C-style `for` loop's `let`.
- `/** method m(…) => R */` above a method is its annotation, as the
  `function` form is: it was read as a prose comment, so the method's
  parameters were left generic and its class took type arguments for
  them.
- A callback passed to a member of `this` in a method (`this.walk(…,
  () => done)`) may take fewer parameters than the member passes, as at
  any call: it fixed the member's type to the callback's, and the class
  failed to check.
- A class that fails to check (an error in a method) is unknown where it
  is named, rather than a class generic in everything; the message for a
  class named without its type arguments names the field or method each
  is in.
- A call of an identity function (`Object.freeze(x)`) is checked at what
  is expected only when its variable is made by the call and nothing else
  constrains it: `check(o)` reading `o.n`, a function iterating its
  argument, and a method sharing its variable with its object's other
  members are synthesised as any call is (each was wrongly refused or
  leaked the expected type). Trying it no longer adds a second `has`
  constraint to inferred schemes.
- Generators: `next().value` is `T | Undefined` (`undefined` once done);
  `return e` with a value in a generator is refused; one that never yields
  gives nothing (`never`); a line break after `yield` ends it; a function
  in a generator's parameter default isn't its body.
- `static` before any member (`static *g()`, `static async f()`) is
  refused, as before a name: it was read as an instance member.
- `TextDecoder.decode` takes any `BufferSource`; an argument of a type not
  known yet is taken as a `Uint8Array`.
- `new Uint8Array(x)` takes a union of buffer kinds, and a value whose
  `byteLength` is read, as a source rather than a length.
- The printed program keeps a loop declaration's keyword
  (`for (const x of xs)` was printed `for (var x of xs)`).
- Go: `T.from(xs)` stores each number as a store does (clamped, or its low
  bits); a generator is reported as unsupported.
- A type alias's optional parameters (`b?: T`) shared presence variables
  with other aliases' and with ones inference made, so deciding one
  decided another: after a `Worker`'s `postMessage(msg)`, a
  `WorkerScope`'s `postMessage(msg, [buf])` was refused ("the function
  takes 2 arguments, but 2 are passed").
- `for (;;)`, `for (…; true; …)` and `do … while (true)` with no `break`
  don't fall through: a function ending in one doesn't also return
  `undefined`.
- A program's own `Iterator`, `ArrayBuffer` or `WebAssemblyModule` alias
  no longer stands in for the library's in a generator's type, a typed
  array's `buffer` or `WebAssembly.instantiate`.
- `/** this.x: T */` above a constructor's `this.x = …` line was ignored
  (read as a prose doc comment), so a field set from an unannotated
  constructor parameter stayed generic and the class took a type
  parameter for it. It now types the field: the value set there is
  checked against `T`, and so is the constructor parameter that flows
  into it. One anywhere else is an error rather than ignored.
- A class field's annotation that doesn't parse (`/** this.w: Wasm */`
  with `Wasm` generic) stopped the whole class from being checked: it is
  reported, the field's type is unknown, and the class is checked.
- A class that failed to check left its name pointing at a type with no
  definition: in modules checked after it, every use of an annotation
  naming it was an error (`expected '{grammars: …}', found 'μ134'`). It
  is now unknown there instead.
- `Object.freeze({fg, wavy: null})` returned where a `{fg: String | Null,
  wavy: String | Null}` is expected was rejected (`wavy`'s `Null` isn't
  `String | Null`), though the literal itself was accepted there: a call
  of a function giving back its argument, `<a>(a) => a` (`Object.freeze`,
  `structuredClone`, a program's own identity), where a type is expected
  now checks its argument against that type.
- A class whose method reads `this` (`get(i) { return this.n + i; }`)
  took a type parameter (`class 'A' takes 1 type argument (a type in
  method 'get')`), so `/** function f(a: A) */` was rejected: the
  method's `this` is the instance, a cycle the class's type is written
  out through, and the variable where that cut it was taken for one the
  class leaves open.
- A module's reads of a field of a value an importing module gives
  (`y.k` in a method an importer calls) wait for the importer's value,
  each resolved against its type. The first read of each name became the
  field of a record and the others were dropped: what they asked of the
  value was lost (with `const r = y.k; y.k.toUpperCase();`, an importer's
  `{k: 1}` was accepted, and rejected with the two reads the other way
  round), and an array or a string given didn't fit the record (an
  array's `map` read twice, at two types). So do the module's other
  requirements on such a value (an `Iterable`, an index, a store, a
  test), which were dropped at its end, and a module imported in between
  (one that imports none of what reaches the value) no longer decides
  them first. A read decided at a module's end leaves the field's kind
  open, as a read does: a getter or a class's method given for it fits.
  Fresh's web client: 22 errors to 11.
- A method call a generic function makes on its parameter (`ed.say(…)`)
  checks the method's own `this` against the receiver when the argument
  is known, as a direct call does: a method of another object, read off
  it (`new K().say`), was accepted, and ran with the wrong `this`.
- Generalising no longer depends on the order the checker meets things
  in: what a type reaches through a cycle of bindings is the same
  wherever a walk enters it, and a recursive type's body found to have no
  free variable during a speculative attempt is looked at again once the
  attempt is undone (a variable it held could be generalised). A
  type annotation's variables escaping into the context are found through
  any binding, not only the one of a variable's own.
- Binding a variable no longer walks everything the type it is bound to
  reaches (the occurs check, and the check for a recursive type) when the
  type can't reach the variable, which is what an index of the bindings
  mentioning each variable says: binding a variable to a type holding a
  large object went through the whole object each time. Fresh's web
  client: 12 s to 10 s, its `App` about 2.7 s to 1.7 s.
- Checking is faster where many functions are generalised with inferred
  recursive types around (an object whose methods take it as `this`), and
  inside large functions: Fresh's web client took 340 s, now 14 s (its
  `App` 30 s to 3 s, `Pane` 13 s to under 1 s). To find what the
  environment fixes, generalising walked through the substitution from
  each of the environment's variables, each such type's body, and each
  waiting constraint's types, on walks of their own, at every
  generalisation (nested functions' too). They are now one walk, and what
  it reaches is kept from one generalisation to the next, brought up to
  date from the bindings made since. A record's fields are shared between
  copies of it until one is changed: an object with many methods was
  copied whole at each binding read and each unification. And binding a
  variable to a row no longer copies the row's fields first to check
  whether it ends in that variable, which it rarely does.
- The fields a spread gives an object literal are fitted to the expected
  record before the members written after it are checked: in
  `list({ ...listProps(items), onActivate: (it) => … })` the spread's
  `items` says what `it` is, as `items` written out does, so `it.kind ===
  "ws"` narrows a union of records rather than fixing an unknown `kind`
  to `"ws"` ("expected '"header"', found '"ws"'").
- A method call on a value an importing module decides
  (`editor.say("hi")` on a `let editor` an importer sets) takes a
  function that uses no `this` as well as a method of the receiver, as
  JavaScript does (an arrow function ignores the receiver). The callee
  became a method of the receiver as the module ended, so an importer's
  `{ say: (t) => … }` was "a function that doesn't use `this`" where
  "one that reads `this`" was expected. Its `this` now waits for the
  importers and is still settled as a method of the receiver when
  nothing else decides it (also when a function the importer generalises
  first reaches it).
- A value of a type not known yet that is both iterated and read from
  (`for (const o of xs) …` and `xs.find(…)`) is a record of what its uses
  read, `[Symbol.iterator]` among them: an array fits it. Iterating such a
  record was an error ("an object isn't iterable"). A closed record, or one
  known to lack an iterator, still isn't iterable.
- A field written after a spread in an object literal is checked against
  the expected record's field, as it is without the spread: a callback
  given to `{ ...ui.BUTTON, onClick: () => { … } }` may take fewer
  parameters than its slot passes. It was inferred on its own and then
  compared, so `(s) => …` didn't fit `(String, Number) => Undefined`.
- A function value taking fewer parameters than its slot passes fits it
  (`ui.listProps("cards", ws, card)` with `const card = (w) => …`), as a
  function literal written in the call does: JavaScript drops the extra
  arguments. Only a literal was accepted; a named function, or one bound
  to a `const`, was "expected '(T, Number) => R', found '(T) => R'". Its
  parameters must still take what the slot passes and its result be the
  slot's; one needing more arguments than the slot passes is still
  rejected.
- Two recursive aliases being compared are assumed equal, while compared,
  as the instances they are, arguments included. Keyed by their ids alone,
  `P<Number>` agreeing with `Q<Number>` let `P<String>` agree with
  `Q<Number>` too: with `type P<A> = {v: A, next: P<String>}` and `type
  Q<A> = {v: A, next: Q<Number>}`, a `Q<Number>` passed as a `P<Number>`
  was accepted, and its `next.v`, a number, read as a string.
- A recursive alias whose recursive use builds a larger argument from its
  own parameter (`type Nest<A> = {next: Nest<{w: A}>}`, directly or
  through an alias it is defined with) is rejected where it is declared:
  its unrollings are ever larger types, so comparing two of them, keyed by
  their arguments, needn't end. A recursive use may pass the alias's own
  parameters, in any order, or types that don't mention them
  (non-expansive definitions, Kennedy and Pierce 2007).
- Unifying recursive types always ends, with no depth limit: the "Type
  too complex: unifying these recursive types did not terminate" error is
  gone. Its cause was a row whose tail led back to itself (`ρ = {| ρ}`, met
  where two mutually recursive classes' rows meet), which inty made into
  the recursive type `μX. {| X}`: a row that never ends, which extended
  any row it was unified with forever. A row ending in itself is now no
  recursive type: with no fields the equation says nothing, and
  `ρ = {F | ρ}` gives `ρ` the fields `F` and a new tail. Two rows whose
  tails lead, through the rows they are bound to, to the same tail (spreads
  whose result flows back into their operand: `o = {...{...o, a: 1}, b: 1}`)
  are compared as the one row each is, the shared tail taking the fields
  only one lists; taken a row at a time, each extended the other's bound
  tail with a fresh one without end. A recursive type met by a variable is
  compared once, keyed by the variable, whatever its type looks like by
  then.
- The language server answers hover, completion, and signature help in a
  file with a type error. A single error anywhere used to turn them off for
  the whole file, though inference had typed every other statement.
- The language server parses a file as the CLI does. It parsed without the
  source text, so a `return` at the end of a line returned the next line's
  value, and TS-style class field types were dropped.
- A type alias that doesn't parse is reported, and the rest of the file is
  still checked (the alias is an error type where it's used). It used to
  stop inference before the first statement, and the language server
  dropped the error, leaving a file with no diagnostics and no hover.
- `infer_program*` fails exactly when it collected an error, and the error
  it returns is the first collected. A read before initialisation used to
  be collected while the call succeeded.
- Hover on the name of an `export function`, `export async function`,
  class, or Lua `local function`. Their name's position was guessed from
  the statement's start, which lands in `export`, `class`, or `local`.
- An unknown type in a function type, `{ run: (String) => Item }`, is named
  (`unknown type 'Item'`) instead of reported as "expected ',' or ';'
  between object-type properties".
- An annotation that doesn't parse (`/** function f(a: String) => Item */`
  with `Item` undeclared) is reported, and the function or variable it
  annotates is checked as if it had none. The whole declaration used to
  fail, so its body was never checked: its parameters and locals had no
  types, and it was an error type wherever it was used.
- Hover off any name (in a function's body, or a declaration's initialiser)
  shows nothing. It used to show the enclosing function or variable.
- The language server resolves a saved file's imports, relative to it, as
  the CLI does: an imported name has its type, where it used to be an
  undefined variable. Only the open file's own errors are shown. Both build
  a program's environment (prelude, imports, Starlark `load`s) with
  `frontends::program_env`; the language server now starts Python and Lua
  from the same stdlib as the CLI, and Python from stdin sees its prelude.
- Hover and hints print types as diagnostics do, with one printer
  (`InferState::printer`): a type that is an alias's body, its parameters
  instantiated, by the alias's name (`items: PaletteItem[]`, `Box<Number>`),
  where they printed the whole record. A function type matches an alias's
  when it prints as the alias's: a checked annotation gives an unstated
  `this` none, which kept a record with a method from matching its alias,
  in diagnostics too.
- Hints leave out what an annotation states: the parameters and return
  type of a function with a `/** function f(x: T) => R */` annotation, and
  a variable annotated `/** const x: T */`. They repeated it, at length.
- `inty.json` is found from the file checked however it is named: `inty
  js/a.js` looked from `js` up to the working directory only, so a config
  above it (its `"libs"`, `"paths"`) was missed.
- `inty.json` `"libs"`: declaration files every module under the config
  is checked with, as `--lib` loads them, found from the file checked (the
  nearest `inty.json` above it). The language server, which takes no
  `--lib`, checked a project whose types live in a shared `.d.js` without
  them: every annotation naming one of its types failed, and was ignored.
  An entry's project libs are loaded once per run, a lib's errors are
  reported against it, and a config or lib that doesn't read against the
  entry.
- An import that fails (a path that doesn't resolve, a cycle, a name the
  module doesn't export) is reported, and its names are `Error`; the
  importer is still checked. It used to stop the importer.
- A module with type errors is reported against itself, and its importers
  see what it typed. It used to fail whole, every name imported from it
  `Error`.
- Hover on a member's property (`s.startsWith`, `o.a.b`) shows its type.
  It showed nothing: hover knew only names, and a method call's callee
  (`obj.m`) wasn't among the expression types inference records.
- Hints and hover name type variables one way, decided once per
  document: per top-level declaration, in reading order (`matching(items:
  a, q: b) -> c`). Hints were named across whatever range the editor asked
  for, so the same binding read `hits: b1` in one view and `hits: c` in
  another, and hover named its own (`hits: a`). Hover shows a binding as
  its hint does, with the constraints its type reaches (`hits: c where c
  has {map: …}`), and a generic binding's own variables (`<a>(a) => a`);
  a variable's `has` constraints print as one (`o has {label: u, detail:
  v}`).
- Hover shows what inference recorded for the word under the cursor: a
  name's declared type, or else the type of the innermost expression the
  word begins or ends (or the literal it is in) — `this`, a literal, a
  global, `new Map()`, each link of `o?.a.b`. It computed types of its own
  for a few cases and showed nothing for the rest. A test now walks every
  expression of the example programs and requires a recorded type for
  each, so a path that types an expression without recording it fails it:
  `check_expr` records in one place, as `infer_expr` does, and an optional
  chain records each link.
- A type error inside a function's body, a block, or a class's method no
  longer stops the rest of it being checked: a statement list collects what
  fails and goes on, at every depth, not only a program's top level. One
  error early in a class used to leave every method after it unchecked
  (no types, no hover).
- A generalised function's scheme no longer carries constraints on
  variables its type doesn't reach. A local generic `const` that read a
  variable of the enclosing function (`const lead = (it) =>
  it.label.startsWith(t[0])`) left a copy of its own constraints in the
  enclosing function's scheme (`y1 has {label: v1}, v1 has {toLowerCase:
  …}, …`), over variables no caller sees; so did a discarded function's
  parameter. Of the constraints a scheme takes, it now keeps only those
  whose subject (a receiver, a container) its type reaches: in every
  instance the others are on a fresh variable that can be whatever meets
  them. What stays pending is unchanged.
- Iterating a value an enclosing function returns, decided later as one
  that isn't iterable, is an error:
  `if (c) { const t = JSON.parse(s); for (const x of t) {} return t; }`
  then a generic local `const` and `return id(0)`. Generalising the local
  `const` deleted the pending `Iterable`, judging it unused, though the
  `return` would decide its container.
- `/** const a: …, b: … */` no longer splits a declarator at a comma inside a
  string literal type (`"a, b"`) or after an arrow inside type arguments
  (`Pair<() => A, B>`).
- An empty comment `/**/` ends at its own `*/`. It used to be read as the
  start of a doc comment running to the next `*/`, swallowing the code in
  between.
