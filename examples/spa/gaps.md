# Gaps found while writing a inty-checked SPA

This started as the list of inty limitations encountered while writing
the todo-list example in this directory. Several of them have since been
fixed — those entries are marked *(resolved)* and kept as a record of
what changed and why.

## Status summary

| # | Gap                                                  | Status       |
|---|------------------------------------------------------|--------------|
| 1 | No function hoisting                                 | *resolved*   |
| 2 | `const x /*: T */;` runtime-unsafe                   | *resolved*   |
| 3 | No nullability / optional types                      | *resolved* (postfix `T?` desugars to `T \| Undefined`) |
| 4 | No built-in DOM / `window` / event types             | *resolved*   |
| 5 | No String methods                                    | *resolved*   |
| 6 | No Array methods                                     | *resolved*   |
| 7 | `String` and `String[]` collide under indexing       | open         |
| 8 | Generic row-polymorphic helpers "forget" fields      | open         |
| 9 | Control-flow-dependent return typing is strict       | open         |
| 10| No ergonomic way to seed an empty typed collection   | *resolved*   |
| 11| No arrow functions                                   | *resolved*   |
| 12| No `let`                                             | *resolved*   |
| 13| No destructuring / spread / rest                     | *resolved* (spread in calls, defaults; rest parameters collect up to eight arguments of one type) |
| 14| No `class`                                           | *resolved* (no prototype chain — by design) |
| 14| No `async`/`await`                                   | *resolved*   |
| — | Inline `/*: T */` annotations not captured           | *resolved*   |
| — | Per-field annotations on object literals             | *resolved*   |
| — | Missing Math methods (log/sin/cos/atan2/…)           | *resolved*   |
| — | No `Object.keys`, `Array.isArray`                    | *resolved*   |
| — | No module resolution (`import`/`export`)             | *resolved*   |
| — | No `.d.js` emit from a checked module                | *resolved*   |
| — | `await` outside an async function                    | *resolved* (now errors at parse time) |
| — | Duplicate `const` in the same scope                  | *resolved* (now errors) |
| — | Constructor statics on primitives (`String.fromCharCode`, `Number.isInteger`, …) | *resolved* (callable rows) |
| — | Function-with-properties idioms (`arr.map(String)`)  | *resolved* (callable rows + row poly) |
| — | Private fields `#x`                                  | *resolved* (sentinel-keyed row entries; cross-instance access works) |
| — | `get foo()` / `set foo(v)` accessors                 | *resolved* (lowered to fields) |
| — | `delete o.a` silent unsoundness                      | *resolved* (now rejected at parse time) |
| — | ASI before `return` / `break` / `continue` / `throw` / postfix `++`/`--` | *resolved* |
| — | Bare-specifier imports (`@hotwired/stimulus`, `controllers/foo`) | *resolved* (`inty.json` paths/baseUrl) |
| — | `Date` global                                         | *resolved* (single pragmatic signature) |
| — | Arrow `this` inheritance / `let` per-iteration / `var` function-scope | **out of scope** (see "By design" below) |
| — | `class extends` (of an external base: *resolved*) / `super.m()` / static fields (static methods: *resolved*) | **out of scope** (see "By design" below) |

## Resolved

### 1. No function hoisting *(resolved)*

Previously, `function outer() { return inner(); } function inner() {...}`
failed with `Undefined variable: 'inner'` because inty resolved names
strictly in source order. Mutual recursion between peer functions was
equivalently blocked. The SPA's original workaround was a mutable
`var doRender = function () { ... };` placeholder rewritten at the bottom
of the file.

`infer_stmt_list` now packs adjacent `function` declarations into a
binding group and processes each group in two passes (hoist names with
fresh type variables, infer all bodies, generalise afterwards). Forward
references and mutual recursion between peers now type-check. The SPA
drops the `doRender` placeholder.

### 2. `const foo /*: T */;` without an initializer is a runtime syntax error *(resolved)*

`const x;` is a `SyntaxError` in every browser, so a file using it can
be type-checked but never loaded as a `<script>`. The SPA's workaround
was `var document /*: T */;`, which has its own fragility.

Resolved by the `stdlib/` approach (see gap 4): the `const x;` forms
live in `stdlib/*.d.js`, which the type checker parses but no JavaScript
runtime ever sees.

The related limitation that `/*: T */` inline annotations (as sketched
in `declare.md`) aren't actually captured by the scanner still stands —
only `/** var x: T */` doc-comment annotations are. The stdlib files
use the doc-comment form.

### 4. No built-in DOM / `window` / event types *(resolved)*

inty now ships `stdlib/core.d.js` and `stdlib/dom.d.js`, baked into
the binary via `include_str!` and auto-loaded before every user program.
Users get `document`, `window`, `console`, `Math`, `JSON`, `setTimeout`,
etc. without writing any declarations themselves. Pass `--lib <path>` to
load additional user libs, or `--no-stdlib` to skip the built-in ones.

Still imperfect: the DOM types are a deliberately simplified subset —
`getElementById` returns one flat "Element" shape with all the fields
the SPA uses, because without union types there's no way to distinguish
`HTMLInputElement` from `HTMLDivElement`.

### 5. No String methods *(resolved)*

`escapeHtml` originally looped character-by-character because
`s.replaceAll`, `s.split`, `s.indexOf` and friends were all undeclared.
After the built-in method dispatch in `builtins/mod.rs::string_method_type`,
the SPA's `escapeHtml` is now a five-line `.replaceAll` chain.

Covers `indexOf`, `lastIndexOf`, `substring`, `substr`, `slice`, `split`,
`trim`, `trimStart`, `trimEnd`, `replace`, `replaceAll`, `toUpperCase`,
`toLowerCase`, `charAt`, `charCodeAt`, `startsWith`, `endsWith`,
`includes`, `repeat`, `padStart`, `padEnd`, `concat`, `toString`.

### 6. No Array methods *(resolved)*

`push`, `pop`, `map`, `filter`, `forEach`, `reduce`, etc. now dispatch
through `builtins/mod.rs::array_method_type`, which hands out a fresh
function type per lookup — polymorphic methods like `map`/`reduce` get a
fresh accumulator or result-element variable so each call site infers
independently.

The SPA's `deleteTodo`, `clearDone`, `countRemaining`, `hasAnyDone`,
`renderList`, and all the per-item handler factories collapsed from
loop-based to one-liners (`state.todos.filter(t => t.id !== id)` etc.).

`find` is typed `(T => Boolean) => T` — inty has no union types, so
"not found" at runtime returns `undefined` regardless of the declared
type. Same trade-off `getElementById` makes.

### 11. No arrow functions *(resolved)*

`(x) => x + 1`, `x => x + 1`, `() => body`, and `{ ... }` block bodies
all parse now. The parser lowers arrows to `Expr::Function` with
`name: None`, so inference/decoration/printing are unchanged.

Not modelled: `this` binding. Arrow functions in JS inherit the
enclosing `this`; inty's function handler re-creates a fresh `this`
variable for every function regardless. The SPA happens not to care.

### 12. No `let` *(resolved)*

`let` now parses as an alias for `var`. Per-block scoping and the
temporal-dead-zone aren't modelled (a `let` inside a `for` still shares
one binding across iterations for inference purposes) but the statement
parses and the types fall out correctly.

## Open gaps

### 3. Nullability *(resolved — `T?` postfix sugar)*

inty has unions and now exposes them as `T?` in annotations:
`T?` desugars to `T | Undefined`. `?.` / `??` / `=== null` /
`=== undefined` / `typeof === "undefined"` narrow through unions
the same way `=== "circle"` narrows discriminator fields. The DOM
stubs no longer pretend `getElementById`, `querySelector` and
`closest` always succeed: they return `Element | Null`, and
`app.js` checks through one `byId` helper.

For DOM APIs that return `null` (not `undefined`), users write
the long form `Element | Null` — `T?` adds `Undefined` only,
matching TypeScript's `?:` convention.

### 7. `String` and `String[]` collide under structural indexing *(resolved)*

A function that only uses `s.length` and `s[i]` used to be forced to
one of `String` and `String[]` by unification order, and the other
caller was rejected. Property reads on a parameter are now constraints
(`a has {length: Number}`, see `docs/type-system.md`) resolved per call,
so the same function takes both:

```js
function count(s) { var n = 0; for (var i = 0; i < s.length; i++) { if (s[i] === "a") n++; } return n; }
count("banana");       // OK
count(["a", "b"]);     // OK
```

### 8. Generic row-polymorphic helpers "forget" fields *(resolved)*

`function removeById(arr, id) { return arr.filter(…) }` couldn't be
called with a concrete todo array at all: `arr` was inferred as an
object with a `filter` field, which an array doesn't unify with. It's
now `a has {filter: …}`, resolved against `Array.prototype.filter` at
the call, and `removeById(todos, 1)[0].text` is a `String`.

### 9. Control-flow-dependent return typing is strict

Any non-trailing branch that uses a bare `return;` forces the whole
function's return type to `Undefined`, and the trailing path must then
also return `undefined` explicitly. Handler bodies still need an explicit
`return undefined;` at the end (see `app.js` event handlers).

### 10. No ergonomic way to seed an empty typed collection *(resolved)*

An annotation on a `var`/`let`/`const` declaration with an initializer
works today — the annotation is parsed, unified with the initializer's
inferred type, and further operations are checked against the result:

```js
/** var todos: {id: Number, text: String, done: Boolean}[] */
var todos = [];

todos.push({id: 1, text: "hi", done: false});   // OK
todos.push({id: "bad", text: "hi", done: false}); // Type error
```

The SPA still seeds `state.todos` with two entries for illustrative
reasons, but the annotation form works and is now mentioned in the
comment above `state` so readers know the option is there.

### 13. No destructuring *(resolved)*

Object and array destructuring in `var`/`let`/`const` declarations
parses and desugars to a sequence of simple declarators sharing a
synthesised temp binding. Covers:

```js
const {a, b: renamed} = obj;        // -> const $t = obj, a = $t.a, renamed = $t.b;
const [x, y] = tuple;               // -> const $t = tuple, x = $t[0], y = $t[1];
const {a, ...rest} = obj;           // -> rest typed as obj's row minus a
const [head, ...tail] = xs;         // -> tail : T[] when xs : T[]
var merged = { ...defaults, x: 2 }; // -> right-biased row merge
var arr = [...xs, last];            // -> T[] propagation
```

Not yet covered: nested patterns (`{a: {b}}`), defaults (`{a = 1}`),
destructuring in function parameters, destructuring in `for`-loop
heads.

### 14a. No `class` *(resolved, partial)*

`class` declarations parse and desugar in the parser to factory
functions that return an object literal, matching the builder-pattern
style `test_builder_pattern.js` already exercises. Methods, a
constructor, and `new Class()` all work.

Class-body field declarations and access modifiers parse too:

```js
class Counter {
  private count: Number = 0;
  private name: String;
  constructor(name) { this.name = name; }
  inc() { return this.count + 1; }
}
```

Modifiers (`public` / `private` / `protected` / `readonly`) erase —
inty has no visibility model. Field annotations are accepted in
TS-style (`field: T`) and JSDoc-style (`/** field: T */`). A
declaration-only annotated field (no initializer, set in the
constructor body) moves its annotation to the constructor's
extracted property so the parameter is type-checked against the
declared type. Duplicate field declarations in the same class body
are rejected.

Getters and private fields are covered too. Fields are set in order, so
an initialiser reads through `this` only a field set before it (an arrow
function initialiser, run later, may use `this` freely); methods and
getters are on the prototype, so a spread doesn't copy them and a store
to one is rejected; and a class is called only with `new`. See
[type-system.md § Class Bodies](../../docs/type-system.md#class-bodies-fields-private-fields-accessors).

Not covered, by design: `extends` of a checked class (one with a body;
an external base is extended, see docs/type-system.md, "Extending an
external base"), `super.method()`, static fields and setters.

### 14b. No `async`/`await` *(resolved)*

`Promise<T>` is a new parameterised nominal type alongside
`Array<T>` and `Map<T>`. `async function foo(x) { ... return e; }`
parses and desugars in the parser to
`function foo(x) { return Promise.resolve((function() { ... return e; })()); }`,
which types `foo` at `(T) => Promise<U>` with no new inference
rules. `await e` is a unary operator whose type rule is "expect
`Promise<T>`, produce `T`". `.then` / `.catch` / `.finally`
dispatch as built-in methods on `Promise<T>` with fresh inner
type variables per lookup. `fetch`, `Promise.resolve`,
`Promise.reject`, `Promise.all` all ship in the stdlib.

Trade-off forced by no-unions: `.then`'s callback must return
`Promise<U>`, not `U | Promise<U>` like in JS. Passing a bare
value errors with "expected Promise<a>, found Number"; users
wrap with `Promise.resolve(x)` or make the callback itself
`async`. The most common pattern is to chain `async` functions,
so the cost is low in practice.

Not enforced: `await` currently type-checks anywhere, not just
inside `async function`. That's a parser-level concern (requires
tracking "in async context") and doesn't affect soundness of
the types produced.

## What's left in priority order

1. **Nullability** (gap 3) — the remaining open gap that blocks idioms
   like `getElementById` safety, `find` results, and `JSON.parse`. Needs
   a type-system extension (unions, options, or a `?T` sugar).
2. **`async`/`await`** (gap 14b) — needs a `Promise<T>` built-in plus
   parser arms for `async` / `await`; the rest falls out of existing
   generics. No other blocker.
3. **Destructuring, round 2** (gap 13 continued) — nesting, defaults,
   rest/spread, patterns in function parameters. All pure parser work.
4. **Inference polish** (gaps 7, 8, 9) — smaller scope but each one
   removes a footgun.
5. **Class extras** (gap 14a continued) — static methods *(done)*.

## Gaps found by checking all of Rosadore's `web/` (2026-12)

Checking every `.js` in Rosadore's frontend (its `#platform` layer,
workers and worklet) with inty `6d0b393` found these; see CHANGELOG.md,
"Fixes from checking all of Rosadore's `web/`", and the regression tests in
`crates/inty/tests/rosadore_regressions.rs`.

Resolved: reading an optional field (`f?: T`) no longer decides its
presence (a store still does, and stores a `T`); optional and default parameters are optional to callers; a
union of records told apart by a discriminant unifies with a copy of
itself; `async` returns are checked against `Promise<T>`'s `T`, and `new
Promise` takes the expected type; `e instanceof Error` narrows a caught
value, and every caught value has one type; rest parameters (up to eight
arguments of one type); `import("x")`; `extend const` in a declaration
file; a sibling `.d.js` for a relative import; `inty declarations --lib`;
`Array.isArray` narrowing; a field store through a union; `/** let x: T */
let x;`; type parameters in scope in a body's annotations; no "always
false" warning for `typeof o.m`; `builtin:node`; standard library members
(promise `then`/`finally`, variadic `Math.min`/`max`/`hypot` and
`push`, element, window, document and `fetch` members).

Still open:

- `F.prototype.m = fn`, `importScripts`/classic-script globals, the
  worker scopes (`builtin:sharedworker`, a two-way `MessagePort`), and
  `globalThis`.
- A `.catch` callback that changes the promise's type; `Object.assign` as
  a spread; a spread of a recursive alias.
- `a && b` / `a || b` with an operand whose type isn't known yet; a nested
  `function` declaration seeing an earlier narrowing; a zero-parameter
  listener inside its own recursive group; narrowing a possibly-missing
  constructor; `gl?.getExtension("X")?.loseContext()`.
- A getter filling a plain field; a closed record of `String`s read as a
  `Dict<String>`; an expected union pushed into an array literal of
  tuples; a module's `type` aliases leaking to files checked after it.
- Most of the standard library list (IndexedDB, BroadcastChannel,
  WebCrypto, WebGL 2, WebCodecs, event constructors, `Reflect.construct`,
  `navigator.clipboard` as optional, splitting `Element<T>`'s `T`).
- Rank-1 generic methods in a record (`getProgramParameter<V>`) are by
  design: a record's field holds a monomorphic type (see
  docs/type-system.md, "Type parameters").

## Additions beyond the original list

These weren't in the original 14 but got addressed alongside:

- **Inline `/*: T */` annotations** — scanner now captures them after
  the most recently emitted identifier, alongside the existing
  `/** var x: T */` doc-comment form. The form shown in `declare.md`
  finally matches what the tool does.
- **More Math / Object / Array static methods** — log/log2/log10, exp,
  all trig and hyperbolic functions, trunc, sign, hypot, LN2/LN10/
  LOG2E/LOG10E/SQRT2. Also `Object.keys` and `Array.isArray` as
  polymorphic declarations so each call site instantiates fresh.
- **ES6 module resolution** — `import "./foo.js"` and
  `import { a, b as c } from "./foo.js"` now resolve relative to the
  importing file, parse the target, infer it recursively, and merge
  the exported bindings into the env. Cycles error out explicitly.
- **`Promise<T>` / `async` / `await`** — new built-in parameterised
  nominal type (same shape as `Array<T>`). `async function` desugars
  to an IIFE wrapped in `Promise.resolve`; `await e` is a unary
  operator that unwraps `Promise<T>` to `T`. `fetch` in the stdlib
  returns `Promise<Response>`.
- **`.d.js` emit from a checked module** — `inty declarations
  <entry.js>` walks the module's effective export table and prints
  one `/** const NAME: T */ const NAME;` line per export. Internal
  bindings are omitted; re-exports flatten into inline schemes.
  Replaces `oxc`'s `IsolatedDeclarations` pass for downstream tools
  that publish a plugin's public surface. Programmatic API:
  `inty::declarations::emit_declarations(&CheckedModule)`.
- **Optional chaining (`?.`) and nullish coalescing (`??`)** — the
  parser builds a single `OptionalChain { head, segments }` AST node
  for chains containing at least one `?.`, so `a?.b.c` types as
  `T_c | Undefined` rather than erroring on the inner `.b` against
  a nullable. `??` is a dedicated `NullishCoalesce` node; result is
  `(T \ {Null, Undefined}) ∪ typeof RHS`. Non-nullable receivers
  type identically to `.` — `o?.name` on a non-null `o` produces
  just the field type, no `Undefined` widening. Idiomatic
  `arr.find(p)?.field ?? default` pulls a clean `T`.
- **Bundler (`inty bundle`)** — new `inty-bundle` crate plus a
  `bundle` subcommand. Walks the import graph from an entry `.js`,
  wraps each module in an IIFE that returns its export table, and
  rewrites cross-module references against a shared `__mods`
  registry. Output is a single QuickJS-eval-able JS blob plus a
  v3 source map. Cycle detection rejects with a clear diagnostic
  in v1; bare specifiers (`import _ from "lodash"`) are also
  rejected — the bundler supports relative paths only. Test suite
  includes a full QuickJS round-trip via `rquickjs` to verify
  emitted bundles execute without errors.
- **User-defined generic type aliases** — `/** type Foo<T> = ... */`
  declarations register a non-nominal alias whose body is parsed
  once and substituted at every reference site (`Foo<X>` is
  interchangeable with the inline form). Mutual references between
  aliases work; direct self-recursion is not yet expanded.
  Multiple type parameters parse left-to-right; arity mismatches
  are diagnosed at the call site. Plays naturally with row
  polymorphism — `Cancellable<T> = { result: Promise<T>, cancel:
  () => Promise<Boolean> }` was the motivating migration form.
- **TS-flavor type-annotation extensions** — the type parser now
  accepts the TypeScript syntax migration sources expect alongside
  the inty form:
  - Optional property `x?: T`: a field a value may leave out; reading it
    gives `T | Undefined` (see docs/type-system.md, "Optional fields").
  - Object types accept either `,` or `;` between properties; a
    trailing separator is allowed.
  - The `readonly` modifier is parsed and erased.
  - `any` and `unknown` reject with a span-anchored diagnostic
    that suggests "use a concrete type, or a closed union of the
    values you actually accept."
  - Intersection `A & B` rejects with "merge the rows into a
    single object type `{ ...fields of A, ...fields of B }`."
  - `never` continues to map to the empty union (`Type::never()`).
- **TS-flavor pretty printer** — `inty declarations --format=ts`
  emits `declare const NAME: T;` lines using lowercase TypeScript
  primitives, `;`-separated object types, `Promise<T>` /
  `Record<string, T>` / `T[]` for compound forms. Default
  `--format=inty` is unchanged. Lets `fresh` consume the
  generated declarations directly from any TypeScript-aware
  tooling.
- **Per-field type annotations on object literals** — the inline
  `/*: T */` form now also attaches to object property keys:
  `{ foo /*: Number */: 1, bar /*: String */: "" }`. The annotation
  is unified with the value's inferred type and the property is
  bound at the annotated type. Makes typed-empty-collection seeding
  in a state object readable:
  ```js
  let state = {
      todos  /*: Todo[] */: [],
      nextId /*: Number */: 1,
      filter /*: String */: "all"
  };
  ```

## SPA features used

The example in `app.js` ended up demonstrating every feature above.
What to look at for each:

| Feature | Where in `app.js` |
|---|---|
| Inline annotation with typed empty seed | `let state /*: {...} */ = {todos: [], ...}` at the top |
| Arrow functions | every event handler and `filter`/`map`/`forEach` callback |
| `let` / `const` | everywhere |
| String methods | `escapeHtml` (`.replaceAll` chain) |
| Array methods | `countRemaining`, `hasAnyDone`, `deleteTodo`, `clearDone`, `renderList` |
| Object destructuring | `renderTodoItem` (`const {id, text, done} = todo`) and the per-todo handler factory |
| Function hoisting | every handler closes over `render()`, which is defined at the bottom |
| Template literals | HTML string building throughout |
| Async / await / Promise | `persistTodos` and `save` for the Save button |
| Stdlib DOM + JSON | `document.getElementById`, `JSON.stringify` |

Modules aren't used in the main SPA because Chromium blocks
`type="module"` imports from `file://` URLs, which would make the
example stop running without a local HTTP server. A minimal
multi-file project demonstrating import/export lives in
`examples/modules/` — type-check with
`inty examples/modules/app.js`.

## By design (not going to fix)

A handful of JavaScript features are deliberately outside the scope
of inty. Marking them explicitly so they don't keep showing up
as "open" on the gap list.

**Prototype chain and anything that rides on it.** inty has no
inheritance model. Classes lower to factory functions returning an
object literal; that literal has no `__proto__`, no constructor
link, no dynamic dispatch through `prototype`. Consequently:

 * `class Child extends Parent` of a checked `Parent` — no way to
   express "Child's instance is also a Parent-shaped thing" without
   subtyping, which we don't have. (A parent declared without a body,
   a library's, is extended: the child's instance is the parent's
   record extended, and no checked method runs on it.)
 * `super.method()` — same root. (`super(…)` in a derived
   constructor is the base's `new`.)
 * `static` class fields — `static n = 1` is a binding with the
   class's name in front: declare a `const` or `let` beside the class.
   (Static methods and getters are taken: the class is a callable row
   with them.) The supported form of `extends` of a checked class is
   a factory holding the base's object: see "Classes" in
   [docs/type-system.md](../../docs/type-system.md).
 * `Object.prototype` / `Array.prototype` patching — user code
   can't walk prototypes because there aren't any to walk.
 * (Private fields, `#foo`, are taken: a class's own fields, which no
   other object has.)
 * Instance-of checks (`instanceof`) narrow only where it is true
   (`e instanceof Error`: `e` has `Error`'s fields): a record of a
   class's type needn't be an instance, so where it is false nothing is
   ruled out.

**Dynamic `this` semantics.** A function's `this` is a fresh type
variable in the current inference rule, the same for every call.
So:

 * Arrow functions don't inherit enclosing `this` distinctly from
   regular functions (both currently get a fresh `this` variable).
 * `.call` / `.apply` / `.bind` to rebind `this` isn't type-checked.
 * (Method detachment, `let f = obj.method; f()`, is caught: a
   function that reads `this` called without a receiver is an error.)

**`let` per-iteration binding and the temporal-dead-zone.** `let`
parses and lowers to the same AST node as `var`; inty treats
both as block-scoped for the purposes of where the name is visible
but doesn't model per-iteration bindings in a `for (let i ...)`
loop or the TDZ where referring to a `let` before its declaration
throws. These are runtime semantics irrelevant to types the way
inty uses them.

**`var` being function-scoped, not block-scoped.** `var` inside a
nested block is visible outside that block at runtime; inty
treats it as block-scoped, which is an over-approximation — the
false positives it produces are strict-but-sound.

If any of these become interesting enough to reconsider, the
minimum additions required are listed above: nominal class types
for inheritance, `this`-aware inference for arrow rebinding.
