# Patterns and idioms

Patterns for checking a real application with inty, collected from
[Rosaclef](https://github.com/sinelaw/rosaclef)'s `web/` (a ~6k-line
vanilla-JS DAW frontend, see [rosaclef-report.md](rosaclef-report.md)).
Some are good architecture whatever the checker; others worked around
inty's gaps. Each says whether it is still needed.

## Typed FFI boundary

*Still recommended.*

Keep untyped browser APIs behind one module whose typed surface is a
declaration file, and have the rest of the code import the module by a
mapped name:

```
web/
  lib/platform.js        plain JS, not checked: the browser API calls
  types/platform.d.js    its typed surface (declarations only)
  src/…                  import { listen, canvas2d } from "#platform"
```

```javascript
// types/platform.d.js
/** type Geo = { x: Number, y: Number, w: Number, h: Number } */
/** const measure: (Handle) => Geo */
export const measure;
```

The mapping lives where each tool looks for it:

- inty: `inty.json` `"paths": { "#platform": ["./types/platform.d.js"] }`;
- Node (tests): `package.json` `"imports": { "#platform": "./lib/platform.js" }`;
- the browser: an `<script type="importmap">` in `index.html`.

inty now also reads `package.json` `"imports"`, and prefers a `.d.js` next
to the `.js` it maps to. Putting the declarations beside the runtime file
(`lib/platform.d.js` next to `lib/platform.js`) makes `inty.json`
unnecessary. A mapped specifier always wins over a same-named file on
disk, as in Node.

The stdlib now covers much more of the platform (DOM events, canvas,
WebSocket, `ResizeObserver`, Web Audio, `fetch`, media devices, see the
[report](rosaclef-report.md)), so fewer APIs need the boundary; it remains
the way to type anything the stdlib doesn't, and to keep the checked code
testable without a browser.

**Buffer views** no longer need it: `new Float32Array(memory.buffer, ptr,
len)` and `new Uint8Array(buffer)` check (a typed array's `new` is typed by
the type of its first argument; one whose type isn't known yet is taken to
be a length, so annotate a parameter that holds an `ArrayBuffer`).

## Global alias lib

*Still recommended; the load-order constraint is gone.*

Shared type aliases live in one declaration file loaded with `--lib`
(`web/types/globals.d.js`). Aliases may now refer to aliases and classes
declared later in the same file, or recursively to themselves, so there is
no need to order them bottom-up or to put classes in a separate file loaded
first.

A lib that adds to a standard global (a classic script's `window.splash`,
`navigator.webdriver`) writes `/** extend const window: {splash: Splash |
Undefined} */ const window;` rather than copying `window` whole.

## Brand newtypes

*Use `nominal type` instead of empty classes.*

Integers with different meanings should not mix. Rather than an empty
`class InsertIx {}` per brand, declare nominal types next to the aliases
that use them, with identity casts in a small module (`x => x` at runtime):

```javascript
// globals.d.js
/** nominal type InsertIx = Number */
/** nominal type TrackIx = Number */

// brands.d.js (brands.js: `export const insertIx = (n) => n;` …)
/** const insertIx: (Number) => InsertIx */
export const insertIx;
/** const insertIndex: (InsertIx) => Number */
export const insertIndex;
```

`InsertIx`s compare with each other; `ix + 1` and `xs[ix]` need
`insertIndex(ix)`; an `InsertIx` is rejected where a `TrackIx` is
expected. See [design-notes.md](design-notes.md#newtypes--use-nominal-type).

## Dictionaries

*Entry-list codecs are no longer needed.*

A JSON object used as a map is a `Dict<V>` (also `{ [String]: V }`):

```javascript
/** type Device = { type: String, enabled: Boolean, params: Dict<Number> } */
const cutoff = device.params.cutoff ?? 1000;      // a read may miss: V | Undefined
for (const [key, value] of Object.entries(device.params)) { … }
```

Decoding `{key, value}[]` lists (and encoding them back) was only needed
because there was no such type.

## Dynamic output objects and generic decoders

*Still useful; `Dict<V>` covers the homogeneous case.*

`JSON.parse` returns a fresh type variable, so a generic decoder lets each
call site say what shape it expects:

```javascript
/** function decode<T>(text: String) => T */
function decode(text) { return JSON.parse(text); }
/** const project: Project */
const project = decode(text);
```

Build an outgoing message with an object literal of the right shape, or a
`Dict<V>` when its values have one type, rather than an open object from
`JSON.parse("{}")`.

## Flat description buffers and integer handles

*Still good design; no longer needed for speed or to avoid recursive aliases.*

Rosaclef's UI builds a flat array of nodes with parent indices and talks to
a backend through integer handles (a DOM backend in the browser, a memory
backend in Node tests). That keeps the UI testable without a browser.
Recursive aliases (`type Node = { children: Node[] }`) now work, and inty no
longer slows down on the DOM's big rows (the cost was copying them, see
[performance.md](performance.md)), so neither the flat buffer nor the
handles are needed to make the checker cope.

## Records instead of tuples

*No longer needed.*

Tuples are types: `[String, Number]`. An array literal where one is
expected is one; `t[0]` reads the first element with its own type, and
`const [a, b] = t` destructures. An unannotated heterogeneous array literal
is an error that suggests a tuple, a record, or an element union.

## Loops instead of `find` and narrowing on module-level data

*No longer needed.*

`XS.find(…)` on a module-level array, then `found ? found.v : ""` (or `!==
undefined`, `!= null`, `&&`, an early return), now narrows: a function
declaration is checked after the module-level declarations it reads, so it
sees their types.

A mutable binding (`let`) isn't narrowed, because anything that runs in
between may write it. Copy it to a `const` first:

```javascript
const t = term;
if (t !== undefined) t.write(s);
```

## Explicit numeric annotations

*No longer needed.*

inty has one number type, `Number`, as JavaScript has, so a field
initialised with an integer and later given a fraction is just a
`Number`. Which numbers are integers is for the Go backend to work out,
from where values flow; nothing in the program says it.

## Typed empty-array seeding for late-initialised state

*No longer needed.*

Late-initialised module state is a `let` of a union:

```javascript
/** let term: Term | Undefined */
let term = undefined;
function attach(t) { term = t; }
function say(s) { const t = term; if (t !== undefined) t.write(s); }
```

## Rank-1 workaround: top-level generic functions

*Still needed.*

A function stored in a record has one type for all its uses; keep generic
helpers at the top level and call them by name. See
[design-notes.md](design-notes.md#polymorphic-record-fields--rank-1-only-with-a-clearer-error).

## Enriched event rows

*Mostly no longer needed.*

Event listeners get a `DomEvent<T>`: one shape with the fields of pointer,
mouse, wheel, keyboard, input, focus, touch, drag and clipboard events
(`clientX`, `button`, `buttons`, `shiftKey`, `key`, `code`, `deltaY`,
`dataTransfer`, `target`, `preventDefault`, …). Read only the fields the
event you listen for has; a field of another kind reads as `undefined` at
runtime. Converting native events into a flat record of your own is still
the way to add computed fields (`targetLeft`) or to keep handlers testable
with a memory backend.

## Caught errors

*Narrow with `instanceof`.* A caught value is opaque, in `catch (e)` and in
`.catch((e) => …)` alike; `if (e instanceof Error) e.message` reads it.
`Object.assign(new Error(m), {near})`-style subclasses read as plain
`Error` after the test.

## `.catch((e) => Promise.resolve(false))`

*No longer needed.* A `then` or `catch` callback may return a value or a
promise: `.catch((e) => false)`.

## Handlers ending with `return undefined;`

*No longer needed.* A function falling off its end returns `undefined`,
and a concise arrow passed where the result is `Undefined` runs for its
effect: `(e) => list.push(e)`.

## Index-taking callbacks and zero-parameter callbacks

*No longer needed.* `xs.map((x, i) => …)`, `filter`, `forEach`, `some`,
`every`, `find`, `findIndex` and `reduce` pass the index (and the array),
and a callback may take fewer parameters than it is passed
(`xs.map(() => 0)`).

## Per-module checking

*No longer needed.* Errors in an imported module are reported in that
module (with a "required here" label where a generic function's body
requires what failed), each module is checked once per run, and
`inty src/*.js src/ui/*.js test/*.js` checks the whole tree in one run
(Rosaclef: 1.5 s). `inty --timings` shows where the time goes.

## AudioWorklet processors

*Now checkable.* An AudioWorklet module can be checked with
`--lib builtin:audioworklet`, which declares `AudioWorkletProcessor`,
`registerProcessor`, `sampleRate`, `currentTime` and `currentFrame`;
`class P extends AudioWorkletProcessor { … }` with a body is checked: the
instance has the base's `port` and the class's members, and the
constructor starts with `super()`. (The `Reflect.construct` constructor
function, or an external class declaration, is no longer needed.)

## Iterables declared as arrays

From the Fresh port. *No longer needed.* With no way to say "iterable of
X", a declaration said "array of X" — `Intl.Segmenter#segment` declared
as returning an array, which then failed at run time where the code used
an array method. Say what iterating it gives instead:

```javascript
/** type Segments = {[Symbol.iterator]: {segment: String, index: Number}} */
```

`for … of`, `[...it]` and `Array.from(it)` accept it; `it.map(…)` is
rejected, as in the browser. Strings, `Set`s and `Map`s iterate too, and
`new Set([...])` / `new Map([[k, v], …])` need no library override.
