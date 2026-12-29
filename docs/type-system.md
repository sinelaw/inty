# Type system

inty's inference engine is language-agnostic: every frontend lowers its surface
syntax onto a shared AST, and inference works on that AST. The examples below
use JavaScript syntax, but the underlying rules apply to the Python and Lua
frontends too.

## Features

### Full Type Inference

No annotations required — every type is inferred. Annotations are accepted (in JSDoc comments or inline) for documentation; inty can also emit them for you.

```javascript
function add(x, y) { return x + y; }
var n = add(1, 2);
```

Inferred:

```
function add<a> where Plus a => (a, a) => a
var n: Number
```

The function is polymorphic in any type that supports `+` (the `Plus` type class — see below). The call site instantiates it at `Number`.

### Parametric Polymorphism (Generic Functions)

`function id(x) { return x; }` works with any type. inty infers `id<a>(a) => a`:

```javascript
function id(x) { return x; }
var a = id(42);
var b = id("hello");
```

```
function id<a>(a) => a
var a: Number
var b: String
```

### Structural Typing (Row Polymorphism)

Objects are typed by their shape. A function that reads `.name` works on anything with a `name` field, regardless of what else the object carries:

```javascript
function getName(obj) { return obj.name; }
var person = {name: "Alice", age: 30};
var dog = {name: "Rover", breed: "Labrador"};
var n1 = getName(person);
var n2 = getName(dog);
```

```
function getName<a, b> where a has {name: b} => (a) => b
var n1: String
var n2: String
```

`a has {name: b}` is a *property constraint* (`HasProp` internally): `getName` works on any `a` from which reading `.name` gives a `b`. That's any object with a `name` field, whatever else it carries — and, for a property built-in types have, a string or an array too:

```javascript
function lastChar(s) { return s.slice(s.length - 1); }
lastChar("abc");     // String: a string has `slice` and `length`
lastChar([1, 2, 3]); // Number[]: so does an array
lastChar(42);        // error: a number has neither
```

inference doesn't decide what `obj` is when it meets `obj.name` on a value whose type isn't known yet. It records the constraint and resolves it once the type is known: a string's or array's built-in property (each read gets its own copy of a built-in method's type, so `s.slice(i)` and `s.slice(i, j)` can both be called on the same parameter), or an object's field. A constraint still open when the function is generalised becomes part of its type, like `Plus` below; the receiver determines the result, so a constraint on a variable the environment fixes fixes its result too (see `fd_determined`). A receiver nothing ever pins down is read as an object with that field, which is what inty inferred for every property access before `HasProp`. (One also read by position or iterated, `xs[0]`, `for (const x of xs)`, may be an array or a string as well: it is left undecided.)

A call of a method not known yet (`app.on("x", () => 5)`, `app` a parameter) is checked once it is, as a call of a known one is: a callback literal may take fewer parameters than it is passed, and an expression body's value is discarded where the callback returns nothing; a parameter declared optional may be left out; an object or array literal is checked against the parameter, field by field, so `{onClose: null}` fits a `{onClose: Null | (() => Undefined)}`. The literal waits as the constraint `Literal τ`, `τ` the parameter's type. So does a store, `app.last = v`, whose value flows into the field. In a declaration (`.d.js`), which has no literals, `τ` is the literal's own type. (Not so for a call of a parameter itself, `(h) => h(() => 5)`, nor of a property tested first, `o.f?.(() => 5)` or `if (o.f) o.f(() => 5)`: the function called is then one of a `() => Number`.)

An object spread (`{a: 1, ...o}`) takes the operand's fields over the ones before it. When the operand's type isn't known yet (a parameter nothing else constrains), which fields it writes over is decided at each use, once it is: a `Spread` constraint in the function's scheme, as `HasProp` is for a property read. So `function f(o) { return {a: 1, ...o}; }` accepts `f({})` (whose `a` is a `Number`), `f({a: 2})` and `f({a: "s"})` (whose `a` is a `String`), and `function g(o1, o2) { return {...o1, ...o2}; }` gives `g({a: "s"}, {a: 1}).a` the type `Number`. When the operand's shape is only partly known (a parameter whose fields are read), it may or may not have `a`, so the result's `a` is the literal's only if `o`'s `a`, when there is one, has the same type, and two such operands must agree on the fields neither names. An operand is an object: spreading a function is an error (a spread copies own properties, never a call signature).

### Operator Overloading (Type Classes)

`+` works on `Number` or `String`; `[]` works on `Array`, `String`, `Map`, or any indexable row, and storing through it (`c[i] = v`) on any of them but a `String`, whose characters are read-only (`IndexWrite`). A property store (`r.p = v`) needs an object (`FieldWrite`): a string's, an array's or a function's built-in properties aren't assigned, but for an array's `length`, which takes a number and truncates the array (`xs.length = 0` clears it; a larger length would leave holes, a fault like a read past the end). Both are encoded as type classes (`Plus`, `Indexable`) — the function is polymorphic in any instance, but the call site fixes a single one. `+` takes two operands of one type, and `Plus a` says that type is a number or a string, so `function add(x, y) { return x + y; }` is `<a> where Plus a => (a, a) => a`: `add(1, 0.5)` is a `Number`, `add("a", "b")` a `String`, and `add(1, "b")` an error. Property reads on values of unknown type (`HasProp`, above) are a third, structural class. A value tested for truthiness (`if`, `while`, `?:`, `!`, the left of `&&` / `||`) is `Testable`: any type but a function's or a promise's, which are always truthy, so that a test always comes out the same (a forgotten call or `await`), and but an annotation's type parameter, which may stand for a function. So `function pick(x) { return x ? 1 : 2; }` is `<a> where Testable a => (a) => Number`: `pick(0)` is a `Number`, and `pick(isReady)`, with `isReady` a function, an error. A function that may be missing says so (`(() => T) | Undefined`), and is then tested as usual. A value converted to a string or a number (`${x}` in a template literal, `String(x)`, `Number(x)`, an array's `join` and `toString`, which convert each element) is `Stringable`: a primitive; an array, tuple or optional of such; a typed array; or an object whose type declares a `toString()` or `valueOf()` that takes no argument and returns a primitive (a class with a `toString()` method, an `Error`). Any other object may have a `toString` of its own that isn't a function, as a record holds more than its type says, and `` `${{ toString: 1 }}` `` throws a `TypeError`. A function or a promise isn't one either: written as its source or `[object Promise]`, it is a forgotten call or `await`. So `function show(x) { return `<${x}>`; }` is `<a> where Stringable a => (a) => String`. What is thrown (`throw x`, a promise's `reject(x)`) must be `Stringable`, so a caught exception converts freely (`String(e)`, `` `failed: ${e}` ``). What `k in o` tests must be an object (`Keyed`): on a primitive or nothing it throws. So must the right of `x instanceof C` (that it is a class or a function isn't checked: `x instanceof {}` passes, and throws). An annotation's type parameter states it: `/** function show<T> where Stringable T => (x: T) => String */`.

A scheme's constraints are part of its written form, so declarations carry them: `inty declarations` prints `/** const add: <a, b, c> where Plus a b c => (a, b) => c */`, and the annotation parser reads the `where` clause back (`Plus t`, short for `Plus t t t`, `Indexable t i e`, `t has {name: T, …}`), so a consumer of the `.d.js` is held to them. A declaration longer than a line is laid out as `inty fmt` lays out written annotations, one parameter or field per line, with a `where` clause's constraints on lines of their own. A `Plus` on a type that is already known is decided when the binding is generalised rather than carried into its scheme, so `const f = function () { return g + g; }` with `g` a function is an error even if `f` is never called.

### Method Chaining & Builders (Equi-recursive Types)

Methods that `return this` produce equi-recursive types: the method's `this` parameter is unified with the object containing the method, so the chain types itself.

```javascript
var requestBuilder = {
    url: "",
    method: "GET",
    setUrl: function(u) { this.url = u; return this; },
    setMethod: function(m) { this.method = m; return this; },
    send: function() { return this.method + " " + this.url; }
};
var response = requestBuilder.setUrl("/api/users").setMethod("POST").send();
```

inty infers `setUrl` as `this: {url: String | c} => (String) => {url: String | c}` — the row variable `c` carries the rest of the builder along through the chain.

### Callable Rows (Functions with Statics)

Function values are rows. A plain function is a row carrying only an internal call signature; a constructor with statics is the same row plus extra named fields. So `String("hi")` and `String.fromCharCode(65)` both work uniformly: the call peels the row's call signature, the member access reads the named field — no special case for "constructor types."

```javascript
const c = String.fromCharCode(65);   // c : String
const s = String(42);                // s : String
const arr = [1, 2, 3];
const stringified = arr.map(String); // stringified : String[]
```

The last line is the payoff: passing `String` (a row carrying a call signature plus statics) where `arr.map` expects a function works via plain row polymorphism. No subtyping rule, no callable-vs-row asymmetry — `Type::Func` is purely a sub-component of a row, never a top-level value type.

In `.d.js` declarations, callable rows use a TS-style keyless call signature inside the row body:

```javascript
/** const String: <T> {
        (T) => String,
        fromCharCode: (Number) => String,
        fromCodePoint: (Number) => String
    } */
const String;
```

### Nullable / Optional Values (Postfix `T?`)

`T | Null` and `T | Undefined` are *sums*, as in the Lean model (`lean/Inty/Types.lean`, `Nullable` and `Optional`): a type of their own, holding either nothing or a `T`. However a union mentions `null` or `undefined`, it is the same sum — `T | Null | Undefined` is `Nullable (Optional T)` — and it prints as the union it reads as. A postfix `?` in a type annotation is `T | Undefined`.

- **Putting a value in.** Where a sum is expected (an annotation, a parameter, a declared return), a `T`, the sum's nothing, or the sum itself is accepted. A value whose type isn't known yet waits, as the constraint `Inject τ (T | Null)`, until its type is (binding it to the sum would guess). A sum is never unified with what it holds: a `Number | Null` is not a `Number`, and a `Number` variable doesn't become one.
- **Getting it out.** `x ?? d` is what `x` holds besides nothing, joined with `d`'s type; `x != null` (and the other tests below) narrows `x` to it in the branch. For an `x` whose type isn't known yet, that is the `σ` of the constraint `Strip τ σ`, which waits for `τ` (a sum gives its value, any other type itself). The other tests of an `x` whose type isn't known yet wait the same way, each a constraint named for it: `Truthy τ σ`, `NotNull τ σ`, `NotUndefined τ σ`, and of a field of `x`, `Is τ σ "kind" "row"` (`x.kind === "row"`), `IsNot τ σ "kind" "row"`, and `Truthy τ σ "ok"` and `Falsy τ σ "ok"` (`x.ok`, `!x.ok`), where `σ` is what the test leaves of a `τ`. And `x?.p` is `Chain τ ρ σ`: `σ` is the read's `ρ`, or `ρ | Undefined` if a `τ` may be nothing. (Not waited for, so not narrowed until the type is known: a test of a longer path, `x.a.kind === "row"`; of a number, `x.length === 0`; that a field is nothing, `x.next === null`, or by `!= null` that it is something; by `typeof` or `Array.isArray`; two joined by `||`, `x.k === "a" || x.k === "b"`; what `x.n || 3` leaves of `x.n`; and the cases of a `switch`. Annotate the parameter to narrow by them.) An `x` that is always nothing (`null ?? d`) is an error.

```javascript
/** function getNum(arr: Number[]) => Number? */
function getNum(arr) {
    return arr.find(function(n) { return n > 0; });
}

/** function safe(arr: Number[]) => Number */
function safe(arr) {
    return getNum(arr) ?? 0;
}
```

For DOM-style APIs that return `null` (not `undefined`), write the long form `Element | Null` explicitly — `?` adds `Undefined` only, matching TypeScript's `?:` convention.

#### Optional fields

A field declared `f?: T` in an annotation may be there or not: its presence is a variable (Rémy's), which each value of the type decides for itself (`{id: "a"}` leaves it out, `{id: "b", at: 2}` writes it).

- **Reading** `o.f` gives `T | Undefined`, as a `Dict`'s entry does, and decides nothing: a function that reads `k.at` can still be called with a `k` that has no `at`. Test it (`const at = k.at; if (at !== undefined) …`) or give it a default (`k.at ?? 0`).
- **Storing** `o.f = v` decides that the field is there, and takes a `T` (not `undefined`). (It can't leave the field optional: a function storing to its parameter's optional field is instantiated afresh at each call, so a caller could pass a closed record without the field and read it later at another type.)
- **Writing `undefined`** in it (`{id: "c", at: undefined}`) is an error: the field is there, and holds no `T`. That is TypeScript's `exactOptionalPropertyTypes`. It has to be, because a field that is there overrides: `{at: 0, ...k}` is typed `{at: Number}`, which `k`'s `at: undefined` would make `undefined` at run time. A field that may hold `undefined` says so: `at?: Number | Undefined` (left out, a `Number`, or `undefined`), or `at: Number | Undefined` (always written).
- When a use does decide it (passing the value where `f: T` is required, or where the record has no `f`), every value that wrote the field, or left it out, is checked against that decision, and a mismatch names the field: "expected 'a record with the field 'tag' (decided elsewhere)', found 'one without 'tag''".

### Unions: declared, not guessed

Branches that must produce one value — the two sides of a conditional, the `return`s of a function, the elements of an array literal, the sides of `??` — must have **one type**, as in Hindley–Milner and the Lean model. inty doesn't guess that disagreeing branches form a union: whether such a guess succeeds could depend on what happens to be known about each side at that point, which makes the verdict depend on statement order.

```javascript
function f(b) { return b ? 42 : "err"; }
// error: Branches have different types: '42' and '"err"'
```

A union is made by saying so. Where an annotation gives the expected type, each branch is *checked* against it instead of being joined:

```javascript
/** function f(Boolean) => Number | String */
function f(b) { return b ? 42 : "err"; }

/** const mixed: (Number | String)[] */
var mixed = [1, "two", 3];

/** var pt: {x: Number, y: Number} | {x: Number, z: Number} */
var pt = b ? {x: 1, y: 2} : {x: 3, z: 4};
var x = pt.x;    // Number — both arms expose `x: Number`
```

The join rules, none of which guesses:

- literals of one base type widen to it (`b ? 1 : 2` is `Number`; also inside tuples and objects);
- a value of a (declared) union or sum joined with one of its arms is that union or sum;
- a branch that doesn't complete (`return`, `throw`) contributes nothing, and statements (`if (c) n += 1; else break;`) aren't joined by value at all;
- a conditional one of whose branches is exactly `undefined` (or `null`) is the other branch's type or nothing: `xs.length > 0 ? xs[0] : undefined` is `Number | Undefined`, `c ? "a" : null` is `String | Null`. The branch itself says which sum, so nothing is guessed.

Other branches that are `null` or `undefined` — the `return`s of a function, an element, a side of `??` — are no exception: the sum is said, and each branch is injected into it.

```javascript
function find(xs, v) { for (const x of xs) { if (x === v) return x; } return null; }
// error: Branches have different types

/** function find<a>(xs: a[], v: a) => a | Null */
function find(xs, v) { for (const x of xs) { if (x === v) return x; } return null; }
var hit = find([1, 2], 2);    // Number | Null
```

A value whose type isn't known yet is unified with the other side, including a parameter whose properties are read (`HasProp`):

```javascript
function h(o, b) { const v = b ? o : "str"; return o.x; }
// error: Property 'x' not found in type String — `o` is joined with a
// String, so it is one; annotate `v` (or `o`) if a union is meant.
```

Reading a member of, or indexing into, a union pushes the operation through every arm; there the results do form a union (`{x: Number} | {x: String}` read at `.x` is `Number | String`) — derived from one that was declared. Unification itself is equality: a union is not any one of its arms. A value of an arm is accepted where the union is expected by *subsumption*, but a `String | Number` is never accepted where a `String` is needed.

In JavaScript annotations a class's name is its type (`/** const xs: (A | B)[] */`); Python annotations already name classes (`x: Dog | Cat = …`).

A class's type takes a type argument for each type its constructor and methods leave generic — a field set from a constructor parameter, the receiver of a method that reads `this` — though the class declares none. `class Box { constructor(v) { this.v = v; } }` is `Box<T>`: write `Box<Number>`, or pass a type parameter through (`/** function f<A>(b: Box<A>) => A */`). The error for a bare `Box` says which fields and methods the arguments come from.

`&&` and `||` return one of their operands. When both operand types are known, the result is what can come out: `a && b` is the falsy part of `a`'s type together with `b`'s, `a || b` the truthy part together with `b`'s. So `cond && maybeObj` (a `Boolean` and an `Undefined | {…}`) is `Boolean | Undefined | {…}`, fine as a test, and `name || "Guest"` with `name: String` is a `String`. An object, array or function is always truthy, so `obj && obj.x` is just `obj.x`'s type. With an operand whose type isn't known yet the two must agree, as before: nothing is guessed. The right operand is checked in the environment the left one leaves (`found && found.v` reads `v` of the narrowed `found`).

### Sum Types: Discriminated Unions & Narrowing (Predicate Refinement)

`typeof e === "..."`, `e === literal`, and `e.kind === "..."` *refine* a union-typed binding within a branch. Use this to write sum types in the canonical tagged-union style — a single value that is exactly one of several known shapes, distinguished by a literal discriminator:

```javascript
/** function area(s: {kind: "circle", r: Number}
                   | {kind: "square", s: Number}) => Number */
function area(shape) {
    if (shape.kind === "circle") { return shape.r; }
    else                          { return shape.s; }
}
```

This type-checks: inside the `if` branch, `shape` is narrowed to `{kind: "circle", r: Number}` so `shape.r` is well-defined. In the `else`, the negated predicate narrows it to `{kind: "square", s: Number}`.

`switch` on a literal-union discriminant gets the same narrowing per case, plus exhaustiveness analysis: a switch with no `default` whose cases don't cover every literal of the discriminant produces a warning.

The other predicates that narrow:
- `x === null` and `x !== undefined`, read by the *type* of the other operand, so a local `const undefined = 0` doesn't count;
- `x == null` / `x != null`;
- any of these tests of an optional chain, `x?.kind === "row"`, which is `undefined` for an `x` that is nothing: so it also says that `x` is something, and `x?.kind !== "row"` that it is nothing or another member;
- truthiness (`if (x)`, `!x`), with each language's rules;
- `&&`, `||` and `?:`, including their right operands (`q !== null && q.x > 0`);
- a disjunction of tests of one path: `if (s.kind === "row" || s.kind === "col")` narrows `s` to those two members (and `s.kind !== "row" && s.kind !== "col"` does in its `else`).

**A property's own type isn't narrowed.** A tag test picks a union's members, but `if (r.palette) use(r.palette)` with `palette: String | Null` leaves `r.palette` a `String | Null`: a record is mutable, and a call between the test and the use, or another reference to the same object, could store `null` there. Copy it into a `const` first: `const p = r.palette; if (p) use(p);` (the error says so, wherever such a value is used, an operator's operand included: `s.min !== null && 3 <= s.min`). This holds even with nothing between the test and the use (`if (o.f) o.f()`, `o.f ? o.f(x) : d`): each `o.f` is a read of its own, and a getter (`get f() { … }`) can give a function to the test and `null` to the call. An object with a getter has the same type as one with a field, so the checker can't tell the two reads give one value.

A test also narrows:
- the code after an `if` whose other branch always returns, throws, breaks or continues (`if (q === null) return 0; return q.x;`);
- the body of a `while` or `for` loop, and the code after a loop that has no `break`.

**Only bindings that never change are narrowed.** Narrowing applies to `const`s, parameters that the function never reassigns, and `let`s that are never reassigned. For any binding that is written after its initialiser, a test says nothing. This is Typed Racket's rule: a fact about a value holds as long as the value is the same, so a narrowing never has to end — not after an assignment, not in a loop, and not inside a closure that runs later. [docs/flow-narrowing-safe.md](flow-narrowing-safe.md) has the full argument. To narrow a variable you update, copy it into a `const` first.

**A binding written once follows its write.** A `let` (or a parameter, or a `var` declared once) that is written exactly once after its initialiser, by a plain `x = e` in the function that declares it (not from a closure), holds its first value until that write runs and a value of `e` ever after. So:

- after the statement `x = e;`, `x` is what every value of `e`'s type is (truthy, not `null`, not `undefined`), on every path and in every closure from there;
- after `if (c) { …; x = e; … }` (no `else`, the write one of the branch's own statements), `x` is what `c`'s false branch says or what `e` always is: the get-or-create idiom types;
- in `while (c) { …; x = e; … }`, the body up to the write sees what `c` says of `x`, when no closure mentions `x`: the `exec` loop types.

```javascript
let x = m.get(k);                      // Number[] | Undefined
if (!x) { x = []; m.set(k, x); }       // x: Number[] after `x = []`
x.push(1);                             // x: Number[]

let r = re.exec(s);                    // String[] | Null
while (r) { use(r[1]); r = re.exec(s); }
```

A store is checked at the binding's own type, never a narrowed one.

The `Array.prototype.find` builtin returns `T | undefined`, so the caller has to narrow before using the result:

```javascript
var arr = [1, 2, 3];
var v = arr.find(function(x) { return x > 0; });
var pick = (typeof v === "undefined") ? 0 : v;
```

```
var v: Number | Undefined
var pick: Number
```

### Class Bodies: Fields, Private Fields, Accessors

Class declarations desugar to factory functions returning a row of
methods + fields. `#name` private fields lower to a sentinel-keyed
row entry that JS source can't tokenise — accessible from inside the
class body via the parser's lowering, unreachable from outside. The
type printer renders the sentinel back as `#name` so error messages
stay readable.

```javascript
class Counter {
  #count = 0;
  inc() { this.#count = this.#count + 1; return this.#count; }
  get current() { return this.#count; }
}
const c = new Counter();
const n = c.inc();   // n : Number
const v = c.current; // v : Number
```

Cross-instance private access works the same way:

```javascript
class Pair {
  #x;
  combineWith(other) { return this.#x + other.#x; }   // both peeled to the same sentinel
}
```

Outside the class body, `obj.#name` is a parse-time error. Two
unrelated classes that both declare `#x` share the storage key
under the current pragmatic lowering — collisions are rare in
practice; per-class suffix is a future option.

**Fields are set in order.** JavaScript sets a class's fields one by
one, the class-body initialisers first and then the constructor's
`this.f = …` lines, on an instance whose later fields aren't set yet. So
in an initialiser (or the value of a constructor's `this.f = …`) `this`
may only be read as `this.f`, of a field set before it, and reads the
value that field was set to. Reading a later field, calling a method
(`this.m()`, which may read one), passing `this` on, or a function that
uses `this` is rejected. There are two exceptions. An initialiser that is a
whole arrow function, `f = () => this.n`, runs later, on the finished
instance, and is typed as a method of the instance (its own property). Any
other arrow function (`xs.map(i => this.n * i)`, `const add = v =>
this.xs.push(v)`) may read `this.n`, a field set before it that no later
line of the constructor sets again. It may run at once or after a method
has stored to the field, so `this.n` in it has the field's own type, and a
test of the field outside it says nothing inside. It may not store to a
field, call `this.m()` or pass `this` on, and in a class that extends a base
it may not use `this`. (`inty bundle` and `inty-go` don't take a class with
such a function yet.)

Fields written in the class body are set before the constructor runs,
wherever they are. The constructor's other statements run where they stand: before the last
`this.f = …` line they may read a field set above, and after it every field
is set, so there `this` is the whole instance (`this.reset()`,
`register(this)`, `this.n += 1`, a closure). `this.a = this.b = e;` and
`const n = this.n = e;` count as the lines they stand for. The fields are
those set in lines of the constructor's own: one first set inside an `if`
or a loop, or in a method (`reset() { this.v = 0; }`), is rejected, as is a
`return`.

```javascript
class P {
  x = 1;
  y = this.x + 1;           // ok: x is set before
  f = () => this.x + this.y; // ok: runs on the finished instance
  constructor(n) { this.z = this.y + n; }
}
class Q { a = this.b; b = 1; }        // rejected: b isn't set yet
class R { a = this.m(); m() { return 1; } } // rejected: a method call
class S {
  constructor(n) { this.n = n; this.reset(); } // ok: every field is set
  reset() { this.n = 0; }
}
```

**Class expressions.** `api.Sound = class { … }`, `const Point = class { …
}`, `return class { … }`, `define("x", class extends Base { … })` and the
like are the class declared just before the statement it is in, whose name
stands in the expression: making a class runs nothing, so it makes no
difference where in the statement it is made. `const Point = class { … }`
declares `Point` itself, a constant. Another anonymous class is named, in
types and messages, after what it is stored as (`Sound`) if the file uses
that name for nothing else, and `$class$0` or so if it does. A class
expression with a name of its own is refused when the file uses the name
outside the class. So is one in a parameter's default, the head of a `for` or a
`case`, whose scope the declaration would be outside of. A class's own name can't be
assigned to inside the class. An annotation can't name the instances of a
class called `$class$0`: declare the class, or write `const P = class { … }`.

**Static members.** A `static` method (an `async` or generator one too) or
getter is a member of the class itself, not of its instances: the class is
a [callable row](#callable-rows-functions-with-statics) with it. The
class's own methods and its other statics may use it by the class's name.
It is generic only as a method is: inside the class it has one type.
`this` in one (the class it is called on), static fields (declare a `const`
beside the class), `static { … }` blocks, setters and private ones are
rejected, and a store to one is too. `inty bundle` and `inty-go` don't take
a class with static members yet.

```javascript
class Hull {
  constructor(w) { this.w = w; }
  static area(h) { return h.w * 2; }
  static of(w) { return new Hull(w); }
  size() { return Hull.area(this); }
}
Hull.area(Hull.of(3));
```

**Methods and getters are on the prototype.** A class's methods and
`get foo() { … }` getters aren't the instance's own properties: a spread
`{...instance}` doesn't copy them, and a store to one is rejected (it
would make an own property where the type says there is none). The
instance's fields are its own and may be stored to. A field with the
same name as a method or getter is rejected. In an object literal, a
method shorthand is the object's own property, and a getter is its own
too. A store to any getter is rejected (it throws in strict code); a
spread copies the getter's value. A function reading a property accepts
an object with either kind. Setters (`set foo(v) { … }`) are rejected:
a store would run code inty doesn't model.

**`new`.** Only `new` calls a class (a call without it throws), so
`C(1)` is rejected. A class's type prints as `new (params) => Instance`,
and an annotation can declare a constructor so: `/** const C: new
(Number) => {n: Number} */`. `new F(…)` of any function gives back what
`F` returns, which must be an object: in JavaScript a primitive result is
replaced by the new object, so a function returning one can't be called
with `new`. A function that uses `this` (a pre-class constructor
function, `function F() { this.n = 1; }`) can't be called with `new`
either: inty has no type for the object it would fill in.

**Extending an external base, not a checked class.** `class Sub extends
Base { … }` with a body is taken when `Base` is a class declared without
one: an external class (below), here or in the module it is imported
from, or one of the library's constructors that are classes (`Error`,
`TypeError`, `RangeError`, `SyntaxError`, `ReferenceError`; the
AudioWorklet scope declares `AudioWorkletProcessor` as an external
class). A function declared without a body isn't one
(`new` on it needn't make an instance a subclass can extend), nor is a
re-exported name (`export { B } from …`; import it from its own
module). It is sugar for extension, not subtyping:

- the instance has every member of a `Base` instance (its prototype's
  included) and the class's own. The class may set a field the base has
  (to a value of the base's type, which the field keeps: `this.cur =
  null` over `cur: Number | Null`), but not override a method or getter
  of the base's prototype: the base's own code, its constructor among it,
  would call the class's on an instance whose fields aren't set yet;
- the constructor starts with `super(args)`, checked against `Base`'s
  constructor as `new Base(args)` is; neither its arguments nor the
  statements before it can use `this` (a `ReferenceError` in JavaScript),
  no constructor parameter or declaration may be named like the base, and
  without a constructor the implicit one calls `super()` (it takes no
  arguments: write one that forwards them);
- the methods, and the constructor after `super(…)`, see `this` as that
  record; in the constructor a field the class hasn't set is read off the
  base's instance (not a method or getter of the class's own, which would
  run on the incomplete instance);
- a `Sub` is not a `Base`: it has more fields, and a record's type says
  which it has. So a caught error narrowed by `e instanceof Error` (which
  may be a subclass's, or a host's with more fields) has `Error`'s fields
  and possibly others: it can be read, rethrown, passed to a function that
  reads fields or to a generic `reject`, but not where the closed `Error`
  record is declared.
- the base's declaration is trusted, as any declaration is: a method it
  declares returning a record (a fluent `add: (n: Number) => {n: Number}`
  that returns `this`) gives that record on a subclass's instance too,
  without the subclass's fields. Declare such a base's methods with their
  `this` (`add: (this: Builder, n: Number) => Builder`), which a
  subclass's instance doesn't fit.

```javascript
class Failure extends Error {
    constructor(message, near) { super(message); this.near = near; }
    where() { return this.message + " near " + this.near; }
}
```

A checked class can't be extended: its methods are checked with its
instance as `this`, and the instance's type says which fields it lacks (a
spread of `this` relies on that), so a base method would not be safe on a
subclass instance, which has more. Write a factory that builds the object
instead, holding the base's object rather than being one, as
[examples/spa/gaps.md § "By design"](../examples/spa/gaps.md) explains:

```javascript
/** type Counter = {n: Number, add: (Number) => Undefined} */
/** function counter(start: Number) => Counter */
function counter(start) {
  /** const self: Counter */
  const self = { n: start, add: (k) => { self.n += k; } };
  return self;
}
// What `class Labelled extends Counter` would be: it holds a `Counter`.
/** function labelled(name: String, start: Number) => {count: Counter, name: String, show: () => String} */
function labelled(name, start) {
  const count = counter(start);
  return { count, name, show: () => `${name}: ${count.n}` };
}
```

(Spreading the base's object in, `{ ...count, name }`, copies its fields:
`add` would then change the copy's `n`, not the new object's.)
`super.method()` is rejected too, and `inty bundle`
doesn't bundle a class that extends (its lowering, for checking only,
would lose the base's prototype).

**External classes.** A class implemented elsewhere is declared without a
body, by a `class` annotation, as `/** const X: T */ const X;` declares a
value:

```javascript
/** class Point(x: Number, y: Number) { x: Number, y: Number, norm: () => Number } */
class Point;
/** class Gain extends AudioWorkletProcessor { gain: Number } */
class Gain;
```

It is a constructor taking the parameters (or, without them, its base's)
whose instances have the members and, with `extends`, every field of the
base's instances a member doesn't redeclare. A member of function type is
a method on the prototype (not copied by a spread, not stored to); the
modifiers `proto` and `readonly` declare another member so, as for a
getter: `{ proto readonly area: Number }`. Such a declaration, like a
class with a body, extends only a class or constructor itself declared
without a body: no code inty checks runs with another class's instance as
`this`. Whether a binding is declared without a body is the binding's: an
import of one is one, and a checked class of the same name elsewhere
isn't.

### Modules (ES `import` / `export`)

inty resolves `import` statements relative to the importing file's
directory and threads inferred types across the module graph. Visibility
is explicit: only what's marked `export` is reachable from another
file, and importing a private binding is a structured error.

```javascript
// identity.js
export function id(x) { return x; }

// app.js
import * as ns from "./identity.js";
var n = ns.id(42);
var s = ns.id("hello");
```

```
var n: Number
var s: String
```

`import * as ns` builds a first-class module type rather than an object,
so each `ns.foo` access re-instantiates the export's scheme — `ns.id`
stays polymorphic across uses. Default imports, named exports and
imports (with renaming), `export default`, and re-exports
(`export … from`, `export * from`, `export * as ns from`) are all
supported. See [../modules.md](../modules.md) for the full design and
`examples/modules/` for runnable fixtures.

#### Path aliases and stub packages (`inty.json`)

Bare specifiers (`@hotwired/stimulus`) and root-relative names
(`controllers/foo`) resolve via an optional `inty.json` at any
ancestor of the importing file. The format mirrors tsconfig-paths:

```jsonc
{
  "baseUrl": "./src",
  "paths": {
    "@hotwired/stimulus": ["./inty-stubs/@hotwired/stimulus.d.js"],
    "controllers/*":      ["./controllers/*"]
  }
}
```

Resolution order: a relative or absolute path names a file, or the declaration file beside it when there is one (`./vendor/x.mjs.d.js` for `./vendor/x.mjs`; `./x.js.d.js` or `./x.d.js` for `./x.js`), which the checker reads in its place, so a vendored module inty can't parse needs no import-map name; any other
specifier goes through the exact-match `paths`, then the wildcard
`paths` (most specific first), then the nearest `package.json`'s
`"imports"` (Node's `#name` subpath imports, conditions and `*` patterns
included; a `.d.js` next to the mapped `.js` is preferred, since the
runtime file is usually untyped), then a same-named file, then
`baseUrl`. A mapped specifier wins over a file of the same name, as in
Node. Third-party `.d.js` stubs live wherever the `paths` map points;
inty doesn't ship npm-package types itself.

Each module is checked once per run, and every importer sees the same
module: its state (a mutable exported object) is shared, so two
importers' uses of it must agree. A module's leftover constraints are
solved when it has been checked, so an error in it is reported in it,
but for those on what its importers may still decide (what they put in
an array it exports a function to add to), which wait for them: in a run
over several files, for the last of these, so that where the module itself
is given doesn't matter. (Two importers are checked in the order given, as
two statements are in the order written: the first to decide a shared type
decides it, and the other is where a disagreement is reported.) Also,
an integer-literal field its importers write a fraction into is a
`Number`, as in one file. `inty a.js b.js …` checks several files in one
run the same way.

### Faults

inty's guarantee is that a program it accepts doesn't go wrong: it never
calls what isn't a function, reads a property a value doesn't have, or
mixes values of different types. It may still stop at one of these
faults, which are not violations of that guarantee:

| Fault | Where | In `dynamics` | In the Lean model |
|---|---|---|---|
| Out of bounds | an element read at an index an array or a string hasn't, or a store past an array's end (see [Primitive and compound types](#primitive-and-compound-types)) | `Stuck::OutOfBounds` | `Fault.outOfBounds` |
| A use in the dead zone | a `let`, `const` or `class` used before its declaration has run, by a function called too early (see below) | `Stuck::DeadZone` | outside its fragment |
| An uncaught exception | a `throw` no `catch` catches | `Stuck::UncaughtThrow` | `Result.thrown` |
| Out of fuel | `dynamics`'s step limit (a program that doesn't end) | `Stuck::FuelExhausted` | `Result.timeout` (its clock) |

The model's soundness theorem (`lean/Inty/Soundness.lean`, `eval_sound`)
says a well-typed program ends in a value of its type or in one of these,
and never gets stuck otherwise.

A use in the dead zone that inty sees run (`x; const x = 1;`, or in a
function called by its name before then) is an error: on any path that
reaches it, it throws. One in a function
that is stored or passed on before the declaration has run
(`new Gallery({ list: () => app.list })` above `const app`) throws a
`ReferenceError` only if something calls it by then, which inty doesn't
know. It is a **warning**, one for each variable however many functions
use it. A timer's callback (`setTimeout`) and the part of an `async`
function after its first `await` run later, and aren't warned of unless an
`await` comes before the declaration; if an exception ends the code first,
they may still find the dead zone. (A gap: a `class` used before its
declaration isn't reported either way.)

`undefined` is another matter: a value of the wrong type. A `let x;` (or a
`var`) read where it may not have been assigned has the type `T |
Undefined`, so a use that needs a `T` is an error until a test rules
`undefined` out. Assigned means on every path: by both branches of an `if`,
by the `try` and the `catch`, by every `case` and a `default`; not by a
loop's body, which may not run, nor by a function only passed on, nor by an
`async` one whose call isn't awaited (see [TDZ
diagnostics](scc-inference.md#5-tdz-diagnostics)).

## Unsupported JavaScript Idioms

A binding's type is fixed at declaration. Operators that combine values still need their operands' types to agree. Output below is verbatim from `inty --no-color`.

**No variable type changes.** Assignment unifies with the binding's existing type. A `let` or `var` that is assigned after its initialiser has one type, never a polymorphic one: `let id = function (x) { return x; }` can be called at two types only if it is never reassigned, as a `const` can.

```javascript
// ❌ Rejected
var x = 1;
x = "hello";
```

```
Error: Type mismatch: expected 'Number', found 'String'
   ╭─[ <stdin>:2:1 ]
   │
 2 │ x = "hello";
   │ ─────┬─────
   │      ╰─────── Type mismatch: expected 'Number', found 'String'
```

**No type coercion at `+`.** The `Plus` class requires both operands to be the same instance.

```javascript
// ❌ Rejected
var msg = "Count: " + 42;
```

```
Error: Type mismatch: expected 'Number', found 'String'
   ╭─[ <stdin>:1:11 ]
   │
 1 │ var msg = "Count: " + 42;
   │           ───────┬──────
   │                  ╰──────── Type mismatch: expected 'Number', found 'String'
```

**No reading a record with a key known only at run time.** `o[k]` on a record needs `k` to be a literal (`o["x"]` reads the field `x`, as `o.x` does). A string variable may name no field, and then the read gives `undefined`. An object used as a string-keyed map is a `Dict<V>`, whose read gives `V | Undefined` (see [Primitive and compound types](#primitive-and-compound-types)).

```javascript
// ❌ Rejected
const o = {x: "s", y: "t"};
function get(k) { return o[k]; }

// ✅ Accepted
/** const d: Dict<String> */
const d = {x: "s", y: "t"};
function get2(k) { return d[k] ?? ""; }
```

```
Error: Type '{x: String, y: String}' is not an instance of Indexable (a key known only at run time may name no field: use a literal key, or a `Dict<V>`)
   ╭─[ <stdin>:2:26 ]
   │
 2 │ function get(k) { return o[k]; }
   │                          ──┬─  
   │                            ╰─── Type '{x: String, y: String}' is not an instance of Indexable (a key known only at run time may name no field: use a literal key, or a `Dict<V>`)
───╯
```

**No `&&` / `||` between values of different types.** `&&` and `||` return one of their operands and inty unifies them, so `1 && "hi"` is rejected. The default-value pattern `name || "Guest"` only works when `name` is also `String`.

```javascript
// ❌ Rejected
var x = 0 || "fallback";
```

```
Error: Type mismatch: expected 'Number', found 'String'
   ╭─[ <stdin>:1:9 ]
   │
 1 │ var x = 0 || "fallback";
   │         ───────┬───────
   │                ╰───────── Type mismatch: expected 'Number', found 'String'
   │
   │ Help: In JavaScript, `||` returns one of its operands
   │       (not a boolean), so both operands must have
   │       compatible types.
   │
   │       Left side has type:  Number
   │       Right side has type: String
```

**No optional properties on inferred row types.** Object literals produce *closed* rows: a property that wasn't written into the literal can't be read out.

```javascript
// ❌ Rejected
var u = {name: "Bob"};
var age = u.age;
```

```
Error: Property 'age' not found in type {name: String}
   ╭─[ <stdin>:2:11 ]
   │
 2 │ var age = u.age;
   │           ──┬──
   │             ╰──── Property 'age' not found in type {name: String}
```

(Optional values exist for built-ins that explicitly return them, e.g. `Array.prototype.find` returns `T | undefined`. See the narrowing example above. Annotations can use the postfix `T?` sugar for `T | Undefined`: `/** function getUser(): User? */`.)

**Narrowing requires an explicit union type.** `if (typeof x === "string")` only refines `x` if `x`'s type is already a union containing `String`. Without an annotation, the parameter is inferred from the branch bodies, and the condition can't widen it after the fact.

```javascript
// ✅ Works (annotation makes x a union)
/** function f(x: String | Number) => Number */
function f(x) {
    if (typeof x === "string") { return x.length; }
    else                        { return x; }
}
```

## Type Annotation Syntax

Type annotations are optional — every type is inferred — but can be written for documentation, narrowing (see [Sum Types](#sum-types-discriminated-unions--narrowing-predicate-refinement) above), or to declare ambient bindings in `.d.js` stubs (`/** const c: T */ const c;`). An annotated `let` without an initialiser, `/** let x: T */ let x;`, is not one: it is a variable holding `undefined` until a value is stored, of type `T | Undefined`. Some higher-ranked types *require* a type annotation, but I'm hoping these turn out to be rarely needed.

Two forms of type annotations:

- **Doc-comment statement** preceding a declaration: `/** var x: T */`, `/** function f(...) => T */`, `/** const c: T */`, `/** type Name = ... */`. A class's or object literal's method takes the `function` form, named for it (`/** function open(x: String) => Number */` above `open(x) { … }`; `/** method open(…) => … */` says the same): its body is checked against it and callers see its type. Its `this` is the object it is on, so the annotation doesn't say `this:`; and a method's type is the same at every call (it is a member of its instance), so the annotation has no type parameters (`<a>`), which on a function mean "for every type". An async function or method may be annotated `async function` or `async method`, the same as `function` and `method`. The annotation gives the whole type, so its result is written `Promise<R>`, as in TypeScript (`/** async function load(path: String) => Promise<String> */`). (Until this release that form was taken for prose and typed nothing.)
- **A class's field**: `/** this.x: T */` directly above a constructor's `this.x = …` line (the TypeScript-style `x: T;` in the class body says the same). The field's type is `T`: the value set there is checked against it, as a `const`'s is (and so a constructor parameter set into the field is a `T`), and the class names `T` rather than leaving a type parameter for the field. A field is annotated once; such an annotation anywhere else (a method's line, a line after another statement) is an error, since it would type nothing. One that doesn't parse is reported, and the field's type is then unknown, so the rest of the class is still checked.
- **A class's constructor**: `/** method constructor(x: T, y: U) => Undefined */` above it types its parameters, named and in order as the constructor has them. A type there may name a class declared later in the file. A field set from a parameter is then of its type, and the class takes no type argument for it. The annotation must fit the constructor: as many parameters, the same names, a return of `Undefined` (`new` gives the instance). A parameter can't be marked optional (`y?: U`), since `new` passes the constructor all of them: declare it `y: U | Undefined` and pass `undefined`. (Until this release the annotation was skipped, typing nothing.)
- **Inline trailing comment** on a binder or parameter: `var x /*: T */ = 1`, `function f(x /*: Number */) { ... }`.

JSDoc `/** @type {T} */` is also accepted, attached to the next object-literal field. The field is declared at `T`, and its initialiser is checked against `T` as a `const`'s is, `null` and `undefined` included: a field that starts as `null` and is filled in later is declared `T | Null`. `typeof Helper` inside `T` resolves to the value type of a binding in scope:

```javascript
const api = {
  /** @type {(typeof helper) | Null} */
  run: null
};
function helper(n) { return n + 1; }
api.run = helper;
const run = api.run;
run ? run(5) : 0;          // typed via `@type {(typeof helper) | Null}`
```

See [jsdoc-at-type.md](jsdoc-at-type.md) for the full rule.

### Long annotations across lines

An annotation can be written across lines, one field, parameter or union member per line, and means exactly what it means on one line. The recommended style is JSDoc's: the type starts on the keyword's line, every following line has a `*` margin, the last item has a trailing comma, and the closer shares its line with `*/`:

```javascript
/** type ScoreView = {
 *   id: String,
 *   size: Number,
 *   fitWidth: Number,  // the width the page is laid out for (follows `width` less often while resizing)
 *   engraveMs: Number, // how long the last engraving took
 * } */

/** function sideView(
 *   b: Builder,
 *   v: ScoreView,
 *   c: Cached,
 * ) => Undefined */
function sideView(b, v, c) { /* … */ }

/** const layout: {
 *   width: Number,
 *   pages: { n: Number, top: Number }[],
 * } */
const layout = { width: 0, pages: [] };

/** type Shape =
 *   | { kind: "circle", r: Number }
 *   | { kind: "rect", w: Number, h: Number }
 */
```

- **Margins.** On every line after the first, a leading `*` (after any spaces or tabs, and followed by one optional space) is a margin and is ignored, as JSDoc does. Lines with only a `*`, blank lines, and lines without a margin are fine too. A `*` that isn't at the start of a line is left alone. The keyword may also go on the line after `/**` (`/**` ⏎ ` * type ScoreView = {` …); written that way, the text must be an annotation in shape (`type X =`, `const c:`, `function f(` or `function f<`, `class C {`/`(`/`<`/`extends`) and its type must parse, so an ordinary JSDoc block whose prose starts with "function …", "type Foo = the kind …" or "const total: the running total" stays documentation. (A syntax error in an annotation written that way therefore isn't reported: it reads as prose. Put the keyword on the `/**` line to have it checked.)
- **Trailing commas** are accepted after the last field of an object type, parameter of a function type, element of a tuple, type argument (`Map<K, V,>`) and type parameter (`<T, U,>`, `type Pair<A, B,> = …`). A union may start with `|`, so its members line up one per line.
- **Comments.** `//` to the end of the line is a comment, anywhere in a `/** … */` annotation (outside a string literal type such as `"http://"`). It is the only comment syntax inside an annotation: `/* */` can't nest inside a doc comment. Comments are ignored by the checker.
- **Errors** in a multi-line annotation are reported where they are: a typo in a field on the seventh line is reported at that line and that field's column, not at the comment's first line. (One-line annotations get this too: the error points at the offending name.)

`inty fmt` lays out long annotations in this style for you (see [Formatting annotations](#formatting-annotations-inty-fmt)).

#### Formatting annotations (`inty fmt`)

```sh
inty fmt web/                  # rewrite every .js file under web/ in place
inty fmt --check web/          # list what would change; exit 1 if anything would
inty fmt --width=120 app.js    # wrap at 120 columns instead of 100
```

`inty fmt` rewrites each one-line `type`, `function` and `const`/`let`/`var` annotation whose line is longer than the width (default 100) one field, parameter or union member per line, as above. When an annotation has more than one list (a function's parameters and a record it returns) the largest is broken, and an item that is itself too long is broken the same way, one level deeper. Only lists are broken: a record's fields (`;`-separated ones come out `,`-separated), a function's parameters, a tuple's elements; not a parenthesised type (`(A | B)[]`) or an index key (`[String]: V`). A union is laid out one member per line only when no member but the last is a function type, since `(A) => B | C` returns `B | C`. It leaves alone: annotations that fit, annotations already written across lines (so running it twice changes nothing more), annotations containing a `//` comment, `class` declarations, annotations of several declarators (`/** var a: A, b: B */`), and all code. Before replacing an annotation it reads both the old and the new text as the checker does and parses each type, and keeps the old one unless they parse to the same types (an annotation that doesn't parse is left alone). It writes the file's own line endings.

### Primitive and compound types

```javascript
/** var n: Number */
/** var s: String */
/** var b: Boolean */
/** var arr: Number[] */              // Array shorthand
/** var maybe: Number? */             // postfix `?` desugars to `T | Undefined`
/** var u: Number | String */         // union
/** var pt: {x: Number, y: Number} */ // record (closed row)
/** var pair: [String, Number] */     // tuple
/** var gains: Dict<Number> */        // plain object used as a map; also `{ [String]: Number }`
/** var seen: Set<String> */          // the instance types of `new Map()` / `new Set()`
/** var index: Map<String, Number> */
```

Built-in type names: `Number`, `String`, `Boolean`, `Null`, `Undefined`. Unknown identifiers are rejected (typos like `Stirng` are an error, not a fresh variable).

**Numbers** are one type, `Number`, as in JavaScript: an integer and a fraction are both `Number`s, arithmetic takes and gives `Number`s, and an index is a `Number`. Whether a number is always an integer is not a matter of types. A code generator that wants machine integers works it out from where values flow: the Go backend computes in Go `int`s wherever a number is always an integer (see `crates/inty-go/src/kinds.rs`), so indices and loop counters are machine integers without an annotation saying so. That analysis can't reject a program: it only decides how a number is stored. (`Int` was a type of its own; an annotation that names it is now an error that says to write `Number`.)

Reading an array's or a string's element at an index it hasn't (`xs[xs.length]`, `xs[-1]`, `xs[0.5]`), or storing an array's element past its end, is a fault: an element read has the element type, not `T | Undefined`, so the program stops there rather than run on with an `undefined` (the Go backend panics; JavaScript reads `undefined`, or makes a hole). A store just past the end (`xs[xs.length] = v`) appends.

A **tuple** `[A, B]` is a fixed-length array whose elements have their own types. An array literal where one is expected is one; `t[0]` with a constant index reads that element, and `const [a, b] = t` destructures it. An array literal with elements of different types and no annotation is an error that suggests a tuple (or a record, or an element union).

A **`Dict<V>`** is a plain object used as a string-keyed map (`{ [String]: V }` is the same type). An object literal where one is expected is one (each value must fit `V`); reading a key, `d.k` or `d[k]`, gives `V | Undefined`, since the key may be missing (`d.k ?? 0`); storing one, `d.k = v` or `d[k] = v`, takes a `V` (not `undefined`, which `Object.values` would then return; an update such as `d.k += 1` reads the entry first, so it needs it narrowed); `Object.keys`, `Object.values(d)` (`V[]`), `Object.entries(d)` (`[String, V][]`) and `Object.fromEntries` work on it.

Typed arrays are `Int8Array`, `Uint8Array`, `Uint8ClampedArray`, `Int16Array`, `Uint16Array`, `Int32Array`, `Uint32Array`, `Float32Array` and `Float64Array`. Each is its own type, not an ordinary array:
- It has a fixed length: `.length`, `.fill(v)`, `.subarray(start?, end?)`, `.slice(start?, end?)`, `.set(other, offset?)`, `.buffer` and `.byteLength`, but no `push`.
- Indexing `a[i]` takes a number index, and reads a `Number`.
- A store into an integer array takes any number and wraps it to the element's bits, as JavaScript's `ToInt32` / `ToUint8` / … do (`a[0] = 1.5` stores 1); a `Uint8ClampedArray` clamps it to 0..255 instead.
- They are made with `new Int32Array(n)` (or `new Int32Array()`, empty), as a view of an `ArrayBuffer`, `new Int32Array(buffer, byteOffset?, length?)`, as a copy, `new Int32Array(xs)` of a `Number[]` or of another typed array, with `Int32Array.from(xs)`, or with `Int32Array.from(it, f)`, whose `f` gives numbers. What `new` takes is decided by its first argument's type (and any call with more than one argument is a view); an argument whose type isn't known yet is taken to be a length.
- `T.BYTES_PER_ELEMENT` and `a.BYTES_PER_ELEMENT` are its element's size.
- `a.set(xs, offset?)` takes a typed array of the same kind or a `Number[]`. `map` and `filter` give a typed array of the same kind, so `map`'s function gives numbers.

### Iteration

`for (const x of it)`, a spread `[...it]` and `Array.from(it)` iterate `it`, which may be:

- an array (its elements), a typed array (numbers), a tuple (its components, all of one type);
- a string (its characters, as strings: code points);
- a `Set<T>` (`T`s), a `Map<K, V>` (`[K, V]` pairs), and what their `keys()`, `values()` and `entries()` give;
- an `Iterator<T>`, what a generator gives (below);
- any record whose type says what iterating it gives with a `[Symbol.iterator]: T` field. A declaration says a host collection is iterable this way without claiming it is an array: `/** type NodeList = {length: Number, item: (Number) => Element | Null, [Symbol.iterator]: Element} */`.

Not a `Dict<V>` or another plain object (`for … of` throws on one): iterate `Object.keys(o)`, `Object.values(o)` or `Object.entries(o)`. A function that iterates its parameter takes any iterable: its scheme says `where Iterable a b` (a `where` clause in an annotation may say it too).

`new Set(items?)` and `new Map(entries?)` take any iterable of items or of `[K, V]` pairs (an array literal of pairs is checked as one). `Array.from(it)` gives an array of `it`'s elements; `Array.from(it, (x, i) => …)` an array of the map function's results, and also takes an array-like object, `Array.from({length: n}, (_, i) => i)` (whose elements are `undefined`).

### `Object.assign`

`Object.assign(target, source)` gives the target. Where the target's fields are all known (a record, not a class's instance), and so are the source's, a field that both have must fit the target's. When the source is a record or an instance, the result has its other fields too. (It has the target's own type when a method of the target reads `this`.)

A limit: the target's own type doesn't change, so another name for the same object doesn't know of the new fields. After `const r = Object.assign(t, {b: 2})`, `Object.assign(t, {b: "s"})` isn't refused, and `r.b` is then a string that inty takes for a `Number`. Use the result in place of the target. Nothing is checked where the source or the target is a value of unknown type.

### Generators

A generator, `function* g(…) { … }` (a declaration, an expression, an `export`, or a `*m() { … }` method of a class or an object literal), gives an `Iterator<T>`: `{next: () => {done: Boolean, value: T | Undefined}, [Symbol.iterator]: T}`, where `T` is what it yields. `next().value` is `undefined` once the generator is done; `done` is a plain `Boolean`, which doesn't narrow it, so test the value (`const v = it.next().value; if (v !== undefined) …`). Each `yield e` gives a `T` (one generator yields one type, or the union its annotation says), `yield* it` gives each element of the iterable `it`, a bare `yield` gives `undefined` (as does `yield` followed by a line break), and a bare `return` ends it. One that returns a value, `return e`, gives a `Generator<T, R>`, `{next: () => {done: Boolean, value: T | R | Undefined}, [Symbol.iterator]: T}`: the last `next()` gives the `R`, and an iteration doesn't see it. `yield* g()`, a call of a generator function by its own name in the file that declares it, gives the `R`; `yield*` of any other `Generator` gives `R | Undefined`, since one that already ended gives `undefined`; of anything else, `undefined`. (The value of a `yield*` of a parameter whose type isn't known can't be used: annotate the parameter.) A generator that never yields gives nothing (its `T` is `never`). A `yield` expression's own value is `undefined` (`next()` takes no argument). An annotation names the result: `/** function rows(n: Number) => Iterator<Row> */`; each `yield` is then checked against `Row`, as a `return` is against a declared result (`Generator<Row, String>` declares what it returns too). `async function*` isn't taken.

### Function types

A function-type annotation is `(P1, P2, ...) => R`. Parameter names are optional. For functions, both forms below are accepted:

```javascript
/** function add(x: Number, y: Number) => Number */
function add(x, y) { return x + y; }

/** const inc: (Number) => Number */
const inc = function(k) { return k + 1; };
```

A function type, `(Number) => Number`, is of a function that uses no `this`: an arrow, or a function that doesn't mention `this`. It can be called on an object, called detached or passed on, wherever it is: an annotated function, a `const`, a parameter or result, or a member of an object type. So a record field can hold a callback:

```javascript
/** const s: { stop: () => Undefined } */
const s = { stop: () => undefined };
/** function set(stop: () => Undefined) => Undefined */
function set(stop) { s.stop = stop; }
const end = s.stop;
end();                 // detached
s.stop();              // on the object
```

A parameter written `name?: T` may be left out by a caller: `/** function f(a: Number, b?: Number) => Number */` is called as `f(1)` and `f(1, 2)`. In the body it is `T | Undefined`, unless it has a default (`function f(a, b = 3)`), and a parameter with a default is optional whether or not it is annotated (`function g(a, b = 2) {…} g(1)`). A function literal filling a record's field `f: (n: Number, m?: Number) => R`, or held by a binding so annotated (`/** const f: (n: Number, m?: Number) => R */ const f = (n, m) => …`), keeps `m` optional the same way. As for a field, `m?: T` may be left out, not passed `undefined`: `f(1, undefined)` is an error, which says so; a parameter that may be passed `undefined` (the `T | Undefined` of `xs.at(0)`) is declared `m?: T | Undefined`. Such a function can't stand for one of fewer parameters, though: a slot whose type takes fewer arguments may still pass that one at another type (`"abc".replace("b", f)` passes the match's offset), so an optional parameter of the program's own function is never decided absent; only a direct call leaves it out. (A callback's optional parameter, such as the index `xs.map` passes, is always passed: it says only that the callback may take fewer.) In a printed annotation an optional parameter is `name?: T`, or `_?: T` without a name: a bare `T?` is the required `T | Undefined`.

A function that reads `this` doesn't have such a type: `/** const f: (Number) => Number */ const f = function (n) { return this.x + n; };` is rejected, since `f(1)` throws.

- A method says its `this` as a first parameter, as TypeScript's `this: T`: `(this: T, n: Number) => Number` is called on a `T`, which it may read as `this`. An object type whose methods read the object names itself: with `/** type O = {x: Number, m: (this: O, n: Number) => Number} */` and `/** const o: O */`, `m` may read `this.x`, and `o.m(1)` is accepted, but `const g = o.m; g(1)` isn't: `g` is a method, and calling it detached passes `this` = undefined. TypeScript's method signature, `m(n: Number): Number`, which leaves `this` unsaid, is an error that says how to write it.
- A body says whether a function is a method: one that mentions `this` is. A type, which has no body, says it: a function type without `this:` is of a function that uses none, in an annotation and in a declaration (`.d.js`) alike. So the standard library declares the host methods that throw when called detached (`Storage`'s, `Location`'s, `History`'s, `Map`'s, `Set`'s, the canvas context's and a gradient's) with their `this`, and `const g = localStorage.getItem; g("k")` is rejected. A type for such an object names the library's (`type Ctx = CanvasRenderingContext2D<…>`): one that describes part of it with plain function fields doesn't fit, since the object's methods need it. Elements, events and audio objects don't say theirs yet.
- A method and a function that uses no `this` are different types, so they don't join (as an array's elements, or a conditional's branches): one or the other could then be called the wrong way.
- An object literal's method that doesn't mention `this` uses none; one that does reads the object.
- A call doesn't make a function a method. `this.f(x)` (or `o.f(x)`) where nothing is known of `f` yet, such as a callback a class keeps in a field, waits to see the function `f` holds: one that reads `this` is called on the receiver; one that doesn't, or one never seen (when the class is generalised), uses none, as a function type without `this:` does. So an arrow function can be kept in the fields of two classes and called as `this.f()` in both, and a callback that reads the class's instance as `this` (`new C(function () { return this.x; })`) is rejected: pass an arrow that takes the instance as a parameter.
- A declaration without a body (`.d.js`) and a built-in method keep their own `this`, but the functions they are given use none. So `[1, 2].map(o.m)` is rejected when `o.m` reads `this`, as JavaScript throws there.

Methods are written as plain fields holding a function; `this` is inferred via row polymorphism (no explicit `this:` annotation):

```javascript
var builder = {
    value: 0,
    setValue: function(v) { this.value = v; return this; },
    get:      function()  { return this.value; }
};
```

### Type parameters (generics)

Quantifiers go at the outermost level (Rank-1):

```javascript
/** const id: <T>(T) => T */
const id = function(x) { return x; };

/** function first<T>(xs: T[]) => T? */
function first(xs) { return xs.length > 0 ? xs[0] : undefined; }
```

The type parameters are rigid in the body, which must work for every instance: `/** function f<T>(x: T) => T */` with a body that returns `1`, adds `x + x`, tests `x` or reads `x.length` is an error. Each use instantiates the declared type. (A `function` that the program reassigns, or an annotation with a `where` clause, keeps the older reading, the parameters filled in by the body.)

Constraints are not written explicitly: type-class obligations like `Plus a` are inferred from operator use, not declared.

#### Functions generic at each call, inside a type

A type's `<…>` are its binding's: chosen for each use of the binding, never at each call of a function inside it. So these are errors:

- a generic function type as a parameter, a result, or a member of a record in one of those (`/** function f(api: {search: (q: String) => {then: <R>(ok: (String[]) => R) => Promise<R>}}) => … */`);
- a method with type parameters (`/** method wrap<R>(f: () => R) => R */`): a method is a member of its instance, whose type is the same at every call.

A member of a record written at the top of a binding's annotation, or of a `type` alias, may be written generic (`/** const editor: {get: <A>(key: String) => A} */`, `/** type Handle = {then: <R>(ok: (String[]) => R) => Promise<R>} */`). What its `<…>` means depends on where the record is used, and it is never "at each call":

- In a declaration without a value (`/** const editor: {get: <A>(key: String) => A} */ const editor;`), the `<A>` is the declaration's, as if written `<A>{get: (key: String) => A}`: chosen at each read of the name. `editor.get("a")` and `editor.get("b")` may be of two types (each reads `editor`).
- Anywhere else (a binding with a value, a parameter, a result, through an alias), it is one type for that use of the record, decided by what uses it and by the value: the "for every `T`" isn't checked. With `/** const o: {fn: <T>(x: T) => T} */ const o = { fn: (x) => x + 1 };` the `T` is `Number`; `o.fn(1)` and `o.fn("a")` can't both be. With `/** type Handle = … */` as a function's result, each call's `Handle` has one `R`: awaiting it once checks, calling its `then` at two types doesn't. (Written inline in a parameter's or result's type, it is the error above; through an alias it is taken so.)

To have a function generic at each call, declare it as a binding (`/** function wrap<R>(c: C, f: () => R) => R */`) and call it by name.

This is a known gap: a function generic at each call as a member needs a type scheme inside a record type (OCaml's polymorphic record fields and methods). [design-notes.md](design-notes.md), "Polymorphic record fields", says what it would take.

#### Awaiting a record with a `then`

`await` takes a record with a `then`, and gives what its `then` passes on: with `/** type Handle<T> = {then: <R>(ok: (T) => R) => Promise<R>, cancel: () => Undefined} */`, `await h` is a `T`. List the record's other members beside `then`. There is no `PromiseLike<T>`: a record type lists every field its values have, so as `{then: …}` it would take neither a `Promise<T>` nor a handle that also has a `cancel`.

### Type aliases

`/** type Name<P1, P2, ...> = Body */` declares a generic, structural alias. It is substituted at use; aliases are not nominal, so `Pair<Number>` and `{first: Number, second: Number}` are interchangeable.

```javascript
/** type Pair<T> = { first: T, second: T } */

/** const p: Pair<Number> */
const p = {first: 1, second: 2};

/** type Mapping<K, V> = { key: K, value: V } */

/** const makePair: <T>(T) => Pair<T> */
const makePair = function(x) { return {first: x, second: x}; };
```

Nullary aliases are allowed and expanded at use (a bare `Func` resolves to the body, not a fresh variable):

```javascript
/** type S = String */
/** type Func = () => {id: String} */
```

Arity is enforced — `Pair` (no args) or `Pair<A, B>` for the 1-parameter alias above are both errors.

An alias may refer to one declared after it, in the same file or a `--lib` file (as may a class). An alias that refers to itself, directly or through others, is a recursive (equi-recursive) type, printed by its name:

```javascript
/** type Tree = { label: String, kids: Tree[] } */
/** type List<T> = { head: T, tail: List<T> | Null } */
```

One defined as itself (`type Bad = Bad`) is an error.

`/** nominal type InsertIx = Number */` declares a *nominal* type instead: a brand that keeps its identity through unification (an `InsertIx` is not a `TrackIx`, nor a `Number`), while comparisons and field access see through it. See [patterns.md](patterns.md#brand-newtypes).

#### Which module's type a name is

An alias has no value, so JavaScript's `import` can't name it (`import { Pair }` is an error: no such export). A type is imported by name in a comment, written as in TypeScript:

```javascript
/** import type { Row, Pair as Two } from "./rows.js" */
/** import type Panel from "./panel.js" */   // the class it exports by default
```

It names any type the module gives: an alias or a class it declares, exported or not, or one it re-exports. It binds no value, and loads nothing at run time. A name the module has no type of is an error, as is one declared in this module too, or imported twice for different types.

What a type name in a module means depends on that module and what it imports, never on what else is checked. It is the first of these that there is:

1. what the module itself declares, or imports with `import type`;
2. the class an import binds to that name: `import { Row } from "./a.js"`, and also `import { Row as R }` (`R`), a default import, and a class re-exported or exported under another name;
3. what a module it imports with a JavaScript `import`, for whatever (`import "./types.js"` is enough), declares, or gives by `export * from` or `export { Row } from`;
4. what a library declares (`--lib`, `inty.json`'s `libs`, the standard one).

Where a step finds two declarations, the name is ambiguous, and naming it an error: inty doesn't pick one. An `import type` says which is meant.

A module is checked after all those it imports, whether values or types, so an `import type` that makes a cycle is an error, unlike in TypeScript: move what both modules use to a module of its own.

### Extending a declared record

A declaration file can add fields to a record an earlier declaration gives, instead of redeclaring it whole: `/** extend const window: {splash: Splash | Undefined} */ const window;` gives `window` the standard library's fields and `splash`. A field it already has must keep its type. Each library's extension builds on the ones loaded before it, so several libraries can each add to `window`, `navigator` or `document`. (Within one file, a name is declared once: put its fields in one `extend const`.)

### Callable rows (functions with statics)

A row may carry a keyless call signature plus named fields. Used for things like `String` and `JSON` in stubs:

```javascript
/** const String: <T>{
        (T) => String,
        fromCharCode: (Number) => String
    } */
const String;
```

See `crates/inty/stdlib/core.d.js` for more `.d.js` examples (`Math`, `Object`, `Array`, `Promise`, etc.).

## Supported JavaScript Syntax

Quick reference for the JavaScript surface inty accepts:

| Category       | What works                                                                                                |
|----------------|-----------------------------------------------------------------------------------------------------------|
| Literals       | template literals, regex literals, object property shorthand (`{a, b}`)                                   |
| Variables      | `var` (function-scoped), `const`, `let` (block-scoped; a `for (const x of …)` binding is the loop body's)  |
| Functions      | declarations, expressions, arrow functions, method shorthand, default params (`x = 1`, which a caller may leave out), destructuring defaults (`{a = null}`), spread in calls (`f(...arr)`, one argument: the array's element); a function is always truthy, so testing one (`if (isReady)`, `!isReady`, `isReady && …`, `isReady ? … : …`) is an error (`Testable`) |
| Destructuring  | object and array, with defaults; rest patterns (`{a, ...rest}`, `[head, ...tail]`); an assignment's may store to places (`[a[0], a[1]] = [a[1], a[0]]`), as a statement of its own                       |
| Rest parameters | `function f(a, ...xs)`: `xs` is an array of the arguments after `a`, all of one type `T`, up to eight of them (lowered to eight optional parameters, so a call passing more is an arity error); a function whose arguments differ in type can't take them as a rest parameter, and a function with a rest parameter can't be passed where fewer than eight arguments are expected (the slot may pass more than its type says, at other types): call it directly. An annotation writes one last, as an array: `(key: String, ...args: String[]) => String`, and a type with one prints so |
| Iteration      | `for`, `while`, `do-while`, `for-in`, `for-of` — see [Iteration](#iteration)                              |
| Classes        | declarations + `export default class`, instance methods, fields, getters (no setters), private fields (`#x`) (see [Class Bodies](#class-bodies-fields-private-fields-accessors)), external classes declared without a body (`/** class X extends B { … } */ class X;`); `static` methods and getters; no `extends` of a class with a body |
| Async          | `async`/`await`, `export async function`, desugared via `Promise.resolve`; declared `=> Promise<T>`, each `return` is checked against `T` (a union's arms included), and `new Promise(executor)` where a `Promise<T>` is expected resolves a `T`; a promise is always truthy, so testing one (`if (p)`, `!p`, `p && …`, `p ? … : …`) is an error (`Testable`): `await` it. Awaiting is one rule, the constraint `Await τ σ` (`σ` is what awaiting a `τ` gives, as `Strip` is what a sum holds, and TypeScript's `Awaited<T>`): a promise gives what awaiting its value gives; so does a thenable, a record whose `then` takes a callback of a `T` (`{then: <U>(f: (r: T) => U) => Promise<U>, kill: …}`, as TypeScript's `PromiseLike<T>`); a sum or a union, its nothing or each arm awaited; any other value itself (`await 5` is `5`); a variable waits. A class's instance with a `then` method is a thenable; an object whose `then` may be left out or isn't known is an error (whether awaiting it calls `then` can't be told). `await` of an annotation's type parameter's value is an error: the parameter may stand for a promise (a promise made of one, `return x` or `Promise.resolve(x)`, is a `Promise<R>`, which holds the same either way). `then`'s callback is passed the promise's value awaited, and `Promise.all` awaits each element. `await e`, an `async` function's `return`, a `then` or `catch` callback's result, `resolve(x)` in an executor and `Promise.resolve(x)` all pose it, and a function generic in what it awaits carries it (`async function g(p) { return await p; }` is `<a, b> where Await a b => (a) => Promise<b>`), so each call decides it. What awaiting gives is never a promise, since JavaScript resolves a promise with a promise by waiting for it: a written `Promise<Promise<T>>` is `Promise<T>`, an awaited value that turns out to be a promise is an error, and a type variable a `Promise<R>` holds can't be made a promise at a call (`Await R R`: `wrap(p)`, with `wrap<R>(x: R) => Promise<R>` and `p` a promise, is an error; declare `<A, R> where Await A R => (x: A) => Promise<R>`) |
| Errors         | `try` / `catch (e)` / `catch {}` (binding optional) / `finally`; `e` may be any thrown value, so its type is opaque: it can be passed on, tested and rethrown, but not used as a number, string or object; `e instanceof Error` (or `TypeError`, …) narrows it to the library's `Error` (`{name, message, stack}`). Every caught value, a promise's `.catch((e) => …)` callback's included, has the one opaque type |
| Primitive methods | the `String.prototype` and `Array.prototype` methods (`replace`/`replaceAll` take a string or a function of the match, `(String) => String`: the capture groups and offset JavaScript also passes have pattern-dependent types and aren't modelled — read them from `match`/`exec` instead); on numbers `toFixed`, `toPrecision`, `toExponential`, `toString(radix?)`, `toLocaleString`, `valueOf`; on booleans `toString`, `valueOf` |
| ASI            | inserted before `return` / `break` / `continue` / `throw` / postfix `++` / `--` when a line terminator separates the next token |
| Rejected       | `delete` (soft type-time diagnostic pointing at workaround — accepted by the parser, the expression's result is `Type::Error` so the rest of the file still checks); `super.member`, `static` fields and blocks |
| Modules        | ES `import`/`export` with `inty.json` paths/baseUrl — see [Modules](#modules-es-import--export) above; `import("x")` of a string literal is a `Promise` of `x`'s namespace record, resolved as `import * as ns from "x"` would be (a computed specifier is rejected); the bundler leaves it a dynamic import |
| Annotations    | inline `var x /*: T */`, doc-comment `/** var x: T */`, postfix `T?` for `T \| Undefined` — see [../declare.md](../declare.md) |

The Python and Lua frontends accept a smaller surface chosen so every construct
lowers cleanly onto the same AST; see the module-level docs in
`crates/inty/src/frontends/python/mod.rs` and
`crates/inty/src/frontends/lua/mod.rs` for the per-language lists.
