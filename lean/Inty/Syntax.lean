import Inty.Types

/-!
# Syntax of the core calculus

The core calculus is the fragment of inty's shared AST (`src/ast`)
that this formalization covers so far. Each frontend lowers onto that AST, so
the calculus is language-agnostic in the same way.

Variables are de Bruijn indices: `var 0` is the innermost binder. The
environment of the semantics and the context of the typing judgement are both
lists indexed the same way, so terms are never substituted into.
-/

namespace Inty

/-- Literals. Numbers are IEEE doubles, as in JavaScript and in
`dynamics::Value::Number(f64)`. -/
inductive Lit where
  | number (n : Float)
  | string (s : String)
  | boolean (b : Bool)
  | undefined
  | null
  deriving Repr

/-- Unary operators, a subset of `ast::UnaryOp`. -/
inductive UnOp where
  /-- `!e`: truthiness negation, defined on every type. -/
  | not
  /-- `typeof e`: defined on every type. -/
  | typeof
  /-- `-e`: `Number` only. -/
  | neg
  deriving DecidableEq, Repr

/-- Binary operators, a subset of `ast::BinOp`. -/
inductive BinOp where
  /-- `+`: any instance of the `Plus` class (`Number`, `String`). -/
  | plus
  /-- `-`: `Number` only. -/
  | minus
  /-- `*`: `Number` only. -/
  | times
  /-- `/`: `Number` only. -/
  | div
  /-- `%`: `Number` only, the remainder of a quotient truncated, with the
  dividend's sign (JavaScript's, C's `fmod`). -/
  | mod
  /-- `<`, `<=`, `>`, `>=`: of two `Number`s or two `String`s, the types
  `+` takes. JavaScript compares any two values after coercing them;
  inty and the model take no coercion. -/
  | lt | le | gt | ge
  /-- `===` (`negated = false`) or `!==`: of any two values. -/
  | strictEq (negated : Bool)
  /-- A string followed by a value written as a string, as a template
  literal joins its parts (`` `a${x}b` `` is `("a" strcat x) strcat "b"`):
  the value must convert (`Stringable`). -/
  | strcat
  deriving DecidableEq, Repr

/-- The operators of `Number`s only: `-`, `*`, `/`, `%`. -/
def BinOp.numeric : BinOp → Bool
  | .minus | .times | .div | .mod => true
  | .plus | .lt | .le | .gt | .ge | .strictEq _ | .strcat => false

/-- The comparisons: `<`, `<=`, `>`, `>=`. -/
def BinOp.compare : BinOp → Bool
  | .lt | .le | .gt | .ge => true
  | .plus | .minus | .times | .div | .mod | .strictEq _ | .strcat => false

/-- How an object literal's field is written. -/
inductive FieldKind where
  /-- `l: e`. -/
  | data
  /-- `l(x₀, …) { body }`, its value a function: it runs as `l: function
  (…) { body }` does, but inty types its `this` as the literal itself
  (`PropDef::Method`). -/
  | method
  /-- `get l() { body }`, its value a function of no parameters: reading
  `l` calls it, with the object as `this`. -/
  | getter
  deriving DecidableEq, Repr

/-- How a class's member is written. -/
inductive ClassKind where
  /-- A field, `l = e;` in the class body or `this.l = e;` in the
  constructor: its initialiser runs when the instance is made, in order,
  and may read the fields before it. -/
  | data
  /-- A field whose initialiser is an arrow function, `l = (…) => body;`,
  written as a function whose `this` is the arrow's, the instance: the
  function is bound to it. It may use the instance as it likes, since it
  runs only once the instance is made. -/
  | arrow
  /-- A method, `l(…) { body }`, on the instances' prototype. -/
  | method
  /-- A getter, `get l() { body }`, on the instances' prototype. -/
  | getter
  deriving DecidableEq, Repr

/-- Expressions. -/
inductive Expr where
  | lit (l : Lit)
  | var (i : Nat)
  /-- A named function of `arity` parameters,
  `function f(x₀, …, xₙ₋₁) { body }`. Inside `body`, `var i` is the
  parameter `xᵢ` for `i < n`, `var n` is the function itself, so functions
  can recurse, as JavaScript's named function expressions can, and
  `var (n + 1)` is `this`. -/
  | func (arity : Nat) (body : Expr)
  /-- A call `f(a₀, …)`, outside any receiver: `this` is `undefined`. -/
  | app (f : Expr) (args : List Expr)
  /-- `const x = e₁; e₂` (`mutable` false) or `let x = e₁; e₂` (`mutable`
  true), with `x` as `var 0` in `e₂`. `x` is generalised when `e₁` is a
  syntactic value and `e₂` never assigns to it. An annotation
  (`/** const x: T */`) declares `x`'s scheme, which must have no free
  type variables: its quantified ones are rigid in `e₁`. -/
  | let_ (mutable : Bool) (ann : Option Scheme) (e₁ e₂ : Expr)
  /-- `x = e`, for the variable `var i`: `e`'s value, stored in `x`. -/
  | assign (i : Nat) (e : Expr)
  /-- `c ? t : e`. The test may have any type and is read by truthiness, as
  in `dynamics::Value::truthy`. -/
  | cond (c t e : Expr)
  | unop (op : UnOp) (e : Expr)
  | binop (op : BinOp) (e₁ e₂ : Expr)
  /-- `return e;`: leaves the enclosing function with `e`'s value. -/
  | ret (e : Expr)
  /-- `throw e;`. -/
  | throw_ (e : Expr)
  /-- `e₁; e₂`: `e₁` for its effects, then `e₂`. -/
  | seq (e₁ e₂ : Expr)
  /-- `while (c) body`; it completes with `undefined`. -/
  | while_ (c body : Expr)
  /-- `break;`, out of the innermost loop. -/
  | break_
  /-- `continue;`, to the innermost loop's next test. -/
  | continue_
  /-- `try { body } catch (e) { handler }`, with `e` as `var 0` in
  `handler`. -/
  | tryCatch (body handler : Expr)
  /-- `try { body } finally { fin }`: `fin` runs however `body` completes,
  and its own abrupt completion, if any, wins. -/
  | tryFinally (body fin : Expr)
  /-- An object literal `{l₀: e₀, …, lₙ₋₁: eₙ₋₁}`: the fields' values, in
  order, in a new cell, each written as its kind says. -/
  | obj (labels : List String) (es : List Expr) (kinds : List FieldKind)
  /-- `e.l`: reading a property. -/
  | get (e : Expr) (l : String)
  /-- `e.l = v`: storing `v`'s value in a property, which must exist; the
  value is the assignment's. -/
  | set (e : Expr) (l : String) (v : Expr)
  /-- `{...e₁, ...e₂}`: a new object with `e₂`'s properties and those of
  `e₁` that `e₂` hasn't. A literal with spreads and fields lowers to
  these, a run of fields being an object literal: `{a: 1, ...o}` is
  `{...{a: 1}, ...o}`. -/
  | spread (e₁ e₂ : Expr)
  /-- An array literal `[e₀, …, eₙ₋₁]`: the elements' values, in order, in
  a new cell. -/
  | arr (es : List Expr)
  /-- `e[i]`: reading an element. -/
  | index (e i : Expr)
  /-- `e[i] = v`: storing an element; the value is the assignment's. -/
  | setIndex (e i v : Expr)
  /-- A method call `e.l(a₀, …)`: the receiver, its property `l`, then the
  arguments, then the call, with `this` the receiver. -/
  | mcall (e : Expr) (l : String) (args : List Expr)
  /-- A class's instance, made by its constructor: the members `labels`,
  each written as its kind says. A field's initialiser `eᵢ` sees the
  fields before it, the latest as `var 0`; an arrow field, a method and a
  getter are functions, the last two on the prototype. inty lowers a class
  to a factory returning such an object literal
  (`parse_class_declaration_named`). -/
  | cls (labels : List String) (es : List Expr) (kinds : List ClassKind)
  /-- A class's constructor, `function C(x₀, …) { body }` as `func` is but
  callable only with `new`: its `this` is what `new` makes. -/
  | ctor (arity : Nat) (body : Expr)
  /-- `new f(a₀, …)`: a call of `f` with a new object as `this`, giving
  what `f` returns if it is an object, or that object if not. -/
  | new_ (f : Expr) (args : List Expr)
  /-- Eliminating a sum: `e₂` if `e₁`'s value is nothing (`null` or
  `undefined`), otherwise `e₃` with that value as `var 0`. In JavaScript,
  `const x = e₁; x != null ? e₃ : e₂`; `e₁ ?? e₂` is `unwrap e₁ e₂ (var 0)`.
  -/
  | unwrap (e₁ e₂ e₃ : Expr)
  /-- Taking apart a variant tagged by its field `l` (`d = .field l`) or a
  sum told apart by `typeof` (`d = .typeOf`): `e₃` if `e₁`'s value has the
  tag `t` (its field `l` holds the string `t`, or its `typeof` is `t`),
  otherwise `e₂`, each with that value as `var 0`. In JavaScript,
  `const x = e₁; x.l === "t" ? e₃ : e₂` or
  `const x = e₁; typeof x === "t" ? e₃ : e₂`, whose branches see `x`
  narrowed. -/
  | caseTag (e₁ : Expr) (d : Disc) (t : Tag) (e₂ e₃ : Expr)
  /-- A run of adjacent function declarations, `function f₀(…) {…} …
  function fₖ₋₁(…) {…}`, then `e`: a recursive group. Each `fs[j]` is a
  function expression (`func`), and inside each and in `e`, `var j` is the
  function `fs[j]`, for `j < k`. The functions are made together, before
  `e` runs, each a closure over all of them, so each may call any. -/
  | letrec (fs : List Expr) (e : Expr)
  /-- `for (const x of e) body` (`mutable` false) or `for (let x of e)
  body` (`mutable` true): `e`'s value, an array, then `body` once for each
  of its elements in order, with the element as `var 0` in a new cell each
  time. The array is read afresh at each step, as JavaScript's array
  iterator reads it, so the body sees (and may change) what is left. It
  completes with `undefined`. -/
  | forOf (mutable : Bool) (e body : Expr)
  /-- `let x; body`: a mutable variable, `var 0` in `body`, holding
  `undefined` until it is assigned (`assignOpt`), of an optional type `τ?`
  whose `τ` its assignments give it. -/
  | letOpt (body : Expr)
  /-- `x = e` to a `let x;` (`letOpt`): `e`, a `τ`, stored where a `τ?` is
  held. Its value is `e`'s. -/
  | assignOpt (i : Nat) (e : Expr)
  /-- `e.l` reading a field that may be left out (`l?: τ`, a field whose
  presence is a variable): its value, a `τ`, or `undefined` if the object
  hasn't the field, as in JavaScript. -/
  | getOpt (e : Expr) (l : String)
  /-- A call `f(a₀, …)` of a function of `n` parameters whose last `n - r`
  are optional (`function f(a, b = 1)`): at least `r` arguments, at most
  `n`; a parameter left out gets `undefined`, as in JavaScript. An
  optional parameter's type is `σ?`, and the function's body takes it
  apart (its default). The lowering knows `r` and `n` from the callee's
  declaration. -/
  | appOpt (r n : Nat) (f : Expr) (args : List Expr)
  /-- `async function f(x₀, …, xₙ₋₁) { body }`: as `func`, except that a
  call runs `body` only until it ends or awaits (`await_`), and gives a
  promise, settled when the body ends: fulfilled with what it returns (or,
  if that is a promise, as that one settles), rejected with what it
  throws. -/
  | funcAsync (arity : Nat) (body : Expr)
  /-- `const x = await e; body`, a statement of an `async` function's body
  (`Expr.awaits`): `e`'s value, a promise; the function suspends until the
  promise settles, then `body` runs with its value as `var 0` in a new
  cell, or what rejected it is thrown here. `await e;` alone is one whose
  `body` ignores `var 0`. -/
  | await_ (e body : Expr)
  deriving Repr

/-- Syntactic values, which the value restriction lets a `const` generalise:
`is_syntactic_value` in `src/infer/features/bindings.rs`. -/
inductive Expr.IsValue : Expr → Prop where
  | lit : Expr.IsValue (.lit l)
  | var : Expr.IsValue (.var i)
  | func : Expr.IsValue (.func n body)
  | ctor : Expr.IsValue (.ctor n body)
  | funcAsync : Expr.IsValue (.funcAsync n body)

/-- Induction on `Expr`, with a hypothesis for each argument of a call. -/
theorem Expr.ind {motive : Expr → Prop} (lit : ∀ l, motive (.lit l))
    (var : ∀ i, motive (.var i)) (func : ∀ n body, motive body → motive (.func n body))
    (app : ∀ f args, motive f → (∀ a ∈ args, motive a) → motive (.app f args))
    (let_ : ∀ m a e₁ e₂, motive e₁ → motive e₂ → motive (.let_ m a e₁ e₂))
    (assign : ∀ i e, motive e → motive (.assign i e))
    (cond : ∀ c t e, motive c → motive t → motive e → motive (.cond c t e))
    (unop : ∀ op e, motive e → motive (.unop op e))
    (binop : ∀ op e₁ e₂, motive e₁ → motive e₂ → motive (.binop op e₁ e₂))
    (ret : ∀ e, motive e → motive (.ret e)) (throw_ : ∀ e, motive e → motive (.throw_ e))
    (seq : ∀ e₁ e₂, motive e₁ → motive e₂ → motive (.seq e₁ e₂))
    (while_ : ∀ c body, motive c → motive body → motive (.while_ c body))
    (break_ : motive .break_) (continue_ : motive .continue_)
    (tryCatch : ∀ body handler, motive body → motive handler → motive (.tryCatch body handler))
    (tryFinally : ∀ body fin, motive body → motive fin → motive (.tryFinally body fin))
    (obj : ∀ ls es ks, (∀ a ∈ es, motive a) → motive (.obj ls es ks))
    (get : ∀ e l, motive e → motive (.get e l))
    (set : ∀ e l v, motive e → motive v → motive (.set e l v))
    (spread : ∀ e₁ e₂, motive e₁ → motive e₂ → motive (.spread e₁ e₂))
    (arr : ∀ es, (∀ a ∈ es, motive a) → motive (.arr es))
    (index : ∀ e i, motive e → motive i → motive (.index e i))
    (setIndex : ∀ e i v, motive e → motive i → motive v → motive (.setIndex e i v))
    (mcall : ∀ e l args, motive e → (∀ a ∈ args, motive a) → motive (.mcall e l args))
    (cls : ∀ ls es ks, (∀ a ∈ es, motive a) → motive (.cls ls es ks))
    (ctor : ∀ n body, motive body → motive (.ctor n body))
    (new_ : ∀ f args, motive f → (∀ a ∈ args, motive a) → motive (.new_ f args))
    (unwrap : ∀ e₁ e₂ e₃, motive e₁ → motive e₂ → motive e₃ → motive (.unwrap e₁ e₂ e₃))
    (caseTag : ∀ e₁ d t e₂ e₃, motive e₁ → motive e₂ → motive e₃ →
      motive (.caseTag e₁ d t e₂ e₃))
    (letrec : ∀ fs e, (∀ f ∈ fs, motive f) → (∀ n b, Expr.func n b ∈ fs → motive b) →
      motive e → motive (.letrec fs e))
    (forOf : ∀ m e body, motive e → motive body → motive (.forOf m e body))
    (letOpt : ∀ body, motive body → motive (.letOpt body))
    (assignOpt : ∀ i e, motive e → motive (.assignOpt i e))
    (getOpt : ∀ e l, motive e → motive (.getOpt e l))
    (appOpt : ∀ r n f args, motive f → (∀ a ∈ args, motive a) → motive (.appOpt r n f args))
    (funcAsync : ∀ n body, motive body → motive (.funcAsync n body))
    (await_ : ∀ e body, motive e → motive body → motive (.await_ e body)) :
    ∀ e, motive e
  | .lit l => lit l
  | .var i => var i
  | .func n body => func n body (Expr.ind lit var func app let_ assign cond unop binop ret throw_ seq while_ break_ continue_
        tryCatch tryFinally obj get set spread arr index setIndex mcall cls ctor new_ unwrap caseTag letrec forOf letOpt assignOpt getOpt appOpt funcAsync await_ body)
  | .app f args =>
    app f args (Expr.ind lit var func app let_ assign cond unop binop ret throw_ seq while_ break_ continue_
        tryCatch tryFinally obj get set spread arr index setIndex mcall cls ctor new_ unwrap caseTag letrec forOf letOpt assignOpt getOpt appOpt funcAsync await_ f)
      (fun a _ => Expr.ind lit var func app let_ assign cond unop binop ret throw_ seq while_ break_ continue_
        tryCatch tryFinally obj get set spread arr index setIndex mcall cls ctor new_ unwrap caseTag letrec forOf letOpt assignOpt getOpt appOpt funcAsync await_ a)
  | .let_ m a e₁ e₂ =>
    let_ m a e₁ e₂ (Expr.ind lit var func app let_ assign cond unop binop ret throw_ seq while_ break_ continue_
        tryCatch tryFinally obj get set spread arr index setIndex mcall cls ctor new_ unwrap caseTag letrec forOf letOpt assignOpt getOpt appOpt funcAsync await_ e₁)
      (Expr.ind lit var func app let_ assign cond unop binop ret throw_ seq while_ break_ continue_
        tryCatch tryFinally obj get set spread arr index setIndex mcall cls ctor new_ unwrap caseTag letrec forOf letOpt assignOpt getOpt appOpt funcAsync await_ e₂)
  | .cond c t e =>
    cond c t e (Expr.ind lit var func app let_ assign cond unop binop ret throw_ seq while_ break_ continue_
        tryCatch tryFinally obj get set spread arr index setIndex mcall cls ctor new_ unwrap caseTag letrec forOf letOpt assignOpt getOpt appOpt funcAsync await_ c)
      (Expr.ind lit var func app let_ assign cond unop binop ret throw_ seq while_ break_ continue_
        tryCatch tryFinally obj get set spread arr index setIndex mcall cls ctor new_ unwrap caseTag letrec forOf letOpt assignOpt getOpt appOpt funcAsync await_ t)
      (Expr.ind lit var func app let_ assign cond unop binop ret throw_ seq while_ break_ continue_
        tryCatch tryFinally obj get set spread arr index setIndex mcall cls ctor new_ unwrap caseTag letrec forOf letOpt assignOpt getOpt appOpt funcAsync await_ e)
  | .assign i e => assign i e (Expr.ind lit var func app let_ assign cond unop binop ret throw_ seq while_ break_ continue_
        tryCatch tryFinally obj get set spread arr index setIndex mcall cls ctor new_ unwrap caseTag letrec forOf letOpt assignOpt getOpt appOpt funcAsync await_ e)
  | .unop op e => unop op e (Expr.ind lit var func app let_ assign cond unop binop ret throw_ seq while_ break_ continue_
        tryCatch tryFinally obj get set spread arr index setIndex mcall cls ctor new_ unwrap caseTag letrec forOf letOpt assignOpt getOpt appOpt funcAsync await_ e)
  | .binop op e₁ e₂ =>
    binop op e₁ e₂ (Expr.ind lit var func app let_ assign cond unop binop ret throw_ seq while_ break_ continue_
        tryCatch tryFinally obj get set spread arr index setIndex mcall cls ctor new_ unwrap caseTag letrec forOf letOpt assignOpt getOpt appOpt funcAsync await_ e₁)
      (Expr.ind lit var func app let_ assign cond unop binop ret throw_ seq while_ break_ continue_
        tryCatch tryFinally obj get set spread arr index setIndex mcall cls ctor new_ unwrap caseTag letrec forOf letOpt assignOpt getOpt appOpt funcAsync await_ e₂)
  | .ret e => ret e (Expr.ind lit var func app let_ assign cond unop binop ret throw_ seq while_ break_ continue_
        tryCatch tryFinally obj get set spread arr index setIndex mcall cls ctor new_ unwrap caseTag letrec forOf letOpt assignOpt getOpt appOpt funcAsync await_ e)
  | .throw_ e => throw_ e (Expr.ind lit var func app let_ assign cond unop binop ret throw_ seq while_ break_ continue_
        tryCatch tryFinally obj get set spread arr index setIndex mcall cls ctor new_ unwrap caseTag letrec forOf letOpt assignOpt getOpt appOpt funcAsync await_ e)
  | .seq e₁ e₂ =>
    seq e₁ e₂ (Expr.ind lit var func app let_ assign cond unop binop ret throw_ seq while_ break_ continue_
        tryCatch tryFinally obj get set spread arr index setIndex mcall cls ctor new_ unwrap caseTag letrec forOf letOpt assignOpt getOpt appOpt funcAsync await_ e₁)
      (Expr.ind lit var func app let_ assign cond unop binop ret throw_ seq while_ break_ continue_
        tryCatch tryFinally obj get set spread arr index setIndex mcall cls ctor new_ unwrap caseTag letrec forOf letOpt assignOpt getOpt appOpt funcAsync await_ e₂)
  | .while_ c body =>
    while_ c body
      (Expr.ind lit var func app let_ assign cond unop binop ret throw_ seq while_ break_ continue_
        tryCatch tryFinally obj get set spread arr index setIndex mcall cls ctor new_ unwrap caseTag letrec forOf letOpt assignOpt getOpt appOpt funcAsync await_ c)
      (Expr.ind lit var func app let_ assign cond unop binop ret throw_ seq while_ break_ continue_
        tryCatch tryFinally obj get set spread arr index setIndex mcall cls ctor new_ unwrap caseTag letrec forOf letOpt assignOpt getOpt appOpt funcAsync await_ body)
  | .break_ => break_
  | .continue_ => continue_
  | .tryCatch body handler =>
    tryCatch body handler
      (Expr.ind lit var func app let_ assign cond unop binop ret throw_ seq while_ break_ continue_
        tryCatch tryFinally obj get set spread arr index setIndex mcall cls ctor new_ unwrap caseTag letrec forOf letOpt assignOpt getOpt appOpt funcAsync await_ body)
      (Expr.ind lit var func app let_ assign cond unop binop ret throw_ seq while_ break_ continue_
        tryCatch tryFinally obj get set spread arr index setIndex mcall cls ctor new_ unwrap caseTag letrec forOf letOpt assignOpt getOpt appOpt funcAsync await_ handler)
  | .tryFinally body fin =>
    tryFinally body fin
      (Expr.ind lit var func app let_ assign cond unop binop ret throw_ seq while_ break_ continue_
        tryCatch tryFinally obj get set spread arr index setIndex mcall cls ctor new_ unwrap caseTag letrec forOf letOpt assignOpt getOpt appOpt funcAsync await_ body)
      (Expr.ind lit var func app let_ assign cond unop binop ret throw_ seq while_ break_ continue_
        tryCatch tryFinally obj get set spread arr index setIndex mcall cls ctor new_ unwrap caseTag letrec forOf letOpt assignOpt getOpt appOpt funcAsync await_ fin)
  | .obj ls es ks => obj ls es ks (fun a _ => Expr.ind lit var func app let_ assign cond unop binop ret throw_ seq while_ break_ continue_
        tryCatch tryFinally obj get set spread arr index setIndex mcall cls ctor new_ unwrap caseTag letrec forOf letOpt assignOpt getOpt appOpt funcAsync await_ a)
  | .get e l => get e l (Expr.ind lit var func app let_ assign cond unop binop ret throw_ seq while_ break_ continue_
        tryCatch tryFinally obj get set spread arr index setIndex mcall cls ctor new_ unwrap caseTag letrec forOf letOpt assignOpt getOpt appOpt funcAsync await_ e)
  | .set e l v => set e l v (Expr.ind lit var func app let_ assign cond unop binop ret throw_ seq while_ break_ continue_
        tryCatch tryFinally obj get set spread arr index setIndex mcall cls ctor new_ unwrap caseTag letrec forOf letOpt assignOpt getOpt appOpt funcAsync await_ e)
      (Expr.ind lit var func app let_ assign cond unop binop ret throw_ seq while_ break_ continue_
        tryCatch tryFinally obj get set spread arr index setIndex mcall cls ctor new_ unwrap caseTag letrec forOf letOpt assignOpt getOpt appOpt funcAsync await_ v)
  | .spread e₁ e₂ => spread e₁ e₂
      (Expr.ind lit var func app let_ assign cond unop binop ret throw_ seq while_ break_ continue_
        tryCatch tryFinally obj get set spread arr index setIndex mcall cls ctor new_ unwrap caseTag letrec forOf letOpt assignOpt getOpt appOpt funcAsync await_ e₁)
      (Expr.ind lit var func app let_ assign cond unop binop ret throw_ seq while_ break_ continue_
        tryCatch tryFinally obj get set spread arr index setIndex mcall cls ctor new_ unwrap caseTag letrec forOf letOpt assignOpt getOpt appOpt funcAsync await_ e₂)
  | .arr es => arr es (fun a _ => Expr.ind lit var func app let_ assign cond unop binop ret throw_ seq while_ break_ continue_
        tryCatch tryFinally obj get set spread arr index setIndex mcall cls ctor new_ unwrap caseTag letrec forOf letOpt assignOpt getOpt appOpt funcAsync await_ a)
  | .index e i => index e i
      (Expr.ind lit var func app let_ assign cond unop binop ret throw_ seq while_ break_ continue_
        tryCatch tryFinally obj get set spread arr index setIndex mcall cls ctor new_ unwrap caseTag letrec forOf letOpt assignOpt getOpt appOpt funcAsync await_ e)
      (Expr.ind lit var func app let_ assign cond unop binop ret throw_ seq while_ break_ continue_
        tryCatch tryFinally obj get set spread arr index setIndex mcall cls ctor new_ unwrap caseTag letrec forOf letOpt assignOpt getOpt appOpt funcAsync await_ i)
  | .setIndex e i v => setIndex e i v
      (Expr.ind lit var func app let_ assign cond unop binop ret throw_ seq while_ break_ continue_
        tryCatch tryFinally obj get set spread arr index setIndex mcall cls ctor new_ unwrap caseTag letrec forOf letOpt assignOpt getOpt appOpt funcAsync await_ e)
      (Expr.ind lit var func app let_ assign cond unop binop ret throw_ seq while_ break_ continue_
        tryCatch tryFinally obj get set spread arr index setIndex mcall cls ctor new_ unwrap caseTag letrec forOf letOpt assignOpt getOpt appOpt funcAsync await_ i)
      (Expr.ind lit var func app let_ assign cond unop binop ret throw_ seq while_ break_ continue_
        tryCatch tryFinally obj get set spread arr index setIndex mcall cls ctor new_ unwrap caseTag letrec forOf letOpt assignOpt getOpt appOpt funcAsync await_ v)
  | .mcall e l args => mcall e l args
      (Expr.ind lit var func app let_ assign cond unop binop ret throw_ seq while_ break_ continue_
        tryCatch tryFinally obj get set spread arr index setIndex mcall cls ctor new_ unwrap caseTag letrec forOf letOpt assignOpt getOpt appOpt funcAsync await_ e)
      (fun a _ => Expr.ind lit var func app let_ assign cond unop binop ret throw_ seq while_
        break_ continue_ tryCatch tryFinally obj get set spread arr index setIndex mcall cls ctor new_ unwrap caseTag letrec forOf letOpt assignOpt getOpt appOpt funcAsync await_ a)
  | .cls ls es ks => cls ls es ks (fun a _ => Expr.ind lit var func app let_ assign cond unop binop ret throw_ seq while_ break_ continue_
        tryCatch tryFinally obj get set spread arr index setIndex mcall cls ctor new_ unwrap caseTag letrec forOf letOpt assignOpt getOpt appOpt funcAsync await_ a)
  | .ctor n body => ctor n body (Expr.ind lit var func app let_ assign cond unop binop ret throw_ seq while_ break_ continue_
        tryCatch tryFinally obj get set spread arr index setIndex mcall cls ctor new_ unwrap caseTag letrec forOf letOpt assignOpt getOpt appOpt funcAsync await_ body)
  | .new_ f args =>
    new_ f args (Expr.ind lit var func app let_ assign cond unop binop ret throw_ seq while_ break_ continue_
        tryCatch tryFinally obj get set spread arr index setIndex mcall cls ctor new_ unwrap caseTag letrec forOf letOpt assignOpt getOpt appOpt funcAsync await_ f)
      (fun a _ => Expr.ind lit var func app let_ assign cond unop binop ret throw_ seq while_ break_ continue_
        tryCatch tryFinally obj get set spread arr index setIndex mcall cls ctor new_ unwrap caseTag letrec forOf letOpt assignOpt getOpt appOpt funcAsync await_ a)
  | .unwrap e₁ e₂ e₃ =>
    unwrap e₁ e₂ e₃ (Expr.ind lit var func app let_ assign cond unop binop ret throw_ seq while_
        break_ continue_ tryCatch tryFinally obj get set spread arr index setIndex mcall cls ctor new_
        unwrap caseTag letrec forOf letOpt assignOpt getOpt appOpt funcAsync await_ e₁)
      (Expr.ind lit var func app let_ assign cond unop binop ret throw_ seq while_ break_ continue_
        tryCatch tryFinally obj get set spread arr index setIndex mcall cls ctor new_ unwrap caseTag letrec forOf letOpt assignOpt getOpt appOpt funcAsync await_ e₂)
      (Expr.ind lit var func app let_ assign cond unop binop ret throw_ seq while_ break_ continue_
        tryCatch tryFinally obj get set spread arr index setIndex mcall cls ctor new_ unwrap caseTag letrec forOf letOpt assignOpt getOpt appOpt funcAsync await_ e₃)
  | .caseTag e₁ d t e₂ e₃ =>
    caseTag e₁ d t e₂ e₃ (Expr.ind lit var func app let_ assign cond unop binop ret throw_ seq while_
        break_ continue_ tryCatch tryFinally obj get set spread arr index setIndex mcall cls ctor new_
        unwrap caseTag letrec forOf letOpt assignOpt getOpt appOpt funcAsync await_ e₁)
      (Expr.ind lit var func app let_ assign cond unop binop ret throw_ seq while_ break_ continue_
        tryCatch tryFinally obj get set spread arr index setIndex mcall cls ctor new_ unwrap caseTag letrec forOf letOpt assignOpt getOpt appOpt funcAsync await_ e₂)
      (Expr.ind lit var func app let_ assign cond unop binop ret throw_ seq while_ break_ continue_
        tryCatch tryFinally obj get set spread arr index setIndex mcall cls ctor new_ unwrap caseTag letrec forOf letOpt assignOpt getOpt appOpt funcAsync await_ e₃)
  | .letrec fs e =>
    letrec fs e (fun a _ => Expr.ind lit var func app let_ assign cond unop binop ret throw_ seq while_ break_ continue_
        tryCatch tryFinally obj get set spread arr index setIndex mcall cls ctor new_ unwrap caseTag letrec forOf letOpt assignOpt getOpt appOpt funcAsync await_ a)
      (fun _ b _ => Expr.ind lit var func app let_ assign cond unop binop ret throw_ seq while_ break_ continue_
        tryCatch tryFinally obj get set spread arr index setIndex mcall cls ctor new_ unwrap caseTag letrec forOf letOpt assignOpt getOpt appOpt funcAsync await_ b)
      (Expr.ind lit var func app let_ assign cond unop binop ret throw_ seq while_ break_ continue_
        tryCatch tryFinally obj get set spread arr index setIndex mcall cls ctor new_ unwrap caseTag letrec forOf letOpt assignOpt getOpt appOpt funcAsync await_ e)
  | .forOf m e body =>
    forOf m e body (Expr.ind lit var func app let_ assign cond unop binop ret throw_ seq while_ break_ continue_
        tryCatch tryFinally obj get set spread arr index setIndex mcall cls ctor new_ unwrap caseTag letrec forOf letOpt assignOpt getOpt appOpt funcAsync await_ e)
      (Expr.ind lit var func app let_ assign cond unop binop ret throw_ seq while_ break_ continue_
        tryCatch tryFinally obj get set spread arr index setIndex mcall cls ctor new_ unwrap caseTag letrec forOf letOpt assignOpt getOpt appOpt funcAsync await_ body)
  | .letOpt body => letOpt body (Expr.ind lit var func app let_ assign cond unop binop ret throw_ seq while_ break_ continue_
        tryCatch tryFinally obj get set spread arr index setIndex mcall cls ctor new_ unwrap caseTag letrec forOf letOpt assignOpt getOpt appOpt funcAsync await_ body)
  | .assignOpt i e => assignOpt i e (Expr.ind lit var func app let_ assign cond unop binop ret throw_ seq while_ break_ continue_
        tryCatch tryFinally obj get set spread arr index setIndex mcall cls ctor new_ unwrap caseTag letrec forOf letOpt assignOpt getOpt appOpt funcAsync await_ e)
  | .getOpt e l => getOpt e l (Expr.ind lit var func app let_ assign cond unop binop ret throw_ seq while_ break_ continue_
        tryCatch tryFinally obj get set spread arr index setIndex mcall cls ctor new_ unwrap caseTag letrec forOf letOpt assignOpt getOpt appOpt funcAsync await_ e)
  | .appOpt r n f args =>
    appOpt r n f args (Expr.ind lit var func app let_ assign cond unop binop ret throw_ seq while_ break_ continue_
        tryCatch tryFinally obj get set spread arr index setIndex mcall cls ctor new_ unwrap caseTag letrec forOf letOpt assignOpt getOpt appOpt funcAsync await_ f)
      (fun a _ => Expr.ind lit var func app let_ assign cond unop binop ret throw_ seq while_ break_ continue_
        tryCatch tryFinally obj get set spread arr index setIndex mcall cls ctor new_ unwrap caseTag letrec forOf letOpt assignOpt getOpt appOpt funcAsync await_ a)
  | .funcAsync n body => funcAsync n body (Expr.ind lit var func app let_ assign cond unop binop ret throw_ seq while_ break_ continue_
        tryCatch tryFinally obj get set spread arr index setIndex mcall cls ctor new_ unwrap caseTag letrec forOf letOpt assignOpt getOpt appOpt funcAsync await_ body)
  | .await_ e body =>
    await_ e body (Expr.ind lit var func app let_ assign cond unop binop ret throw_ seq while_ break_ continue_
        tryCatch tryFinally obj get set spread arr index setIndex mcall cls ctor new_ unwrap caseTag letrec forOf letOpt assignOpt getOpt appOpt funcAsync await_ e)
      (Expr.ind lit var func app let_ assign cond unop binop ret throw_ seq while_ break_ continue_
        tryCatch tryFinally obj get set spread arr index setIndex mcall cls ctor new_ unwrap caseTag letrec forOf letOpt assignOpt getOpt appOpt funcAsync await_ body)
termination_by e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem ‹Expr.func _ _ ∈ _›; simp at this; omega)
    | (have := List.sizeOf_lt_of_mem ‹_›; omega)


-- Kept although nothing in the project uses it yet: every expression has positive size, the basic
-- fact a termination proof over `Expr` reaches for.
theorem Expr.sizeOf_pos (e : Expr) : 0 < sizeOf e := by cases e <;> simp <;> omega

mutual
/-- Whether `e` assigns to the variable `var i` (in a function in it, too). -/
def Expr.writes (i : Nat) : Expr → Bool
  | .lit _ | .var _ => false
  | .func n body => body.writes (i + n + 2)
  | .app f args | .appOpt _ _ f args => f.writes i || Expr.writesList i args
  | .let_ _ _ e₁ e₂ => e₁.writes i || e₂.writes (i + 1)
  | .assign j e => j == i || e.writes i
  | .cond c t e => c.writes i || t.writes i || e.writes i
  | .unop _ e | .ret e | .throw_ e => e.writes i
  | .binop _ e₁ e₂ | .seq e₁ e₂ | .while_ e₁ e₂ | .tryFinally e₁ e₂ | .spread e₁ e₂
  | .index e₁ e₂ => e₁.writes i || e₂.writes i
  | .break_ | .continue_ => false
  | .tryCatch body handler => body.writes i || handler.writes (i + 1)
  | .obj _ es _ | .arr es => Expr.writesList i es
  | .setIndex e j v => e.writes i || j.writes i || v.writes i
  | .get e _ | .getOpt e _ => e.writes i
  | .set e _ v => e.writes i || v.writes i
  | .mcall e _ args | .new_ e args => e.writes i || Expr.writesList i args
  | .cls _ es ks => Expr.writesCls i 0 es ks
  | .ctor n body => body.writes (i + n + 2)
  | .unwrap e₁ e₂ e₃ => e₁.writes i || e₂.writes i || e₃.writes (i + 1)
  | .caseTag e₁ _ _ e₂ e₃ => e₁.writes i || e₂.writes (i + 1) || e₃.writes (i + 1)
  | .letrec fs e => Expr.writesList (i + fs.length) fs || e.writes (i + fs.length)
  | .forOf _ e body => e.writes i || body.writes (i + 1)
  | .letOpt body => body.writes (i + 1)
  | .assignOpt j e => j == i || e.writes i
  | .funcAsync n body => body.writes (i + n + 2)
  | .await_ e body => e.writes i || body.writes (i + 1)
/-- `writes`, for a list of arguments. -/
def Expr.writesList (i : Nat) : List Expr → Bool
  | [] => false
  | e :: es => e.writes i || Expr.writesList i es
/-- `writes`, for a class's members: a field's initialiser sees the `d`
fields before it, the other members only the class's context. -/
def Expr.writesCls (i : Nat) : Nat → List Expr → List ClassKind → Bool
  | d, e :: es, .data :: ks => e.writes (i + d) || Expr.writesCls i (d + 1) es ks
  | d, e :: es, _ :: ks => e.writes i || Expr.writesCls i d es ks
  | _, _, _ => false
end

mutual
/-- Whether every assignment is to a variable `mutables` says is mutable: a
`let` or a parameter, not a `const`, a function's own name (which a named
function expression binds immutably) or `this`. inty rejects assigning to
a `const` (`check_assignment_target`). It is a scope check beside the
typing rules, not one of them: the assignment would be type-safe. -/
def Expr.assignsMutable (mutables : List Bool) : Expr → Bool
  | .lit _ | .var _ => true
  | .func n body => body.assignsMutable (List.replicate n true ++ false :: false :: mutables)
  | .app f args | .appOpt _ _ f args =>
    f.assignsMutable mutables && Expr.assignsMutableList mutables args
  | .let_ m _ e₁ e₂ => e₁.assignsMutable mutables && e₂.assignsMutable (m :: mutables)
  | .assign j e => mutables[j]? == some true && e.assignsMutable mutables
  | .cond c t e => c.assignsMutable mutables && t.assignsMutable mutables &&
      e.assignsMutable mutables
  | .unop _ e | .ret e | .throw_ e => e.assignsMutable mutables
  | .binop _ e₁ e₂ | .seq e₁ e₂ | .while_ e₁ e₂ | .tryFinally e₁ e₂ | .spread e₁ e₂
  | .index e₁ e₂ => e₁.assignsMutable mutables && e₂.assignsMutable mutables
  | .break_ | .continue_ => true
  -- What a `catch` binds can be assigned.
  | .tryCatch body handler =>
    body.assignsMutable mutables && handler.assignsMutable (true :: mutables)
  | .obj _ es _ | .arr es => Expr.assignsMutableList mutables es
  | .setIndex e i v => e.assignsMutable mutables && i.assignsMutable mutables &&
      v.assignsMutable mutables
  | .get e _ | .getOpt e _ => e.assignsMutable mutables
  | .set e _ v => e.assignsMutable mutables && v.assignsMutable mutables
  | .mcall e _ args | .new_ e args =>
    e.assignsMutable mutables && Expr.assignsMutableList mutables args
  | .cls _ es ks => Expr.assignsMutableCls mutables 0 es ks
  | .ctor n body => body.assignsMutable (List.replicate n true ++ false :: false :: mutables)
  -- What `unwrap` binds is a `const`.
  | .unwrap e₁ e₂ e₃ => e₁.assignsMutable mutables && e₂.assignsMutable mutables &&
      e₃.assignsMutable (false :: mutables)
  -- What `caseTag` binds is a `const`.
  | .caseTag e₁ _ _ e₂ e₃ => e₁.assignsMutable mutables && e₂.assignsMutable (false :: mutables) &&
      e₃.assignsMutable (false :: mutables)
  -- A group's functions are `const`s.
  | .letrec fs e =>
    Expr.assignsMutableList (List.replicate fs.length false ++ mutables) fs &&
      e.assignsMutable (List.replicate fs.length false ++ mutables)
  -- The element's binding is a `let` or a `const`, as declared.
  | .forOf m e body => e.assignsMutable mutables && body.assignsMutable (m :: mutables)
  | .letOpt body => body.assignsMutable (true :: mutables)
  | .assignOpt j e => mutables[j]? == some true && e.assignsMutable mutables
  | .funcAsync n body =>
    body.assignsMutable (List.replicate n true ++ false :: false :: mutables)
  -- What `await` binds is a `const`.
  | .await_ e body => e.assignsMutable mutables && body.assignsMutable (false :: mutables)
/-- `assignsMutable`, for a list of arguments. -/
def Expr.assignsMutableList (mutables : List Bool) : List Expr → Bool
  | [] => true
  | e :: es => e.assignsMutable mutables && Expr.assignsMutableList mutables es
/-- `assignsMutable`, for a class's members: the fields an initialiser
sees aren't assigned. -/
def Expr.assignsMutableCls (mutables : List Bool) : Nat → List Expr → List ClassKind → Bool
  | d, e :: es, .data :: ks =>
    e.assignsMutable (List.replicate d false ++ mutables) &&
      Expr.assignsMutableCls mutables (d + 1) es ks
  | d, e :: es, _ :: ks => e.assignsMutable mutables && Expr.assignsMutableCls mutables d es ks
  | _, _, _ => true
end

mutual
/-- Whether every `break` and `continue` is inside a loop (`inLoop`) of the
same function: JavaScript rejects the program otherwise. -/
def Expr.jumpsInLoop (inLoop : Bool) : Expr → Bool
  | .lit _ | .var _ => true
  | .func _ body => body.jumpsInLoop false
  | .app f args | .appOpt _ _ f args => f.jumpsInLoop inLoop && Expr.jumpsInLoopList inLoop args
  | .let_ _ _ e₁ e₂ | .binop _ e₁ e₂ | .seq e₁ e₂ | .tryCatch e₁ e₂ | .tryFinally e₁ e₂
  | .spread e₁ e₂ | .index e₁ e₂ => e₁.jumpsInLoop inLoop && e₂.jumpsInLoop inLoop
  | .assign _ e | .unop _ e | .ret e | .throw_ e => e.jumpsInLoop inLoop
  | .cond c t e => c.jumpsInLoop inLoop && t.jumpsInLoop inLoop && e.jumpsInLoop inLoop
  | .while_ c body => c.jumpsInLoop inLoop && body.jumpsInLoop true
  | .break_ | .continue_ => inLoop
  | .obj _ es _ | .arr es => Expr.jumpsInLoopList inLoop es
  | .setIndex e i v => e.jumpsInLoop inLoop && i.jumpsInLoop inLoop && v.jumpsInLoop inLoop
  | .get e _ | .getOpt e _ => e.jumpsInLoop inLoop
  | .set e _ v => e.jumpsInLoop inLoop && v.jumpsInLoop inLoop
  | .mcall e _ args | .new_ e args => e.jumpsInLoop inLoop && Expr.jumpsInLoopList inLoop args
  -- A class's initialisers are expressions, outside any loop.
  | .cls _ es _ => Expr.jumpsInLoopList false es
  | .ctor _ body => body.jumpsInLoop false
  | .unwrap e₁ e₂ e₃ | .caseTag e₁ _ _ e₂ e₃ =>
    e₁.jumpsInLoop inLoop && e₂.jumpsInLoop inLoop && e₃.jumpsInLoop inLoop
  | .letrec fs e => Expr.jumpsInLoopList false fs && e.jumpsInLoop inLoop
  | .forOf _ e body => e.jumpsInLoop inLoop && body.jumpsInLoop true
  | .letOpt body | .assignOpt _ body => body.jumpsInLoop inLoop
  | .funcAsync _ body => body.jumpsInLoop false
  | .await_ e body => e.jumpsInLoop inLoop && body.jumpsInLoop inLoop
/-- `jumpsInLoop`, for a list of arguments. -/
def Expr.jumpsInLoopList (inLoop : Bool) : List Expr → Bool
  | [] => true
  | e :: es => e.jumpsInLoop inLoop && Expr.jumpsInLoopList inLoop es
end

mutual
/-- Whether every `await` is a statement of an `async` function's body
(`inAsync`, of the same function): one of its statements, or of a block,
loop body, branch or `try` (or `catch`) block in it, never in an
expression or a `finally` block. JavaScript allows `await` only in an
`async` function too; one inside an expression is first written as a
statement (`const x = await e;` before it), which the front end does. A
loop's test, a branch's condition and a `finally` block are expressions
here. -/
def Expr.awaits (inAsync : Bool) : Expr → Bool
  | .lit _ | .var _ | .break_ | .continue_ => true
  | .func _ body | .ctor _ body => body.awaits false
  | .funcAsync _ body => body.awaits true
  | .await_ e body => inAsync && e.awaits false && body.awaits inAsync
  | .seq e₁ e₂ | .tryCatch e₁ e₂ => e₁.awaits inAsync && e₂.awaits inAsync
  | .tryFinally body fin => body.awaits inAsync && fin.awaits false
  | .while_ c body | .forOf _ c body => c.awaits false && body.awaits inAsync
  | .let_ _ _ e₁ e₂ => e₁.awaits false && e₂.awaits inAsync
  | .cond c t e | .unwrap c t e | .caseTag c _ _ t e =>
    c.awaits false && t.awaits inAsync && e.awaits inAsync
  | .letOpt body => body.awaits inAsync
  | .letrec fs e => Expr.awaitsList fs && e.awaits inAsync
  | .app f args | .appOpt _ _ f args | .mcall f _ args | .new_ f args =>
    f.awaits false && Expr.awaitsList args
  | .assign _ e | .unop _ e | .ret e | .throw_ e | .get e _ | .getOpt e _ | .assignOpt _ e =>
    e.awaits false
  | .binop _ e₁ e₂ | .spread e₁ e₂ | .index e₁ e₂ | .set e₁ _ e₂ =>
    e₁.awaits false && e₂.awaits false
  | .setIndex e i v => e.awaits false && i.awaits false && v.awaits false
  | .obj _ es _ | .arr es | .cls _ es _ => Expr.awaitsList es
/-- `awaits false` of each expression. -/
def Expr.awaitsList : List Expr → Bool
  | [] => true
  | e :: es => e.awaits false && Expr.awaitsList es
end

/-- The checks beside the typing rules, all of scope: assignments only to
mutable variables, `break` and `continue` only in loops, `await` only in
`async` functions' statements. -/
def Expr.scoped (mutables : List Bool) (e : Expr) : Bool :=
  e.assignsMutable mutables && e.jumpsInLoop false && e.awaits false

end Inty
