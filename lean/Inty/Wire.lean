import Inty.Builtins

/-!
# Wire format for differential testing

The Rust side generates core programs, writes each one for inty as
JavaScript and for this model as an s-expression, one program per line:

```
(num M E)   M × 10^-E      (str s:abc)   a string, `s:` then its text, `%XX`
               for a character of hex code XX a token can't hold (also in
               labels)
(bool true) (undef) (null) (var i)  (func N BODY)  (app F A₀ A₁ …)
(let E₁ E₂) (letmut E₁ E₂) (assign I E)   `const`, `let` and `x = e` (to an
               annotated `let`, read as `x = (const t: T = e; t)`)
(letann T E₁ E₂) (letmutann T E₁ E₂)   annotated `/** const v: T */`, with T
               number, string, boolean, undefined, null, (arr T),
               (nullable T), (optional T) or (fn R A₀ A₁ …), a function
               called detached
(letpoly N T E₁ E₂)   `/** const v: <a, b, …>T */`, a scheme quantifying N
               variables, written (tv I) in T
(unwrap E₁ E₂ E₃)   `const x = E₁; x != null ? E₃ : E₂`, x as var 0 in E₃
(casetag E₁ s:l s:t E₂ E₃)   `const x = E₁; x.l === "t" ? E₃ : E₂`, x as var 0
               in both; the tag `true` or `false` for `x.l === true`
(typetest E₁ s:t E₂ E₃)   `const x = E₁; typeof x === "t" ? E₃ : E₂`, alike
annotations also take (rec (s:x T) …), a record, (strlit s:t), the type of
the string t, (boollit true) and (boollit false), and (variant s:l (rec …) …),
a variant tagged by its field l, whose cases are records with a string's or
a boolean's type at l, and (sum T …), a sum told
apart by `typeof` (`Number | String`)
(cond C T E)   (not E) (typeof E) (neg E)  (plus A B) (minus A B)
(times A B) (div A B)   `*`, `/`   (lt A B) (le A B) (gt A B) (ge A B)   `<` … `>=`
(eq A B) (ne A B)   `===`, `!==`
(ret E)     (throw E)      (seq A B)
(while C B) (break) (continue) (trycatch B H) (tryfinally B F)
(obj (field s:x E) (method s:m F) (getter s:g F) …)   an object literal, a
               `method` field written `m(…) {…}` and a `getter` `get g() {…}`,
               each F a function   (get E s:x)   (set E s:x V)
(class (field s:x E) (arrow s:f F) (method s:m F) (getter s:g F) …)   a class's
               instance: fields with initialisers, arrow fields, and
               methods and getters on the prototype
(ctor N BODY)  a constructor   (new F A₀ A₁ …)  `new F(A₀, A₁, …)`
(spread A B)   `{...A, ...B}`
(arr E₀ E₁ …)  `[E₀, E₁, …]`    (index E I)  `E[I]`    (setindex E I V)  `E[I] = V`
(mcall E s:x A₀ A₁ …)  `E.x(A₀, A₁, …)`
(async N BODY)   an `async` function, its variables as `func`'s
(await E₁ E₂)    `const x = await E₁; E₂`, x as var 0 in E₂, in an `async`
               function's body; annotations take (promise T), `Promise<T>`
```

A program's value is followed, as `value V`, once its promises' jobs have
run (`drain`); a promise it ends with is shown as it is then:
`promise fulfilled V`, `promise rejected V` or `promise pending`.

`inty-model` (`Main.lean`) answers each line with the model's verdicts, as
`verdict` prints them. The parser and printer aren't part of what is proved;
they only carry programs and answers across.
-/

namespace Inty.Wire

open Inty

/-- Split a line into `(`, `)` and atoms. -/
def tokenize (s : String) : List String :=
  let spaced := s.replace "(" " ( " |>.replace ")" " ) "
  spaced.splitOn " " |>.filter (· ≠ "")

/-- A string's or a label's text as a token: `unescape`'s inverse. -/
def escape (s : String) : String :=
  String.join (s.toList.map fun c =>
    if c.isWhitespace ∨ c = '(' ∨ c = ')' ∨ c = '%' then
      let h := Nat.toDigits 16 c.toNat
      "%" ++ String.ofList ((if h.length < 2 then ['0'] else []) ++ h.map Char.toUpper)
    else c.toString)

/-- A hexadecimal digit's value. -/
def hexVal (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else none

/-- A string's or a label's text in a token: `%XX` is the character of the
hexadecimal code `XX`, for what a token can't hold (whitespace, `(`, `)`
and `%`). -/
def unescape (s : String) : String :=
  let rec go : List Char → List Char
    | '%' :: a :: b :: rest =>
      match hexVal a, hexVal b with
      | some x, some y => Char.ofNat (16 * x + y) :: go rest
      | _, _ => '%' :: go (a :: b :: rest)
    | c :: rest => c :: go rest
    | [] => []
  String.ofList (go s.toList)

/-- Inside a recursive type's equations, `(self j)`, its `j`-th type, is
read as the variable `selfBase + j`, past any annotation's own, and the
`mu` around it makes it `RTy.self j`. -/
def selfBase : Nat := 1000000

mutual
/-- An equation of a recursive type, read as a type: the variables
`selfBase + j` are its system's types. -/
def eqOfTy : Ty → RTy
  | .var a => if selfBase ≤ a then .self (a - selfBase) else .free a
  | .app c args => .app c (eqsOfTys args)
  | .mu i sys => .mu i sys
/-- `eqOfTy`, for a list of types. -/
def eqsOfTys : List Ty → List RTy
  | [] => []
  | t :: ts => eqOfTy t :: eqsOfTys ts
end

/-- Parse an annotation's type from the front of the tokens. -/
partial def parseTy (L : Option (List String)) : List String → Option (Ty × List String)
  | "number" :: rest => some (.number, rest)
  | "string" :: rest => some (.string, rest)
  | "boolean" :: rest => some (.boolean, rest)
  | "undefined" :: rest => some (.undefined, rest)
  | "null" :: rest => some (.null, rest)
  | "(" :: "tv" :: i :: ")" :: rest => do
    let i ← i.toNat?
    if i < selfBase then some (.var i, rest) else none
  -- A recursive type, `(mu i T₀ T₁ …)`: the `i`-th type of the system of
  -- equations `Tⱼ`, in which `(self j)` is its `j`-th type (inty's
  -- recursive aliases, `Type::Named`). Every variable in it is one of its
  -- types: no annotation's variable, no `self` past its equations.
  | "(" :: "self" :: j :: ")" :: rest => do some (.var (selfBase + (← j.toNat?)), rest)
  | "(" :: "mu" :: i :: rest => do
    let i ← i.toNat?
    let rec eqs (ts : List String) (acc : List Ty) : Option (List Ty × List String) :=
      match ts with
      | ")" :: rest => some (acc.reverse, rest)
      | _ => do
        let (t, rest) ← parseTy L ts
        eqs rest (t :: acc)
    let (sys, rest) ← eqs rest []
    let n := sys.length
    if i < n ∧ sys.all (fun t => t.ftv.all fun a => selfBase ≤ a ∧ a < selfBase + n) then
      some (.mu i (eqsOfTys sys), rest)
    else none
  | "(" :: "arr" :: rest => do
    let (t, rest) ← parseTy L rest
    match rest with
    | ")" :: rest => some (.array t, rest)
    | _ => none
  | "(" :: "nullable" :: rest => do
    let (t, rest) ← parseTy L rest
    match rest with
    | ")" :: rest => some (.nullable t, rest)
    | _ => none
  | "(" :: "optional" :: rest => do
    let (t, rest) ← parseTy L rest
    match rest with
    | ")" :: rest => some (.optional t, rest)
    | _ => none
  | "(" :: "promise" :: rest => do
    let (t, rest) ← parseTy L rest
    match rest with
    | ")" :: rest => some (.promise t, rest)
    | _ => none
  | "(" :: "fn" :: rest => do
    let (r, rest) ← parseTy L rest
    let rec params (ts : List String) (acc : List Ty) : Option (List Ty × List String) :=
      match ts with
      | ")" :: rest => some (acc.reverse, rest)
      | _ => do
        let (t, rest) ← parseTy L ts
        params rest (t :: acc)
    let (ps, rest) ← params rest []
    some (.fn .undefined ps r, rest)
  | "(" :: "strlit" :: t :: ")" :: rest =>
    if t.startsWith "s:" then some (.strLit (unescape (t.drop 2).toString), rest) else none
  | "(" :: "boollit" :: "true" :: ")" :: rest => some (.boolLit true, rest)
  | "(" :: "boollit" :: "false" :: ")" :: rest => some (.boolLit false, rest)
  -- A record: its fields over the program's labels `L`, once they are
  -- known, and over its own labels before.
  | "(" :: "rec" :: rest => do
    let rec fields (ts : List String) (acc : List (String × Ty)) :
        Option (List (String × Ty) × List String) :=
      match ts with
      | ")" :: rest => some (acc.reverse, rest)
      -- A field that may be left out, `(? l P T)`: its presence `P` a
      -- type variable of the annotation's (inty's presence variable).
      | "(" :: "?" :: l :: ts =>
        if l.startsWith "s:" then do
          let (p, rest) ← parseTy L ts
          let (t, rest) ← parseTy L rest
          match rest with
          | ")" :: rest => fields rest ((unescape (l.drop 2).toString, .slot p .data t) :: acc)
          | _ => none
        else none
      | "(" :: l :: ts =>
        if l.startsWith "s:" then do
          let (t, rest) ← parseTy L ts
          match rest with
          | ")" :: rest => fields rest ((unescape (l.drop 2).toString, .slot .pre .data t) :: acc)
          | _ => none
        else none
      | _ => none
    let (fs, rest) ← fields rest []
    let ls := fs.map (·.1)
    let ss := fs.map (·.2)
    match L with
    | some L => some (.record L (objSlots L ls ss), rest)
    | none => some (.record ls ss, rest)
  -- A variant tagged by `l`: its cases, each with a tag.
  | "(" :: "variant" :: l :: rest => do
    unless l.startsWith "s:" do none
    let l := unescape (l.drop 2).toString
    let rec cases (ts : List String) (acc : List Ty) : Option (List Ty × List String) :=
      match ts with
      | ")" :: rest => some (acc.reverse, rest)
      | _ => do
        let (t, rest) ← parseTy L ts
        cases rest (t :: acc)
    let (Rs, rest) ← cases rest []
    let tags ← Rs.mapM (·.tagOf l)
    if tags.Nodup then some (.variant (.field l) tags Rs, rest) else none
  -- A sum told apart by `typeof`: its cases, each tagged by its head's
  -- `typeof`.
  | "(" :: "sum" :: rest => do
    let rec arms (ts : List String) (acc : List Ty) : Option (List Ty × List String) :=
      match ts with
      | ")" :: rest => some (acc.reverse, rest)
      | _ => do
        let (t, rest) ← parseTy L ts
        arms rest (t :: acc)
    let (Rs, rest) ← arms rest []
    let tags ← Rs.mapM fun R => match R.whnf with
      | .app c _ => c.typeTag
      | _ => none
    -- (At least two cases: inty reads `Number` alone as `Number`.)
    if tags.Nodup ∧ 2 ≤ tags.length then some (.variant .typeOf tags Rs, rest) else none
  | _ => none

mutual
/-- A polymorphic annotation's type, whose variable `i` (`(tv i)`) is the
scheme's quantified variable `i`. -/
def bindVars : Ty → PTy
  | .var i => .bound i
  | .app c args => .app c (bindVarsL args)
  | .mu i sys => .mu i (sys.map RTy.toPTy)
/-- `bindVars`, for a list of types. -/
def bindVarsL : List Ty → List PTy
  | [] => []
  | t :: ts => bindVars t :: bindVarsL ts
end

mutual
/-- Parse one expression from the front of the tokens. -/
partial def parseExpr (L : Option (List String)) : List String → Option (Expr × List String)
  | "(" :: tag :: rest => do
    let (e, rest) ← parseForm L tag rest
    match rest with
    | ")" :: rest => some (e, rest)
    | _ => none
  | _ => none

partial def parseForm (L : Option (List String)) (tag : String) (ts : List String) :
    Option (Expr × List String) :=
  match tag, ts with
  | "num", m :: e :: rest => do
    let m ← m.toNat?
    let e ← e.toNat?
    some (.lit (.number (Float.ofScientific m true e)), rest)
  | "str", s :: rest =>
    if s.startsWith "s:" then some (.lit (.string (unescape (s.drop 2).toString)), rest) else none
  | "bool", "true" :: rest => some (.lit (.boolean true), rest)
  | "bool", "false" :: rest => some (.lit (.boolean false), rest)
  | "undef", rest => some (.lit .undefined, rest)
  | "null", rest => some (.lit .null, rest)
  | "var", i :: rest => do some (.var (← i.toNat?), rest)
  | "func", n :: rest => do
    let n ← n.toNat?
    let (b, rest) ← parseExpr L rest
    some (.func n b, rest)
  | "async", n :: rest => do
    let n ← n.toNat?
    let (b, rest) ← parseExpr L rest
    some (.funcAsync n b, rest)
  | "await", rest => do
    let (a, rest) ← parseExpr L rest
    let (b, rest) ← parseExpr L rest
    some (.await_ a b, rest)
  | "app", rest => do
    let (f, rest) ← parseExpr L rest
    let (args, rest) ← parseMany L rest
    some (.app f args, rest)
  -- `(appopt r n f a₀ …)`: a call of a function of `n` parameters, the
  -- last `n - r` optional.
  | "appopt", r :: n :: rest => do
    let r ← r.toNat?
    let n ← n.toNat?
    let (f, rest) ← parseExpr L rest
    let (args, rest) ← parseMany L rest
    some (.appOpt r n f args, rest)
  | "let", rest => do
    let (e₁, rest) ← parseExpr L rest
    let (e₂, rest) ← parseExpr L rest
    some (.let_ false none e₁ e₂, rest)
  | "letmut", rest => do
    let (e₁, rest) ← parseExpr L rest
    let (e₂, rest) ← parseExpr L rest
    some (.let_ true none e₁ e₂, rest)
  | "letann", rest => do
    let (t, rest) ← parseTy L rest
    unless t.ftv.all (· < selfBase) do none
    let (e₁, rest) ← parseExpr L rest
    let (e₂, rest) ← parseExpr L rest
    some (.let_ false (some (.mono t)) e₁ e₂, rest)
  | "letpoly", n :: rest => do
    let n ← n.toNat?
    let (t, rest) ← parseTy L rest
    unless t.ftv.all (· < selfBase) do none
    let (e₁, rest) ← parseExpr L rest
    let (e₂, rest) ← parseExpr L rest
    some (.let_ false (some ⟨n, bindVars t, []⟩) e₁ e₂, rest)
  | "letmutann", rest => do
    let (t, rest) ← parseTy L rest
    unless t.ftv.all (· < selfBase) do none
    let (e₁, rest) ← parseExpr L rest
    let (e₂, rest) ← parseExpr L rest
    some (.let_ true (some (.mono t)) e₁ e₂, rest)
  | "assign", i :: rest => do
    let i ← i.toNat?
    let (e, rest) ← parseExpr L rest
    some (.assign i e, rest)
  | "letopt", rest => do
    let (e, rest) ← parseExpr L rest
    some (.letOpt e, rest)
  | "assignopt", i :: rest => do
    let i ← i.toNat?
    let (e, rest) ← parseExpr L rest
    some (.assignOpt i e, rest)
  | "cond", rest => do
    let (c, rest) ← parseExpr L rest
    let (t, rest) ← parseExpr L rest
    let (e, rest) ← parseExpr L rest
    some (.cond c t e, rest)
  | "not", rest => do let (e, rest) ← parseExpr L rest; some (.unop .not e, rest)
  | "typeof", rest => do let (e, rest) ← parseExpr L rest; some (.unop .typeof e, rest)
  | "neg", rest => do let (e, rest) ← parseExpr L rest; some (.unop .neg e, rest)
  | "plus", rest => do
    let (a, rest) ← parseExpr L rest
    let (b, rest) ← parseExpr L rest
    some (.binop .plus a b, rest)
  | "minus", rest => do
    let (a, rest) ← parseExpr L rest
    let (b, rest) ← parseExpr L rest
    some (.binop .minus a b, rest)
  | "times", rest => parseBin L .times rest
  | "mod", rest => parseBin L .mod rest
  | "div", rest => parseBin L .div rest
  | "lt", rest => parseBin L .lt rest
  | "le", rest => parseBin L .le rest
  | "gt", rest => parseBin L .gt rest
  | "ge", rest => parseBin L .ge rest
  | "eq", rest => parseBin L (.strictEq false) rest
  | "ne", rest => parseBin L (.strictEq true) rest
  | "strcat", rest => parseBin L .strcat rest
  | "ret", rest => do let (e, rest) ← parseExpr L rest; some (.ret e, rest)
  | "throw", rest => do let (e, rest) ← parseExpr L rest; some (.throw_ e, rest)
  | "seq", rest => do
    let (a, rest) ← parseExpr L rest
    let (b, rest) ← parseExpr L rest
    some (.seq a b, rest)
  | "while", rest => do
    let (c, rest) ← parseExpr L rest
    let (b, rest) ← parseExpr L rest
    some (.while_ c b, rest)
  | "break", rest => some (.break_, rest)
  | "continue", rest => some (.continue_, rest)
  | "trycatch", rest => do
    let (b, rest) ← parseExpr L rest
    let (h, rest) ← parseExpr L rest
    some (.tryCatch b h, rest)
  | "unwrap", rest => do
    let (a, rest) ← parseExpr L rest
    let (b, rest) ← parseExpr L rest
    let (c, rest) ← parseExpr L rest
    some (.unwrap a b c, rest)
  | "casetag", rest => do
    let (a, rest) ← parseExpr L rest
    let (l, rest) ← parseLabel rest
    let (t, rest) ← match rest with
      | "true" :: rest => some (Tag.bool true, rest)
      | "false" :: rest => some (Tag.bool false, rest)
      | _ => (parseLabel rest).map fun (t, rest) => (Tag.str t, rest)
    let (b, rest) ← parseExpr L rest
    let (c, rest) ← parseExpr L rest
    some (.caseTag a (.field l) t b c, rest)
  | "typetest", rest => do
    let (a, rest) ← parseExpr L rest
    let (t, rest) ← parseLabel rest
    let (b, rest) ← parseExpr L rest
    let (c, rest) ← parseExpr L rest
    some (.caseTag a .typeOf (.str t) b c, rest)
  -- `for (const x of e) body` and `for (let x of e) body`.
  | "forof", rest => do
    let (e, rest) ← parseExpr L rest
    let (b, rest) ← parseExpr L rest
    some (.forOf false e b, rest)
  | "forofmut", rest => do
    let (e, rest) ← parseExpr L rest
    let (b, rest) ← parseExpr L rest
    some (.forOf true e b, rest)
  -- A recursive group: its functions, then what follows them.
  | "letrec", rest => do
    let (es, rest) ← parseMany L rest
    match es.reverse with
    | e :: fs => some (.letrec fs.reverse e, rest)
    | [] => none
  | "tryfinally", rest => do
    let (b, rest) ← parseExpr L rest
    let (f, rest) ← parseExpr L rest
    some (.tryFinally b f, rest)
  | "obj", rest => do
    let (fs, rest) ← parseFields L rest
    let ks ← fs.mapM fun f => match f.2.2 with
      | "field" => some FieldKind.data
      | "method" => some .method
      | "getter" => some .getter
      | _ => none
    some (.obj (fs.map (·.1)) (fs.map (·.2.1)) ks, rest)
  | "class", rest => do
    let (fs, rest) ← parseFields L rest
    let ks ← fs.mapM fun f => match f.2.2 with
      | "field" => some ClassKind.data
      | "arrow" => some .arrow
      | "method" => some .method
      | "getter" => some .getter
      | _ => none
    some (.cls (fs.map (·.1)) (fs.map (·.2.1)) ks, rest)
  | "ctor", n :: rest => do
    let n ← n.toNat?
    let (b, rest) ← parseExpr L rest
    some (.ctor n b, rest)
  | "new", rest => do
    let (f, rest) ← parseExpr L rest
    let (args, rest) ← parseMany L rest
    some (.new_ f args, rest)
  | "get", rest => do
    let (e, rest) ← parseExpr L rest
    let (l, rest) ← parseLabel rest
    some (.get e l, rest)
  | "getopt", rest => do
    let (e, rest) ← parseExpr L rest
    let (l, rest) ← parseLabel rest
    some (.getOpt e l, rest)
  | "set", rest => do
    let (e, rest) ← parseExpr L rest
    let (l, rest) ← parseLabel rest
    let (v, rest) ← parseExpr L rest
    some (.set e l v, rest)
  | "spread", rest => do
    let (a, rest) ← parseExpr L rest
    let (b, rest) ← parseExpr L rest
    some (.spread a b, rest)
  | "arr", rest => do
    let (es, rest) ← parseMany L rest
    some (.arr es, rest)
  | "index", rest => do
    let (e, rest) ← parseExpr L rest
    let (i, rest) ← parseExpr L rest
    some (.index e i, rest)
  | "setindex", rest => do
    let (e, rest) ← parseExpr L rest
    let (i, rest) ← parseExpr L rest
    let (v, rest) ← parseExpr L rest
    some (.setIndex e i v, rest)
  | "mcall", rest => do
    let (e, rest) ← parseExpr L rest
    let (l, rest) ← parseLabel rest
    let (args, rest) ← parseMany L rest
    some (.mcall e l args, rest)
  | _, _ => none

/-- A binary operator's operands. -/
partial def parseBin (L : Option (List String)) (op : BinOp) (ts : List String) :
    Option (Expr × List String) := do
  let (a, rest) ← parseExpr L ts
  let (b, rest) ← parseExpr L rest
  some (.binop op a b, rest)

/-- A property label, written `s:` then the label. -/
partial def parseLabel : List String → Option (String × List String)
  | l :: rest => if l.startsWith "s:" then some (unescape (l.drop 2).toString, rest) else none
  | [] => none

/-- An object literal's or a class's members, `(KIND s:x E)` each, with
its kind, up to a closing `)`, which is left in place. -/
partial def parseFields (L : Option (List String)) :
    List String → Option (List (String × Expr × String) × List String)
  | ")" :: rest => some ([], ")" :: rest)
  | "(" :: kind :: ts => do
    let (l, rest) ← parseLabel ts
    let (e, rest) ← parseExpr L rest
    match rest with
    | ")" :: rest => do
      let (fs, rest) ← parseFields L rest
      some ((l, e, kind) :: fs, rest)
    | _ => none
  | _ => none

/-- Parse expressions up to a closing `)`, which is left in place. -/
partial def parseMany (L : Option (List String)) : List String → Option (List Expr × List String)
  | ")" :: rest => some ([], ")" :: rest)
  | ts => do
    let (e, rest) ← parseExpr L ts
    let (es, rest) ← parseMany L rest
    some (e :: es, rest)
end

mutual
/-- Read an assignment to an annotated `let`, `x = e`, as
`x = (const t: T = e; t)`, so that `e` is checked against `x`'s
annotation `T` (inty subsumes `e` into it), and its value taken into `T`'s
sum if it's one: `anns` gives each variable's annotation, if it's an
annotated `let`. The two evaluate alike. -/
partial def annAssigns (anns : List (Option Scheme)) : Expr → Expr
  | .func n body => .func n (annAssigns (List.replicate n none ++ none :: none :: anns) body)
  | .ctor n body => .ctor n (annAssigns (List.replicate n none ++ none :: none :: anns) body)
  | .funcAsync n body =>
    .funcAsync n (annAssigns (List.replicate n none ++ none :: none :: anns) body)
  | .await_ a b => .await_ (annAssigns anns a) (annAssigns (none :: anns) b)
  | .app f args => .app (annAssigns anns f) (args.map (annAssigns anns))
  | .let_ m s e₁ e₂ =>
    .let_ m s (annAssigns anns e₁) (annAssigns ((if m then s else none) :: anns) e₂)
  | .assign j e =>
    match anns[j]? with
    | some (some s) => .assign j (.let_ false (some s) (annAssigns anns e) (.var 0))
    | _ => .assign j (annAssigns anns e)
  | .cond c t e => .cond (annAssigns anns c) (annAssigns anns t) (annAssigns anns e)
  | .unop o e => .unop o (annAssigns anns e)
  | .ret e => .ret (annAssigns anns e)
  | .throw_ e => .throw_ (annAssigns anns e)
  | .binop o a b => .binop o (annAssigns anns a) (annAssigns anns b)
  | .seq a b => .seq (annAssigns anns a) (annAssigns anns b)
  | .while_ a b => .while_ (annAssigns anns a) (annAssigns anns b)
  | .tryFinally a b => .tryFinally (annAssigns anns a) (annAssigns anns b)
  | .spread a b => .spread (annAssigns anns a) (annAssigns anns b)
  | .index a b => .index (annAssigns anns a) (annAssigns anns b)
  | .tryCatch b h => .tryCatch (annAssigns anns b) (annAssigns (none :: anns) h)
  | .obj ls es ks => .obj ls (es.map (annAssigns anns)) ks
  | .arr es => .arr (es.map (annAssigns anns))
  | .setIndex e i v => .setIndex (annAssigns anns e) (annAssigns anns i) (annAssigns anns v)
  | .get e l => .get (annAssigns anns e) l
  | .set e l v => .set (annAssigns anns e) l (annAssigns anns v)
  | .mcall e l args => .mcall (annAssigns anns e) l (args.map (annAssigns anns))
  | .new_ f args => .new_ (annAssigns anns f) (args.map (annAssigns anns))
  | .cls ls es ks => .cls ls (annAssignsCls anns 0 es ks) ks
  | .unwrap a b c => .unwrap (annAssigns anns a) (annAssigns anns b) (annAssigns (none :: anns) c)
  | .caseTag a d t b c =>
    .caseTag (annAssigns anns a) d t (annAssigns (none :: anns) b) (annAssigns (none :: anns) c)
  | .forOf m a b => .forOf m (annAssigns anns a) (annAssigns (none :: anns) b)
  | .letrec fs e =>
    let anns' := List.replicate fs.length none ++ anns
    .letrec (fs.map (annAssigns anns')) (annAssigns anns' e)
  | .letOpt b => .letOpt (annAssigns (none :: anns) b)
  | .assignOpt j e => .assignOpt j (annAssigns anns e)
  | e => e

/-- `annAssigns`, for a class's members: an initialiser sees the fields
before it. -/
partial def annAssignsCls (anns : List (Option Scheme)) :
    Nat → List Expr → List ClassKind → List Expr
  | d, e :: es, .data :: ks =>
    annAssigns (List.replicate d none ++ anns) e :: annAssignsCls anns (d + 1) es ks
  | d, e :: es, _ :: ks => annAssigns anns e :: annAssignsCls anns d es ks
  | _, es, _ => es
end

/-- The labels of the annotations' records: an `s:` token right after `(`. -/
def annLabels : List String → List String
  | "(" :: l :: rest => if l.startsWith "s:" then unescape (l.drop 2).toString :: annLabels rest
    else annLabels (l :: rest)
  | _ :: rest => annLabels rest
  | [] => []

/-- Parse a whole line, with the labels its records are over: the
program's and its annotations'. The annotations' records are over the
labels once these are known, so the line is parsed twice. -/
def parse (s : String) : Option (List String × Expr) :=
  let ts := tokenize s
  match parseExpr none ts with
  | some (e₀, []) =>
    let L := (e₀.labels ++ annLabels ts).eraseDups
    match parseExpr (some L) ts with
    | some (e, []) => some (L, annAssigns [] e)
    | _ => none
  | _ => none

/-- A class a declared scheme's constraint may be of: `(stringable T)`,
`(testable T)`, `(plus T)`. -/
def parseCls : String → Option Cls
  | "stringable" => some .stringable
  | "testable" => some .testable
  | "plus" => some .plus
  | _ => none

/-- A scheme's constraints, `(c T)` each, up to the `)` closing them. -/
partial def parsePreds (L : Option (List String)) (n : Nat) :
    List String → Option (List PPred × List String)
  | ")" :: rest => some ([], rest)
  | "(" :: c :: rest => do
    let c ← parseCls c
    let (t, rest) ← parseTy L rest
    unless t.ftv.all (· < n) do none
    let rest ← match rest with
      | ")" :: rest => some rest
      | _ => none
    let (ps, rest) ← parsePreds L n rest
    some (⟨c, [bindVars t]⟩ :: ps, rest)
  | _ => none

/-- `k` schemes, each `(n T)` or `(n T (where P…))`: `T` over the type
variables `tv 0` … `tv (n - 1)`, which it quantifies, under the
constraints `P`. -/
def parseSchemes (L : Option (List String)) : Nat → List String → Option (List Scheme × List String)
  | 0, rest => some ([], rest)
  | k + 1, "(" :: n :: rest => do
    let n ← n.toNat?
    let (t, rest) ← parseTy L rest
    unless t.ftv.all (· < n) do none
    let (ps, rest) ← match rest with
      | ")" :: rest => some ([], rest)
      | "(" :: "where" :: rest => do
        let (ps, rest) ← parsePreds L n rest
        match rest with
        | ")" :: rest => some (ps, rest)
        | _ => none
      | _ => none
    let (ss, rest) ← parseSchemes L k rest
    some (⟨n, bindVars t, ps⟩ :: ss, rest)
  | _ + 1, _ => none

/-- `(declared k (n₀ T₀) … (n_{k-1} T_{k-1}) e)`: `e`, checked with the
declared globals in scope, past the builtins: the `j`-th, of the scheme
`(n_j T_j)`, is the variable `builtinCtx.length + j` outside the
program's binders. A declared global is a typed assumption, a library
value of its declaration's type (a `.d.js` file's) that the model has no
definition of: the program is typed, not run, and `run_sound` says what
holds of it, for any environment whose values have the declared types. -/
def parseDeclared (L : Option (List String)) : List String → Option (List Scheme × Expr)
  | "(" :: "declared" :: k :: rest => do
    let k ← k.toNat?
    let (ss, rest) ← parseSchemes L k rest
    let (e, rest) ← parseExpr L rest
    match rest with
    | [")"] => some (ss, e)
    | _ => none
  | _ => none

/-- `parse` of a program with declared globals. -/
def parseWithDeclared (s : String) : Option (List String × List Scheme × Expr) :=
  let ts := tokenize s
  match parseDeclared none ts with
  | some (_, e₀) =>
    let L := (e₀.labels ++ annLabels ts).eraseDups
    match parseDeclared (some L) ts with
    | some (ss, e) => some (L, ss, annAssigns [] e)
    | none => none
  | none => none

def tyWire : Ty → String
  | .number => "number"
  | .string => "string"
  | .boolean => "boolean"
  | .undefined => "undefined"
  | .null => "null"
  | .fn .. => "fun"
  | .record .. => "obj"
  | .array _ => "array"
  | .nullable _ => "nullable"
  | .optional _ => "optional"
  | .promise _ => "promise"
  -- inty's type for what a `catch` binds is a rigid type variable.
  | .unknown | .var _ => "var"
  -- A sum told apart by `typeof`, inty's union of its cases.
  | .variant .typeOf _ _ => "union"
  -- A recursive type, by its unfolding.
  | .mu i sys =>
    match (Ty.mu i sys).view with
    | some (.app .fn _) => "fun"
    | some (.app (.record _) _) => "obj"
    | _ => "other"
  | _ => "other"

/-- Inference's verdict, with the builtins in scope (`builtinCtx`, as the
program runs with them) if it is written `(builtins e)`, and none
otherwise: `type T`, or `reject`, which includes a constraint
no type could satisfy (`Plus` on `undefined`, or on a function; a property
an object doesn't have) and a program failing the scope checks (an
assignment to a `const`, a `break` outside a loop). A constraint left on a
type variable is harmless, and inty leaves it in place; `T` keeps the
variable, as inty's type does. -/
def inferVerdict (L : List String) (e : Expr) (builtins : Bool) : String :=
  match inferIn L (if builtins then builtinCtx else []) e with
  | none => "reject"
  | some τ => s!"type {tyWire τ}"

def valueWire : Value → String
  | .number n => s!"num {n.toBits}"
  | .string s => s!"str s:{escape s}"
  | .boolean b => s!"bool {b}"
  | .undefined => "undef"
  | .null => "null"
  | .closure .. | .prim _ | .bound .. | .aclosure .. => "fun"
  | .prom _ => "promise"
  | .obj _ => "obj"
  | .arr _ => "arr"
  -- An object's and an array's contents are in its cell, never a
  -- program's value.
  | .fields _ => "fields"
  | .items _ => "items"
  | .pcell .. => "pcell"

def stuckWire : Stuck → String
  | .undefinedVariable => "undefinedVariable"
  | .notCallable => "notCallable"
  | .typeMismatch => "typeMismatch"
  | .arityMismatch => "arityMismatch"
  | .notIndexable => "notIndexable"
  | .propertyNotFound => "propertyNotFound"
  | .badAssignmentTarget => "badAssignmentTarget"
  | .notSpreadable => "notSpreadable"
  | .readOnly => "readOnly"
  | .notAsync => "notAsync"

/-- The first promise's cell with a job ready: settled, with a waiter. -/
def readyJob (h : Heap) : Option Nat :=
  (List.range h.length).find? fun ℓ =>
    match h[ℓ]? with
    | some (.pcell (some _) (_ :: _)) => true
    | _ => false

/-- The jobs run until none is ready, the first ready (`readyJob`) first,
with `clock` calls to spare; `fuel` bounds how many. -/
def drain : Nat → Nat → Heap → Ran
  | 0, c, h => (.timeout, c, h)
  | fuel + 1, c, h =>
    match readyJob h with
    | none => (.ok .undefined, c, h)
    | some ℓ =>
      match runJob c h ℓ 0 with
      | some (.ok _, c', h') => drain fuel c' h'
      | some p => p
      | none => (.ok .undefined, c, h)

/-- `drain` runs jobs in one of the orders `runJobs` takes, so
`never_stuck_jobs` covers it (`never_stuck_drain`). -/
theorem drain_runJobs : ∀ fuel c h,
    (drain fuel c h).1 = .timeout ∨ ∃ js, drain fuel c h = runJobs c h js
  | 0, _, _ => .inl rfl
  | fuel + 1, c, h => by
    unfold drain
    cases readyJob h with
    | none => exact .inr ⟨[], rfl⟩
    | some ℓ =>
      dsimp only
      cases hj : runJob c h ℓ 0 with
      | none => exact .inr ⟨[], rfl⟩
      | some p =>
        obtain ⟨r, c', h'⟩ := p
        cases r with
        | ok v =>
          rcases drain_runJobs fuel c' h' with ht | ⟨js, hjs⟩
          · exact .inl ht
          · exact .inr ⟨(ℓ, 0) :: js, by simp [runJobs, hj, hjs]⟩
        | _ => exact .inr ⟨[(ℓ, 0)], by simp [runJobs, hj]⟩

/-- A well-typed program, then its jobs as `drain` runs them, never gets
stuck. -/
theorem never_stuck_drain {L C rm md e τ} (ht : HasType L C [] none rm md e τ)
    (hC : HoldsOrVar C) (hA : e.awaits false = true) {clock c r h}
    (hrun : run clock [] [] e = (r, c, h)) (hr : r ≠ .timeout) (fuel) (s) :
    (drain fuel c h).1 ≠ .stuck s := by
  rcases drain_runJobs fuel c h with ht' | ⟨js, hjs⟩
  · rw [ht']; exact nofun
  · rw [hjs]; exact never_stuck_jobs ht hC hA hrun hr js s

/-- A promise's state, as the verdict prints it: `fulfilled V`,
`rejected V`, or `pending`. -/
def promWire (h : Heap) (ℓ : Nat) : String :=
  match h[ℓ]? with
  | some (.pcell (some (true, v)) _) => s!"fulfilled {valueWire v}"
  | some (.pcell (some (false, v)) _) => s!"rejected {valueWire v}"
  | _ => "pending"

/-- The interpreter's verdict: `value V`, `stuck R`, or `timeout`. When the
program ends, its promises' jobs run (`drain`), and a promise it ends with
is shown as it is then (`value promise fulfilled V`, say). -/
def evalVerdict (clock : Nat) (e : Expr) (builtins : Bool) : String :=
  match (if builtins then run clock builtinEnv builtinHeap e else run clock [] [] e) with
  | (.ok v, c, h) =>
    match drain (c + 1) c h with
    | (.ok _, _, h') =>
      match v with
      | .prom ℓ => s!"value promise {promWire h' ℓ}"
      | v => s!"value {valueWire v}"
    | (.stuck s, _, _) => s!"stuck {stuckWire s}"
    | (.fault .outOfBounds, _, _) => "fault outOfBounds"
    | _ => "timeout"
  | (.stuck s, _, _) => s!"stuck {stuckWire s}"
  | (.timeout, _, _) => "timeout"
  | (.thrown v, _, _) => s!"thrown {valueWire v}"
  -- Only inside a function; at the top level the typing rules rule it out.
  | (.returned v, _, _) => s!"returned {valueWire v}"
  -- Only in a program that fails the scope checks.
  | (.broke, _, _) => "stuck break"
  | (.continued, _, _) => "stuck continue"
  -- A fault the typing rules allow, such as an index out of bounds.
  | (.fault .outOfBounds, _, _) => "fault outOfBounds"
  -- Only inside an `async` function's body.
  | (.awaiting .., _, _) => "stuck awaiting"

/-- The answer to one line. -/
def verdict (clock : Nat) (line : String) : String :=
  -- `(builtins e)`: `e` is checked and run with the builtins in scope; any
  -- other program with none, so a variable it doesn't bind is unbound.
  let (builtins, line) :=
    if line.startsWith "(builtins " ∧ line.endsWith ")" then
      (true, ((line.drop 10).dropEnd 1).toString)
    else (false, line)
  -- `(declared …)`: typed with the declared globals past the builtins,
  -- and not run (the model has no definition of them).
  if line.startsWith "(declared " then
    match parseWithDeclared line with
    | none => "error unparsable"
    | some (L, ss, e) =>
      match inferIn L (builtinCtx ++ ss) e with
      | none => "reject;unrun"
      | some τ => s!"type {tyWire τ};unrun"
  else
  match parse line with
  | none => "error unparsable"
  | some (L, e) => s!"{inferVerdict L e builtins};{evalVerdict clock e builtins}"

#guard verdict 100 "(app (func 1 (var 0)) (num 15 1))" ==
  s!"type number;value num {(1.5 : Float).toBits}"
#guard verdict 100 "(plus (num 1 0) (str s:a))" == "reject;stuck typeMismatch"
-- A function is always truthy, so testing one is rejected (`Testable`).
#guard verdict 100 "(not (func 1 (plus (var 0) (var 0))))" == "reject;value bool false"
#guard verdict 100 "(not (num 0 0))" == "type boolean;value bool true"
#guard verdict 100 "(let (func 1 (var 0)) (app (var 0) (str s:)))" == "type string;value str s:"
#guard verdict 100 "(app (func 2 (var 1)) (num 1 0) (str s:a))" == "type string;value str s:a"
#guard verdict 100 "(app (func 0 (var 1)))" == "type undefined;value undef"
#guard verdict 100 "(app (func 2 (var 1)) (num 1 0))" == "reject;stuck arityMismatch"
-- An extra argument is ignored, as in JavaScript; the typing rules still
-- want one argument per parameter (optional parameters come with phase 10).
#guard verdict 100 "(app (func 0 (str s:a)) (num 1 0))" == "reject;value str s:a"
#guard verdict 100 "(app (num 1 0" == "error unparsable"
-- A program written `(builtins e)` runs with the builtins in scope
-- (`builtinCtx`): `map` is the variable 2 of a program that binds nothing.
-- Without it, the variable is unbound.
#guard verdict 100 "(builtins (app (var 2) (arr (num 1 0) (num 2 0)) (func 1 (ret (plus (var 0) (var 0))))))" ==
  "type array;value arr"
#guard verdict 100 "(builtins (app (var 2) (arr (num 1 0)) (func 1 (ret (plus (var 0) (str s:a))))))" ==
  "reject;stuck typeMismatch"
#guard verdict 100 "(app (var 2) (arr (num 1 0)) (func 1 (ret (var 0))))" ==
  "reject;stuck undefinedVariable"
-- `filter` (3), `find` (4), `some` (5), `every` (6), `forEach` (7).
#guard verdict 100 "(builtins (app (var 3) (arr (num 1 0) (num 2 0)) (func 1 (ret (gt (var 0) (num 1 0))))))" ==
  "type array;value arr"
#guard verdict 100 "(builtins (app (var 4) (arr (num 1 0) (num 2 0)) (func 1 (ret (gt (var 0) (num 1 0))))))" ==
  s!"type optional;value num {(2 : Float).toBits}"
#guard verdict 100 "(builtins (app (var 4) (arr (num 1 0)) (func 1 (ret (gt (var 0) (num 5 0))))))" ==
  "type optional;value undef"
#guard verdict 100 "(builtins (app (var 5) (arr (num 1 0) (num 2 0)) (func 1 (ret (gt (var 0) (num 1 0))))))" ==
  "type boolean;value bool true"
#guard verdict 100 "(builtins (app (var 6) (arr (num 1 0) (num 2 0)) (func 1 (ret (gt (var 0) (num 1 0))))))" ==
  "type boolean;value bool false"
#guard verdict 100 "(builtins (app (var 7) (arr (num 1 0)) (func 1 (ret (undef)))))" ==
  "type undefined;value undef"
-- A test's callback gives a `Boolean`, as inty types it.
#guard verdict 100 "(builtins (app (var 3) (arr (num 1 0)) (func 1 (ret (var 0)))))" ==
  "reject;value arr"
-- `Math`'s functions of numbers: `Math.round(-2.5)` is `-2` (a tie goes up),
-- `Math.round(-0.4)` is `-0`, `Math.max(-0, 0)` is `+0`, and `Math.min` of a
-- string is rejected, and stuck.
#guard verdict 100 "(builtins (app (var 10) (neg (num 25 1))))" ==
  s!"type number;value num {(-2 : Float).toBits}"
#guard verdict 100 "(builtins (app (var 10) (neg (num 4 1))))" ==
  s!"type number;value num {(-0 : Float).toBits}"
#guard verdict 100 "(builtins (app (var 14) (neg (num 0 0)) (num 0 0)))" ==
  s!"type number;value num {(0 : Float).toBits}"
#guard verdict 100 "(builtins (app (var 15) (str s:a) (num 0 0)))" == "reject;stuck typeMismatch"
-- A string's and an array's methods, natives by their number of arguments.
#guard verdict 100 "(mcall (str s:hello) s:slice/1 (num 1 0))" == "type string;value str s:ello"
#guard verdict 100 "(get (mcall (arr (num 1 0) (num 2 0)) s:slice/1 (num 1 0)) s:length)" ==
  s!"type number;value num {(1 : Float).toBits}"
#guard verdict 100 "(mcall (num 1 0) s:slice/1 (num 1 0))" == "reject;stuck notIndexable"
-- A sum told apart by `typeof`: a value of a case is injected into it, and a
-- test of its `typeof` takes it apart; it can't be used as a case.
#guard verdict 100
  "(letann (sum number string) (num 1 0) (typetest (var 0) s:number (num 0 0) (minus (var 0) (num 1 0))))"
  == s!"type number;value num {(0 : Float).toBits}"
#guard verdict 100
  "(letann (sum number string) (str s:ab) (typetest (var 0) s:number (str s:no) (str s:yes)))"
  == "type string;value str s:no"
#guard verdict 100 "(letann (sum number string) (num 1 0) (minus (var 0) (num 1 0)))" ==
  s!"reject;value num {(0 : Float).toBits}"
#guard verdict 100 "(letann (sum number string) (bool true) (num 0 0))" ==
  s!"reject;value num {(0 : Float).toBits}"
#guard verdict 100
  "(letann (sum number (fn number number)) (func 1 (var 0)) (typetest (var 0) s:function (num 0 0) (app (var 0) (num 2 0))))"
  == s!"type number;value num {(2 : Float).toBits}"
#guard verdict 100
  "(letann (sum number string) (num 1 0) (typetest (var 0) s:boolean (num 0 0) (num 1 0)))" ==
  s!"reject;value num {(0 : Float).toBits}"
-- A variant tagged by `k`: an object literal checked against it takes its
-- tag's case, and a test of the tag takes it apart, the case's fields
-- readable in its branch and only the rest's in the other.
#guard verdict 100
  "(letann (variant s:k (rec (s:k (strlit s:a)) (s:x number)) (rec (s:k (strlit s:b)))) (obj (field s:k (str s:a)) (field s:x (num 1 0))) (casetag (var 0) s:k s:a (num 0 0) (get (var 0) s:x)))"
  == s!"type number;value num {(1 : Float).toBits}"
#guard verdict 100
  "(letann (variant s:k (rec (s:k (strlit s:a)) (s:x number)) (rec (s:k (strlit s:b)))) (obj (field s:k (str s:b))) (casetag (var 0) s:k s:a (str s:no) (str s:yes)))"
  == "type string;value str s:no"
#guard verdict 100
  "(letann (variant s:k (rec (s:k (strlit s:a)) (s:x number)) (rec (s:k (strlit s:b)))) (obj (field s:k (str s:b))) (casetag (var 0) s:k s:a (get (var 0) s:x) (num 0 0)))"
  == s!"reject;stuck propertyNotFound"
#guard verdict 100 "(letann (variant s:k (rec (s:k (strlit s:a)) (s:x number)) (rec (s:k (strlit s:b)))) (obj (field s:k (str s:c))) (num 0 0))" ==
  s!"reject;value num {(0 : Float).toBits}"
#guard verdict 100 "(letann (variant s:k (rec (s:k (strlit s:a)) (s:x number)) (rec (s:k (strlit s:b)))) (obj (field s:k (str s:a))) (num 0 0))" ==
  s!"reject;value num {(0 : Float).toBits}"
#guard verdict 100
  "(let (obj (field s:k (str s:a))) (casetag (var 0) s:k s:a (num 0 0) (num 1 0)))"
  == s!"reject;value num {(1 : Float).toBits}"
#guard verdict 100 "(app (func 1 (seq (ret (str s:a)) (str s:b))) (null))" == "type string;value str s:a"
-- A polymorphic annotation: the initialiser is checked with its variables
-- rigid; one that isn't polymorphic enough, or whose rigid variable would
-- escape into a parameter's type, is rejected.
#guard verdict 100 "(letpoly 1 (fn (tv 0) (tv 0)) (func 1 (var 0)) (app (var 0) (str s:)))" ==
  "type string;value str s:"
#guard verdict 100 "(letpoly 1 (fn (tv 0) (tv 0)) (func 1 (num 5 0)) (app (var 0) (str s:)))" ==
  s!"reject;value num {(5 : Float).toBits}"
#guard verdict 100
  "(app (func 1 (letpoly 1 (fn (tv 0) (tv 0)) (func 1 (seq (arr (var 3) (var 0)) (var 0))) (var 1))) (num 1 0))" ==
  s!"reject;value num {(1 : Float).toBits}"
-- A statement's value is dropped: the branches of an `if` whose value
-- nothing uses needn't have one type.
#guard verdict 100 "(seq (cond (bool true) (num 1 0) (str s:a)) (num 2 0))" ==
  s!"type number;value num {(2 : Float).toBits}"
#guard verdict 100 "(cond (bool true) (num 1 0) (str s:a))" == s!"reject;value num {(1 : Float).toBits}"
-- Async functions: a promise, settled when the program's jobs have run. A
-- `throw` in the body rejects it; a rejection is thrown at the `await`, where
-- a `finally` runs (and its `return` wins); a promise returned is adopted.
#guard verdict 100 "(let (async 0 (ret (num 7 0))) (let (async 0 (await (app (var 2)) (ret (plus (var 0) (num 1 0))))) (app (var 0))))" ==
  s!"type promise;value promise fulfilled num {(8 : Float).toBits}"
#guard verdict 100 "(app (async 0 (throw (num 1 0))))" ==
  s!"type promise;value promise rejected num {(1 : Float).toBits}"
#guard verdict 100 "(let (async 0 (await (app (async 0 (throw (str s:no)))) (ret (num 1 0)))) (app (var 0)))" ==
  "type promise;value promise rejected str s:no"
#guard verdict 100 "(let (async 0 (tryfinally (await (app (async 0 (throw (str s:no)))) (ret (num 1 0))) (ret (num 2 0)))) (app (var 0)))" ==
  s!"type promise;value promise fulfilled num {(2 : Float).toBits}"
#guard verdict 100 "(app (async 0 (ret (app (async 0 (ret (num 3 0)))))))" ==
  s!"type promise;value promise fulfilled num {(3 : Float).toBits}"
-- `await` takes a promise (the model's is stuck on anything else, where
-- JavaScript would wrap it in one).
#guard (verdict 100 "(app (async 0 (await (num 1 0) (ret (var 0)))))").startsWith "reject;"
#guard verdict 100 "(throw (num 1 0))" == s!"type var;thrown num {(1 : Float).toBits}"
#guard verdict 100 "(ret (num 1 0))" == "reject;returned num 4607182418800017408"
#guard verdict 100 "(letmut (num 1 0) (seq (assign 0 (str s:a)) (var 0)))" ==
  "reject;value str s:a"
#guard verdict 100 "(letmut (num 1 0) (seq (assign 0 (num 2 0)) (var 0)))" ==
  s!"type number;value num {(2 : Float).toBits}"
#guard verdict 100 "(let (num 1 0) (assign 0 (num 2 0)))" ==
  s!"reject;value num {(2 : Float).toBits}"
#guard verdict 100 "(trycatch (throw (str s:x)) (typeof (var 0)))" == "type string;value str s:string"
#guard verdict 100 "(break)" == "reject;stuck break"
-- A recursive group: `isEven` and `isOdd` call each other; inside each,
-- `var 3` and `var 4` are the group's two functions.
#guard verdict 100 ("(letrec (func 1 (cond (eq (var 0) (num 0 0)) (bool true) " ++
  "(app (var 4) (minus (var 0) (num 1 0))))) (func 1 (cond (eq (var 0) (num 0 0)) (bool false) " ++
  "(app (var 3) (minus (var 0) (num 1 0))))) (app (var 0) (num 4 0)))") ==
  "type boolean;value bool true"
-- `let s = 0; for (const x of [1, 2, 3]) { s = s + x; } s`
#guard verdict 100 ("(letmut (num 0 0) (seq (forof (arr (num 1 0) (num 2 0) (num 3 0)) " ++
  "(assign 1 (plus (var 1) (var 0)))) (var 0)))") == s!"type number;value num {(6 : Float).toBits}"
-- The array is read afresh at each step: pushing in the body is seen, and
-- the loop runs out of clock.
#guard verdict 50 ("(let (arr (num 1 0)) (forof (var 0) (setindex (var 1) (get (var 1) s:length) " ++
  "(num 1 0))))") == "type undefined;timeout"
-- `break` leaves the loop. A string is iterated by its code points, as
-- JavaScript does, but typed only as an array: the rules have no string
-- iteration yet.
#guard verdict 100 "(forof (arr (num 1 0) (num 2 0)) (break))" == "type undefined;value undef"
#guard verdict 100 "(letmut (str s:) (seq (forof (str s:ab) (assign 1 (plus (var 0) (var 1)))) (var 0)))" ==
  "reject;value str s:ba"
#guard verdict 100 "(forof (num 1 0) (var 0))" == "reject;stuck typeMismatch"
-- Generalised after the group, monomorphic in it.
#guard verdict 100 "(letrec (func 1 (var 0)) (seq (app (var 0) (num 1 0)) (app (var 0) (str s:a))))" ==
  "type string;value str s:a"
#guard verdict 100 "(letrec (func 1 (seq (app (var 3) (num 1 0)) (app (var 3) (str s:a)))) (num 0 0))" ==
  s!"reject;value num {(0 : Float).toBits}"
-- The operators of numbers, and `===`.
#guard verdict 100 "(lt (times (num 3 0) (num 2 0)) (div (num 13 0) (num 2 0)))" ==
  "type boolean;value bool true"
#guard verdict 100 "(eq (str s:a) (num 1 0))" == "type boolean;value bool false"
#guard verdict 100 "(ne (null) (undef))" == "type boolean;value bool true"
-- The comparisons: two numbers or two strings, by UTF-16 code units; no
-- coercion between types.
#guard verdict 100 "(lt (str s:a) (str s:b))" == "type boolean;value bool true"
#guard verdict 100 "(ge (str s:ab) (str s:a))" == "type boolean;value bool true"
#guard verdict 100 "(lt (str s:a) (num 1 0))" == "reject;stuck typeMismatch"
#guard verdict 100 "(lt (bool true) (bool false))" == "reject;stuck typeMismatch"
#guard unitsLt "😀".utf16 "｡".utf16 && !unitsLt "｡".utf16 "😀".utf16

#guard verdict 100 "(letmut (num 2 0) (seq (while (var 0) (assign 0 (minus (var 0) (num 1 0)))) (var 0)))"
  == s!"type number;value num {(0 : Float).toBits}"
#guard verdict 100 "(get (obj (field s:x (num 1 0)) (field s:y (str s:a))) s:y)" ==
  "type string;value str s:a"
#guard verdict 100 "(get (obj (field s:x (num 1 0))) s:y)" == "reject;stuck propertyNotFound"
#guard verdict 100 "(let (obj (field s:x (num 1 0))) (seq (set (var 0) s:x (num 2 0)) (get (var 0) s:x)))"
  == s!"type number;value num {(2 : Float).toBits}"
#guard verdict 100 "(let (obj (field s:x (num 1 0))) (set (var 0) s:x (str s:a)))" ==
  "reject;value str s:a"
-- A function reading a property works on any object with it.
#guard verdict 100
  "(let (func 1 (get (var 0) s:x)) (plus (app (var 0) (obj (field s:x (num 1 0)))) (app (var 0) (obj (field s:x (num 2 0)) (field s:y (null))))))"
  == s!"type number;value num {(3 : Float).toBits}"
#guard verdict 100 "(get (num 1 0) s:x)" == "reject;stuck notIndexable"
-- Writing a property an object hasn't adds it, as in JavaScript; the typing
-- rules reject it, since a record has the fields of its literal.
#guard verdict 100 "(let (obj) (seq (set (var 0) s:y (num 1 0)) (get (var 0) s:y)))" ==
  s!"reject;value num {(1 : Float).toBits}"
-- A later field overrides an earlier one, as in JavaScript.
#guard verdict 100 "(get (obj (field s:x (num 1 0)) (field s:x (str s:a))) s:x)" ==
  "type string;value str s:a"
-- A spread's later operand wins where it has the field, the earlier one
-- where it hasn't.
#guard verdict 100 "(get (spread (obj (field s:x (num 1 0))) (obj (field s:x (str s:a)))) s:x)" ==
  "type string;value str s:a"
#guard verdict 100 "(get (spread (obj (field s:x (num 1 0))) (obj (field s:y (null)))) s:x)" ==
  s!"type number;value num {(1 : Float).toBits}"
-- `function (o) { return {a: 1, ...o}; }`: the result's `a` is `o`'s if it
-- has one, so its type waits for `o`'s.
#guard verdict 100
  "(let (func 1 (spread (obj (field s:a (num 1 0))) (var 0))) (minus (get (app (var 0) (obj (field s:a (str s:s)))) s:a) (num 1 0)))"
  == "reject;stuck typeMismatch"
#guard verdict 100
  "(let (func 1 (spread (obj (field s:a (num 1 0))) (var 0))) (minus (get (app (var 0) (obj)) s:a) (num 1 0)))"
  == s!"type number;value num {(0 : Float).toBits}"
#guard verdict 100 "(spread (num 1 0) (obj))" == "reject;stuck notSpreadable"
-- Arrays: one element type; an index in bounds reads and writes, one just
-- past the end appends, and any other is a fault.
#guard verdict 100 "(index (arr (num 1 0) (num 2 0)) (num 1 0))" ==
  s!"type number;value num {(2 : Float).toBits}"
#guard verdict 100 "(arr (num 1 0) (str s:a))" == "reject;value arr"
#guard verdict 100 "(get (arr (num 1 0) (num 2 0)) s:length)" ==
  s!"type number;value num {(2 : Float).toBits}"
#guard verdict 100 "(index (str s:ab) (num 1 0))" == "type string;value str s:b"
#guard verdict 100 "(index (arr (num 1 0)) (num 3 0))" == "type number;fault outOfBounds"
#guard verdict 100
  "(let (arr (num 1 0)) (seq (setindex (var 0) (num 1 0) (num 5 0)) (get (var 0) s:length)))" ==
  s!"type number;value num {(2 : Float).toBits}"
#guard verdict 100 "(setindex (str s:ab) (num 0 0) (str s:c))" == "reject;stuck badAssignmentTarget"
#guard verdict 100 "(set (arr) s:length (num 0 0))" == "reject;stuck badAssignmentTarget"
#guard verdict 100 "(let (func 1 (index (var 0) (num 0 0))) (app (var 0) (arr (bool true))))" ==
  "type boolean;value bool true"

-- A method's `this` is its receiver; `c.inc().inc()` types through a
-- recursive type.
#guard verdict 100
  "(let (obj (field s:v (num 0 0)) (field s:inc (func 0 (seq (set (var 1) s:v (plus (get (var 1) s:v) (num 1 0))) (ret (var 1)))))) (get (mcall (mcall (var 0) s:inc) s:inc) s:v))"
  == s!"type number;value num {(2 : Float).toBits}"
#guard verdict 100
  "(let (obj (field s:me (func 0 (var 1)))) (mcall (var 0) s:me))" == "type obj;value obj"
#guard verdict 100 "(mcall (obj (field s:f (num 1 0))) s:f)" == "reject;stuck notCallable"
#guard verdict 100 "(mcall (obj) s:f)" == "reject;stuck propertyNotFound"

-- A template literal's parts joined (`` `n=${1.5}, ${null}` ``): a number as
-- JavaScript writes it; a value of a type variable needs `Stringable`, and
-- a function's doesn't hold.
#guard verdict 100 "(strcat (strcat (strcat (str s:n=) (num 15 1)) (str s:,%20)) (null))" ==
  "type string;value str s:n=1.5,%20null"
#guard verdict 100 "(strcat (str s:) (num 1 21))" == "type string;value str s:1e-21"
#guard verdict 100 "(strcat (str s:) (num 1000000000000000000000 0))" == "type string;value str s:1e+21"
#guard verdict 100 "(let (func 1 (strcat (str s:) (var 0))) (app (var 0) (bool true)))" ==
  "type string;value str s:true"
#guard (verdict 100 "(strcat (str s:) (func 0 (num 1 0)))").startsWith "reject"
#guard (verdict 100 "(strcat (num 1 0) (str s:))").startsWith "reject"

-- A declared global: a typed assumption, past the 16 builtins. `JSON.parse`
-- as `<a>(String) => a`, applied and used as a number.
#guard verdict 100 "(builtins (declared 1 (1 (fn (tv 0) string)) (plus (app (var 16) (str s:1)) (num 1 0))))" ==
  "type number;unrun"
#guard verdict 100 "(builtins (declared 1 (0 (fn number number)) (app (var 16) (str s:1))))" ==
  "reject;unrun"
-- `String(x)`'s signature, `<a> where Stringable a => (a) => String`: a
-- number converts, a function doesn't.
#guard verdict 100 "(builtins (declared 1 (1 (fn string (tv 0)) (where (stringable (tv 0)))) (app (var 16) (num 1 0))))" ==
  "type string;unrun"
#guard verdict 100 "(builtins (declared 1 (1 (fn string (tv 0)) (where (stringable (tv 0)))) (app (var 16) (func 0 (num 1 0)))))" ==
  "reject;unrun"

-- `let x;`: `x` holds `undefined` until assigned, a `τ?`. A read that may
-- come before the assignment is of `τ?`; one after it, taken apart by a
-- test that can't fail, of `τ`.
#guard verdict 100 "(letopt (seq (assignopt 0 (num 1 0)) (unwrap (var 0) (throw (undef)) (plus (var 0) (num 1 0)))))" ==
  s!"type number;value num {(2 : Float).toBits}"
#guard verdict 100 "(letopt (seq (assignopt 0 (num 1 0)) (plus (var 0) (num 1 0))))" == "reject;value num " ++ toString ((2 : Float).toBits)
#guard verdict 100 "(letopt (var 0))" == "type optional;value undef"
-- A function whose second parameter is optional (`function f(a, b = 10)
-- { return a + b; }`: the default takes `b`, a `number?`, apart), called
-- with one argument and with two; with none, or a string for `b`, it is
-- rejected.
#guard verdict 100 "(let (func 2 (ret (plus (var 0) (unwrap (var 1) (num 10 0) (var 0))))) (plus (appopt 1 2 (var 0) (num 1 0)) (appopt 1 2 (var 0) (num 1 0) (num 2 0))))" ==
  s!"type number;value num {(14 : Float).toBits}"
#guard (verdict 100 "(let (func 2 (ret (plus (var 0) (unwrap (var 1) (num 10 0) (var 0))))) (appopt 1 2 (var 0)))").startsWith "reject"
#guard (verdict 100 "(let (func 2 (ret (plus (var 0) (unwrap (var 1) (num 10 0) (var 0))))) (appopt 1 2 (var 0) (num 1 0) (str s:a)))").startsWith "reject"
-- A field that may be left out (`{x?: Number}`, its presence the
-- annotation's variable): a caller may leave it out or give it, and the
-- function reads it as `Number?` (`getopt`); reading it as a field that is
-- there, or giving it at another type or another field, is rejected.
#guard verdict 100 "(letpoly 1 (fn (optional number) (rec (? s:x (tv 0) number))) (func 1 (getopt (var 0) s:x)) (app (var 0) (obj)))" ==
  "type optional;value undef"
#guard verdict 100 "(letpoly 1 (fn (optional number) (rec (? s:x (tv 0) number))) (func 1 (getopt (var 0) s:x)) (let (obj (field s:x (num 3 0))) (app (var 1) (var 0))))" ==
  s!"type optional;value num {(3 : Float).toBits}"
#guard verdict 100 "(letpoly 1 (fn (optional number) (rec (? s:x (tv 0) number))) (func 1 (get (var 0) s:x)) (app (var 0) (obj)))" ==
  "reject;stuck propertyNotFound"
#guard verdict 100 "(letpoly 1 (fn (optional number) (rec (? s:x (tv 0) number))) (func 1 (getopt (var 0) s:x)) (app (var 0) (obj (field s:x (str s:a)))))" ==
  "reject;value str s:a"
#guard verdict 100 "(letpoly 1 (fn (optional number) (rec (? s:x (tv 0) number))) (func 1 (getopt (var 0) s:x)) (let (obj (field s:y (num 3 0))) (app (var 1) (var 0))))" ==
  "reject;value undef"
#guard (verdict 100 "(letopt (seq (assignopt 0 (num 1 0)) (assignopt 0 (str s:a))))").startsWith "reject"

end Inty.Wire
