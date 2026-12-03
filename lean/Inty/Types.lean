/-!
# Types and type schemes

Monotypes `Ty` may mention free type variables `var a`. A type scheme
`∀ α₀ … αₖ₋₁. τ` is a `Scheme` whose body is a `PTy`, where `bound i` refers to
the `i`-th quantified variable. Keeping bound and free variables in separate
syntax (a locally nameless representation) means substituting for free
variables can never capture a bound one, and a monotype can never contain a
dangling bound variable.
-/

namespace Inty

/-- The value a `Con.maybe` adds to a type: `null` or `undefined`. -/
inductive Nothing where
  | null
  | undefined
  deriving DecidableEq, Repr

/-- What tells a variant's cases apart: a field, holding a string or a
boolean literal (`x.kind === "circle"`, `x.ok === true`), or the value's
`typeof` (`typeof x === "number"`). -/
inductive Disc where
  | field (l : String)
  | typeOf
  deriving DecidableEq, Repr

/-- A variant's tag: the string or the boolean its tag field holds, or the
string its values' `typeof` gives. -/
inductive Tag where
  | str (s : String)
  | bool (b : Bool)
  deriving DecidableEq, Repr

/-- Type constructors. Every type former is one, applied to its argument
types (`Ty.app`), so substitution, unification and their lemmas are written
once for all of them. -/
inductive Con where
  | number
  | string
  | boolean
  | undefined
  | null
  /-- What a `catch` binds: any value at all, since anything can be thrown.
  Nothing can be done with it but what any type allows: passing it on,
  testing it, `typeof`, rethrowing it. inty gives it a rigid type variable
  (a skolem). -/
  | unknown
  /-- A function, applied to the type of `this` in its body, its result's
  type, and its parameters' types (`Ty.fn`). In inty a function value is a
  row carrying a call signature (`Type::Func` inside a row); this is that
  signature alone. -/
  | fn
  /-- A record over the labels `labels`, applied to one slot per label
  (`Ty.record`). The typing rules use the program's labels (Rémy's flat
  rows): a record has a slot for every label of the program, saying whether
  the field is there. -/
  | record (labels : List String)
  /-- A record's slot, applied to a presence, a kind and the field's type
  (`types::FieldEntry`). -/
  | slot
  /-- The presence of a field that is there, `Presence::Pre`. -/
  | pre
  /-- The presence of a field that isn't, `Presence::Abs`. -/
  | abs
  /-- The kind of a field that holds a value: it can be stored to, and a
  spread copies it. -/
  | data
  /-- The kind of an object's own getter, `get l() {…}`: reading it runs
  the getter, a spread copies what it gives, and it can't be stored to. -/
  | getter
  /-- The kind of a class's method or getter, on its instances' prototype:
  it can be read (a getter runs), but not stored to, and a spread doesn't
  copy it. -/
  | proto
  /-- The type of `this` in a class's constructor, which only `new` calls
  (with a new object): a call outside `new` gives `undefined`, which isn't
  of it. -/
  | newTarget
  /-- An array, applied to its element type (`Type::Array`). -/
  | array
  /-- A tuple, applied to its components' types. Inference uses it to state
  several equations as one (`unify` on two tuples). -/
  | tuple
  /-- `Nullable τ` (`z = null`) or `Optional τ`, written `τ?`
  (`z = undefined`), applied to `τ`: the value `z`, or a value of `τ`. A
  sum type, not a union: only `z` itself, an annotation or a library
  function makes one, and only a test against `z`, `== null` or `??` takes
  it apart. At run time a value of `τ` is a value of the sum as it is. -/
  | maybe (z : Nothing)
  /-- A rigid type variable: the `i`-th quantified variable of a
  polymorphic annotation, inside the initialiser it is checked against
  (`/** const id: <a>(a) => a */`). It is a constant there, which
  unification never binds; the annotated binding gets the annotation's
  scheme, every instance of which the initialiser has. An annotation's
  rigid variables are named by a key `s` apart from every other in sight
  (`HasTypeS.letPoly` takes any key outside a finite set). -/
  | rigid (s i : Nat)
  /-- The type of the one string `s`: an annotation's (`/** const t: "a"
  */`) or a variant's tag field (`{kind: "circle", …}`), which only a
  string literal checked against it has. A value of it is a string, and is
  injected wherever one is (`Inst.injectLit`). -/
  | strLit (s : String)
  /-- The type of the one boolean `b`: a variant's tag field
  (`{ok: true, …}`), which only a boolean literal checked against it
  has. -/
  | boolLit (b : Bool)
  /-- A variant told apart by `d`, with the tags `ts`, applied to the
  types of its cases. Told apart by a field `l`, the case of the tag
  `ts[i]` is a record whose field `l` holds that tag's string literal type:
  a discriminated union `{kind: "circle", r: Number} | {kind: "square", w:
  Number}`, which only an object literal checked against it makes. Told
  apart by `typeof`, the case of the tag `ts[i]` is a type whose values'
  `typeof` is that tag: `Number | String`, into which a value of a case is
  injected. The tags are the constructor's, so that a case is picked by
  its tag whatever is known of the cases. Only a test of the tag
  (`caseTag`) takes one apart. -/
  | variant (d : Disc) (ts : List Tag)
  /-- `Promise τ` (`Type::Promise`): a promise, settled at most once,
  fulfilled with a `τ` or rejected with anything. An `async` function's
  call gives one, and `await` waits for it. -/
  | promise
  deriving DecidableEq, Repr

/-- The `typeof` of the values of a type of this head, if one string: what
tells the cases of a variant told apart by `typeof` apart. -/
def Con.typeTag : Con → Option Tag
  | .number => some (.str "number")
  | .string | .strLit _ => some (.str "string")
  | .boolean | .boolLit _ => some (.str "boolean")
  | .undefined => some (.str "undefined")
  | .null | .record _ | .array | .variant (.field _) _ => some (.str "object")
  | .fn => some (.str "function")
  | _ => none

/-- Whether a type of this head is a primitive's: its values convert to a
string (`Stringable`). -/
def Con.isPrim : Con → Bool
  | .number | .string | .boolean | .undefined | .null | .strLit _ | .boolLit _ => true
  | _ => false

/-- Whether a constructor is a rigid type variable. -/
def Con.isRigid : Con → Bool
  | .rigid _ _ => true
  | _ => false

theorem Con.isRigid_of_isPrim {c : Con} (h : c.isPrim = true) : c.isRigid = false := by
  cases c <;> simp_all [Con.isPrim, Con.isRigid]

theorem Con.isRigid_of_typeTag {c : Con} {t : Tag} (h : c.typeTag = some t) :
    c.isRigid = false := by
  cases c <;> simp_all [Con.typeTag, Con.isRigid]

/-- The right-hand side of one equation of a recursive type: a type that
may refer to the system's types by position, `self j`. A free variable is
the enclosing type's. A nested `mu` is a recursive type of its own, whose
`self`s are its own: the innermost system binds them. -/
inductive RTy where
  | free (a : Nat)
  | self (j : Nat)
  | app (c : Con) (args : List RTy)
  | mu (i : Nat) (sys : List RTy)
  deriving Repr

/-- Monotypes: a type variable, a constructor applied to types, or the
`i`-th type of a system of recursive equations `sys` (equi-recursive:
`mu i sys` is the type its equation's right-hand side gives, with
`self j` read as `mu j sys`). inty's recursive types are such systems,
kept in one global table (`Type::Named`, `InferState::unroll_named`); here
each type carries its own, so substitution reaches the variables inside
and a recursive type can be polymorphic. A type variable stands for a
type, a presence or a slot alike: the constructors keep them apart. -/
inductive Ty where
  | var (a : Nat)
  | app (c : Con) (args : List Ty)
  | mu (i : Nat) (sys : List RTy)
  deriving Repr

/-- The body of a type scheme: a monotype that may also mention the
scheme's quantified variables, `bound i`, and, inside a `mu`, the system's
types, `self j`. -/
inductive PTy where
  | free (a : Nat)
  | bound (i : Nat)
  | self (j : Nat)
  | app (c : Con) (args : List PTy)
  | mu (i : Nat) (sys : List PTy)
  deriving Repr

/-! `RTy`, `Ty` and `PTy` nest lists, so Lean derives neither their
equality test nor their induction principles; they are below. The functions
on them recurse through a list by a mutual function on the list
(`Ty.substs`), which keeps them structural, so the kernel evaluates them
(`by decide`), and a simp lemma rewrites each list function to a `map`. -/

mutual
def RTy.decEq : (a b : RTy) → Decidable (a = b)
  | .free a, .free b | .self a, .self b =>
    if h : a = b then isTrue (h ▸ rfl) else isFalse (by intro e; cases e; exact h rfl)
  | .app c₁ a₁, .app c₂ a₂ =>
    if hc : c₁ = c₂ then
      match RTy.decEqs a₁ a₂ with
      | isTrue ha => isTrue (by subst hc ha; rfl)
      | isFalse ha => isFalse (by intro e; cases e; exact ha rfl)
    else isFalse (by intro e; cases e; exact hc rfl)
  | .mu i₁ a₁, .mu i₂ a₂ =>
    if hc : i₁ = i₂ then
      match RTy.decEqs a₁ a₂ with
      | isTrue ha => isTrue (by subst hc ha; rfl)
      | isFalse ha => isFalse (by intro e; cases e; exact ha rfl)
    else isFalse (by intro e; cases e; exact hc rfl)
  | .free _, .self _ | .free _, .app .. | .free _, .mu .. | .self _, .free _ | .self _, .app ..
  | .self _, .mu .. | .app .., .free _ | .app .., .self _ | .app .., .mu ..
  | .mu .., .free _ | .mu .., .self _ | .mu .., .app .. => isFalse (by intro e; cases e)
def RTy.decEqs : (a b : List RTy) → Decidable (a = b)
  | [], [] => isTrue rfl
  | a :: as, b :: bs =>
    match RTy.decEq a b, RTy.decEqs as bs with
    | isTrue h₁, isTrue h₂ => isTrue (by subst h₁ h₂; rfl)
    | isFalse h, _ | _, isFalse h => isFalse (by intro e; cases e; exact h rfl)
  | [], _ :: _ | _ :: _, [] => isFalse (by intro e; cases e)
end

instance : DecidableEq RTy := RTy.decEq

mutual
def Ty.decEq : (a b : Ty) → Decidable (a = b)
  | .var a, .var b => if h : a = b then isTrue (h ▸ rfl) else isFalse (by intro e; cases e; exact h rfl)
  | .app c₁ a₁, .app c₂ a₂ =>
    if hc : c₁ = c₂ then
      match Ty.decEqs a₁ a₂ with
      | isTrue ha => isTrue (by subst hc ha; rfl)
      | isFalse ha => isFalse (by intro e; cases e; exact ha rfl)
    else isFalse (by intro e; cases e; exact hc rfl)
  | .mu i₁ s₁, .mu i₂ s₂ =>
    if h : i₁ = i₂ ∧ s₁ = s₂ then isTrue (by rw [h.1, h.2])
    else isFalse (by intro e; cases e; exact h ⟨rfl, rfl⟩)
  | .var _, .app .. | .app .., .var _ | .var _, .mu .. | .mu .., .var _ | .app .., .mu ..
  | .mu .., .app .. => isFalse (by intro e; cases e)
def Ty.decEqs : (a b : List Ty) → Decidable (a = b)
  | [], [] => isTrue rfl
  | a :: as, b :: bs =>
    match Ty.decEq a b, Ty.decEqs as bs with
    | isTrue h₁, isTrue h₂ => isTrue (by subst h₁ h₂; rfl)
    | isFalse h, _ | _, isFalse h => isFalse (by intro e; cases e; exact h rfl)
  | [], _ :: _ | _ :: _, [] => isFalse (by intro e; cases e)
end

instance : DecidableEq Ty := Ty.decEq

mutual
def PTy.decEq : (a b : PTy) → Decidable (a = b)
  | .free a, .free b | .bound a, .bound b | .self a, .self b =>
    if h : a = b then isTrue (h ▸ rfl) else isFalse (by intro e; cases e; exact h rfl)
  | .app c₁ a₁, .app c₂ a₂ =>
    if hc : c₁ = c₂ then
      match PTy.decEqs a₁ a₂ with
      | isTrue ha => isTrue (by subst hc ha; rfl)
      | isFalse ha => isFalse (by intro e; cases e; exact ha rfl)
    else isFalse (by intro e; cases e; exact hc rfl)
  | .mu i₁ a₁, .mu i₂ a₂ =>
    if hc : i₁ = i₂ then
      match PTy.decEqs a₁ a₂ with
      | isTrue ha => isTrue (by subst hc ha; rfl)
      | isFalse ha => isFalse (by intro e; cases e; exact ha rfl)
    else isFalse (by intro e; cases e; exact hc rfl)
  | .free _, .bound _ | .free _, .self _ | .free _, .app .. | .free _, .mu ..
  | .bound _, .free _ | .bound _, .self _ | .bound _, .app .. | .bound _, .mu ..
  | .self _, .free _ | .self _, .bound _ | .self _, .app .. | .self _, .mu ..
  | .app .., .free _ | .app .., .bound _ | .app .., .self _ | .app .., .mu ..
  | .mu .., .free _ | .mu .., .bound _ | .mu .., .self _ | .mu .., .app .. =>
    isFalse (by intro e; cases e)
def PTy.decEqs : (a b : List PTy) → Decidable (a = b)
  | [], [] => isTrue rfl
  | a :: as, b :: bs =>
    match PTy.decEq a b, PTy.decEqs as bs with
    | isTrue h₁, isTrue h₂ => isTrue (by subst h₁ h₂; rfl)
    | isFalse h, _ | _, isFalse h => isFalse (by intro e; cases e; exact h rfl)
  | [], _ :: _ | _ :: _, [] => isFalse (by intro e; cases e)
end

instance : DecidableEq PTy := PTy.decEq

/-! Names for the types of each constructor, usable as patterns. -/

@[match_pattern] abbrev Ty.number : Ty := .app .number []
@[match_pattern] abbrev Ty.string : Ty := .app .string []
@[match_pattern] abbrev Ty.boolean : Ty := .app .boolean []
@[match_pattern] abbrev Ty.undefined : Ty := .app .undefined []
@[match_pattern] abbrev Ty.null : Ty := .app .null []
@[match_pattern] abbrev Ty.unknown : Ty := .app .unknown []
/-- `θ, (τs) => ρ`: `this` of type `θ`, parameters `τs`, result `ρ`. -/
@[match_pattern] abbrev Ty.fn (θ : Ty) (τs : List Ty) (ρ : Ty) : Ty := .app .fn (θ :: ρ :: τs)
@[match_pattern] abbrev Ty.record (ls : List String) (slots : List Ty) : Ty :=
  .app (.record ls) slots
@[match_pattern] abbrev Ty.slot (p k τ : Ty) : Ty := .app .slot [p, k, τ]
@[match_pattern] abbrev Ty.pre : Ty := .app .pre []
@[match_pattern] abbrev Ty.abs : Ty := .app .abs []
@[match_pattern] abbrev Ty.data : Ty := .app .data []
@[match_pattern] abbrev Ty.getter : Ty := .app .getter []
@[match_pattern] abbrev Ty.proto : Ty := .app .proto []
@[match_pattern] abbrev Ty.newTarget : Ty := .app .newTarget []
/-- The slot of a field a record hasn't: one slot for every absent field,
as an absent field has no type in Rémy's rows. -/
@[match_pattern] abbrev Ty.absSlot : Ty := .slot .abs .data .undefined
@[match_pattern] abbrev Ty.array (τ : Ty) : Ty := .app .array [τ]
@[match_pattern] abbrev Ty.tuple (τs : List Ty) : Ty := .app .tuple τs
@[match_pattern] abbrev Ty.maybe (z : Nothing) (τ : Ty) : Ty := .app (.maybe z) [τ]
@[match_pattern] abbrev Ty.nullable (τ : Ty) : Ty := .maybe .null τ
@[match_pattern] abbrev Ty.optional (τ : Ty) : Ty := .maybe .undefined τ
@[match_pattern] abbrev Ty.strLit (s : String) : Ty := .app (.strLit s) []
@[match_pattern] abbrev Ty.boolLit (b : Bool) : Ty := .app (.boolLit b) []
@[match_pattern] abbrev Ty.promise (τ : Ty) : Ty := .app .promise [τ]
@[match_pattern] abbrev Ty.variant (d : Disc) (ts : List Tag) (cases : List Ty) : Ty :=
  .app (.variant d ts) cases

/-- The constructor of the type of the value a sum adds. -/
def Nothing.con : Nothing → Con
  | .null => .null
  | .undefined => .undefined

/-- The type of the value a sum adds: `Null` or `Undefined`. -/
def Nothing.ty (z : Nothing) : Ty := .app z.con []

@[match_pattern] abbrev PTy.number : PTy := .app .number []
@[match_pattern] abbrev PTy.string : PTy := .app .string []
@[match_pattern] abbrev PTy.boolean : PTy := .app .boolean []
@[match_pattern] abbrev PTy.undefined : PTy := .app .undefined []
@[match_pattern] abbrev PTy.null : PTy := .app .null []
@[match_pattern] abbrev PTy.unknown : PTy := .app .unknown []
@[match_pattern] abbrev PTy.fn (θ : PTy) (τs : List PTy) (ρ : PTy) : PTy :=
  .app .fn (θ :: ρ :: τs)

/-- Induction on `RTy`, with a hypothesis for each argument and each
equation. -/
theorem RTy.ind {motive : RTy → Prop} (free : ∀ a, motive (.free a))
    (self : ∀ j, motive (.self j))
    (app : ∀ c args, (∀ p ∈ args, motive p) → motive (.app c args))
    (mu : ∀ i sys, (∀ p ∈ sys, motive p) → motive (.mu i sys)) : ∀ r, motive r
  | .free a => free a
  | .self j => self j
  | .app c args => app c args (fun p _ => RTy.ind free self app mu p)
  | .mu i sys => mu i sys (fun p _ => RTy.ind free self app mu p)
termination_by r => sizeOf r
decreasing_by
  all_goals simp_wf
  all_goals (have := List.sizeOf_lt_of_mem ‹_›; omega)

/-- Induction on `Ty`, with a hypothesis for each argument type. A
recursive type's equations are `RTy`s, so it is a leaf. -/
theorem Ty.ind {motive : Ty → Prop} (var : ∀ a, motive (.var a))
    (app : ∀ c args, (∀ p ∈ args, motive p) → motive (.app c args))
    (mu : ∀ i sys, motive (.mu i sys)) : ∀ τ, motive τ
  | .var a => var a
  | .app c args => app c args (fun p _ => Ty.ind var app mu p)
  | .mu i sys => mu i sys
termination_by τ => sizeOf τ
decreasing_by
  all_goals simp_wf
  all_goals (have := List.sizeOf_lt_of_mem ‹_›; omega)

/-- Induction on `PTy`, with a hypothesis for each argument type. -/
theorem PTy.ind {motive : PTy → Prop} (free : ∀ a, motive (.free a))
    (bound : ∀ i, motive (.bound i)) (self : ∀ j, motive (.self j))
    (app : ∀ c args, (∀ p ∈ args, motive p) → motive (.app c args))
    (mu : ∀ i sys, (∀ p ∈ sys, motive p) → motive (.mu i sys)) : ∀ p, motive p
  | .free a => free a
  | .bound i => bound i
  | .self j => self j
  | .app c args => app c args (fun p _ => PTy.ind free bound self app mu p)
  | .mu i sys => mu i sys (fun p _ => PTy.ind free bound self app mu p)
termination_by p => sizeOf p
decreasing_by
  all_goals simp_wf
  all_goals (have := List.sizeOf_lt_of_mem ‹_›; omega)

/-- Type classes, as `classes::ClassName`. Their instances are in
`Inty.Classes`. -/
inductive Cls where
  /-- `Plus a`: the types `+` is defined on. -/
  | plus
  /-- `HasProp l a k b` (`a has {l: b}` in inty's syntax): reading `.l`
  from a value of type `a` gives a `b`, from a property of the kind `k`
  (`data`, `getter` or `proto`). It is what a property read on a value
  whose type isn't known yet records; a store needs a field that holds a
  value, `HasProp l a data b`. -/
  | hasProp (l : String)
  /-- `OptProp l a p b` (`a has {l?: b}`): reading `.l` from a value of
  type `a` whose field `l`, holding a `b`, has the presence `p`, whatever
  it is, gives a `b` or `undefined`. It is what inty's read of a field
  whose presence is a variable (an optional field `l?: b`) records: the
  read doesn't decide whether the field is there. -/
  | optProp (l : String)
  /-- `Merge p k τ s r`: a spread operand whose slot for some label has the
  presence `p`, the kind `k` and the type `τ`, written over a slot `s`,
  gives the slot `r`: the operand's own field if it has one (a getter's
  value, copied as data), `s` copied if not (data, and not a prototype
  member). Its decision waits for `p` and `k`, so a spread of a row whose
  fields aren't known yet has a principal type. -/
  | merge
  /-- `Indexable c i e`: indexing a `c` by an `i` gives an `e` (`c[i]`):
  an array by a number, its element; a string by a number, a string. The
  container determines the rest. -/
  | indexable
  /-- `IndexWrite c`: an element of a `c` can be stored (`c[i] = v`): an
  array's, not a string's. -/
  | indexWrite
  /-- `NotNew a`: a function whose `this` is an `a` isn't called by `new`:
  any type but `newTarget`. An arrow field's `this` is one, as `new` on an
  arrow function throws. -/
  | notNew
  /-- `Testable a`: a value of `a` may be tested for truthiness (`if`,
  `while`, `?:`, `!`, and `&&` / `||`, which test their left operand): any
  type but a function's, which is always truthy, so a test of one always
  comes out the same (a forgotten call), and but a rigid type variable,
  which may stand for one. It waits while `a` is a type variable, so a test
  of a value whose type isn't known yet has a principal type. -/
  | testable
  /-- `Stringable a`: a value of `a` converts to a string without throwing
  (a template literal's `${x}`): a primitive, a number, string, boolean,
  `null` or `undefined` (inty's takes more: arrays of such, and objects
  that declare a `toString`). It waits while `a` is a type variable. -/
  | stringable
  /-- `Inject T τ`: a value of `τ` is one of `T`, an annotation's type
  (which has no type variables, so a substitution doesn't reach it): `τ`
  is `T`; or `T` is a sum `Nullable σ` (`Optional σ`) and `τ` is `Null`
  (`Undefined`) or `σ`. It waits while `τ` is a type variable, so checking
  against an annotation has a principal type. -/
  | inject (T : Ty)
  /-- `Strip τ σ`: a value of `τ` that is neither `null` nor `undefined` is
  one of `σ`. `τ` is a sum `Nullable σ` or `Optional σ`; or it is `σ`, any
  known type but a sum, `Null` or `Undefined`. It waits while `τ` is a type
  variable, so eliminating a sum has a principal type. -/
  | strip
  /-- `InjectW τ T`: the wide system's injection (`Inty.Soundness`), with
  the expected type `T` an argument, so that a substitution reaches it. -/
  | injectW
  /-- `Case_{l,t} τ σ ρ`: `τ` is a variant tagged by its field `l` with a
  case of the tag `t`, `σ`, and `ρ` the rest of it, the cases of the other
  tags (`variantRest`). It waits while `τ` is a type variable, so taking a
  variant apart (`caseTag`) has a principal type. -/
  | caseTag (d : Disc) (t : Tag)
  /-- `Awaited τ ρ`: what an `async` function returning a `τ` fulfils its
  promise with is a `ρ`. JavaScript adopts a promise returned (a `return`
  of a `Promise ρ` fulfils with what that one is fulfilled with), so `τ` is
  `Promise ρ`, or `τ` is `ρ`; either way `ρ` holds no promise
  (`Ty.promFreeN`), so the promise isn't one of a promise, which
  JavaScript can't make. It waits while `τ` is a type variable. -/
  | awaited
  deriving DecidableEq, Repr

/-- How many types a class is applied to. -/
def Cls.arity : Cls → Nat
  | .plus | .indexWrite | .notNew | .testable | .stringable | .inject _ => 1
  | .strip | .injectW | .awaited => 2
  | .indexable | .hasProp _ | .optProp _ | .caseTag _ _ => 3
  | .merge => 5

/-- A class constraint: a class applied to types, such as `Plus a`. -/
structure Pred where
  cls : Cls
  args : List Ty
  deriving DecidableEq, Repr

/-- A class constraint in a scheme, which may mention its quantified
variables. -/
structure PPred where
  cls : Cls
  args : List PTy
  deriving DecidableEq, Repr

/-- A type scheme `∀ α₀ … α_{arity-1}. preds ⇒ body`: `preds` are the class
constraints an instance must satisfy, as in inty's
`<a> where Plus a => (a, a) => a`. -/
structure Scheme where
  arity : Nat
  body : PTy
  preds : List PPred := []
  deriving DecidableEq, Repr

/-- A typing context: the type scheme of each variable, innermost first. -/
abbrev Ctx := List Scheme

mutual
/-- A monotype as an equation's right-hand side. -/
def Ty.toRTy : Ty → RTy
  | .var a => .free a
  | .app c args => .app c (Ty.toRTys args)
  | .mu i sys => .mu i sys
def Ty.toRTys : List Ty → List RTy
  | [] => []
  | τ :: τs => τ.toRTy :: Ty.toRTys τs
end

@[simp] theorem Ty.toRTys_eq (τs : List Ty) : Ty.toRTys τs = τs.map Ty.toRTy := by
  induction τs <;> simp_all [Ty.toRTys]

@[simp] theorem Ty.toRTy_app (c : Con) (args : List Ty) :
    (Ty.app c args).toRTy = .app c (args.map Ty.toRTy) := by simp [Ty.toRTy]

mutual
/-- An equation's right-hand side as a scheme body's. -/
def RTy.toPTy : RTy → PTy
  | .free a => .free a
  | .self j => .self j
  | .app c args => .app c (RTy.toPTys args)
  | .mu i sys => .mu i (RTy.toPTys sys)
def RTy.toPTys : List RTy → List PTy
  | [] => []
  | r :: rs => r.toPTy :: RTy.toPTys rs
end

@[simp] theorem RTy.toPTys_eq (rs : List RTy) : RTy.toPTys rs = rs.map RTy.toPTy := by
  induction rs <;> simp_all [RTy.toPTys]

@[simp] theorem RTy.toPTy_app (c : Con) (args : List RTy) :
    (RTy.app c args).toPTy = .app c (args.map RTy.toPTy) := by simp [RTy.toPTy]

@[simp] theorem RTy.toPTy_mu (i : Nat) (sys : List RTy) :
    (RTy.mu i sys).toPTy = .mu i (sys.map RTy.toPTy) := by simp [RTy.toPTy]

mutual
/-- A monotype as a scheme body. -/
def Ty.toPTy : Ty → PTy
  | .var a => .free a
  | .app c args => .app c (Ty.toPTys args)
  | .mu i sys => .mu i (RTy.toPTys sys)
def Ty.toPTys : List Ty → List PTy
  | [] => []
  | τ :: τs => τ.toPTy :: Ty.toPTys τs
end

@[simp] theorem Ty.toPTys_eq (τs : List Ty) : Ty.toPTys τs = τs.map Ty.toPTy := by
  induction τs <;> simp_all [Ty.toPTys]

@[simp] theorem Ty.toPTy_app (c : Con) (args : List Ty) :
    (Ty.app c args).toPTy = .app c (args.map Ty.toPTy) := by simp [Ty.toPTy]

@[simp] theorem Ty.toPTy_mu (i : Nat) (sys : List RTy) :
    (Ty.mu i sys).toPTy = .mu i (sys.map RTy.toPTy) := by simp [Ty.toPTy]

mutual
/-- Instantiate a scheme body inside a recursive type: `bound i` becomes
`τs[i]`, and `self j` stays. -/
def PTy.instR (τs : List Ty) : PTy → RTy
  | .free a => .free a
  | .bound i => (τs.getD i .undefined).toRTy
  | .self j => .self j
  | .app c args => .app c (PTy.instRs τs args)
  | .mu i sys => .mu i (PTy.instRs τs sys)
def PTy.instRs (τs : List Ty) : List PTy → List RTy
  | [] => []
  | p :: ps => p.instR τs :: PTy.instRs τs ps
end

@[simp] theorem PTy.instRs_eq (τs : List Ty) (ps : List PTy) :
    PTy.instRs τs ps = ps.map (PTy.instR τs) := by
  induction ps <;> simp_all [PTy.instRs]

@[simp] theorem PTy.instR_app (τs : List Ty) (c : Con) (args : List PTy) :
    (PTy.app c args).instR τs = .app c (args.map (·.instR τs)) := by simp [PTy.instR]

@[simp] theorem PTy.instR_mu (τs : List Ty) (i : Nat) (sys : List PTy) :
    (PTy.mu i sys).instR τs = .mu i (sys.map (·.instR τs)) := by simp [PTy.instR]

mutual
/-- Instantiate a scheme body: `bound i` becomes `τs[i]`. A well-formed
scheme only has `bound i` with `i < arity`, and `self j` only inside a
`mu`; out of range gives `undefined`. -/
def PTy.inst (τs : List Ty) : PTy → Ty
  | .free a => .var a
  | .bound i => τs.getD i .undefined
  | .self _ => .undefined
  | .app c args => .app c (PTy.insts τs args)
  | .mu i sys => .mu i (PTy.instRs τs sys)
def PTy.insts (τs : List Ty) : List PTy → List Ty
  | [] => []
  | p :: ps => p.inst τs :: PTy.insts τs ps
end

@[simp] theorem PTy.insts_eq (τs : List Ty) (ps : List PTy) :
    PTy.insts τs ps = ps.map (PTy.inst τs) := by
  induction ps <;> simp_all [PTy.insts]

@[simp] theorem PTy.inst_app (τs : List Ty) (c : Con) (args : List PTy) :
    (PTy.app c args).inst τs = .app c (args.map (·.inst τs)) := by simp [PTy.inst]

@[simp] theorem PTy.inst_mu (τs : List Ty) (i : Nat) (sys : List PTy) :
    (PTy.mu i sys).inst τs = .mu i (sys.map (·.instR τs)) := by simp [PTy.inst]

def PPred.inst (τs : List Ty) (p : PPred) : Pred := ⟨p.cls, p.args.map (·.inst τs)⟩

/-- A monotype as a scheme that quantifies nothing. -/
def Scheme.mono (τ : Ty) : Scheme := ⟨0, τ.toPTy, []⟩

def Scheme.inst (s : Scheme) (τs : List Ty) : Ty := s.body.inst τs

/-- The constraints of an instance. -/
def Scheme.instPreds (s : Scheme) (τs : List Ty) : List Pred := s.preds.map (·.inst τs)

/-- The type variables `m, m+1, …, m+k-1`. -/
def varBlock (m k : Nat) : List Ty := (List.range' m k).map .var

/-- Open a scheme with the type variables `m, m+1, …`, one per quantified
variable. -/
def Scheme.open (s : Scheme) (m : Nat) : Ty := s.inst (varBlock m s.arity)

/-- The constraints of a scheme opened at `m`. -/
def Scheme.openPreds (s : Scheme) (m : Nat) : List Pred := s.instPreds (varBlock m s.arity)

/-! ## Free type variables -/

mutual
def RTy.ftv : RTy → List Nat
  | .free a => [a]
  | .self _ => []
  | .app _ args => RTy.ftvs args
  | .mu _ sys => RTy.ftvs sys
def RTy.ftvs : List RTy → List Nat
  | [] => []
  | r :: rs => r.ftv ++ RTy.ftvs rs
end

@[simp] theorem RTy.ftvs_eq (rs : List RTy) : RTy.ftvs rs = rs.flatMap RTy.ftv := by
  induction rs <;> simp_all [RTy.ftvs]

@[simp] theorem RTy.ftv_app (c : Con) (args : List RTy) :
    (RTy.app c args).ftv = args.flatMap RTy.ftv := by simp [RTy.ftv]

@[simp] theorem RTy.ftv_mu (i : Nat) (sys : List RTy) :
    (RTy.mu i sys).ftv = sys.flatMap RTy.ftv := by simp [RTy.ftv]

mutual
def Ty.ftv : Ty → List Nat
  | .var a => [a]
  | .app _ args => Ty.ftvs args
  | .mu _ sys => RTy.ftvs sys
def Ty.ftvs : List Ty → List Nat
  | [] => []
  | τ :: τs => τ.ftv ++ Ty.ftvs τs
end

@[simp] theorem Ty.ftvs_eq (τs : List Ty) : Ty.ftvs τs = τs.flatMap Ty.ftv := by
  induction τs <;> simp_all [Ty.ftvs]

@[simp] theorem Ty.ftv_var (a : Nat) : (Ty.var a).ftv = [a] := rfl
@[simp] theorem Ty.ftv_app (c : Con) (args : List Ty) :
    (Ty.app c args).ftv = args.flatMap Ty.ftv := by simp [Ty.ftv]
@[simp] theorem Ty.ftv_mu (i : Nat) (sys : List RTy) :
    (Ty.mu i sys).ftv = sys.flatMap RTy.ftv := by simp [Ty.ftv]

mutual
def PTy.ftv : PTy → List Nat
  | .free a => [a]
  | .bound _ | .self _ => []
  | .app _ args => PTy.ftvs args
  | .mu _ sys => PTy.ftvs sys
def PTy.ftvs : List PTy → List Nat
  | [] => []
  | p :: ps => p.ftv ++ PTy.ftvs ps
end

@[simp] theorem PTy.ftvs_eq (ps : List PTy) : PTy.ftvs ps = ps.flatMap PTy.ftv := by
  induction ps <;> simp_all [PTy.ftvs]

@[simp] theorem PTy.ftv_app (c : Con) (args : List PTy) :
    (PTy.app c args).ftv = args.flatMap PTy.ftv := by simp [PTy.ftv]

@[simp] theorem PTy.ftv_mu (i : Nat) (sys : List PTy) :
    (PTy.mu i sys).ftv = sys.flatMap PTy.ftv := by simp [PTy.ftv]

mutual
/-- A scheme body's quantified variables, as their indices. -/
def PTy.bvs : PTy → List Nat
  | .free _ | .self _ => []
  | .bound i => [i]
  | .app _ args => PTy.bvss args
  | .mu _ sys => PTy.bvss sys
def PTy.bvss : List PTy → List Nat
  | [] => []
  | p :: ps => p.bvs ++ PTy.bvss ps
end

@[simp] theorem PTy.bvss_eq (ps : List PTy) : PTy.bvss ps = ps.flatMap PTy.bvs := by
  induction ps <;> simp_all [PTy.bvss]

@[simp] theorem PTy.bvs_app (c : Con) (args : List PTy) :
    (PTy.app c args).bvs = args.flatMap PTy.bvs := by simp [PTy.bvs]

@[simp] theorem PTy.bvs_mu (i : Nat) (sys : List PTy) :
    (PTy.mu i sys).bvs = sys.flatMap PTy.bvs := by simp [PTy.bvs]

def Pred.ftv (p : Pred) : List Nat := p.args.flatMap Ty.ftv

def PPred.ftv (p : PPred) : List Nat := p.args.flatMap PTy.ftv

def Scheme.ftv (s : Scheme) : List Nat := s.body.ftv ++ s.preds.flatMap PPred.ftv

def ctxFtv (Γ : List Scheme) : List Nat := Γ.flatMap Scheme.ftv

/-! ## Substitution of free type variables -/

/-- A finite substitution of types for type variables. -/
abbrev Subst := List (Nat × Ty)

def Subst.find : Subst → Nat → Option Ty
  | [], _ => none
  | (b, τ) :: σ, a => if a = b then some τ else Subst.find σ a

mutual
def RTy.subst (σ : Subst) : RTy → RTy
  | .free a => ((σ.find a).getD (.var a)).toRTy
  | .self j => .self j
  | .app c args => .app c (RTy.substs σ args)
  | .mu i sys => .mu i (RTy.substs σ sys)
def RTy.substs (σ : Subst) : List RTy → List RTy
  | [] => []
  | r :: rs => r.subst σ :: RTy.substs σ rs
end

@[simp] theorem RTy.substs_eq (σ : Subst) (rs : List RTy) :
    RTy.substs σ rs = rs.map (RTy.subst σ) := by
  induction rs <;> simp_all [RTy.substs]

@[simp] theorem RTy.subst_app (σ : Subst) (c : Con) (args : List RTy) :
    (RTy.app c args).subst σ = .app c (args.map (·.subst σ)) := by simp [RTy.subst]

@[simp] theorem RTy.subst_mu (σ : Subst) (i : Nat) (sys : List RTy) :
    (RTy.mu i sys).subst σ = .mu i (sys.map (·.subst σ)) := by simp [RTy.subst]

mutual
def Ty.subst (σ : Subst) : Ty → Ty
  | .var a => (σ.find a).getD (.var a)
  | .app c args => .app c (Ty.substs σ args)
  | .mu i sys => .mu i (RTy.substs σ sys)
def Ty.substs (σ : Subst) : List Ty → List Ty
  | [] => []
  | τ :: τs => τ.subst σ :: Ty.substs σ τs
end

@[simp] theorem Ty.substs_eq (σ : Subst) (τs : List Ty) :
    Ty.substs σ τs = τs.map (Ty.subst σ) := by
  induction τs <;> simp_all [Ty.substs]

@[simp] theorem Ty.subst_app (σ : Subst) (c : Con) (args : List Ty) :
    (Ty.app c args).subst σ = .app c (args.map (·.subst σ)) := by
  simp [Ty.subst]

@[simp] theorem Ty.subst_mu (σ : Subst) (i : Nat) (sys : List RTy) :
    (Ty.mu i sys).subst σ = .mu i (sys.map (·.subst σ)) := by
  simp [Ty.subst]

theorem Ty.subst_fn (σ : Subst) (t : Ty) (ps : List Ty) (r : Ty) :
    (Ty.fn t ps r).subst σ = .fn (t.subst σ) (ps.map (·.subst σ)) (r.subst σ) := by
  simp

@[simp] theorem Ty.subst_promise (σ : Subst) (τ : Ty) :
    (Ty.promise τ).subst σ = .promise (τ.subst σ) := by
  simp [Ty.promise]

mutual
def PTy.subst (σ : Subst) : PTy → PTy
  | .free a => ((σ.find a).getD (.var a)).toPTy
  | .bound i => .bound i
  | .self j => .self j
  | .app c args => .app c (PTy.substs σ args)
  | .mu i sys => .mu i (PTy.substs σ sys)
def PTy.substs (σ : Subst) : List PTy → List PTy
  | [] => []
  | p :: ps => p.subst σ :: PTy.substs σ ps
end

@[simp] theorem PTy.substs_eq (σ : Subst) (ps : List PTy) :
    PTy.substs σ ps = ps.map (PTy.subst σ) := by
  induction ps <;> simp_all [PTy.substs]

@[simp] theorem PTy.subst_app (σ : Subst) (c : Con) (args : List PTy) :
    (PTy.app c args).subst σ = .app c (args.map (·.subst σ)) := by
  simp [PTy.subst]

@[simp] theorem PTy.subst_mu (σ : Subst) (i : Nat) (sys : List PTy) :
    (PTy.mu i sys).subst σ = .mu i (sys.map (·.subst σ)) := by
  simp [PTy.subst]

def Pred.subst (σ : Subst) (p : Pred) : Pred := ⟨p.cls, p.args.map (·.subst σ)⟩

def PPred.subst (σ : Subst) (p : PPred) : PPred := ⟨p.cls, p.args.map (·.subst σ)⟩

def Scheme.subst (σ : Subst) (s : Scheme) : Scheme :=
  ⟨s.arity, s.body.subst σ, s.preds.map (·.subst σ)⟩

/-! ## Lemmas -/

@[simp] theorem RTy.toPTy_instR (r : RTy) (τs : List Ty) : r.toPTy.instR τs = r := by
  induction r using RTy.ind with
  | free a => rfl
  | self j => rfl
  | app c args ih =>
    simp only [RTy.toPTy_app, PTy.instR_app, List.map_map, RTy.app.injEq, true_and]
    conv => rhs; rw [← List.map_id args]
    exact List.map_congr_left ih
  | mu i sys ih =>
    simp only [RTy.toPTy_mu, PTy.instR_mu, List.map_map, RTy.mu.injEq, true_and]
    conv => rhs; rw [← List.map_id sys]
    exact List.map_congr_left ih

@[simp] theorem Ty.toPTy_instR (τ : Ty) (τs : List Ty) : τ.toPTy.instR τs = τ.toRTy := by
  induction τ using Ty.ind with
  | var a => rfl
  | app c args ih =>
    simp only [Ty.toPTy_app, PTy.instR_app, List.map_map, Ty.toRTy_app, RTy.app.injEq, true_and]
    exact List.map_congr_left ih
  | mu i sys =>
    simp only [Ty.toPTy_mu, PTy.instR_mu, List.map_map]
    simp [Function.comp_def, Ty.toRTy]

@[simp] theorem Ty.toPTy_inst (τ : Ty) (τs : List Ty) : τ.toPTy.inst τs = τ := by
  induction τ using Ty.ind with
  | var a => rfl
  | app c args ih =>
    simp only [Ty.toPTy_app, PTy.inst_app, List.map_map, Ty.app.injEq, true_and]
    conv => rhs; rw [← List.map_id args]
    exact List.map_congr_left ih
  | mu i sys => simp [Function.comp_def]

@[simp] theorem Ty.toRTy_toPTy (τ : Ty) : τ.toRTy.toPTy = τ.toPTy := by
  induction τ using Ty.ind with
  | var a => rfl
  | app c args ih =>
    simp only [Ty.toRTy_app, RTy.toPTy_app, List.map_map, Ty.toPTy_app, PTy.app.injEq, true_and]
    exact List.map_congr_left ih
  | mu i sys => simp [Ty.toRTy]

@[simp] theorem Scheme.mono_inst (τ : Ty) (τs : List Ty) :
    (Scheme.mono τ).inst τs = τ := by
  simp [Scheme.mono, Scheme.inst]

@[simp] theorem Ty.toRTy_subst (σ : Subst) (τ : Ty) :
    τ.toRTy.subst σ = (τ.subst σ).toRTy := by
  induction τ using Ty.ind with
  | var a => rfl
  | app c args ih =>
    simp only [Ty.toRTy_app, RTy.subst_app, Ty.subst_app, List.map_map, RTy.app.injEq, true_and]
    exact List.map_congr_left ih
  | mu i sys => simp [Ty.toRTy]

@[simp] theorem RTy.toPTy_subst (σ : Subst) (r : RTy) :
    r.toPTy.subst σ = (r.subst σ).toPTy := by
  induction r using RTy.ind with
  | free a => simp [RTy.toPTy, PTy.subst, RTy.subst]
  | self j => rfl
  | app c args ih =>
    simp only [RTy.toPTy_app, PTy.subst_app, RTy.subst_app, List.map_map, PTy.app.injEq, true_and]
    exact List.map_congr_left ih
  | mu i sys ih =>
    simp only [RTy.toPTy_mu, PTy.subst_mu, RTy.subst_mu, List.map_map, PTy.mu.injEq, true_and]
    exact List.map_congr_left ih

@[simp] theorem Ty.toPTy_subst (σ : Subst) (τ : Ty) :
    τ.toPTy.subst σ = (τ.subst σ).toPTy := by
  induction τ using Ty.ind with
  | var a => rfl
  | app c args ih =>
    simp only [Ty.toPTy_app, PTy.subst_app, Ty.subst_app, List.map_map, PTy.app.injEq, true_and]
    exact List.map_congr_left ih
  | mu i sys =>
    simp only [Ty.toPTy_mu, PTy.subst_mu, Ty.subst_mu, List.map_map, PTy.mu.injEq, true_and]
    exact List.map_congr_left (fun r _ => RTy.toPTy_subst σ r)

@[simp] theorem RTy.toPTy_bvs (r : RTy) : r.toPTy.bvs = [] := by
  induction r using RTy.ind with
  | free a => rfl
  | self j => rfl
  | app c args ih =>
    simp only [RTy.toPTy_app, PTy.bvs_app, List.flatMap_map, List.flatMap_eq_nil_iff]
    exact ih
  | mu i sys ih =>
    simp only [RTy.toPTy_mu, PTy.bvs_mu, List.flatMap_map, List.flatMap_eq_nil_iff]
    exact ih

@[simp] theorem Ty.toPTy_bvs (τ : Ty) : τ.toPTy.bvs = [] := by
  induction τ using Ty.ind with
  | var a => rfl
  | app c args ih =>
    simp only [Ty.toPTy_app, PTy.bvs_app, List.flatMap_map, List.flatMap_eq_nil_iff]
    exact ih
  | mu i sys =>
    simp only [Ty.toPTy_mu, PTy.bvs_mu, List.flatMap_map, List.flatMap_eq_nil_iff]
    exact fun r _ => RTy.toPTy_bvs r

/-- Substitution touches only the free variables. -/
@[simp] theorem PTy.bvs_subst (σ : Subst) (p : PTy) : (p.subst σ).bvs = p.bvs := by
  induction p using PTy.ind with
  | free a => simp [PTy.subst, PTy.bvs]
  | bound i => rfl
  | self j => rfl
  | app c args ih =>
    simp only [PTy.subst_app, PTy.bvs_app, List.flatMap_map]
    simp only [List.flatMap]
    congr 1
    exact List.map_congr_left ih
  | mu i sys ih =>
    simp only [PTy.subst_mu, PTy.bvs_mu, List.flatMap_map]
    simp only [List.flatMap]
    congr 1
    exact List.map_congr_left ih

@[simp] theorem Scheme.mono_subst (σ : Subst) (τ : Ty) :
    (Scheme.mono τ).subst σ = Scheme.mono (τ.subst σ) := by
  simp [Scheme.mono, Scheme.subst]

/-- Substitution commutes with instantiation inside a recursive type. -/
theorem PTy.instR_subst (σ : Subst) (τs : List Ty) (p : PTy) :
    (p.instR τs).subst σ = (p.subst σ).instR (τs.map (·.subst σ)) := by
  induction p using PTy.ind with
  | free a => simp [PTy.instR, PTy.subst, RTy.subst]
  | bound i =>
    simp only [PTy.instR, PTy.subst, Ty.toRTy_subst, List.getD_eq_getElem?_getD,
      List.getElem?_map]
    cases τs[i]? <;> rfl
  | self j => rfl
  | app c args ih =>
    simp only [PTy.instR_app, PTy.subst_app, RTy.subst_app, List.map_map, RTy.app.injEq,
      true_and]
    exact List.map_congr_left ih
  | mu i sys ih =>
    simp only [PTy.instR_mu, PTy.subst_mu, RTy.subst_mu, List.map_map, RTy.mu.injEq, true_and]
    exact List.map_congr_left ih

/-- Substitution commutes with instantiation. -/
theorem PTy.inst_subst (σ : Subst) (τs : List Ty) (p : PTy) :
    (p.inst τs).subst σ = (p.subst σ).inst (τs.map (·.subst σ)) := by
  induction p using PTy.ind with
  | free a => simp [PTy.inst, PTy.subst]; rfl
  | bound i =>
    simp only [PTy.inst, PTy.subst, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases τs[i]? <;> rfl
  | self j => rfl
  | app c args ih =>
    simp only [PTy.inst_app, PTy.subst_app, Ty.subst_app, List.map_map, Ty.app.injEq, true_and]
    exact List.map_congr_left ih
  | mu i sys _ =>
    simp only [PTy.inst_mu, PTy.subst_mu, Ty.subst_mu, List.map_map, Ty.mu.injEq, true_and]
    exact List.map_congr_left (fun p _ => PTy.instR_subst σ τs p)

theorem Scheme.inst_subst (σ : Subst) (τs : List Ty) (s : Scheme) :
    (s.inst τs).subst σ = (s.subst σ).inst (τs.map (·.subst σ)) :=
  PTy.inst_subst σ τs s.body

theorem Scheme.inst_nil_subst (σ : Subst) (s : Scheme) :
    (s.inst []).subst σ = (s.subst σ).inst [] := by
  simpa using Scheme.inst_subst σ [] s

theorem PPred.inst_subst (σ : Subst) (τs : List Ty) (p : PPred) :
    (p.inst τs).subst σ = (p.subst σ).inst (τs.map (·.subst σ)) := by
  simp [PPred.inst, Pred.subst, PPred.subst, PTy.inst_subst]

theorem Scheme.instPreds_subst (σ : Subst) (τs : List Ty) (s : Scheme) :
    (s.instPreds τs).map (·.subst σ) = (s.subst σ).instPreds (τs.map (·.subst σ)) := by
  simp [Scheme.instPreds, Scheme.subst, PPred.inst_subst]

/-- A substitution that leaves alone every variable it doesn't map. -/
theorem Subst.find_none {σ : Subst} {a : Nat} (h : ∀ p ∈ σ, p.1 ≠ a) :
    σ.find a = none := by
  induction σ with
  | nil => rfl
  | cons p σ ih =>
    obtain ⟨b, τ⟩ := p
    have hb : a ≠ b := fun e => h (b, τ) List.mem_cons_self e.symm
    simp [Subst.find, hb, ih (fun q hq => h q (by simp [hq]))]

theorem RTy.subst_id {σ : Subst} {r : RTy} (h : ∀ a ∈ r.ftv, σ.find a = none) :
    r.subst σ = r := by
  induction r using RTy.ind with
  | free a => simp [RTy.subst, h a (by simp [RTy.ftv]), Ty.toRTy]
  | self j => rfl
  | app c args ih =>
    simp only [RTy.ftv_app, List.mem_flatMap] at h
    simp only [RTy.subst_app, RTy.app.injEq, true_and]
    conv => rhs; rw [← List.map_id args]
    exact List.map_congr_left (fun p hp => ih p hp (fun a ha => h a ⟨p, hp, ha⟩))
  | mu i sys ih =>
    simp only [RTy.ftv_mu, List.mem_flatMap] at h
    simp only [RTy.subst_mu, RTy.mu.injEq, true_and]
    conv => rhs; rw [← List.map_id sys]
    exact List.map_congr_left (fun p hp => ih p hp (fun a ha => h a ⟨p, hp, ha⟩))

theorem Ty.subst_id {σ : Subst} {τ : Ty} (h : ∀ a ∈ τ.ftv, σ.find a = none) :
    τ.subst σ = τ := by
  induction τ using Ty.ind with
  | var a => simp [Ty.subst, h a (by simp)]
  | app c args ih =>
    simp only [Ty.ftv_app, List.mem_flatMap] at h
    simp only [Ty.subst_app, Ty.app.injEq, true_and]
    conv => rhs; rw [← List.map_id args]
    exact List.map_congr_left (fun p hp => ih p hp (fun a ha => h a ⟨p, hp, ha⟩))
  | mu i sys =>
    simp only [Ty.ftv_mu, List.mem_flatMap] at h
    simp only [Ty.subst_mu, Ty.mu.injEq, true_and]
    conv => rhs; rw [← List.map_id sys]
    exact List.map_congr_left (fun p hp => RTy.subst_id (fun a ha => h a ⟨p, hp, ha⟩))

theorem PTy.subst_id {σ : Subst} {p : PTy} (h : ∀ a ∈ p.ftv, σ.find a = none) :
    p.subst σ = p := by
  induction p using PTy.ind with
  | free a => simp [PTy.subst, h a (by simp [PTy.ftv]), Ty.toPTy]
  | bound i => rfl
  | self j => rfl
  | app c args ih =>
    simp only [PTy.ftv_app, List.mem_flatMap] at h
    simp only [PTy.subst_app, PTy.app.injEq, true_and]
    conv => rhs; rw [← List.map_id args]
    exact List.map_congr_left (fun p hp => ih p hp (fun a ha => h a ⟨p, hp, ha⟩))
  | mu i sys ih =>
    simp only [PTy.ftv_mu, List.mem_flatMap] at h
    simp only [PTy.subst_mu, PTy.mu.injEq, true_and]
    conv => rhs; rw [← List.map_id sys]
    exact List.map_congr_left (fun p hp => ih p hp (fun a ha => h a ⟨p, hp, ha⟩))

theorem Pred.subst_id {σ : Subst} {p : Pred} (h : ∀ a ∈ p.ftv, σ.find a = none) :
    p.subst σ = p := by
  obtain ⟨c, args⟩ := p
  simp only [Pred.subst, Pred.mk.injEq, true_and]
  conv => rhs; rw [← List.map_id args]
  exact List.map_congr_left (fun τ hτ =>
    Ty.subst_id (fun a ha => h a (List.mem_flatMap.mpr ⟨τ, hτ, ha⟩)))

theorem PPred.subst_id {σ : Subst} {p : PPred} (h : ∀ a ∈ p.ftv, σ.find a = none) :
    p.subst σ = p := by
  obtain ⟨c, args⟩ := p
  simp only [PPred.subst, PPred.mk.injEq, true_and]
  conv => rhs; rw [← List.map_id args]
  exact List.map_congr_left (fun q hq =>
    PTy.subst_id (fun a ha => h a (List.mem_flatMap.mpr ⟨q, hq, ha⟩)))

theorem ctx_subst_id {σ : Subst} {Γ : List Scheme}
    (h : ∀ a ∈ ctxFtv Γ, σ.find a = none) : Γ.map (Scheme.subst σ) = Γ := by
  induction Γ with
  | nil => rfl
  | cons s Γ ih =>
    simp only [ctxFtv, List.flatMap_cons, List.mem_append] at h
    have hs : s.subst σ = s := by
      obtain ⟨k, p, ps⟩ := s
      simp only [Scheme.ftv, List.mem_append, List.mem_flatMap] at h
      simp only [Scheme.subst, Scheme.mk.injEq, true_and]
      refine ⟨PTy.subst_id (fun a ha => h a (.inl (.inl ha))), ?_⟩
      conv => rhs; rw [← List.map_id ps]
      exact List.map_congr_left (fun q hq =>
        PPred.subst_id (fun a ha => h a (.inl (.inr ⟨q, hq, ha⟩))))
    simp [hs, ih (fun a ha => h a (.inr (by simpa [ctxFtv] using ha)))]

/-- Substituting for variables below `m` commutes with opening at `m`. -/
theorem PTy.open_subst {σ : Subst} {m : Nat} (k : Nat) (p : PTy)
    (h : ∀ q ∈ σ, q.1 < m) : (p.inst (varBlock m k)).subst σ = (p.subst σ).inst (varBlock m k) := by
  simp only [varBlock, PTy.inst_subst, List.map_map]
  congr 1
  apply List.map_congr_left
  intro a ha
  have hm : m ≤ a := by
    obtain ⟨i, _, rfl⟩ := List.mem_range'.mp ha; omega
  have : σ.find a = none :=
    Subst.find_none (fun q hq e => by have := h q hq; omega)
  simp [Ty.subst, this]

theorem Scheme.open_subst {σ : Subst} {m : Nat} (s : Scheme)
    (h : ∀ p ∈ σ, p.1 < m) : (s.open m).subst σ = (s.subst σ).open m :=
  PTy.open_subst _ s.body h

theorem PPred.open_subst {σ : Subst} {m : Nat} (k : Nat) (p : PPred)
    (h : ∀ q ∈ σ, q.1 < m) :
    (p.inst (varBlock m k)).subst σ = (p.subst σ).inst (varBlock m k) := by
  simp only [PPred.inst, Pred.subst, PPred.subst, List.map_map, Pred.mk.injEq,
    true_and]
  exact List.map_congr_left (fun q _ => PTy.open_subst k q h)

theorem Scheme.openPreds_subst {σ : Subst} {m : Nat} (s : Scheme)
    (h : ∀ p ∈ σ, p.1 < m) : (s.openPreds m).map (·.subst σ) = (s.subst σ).openPreds m := by
  simp only [Scheme.openPreds, Scheme.instPreds, Scheme.subst, List.map_map]
  exact List.map_congr_left (fun p _ => PPred.open_subst _ p h)

/-- The substitution sending `m + i` to `τs[i]`. -/
def Subst.block (m : Nat) (τs : List Ty) : Subst :=
  (List.range' m τs.length).zip τs

theorem Subst.block_keys {m : Nat} {τs : List Ty} :
    ∀ p ∈ Subst.block m τs, m ≤ p.1 := by
  intro p hp
  have := (List.of_mem_zip hp).1
  obtain ⟨i, _, h⟩ := List.mem_range'.mp this; omega

theorem Subst.block_find (m : Nat) (τs : List Ty) :
    ∀ i, (Subst.block m τs).find (m + i) = τs[i]? := by
  induction τs generalizing m with
  | nil => intro i; rfl
  | cons τ τs ih =>
    intro i
    cases i with
    | zero => simp [Subst.block, List.range'_succ, Subst.find]
    | succ i =>
      have := ih (m + 1) i
      simp only [Subst.block, List.length_cons, List.range'_succ, List.zip_cons_cons,
        Subst.find] at this ⊢
      rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega))]
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using this

theorem PTy.instR_open_block (p : PTy) {m : Nat} {τs : List Ty}
    (hm : ∀ a ∈ p.ftv, a < m) :
    (p.instR (varBlock m τs.length)).subst (Subst.block m τs) = p.instR τs := by
  induction p using PTy.ind with
  | free a =>
    have ha := hm a (by simp [PTy.ftv])
    have : (Subst.block m τs).find a = none :=
      Subst.find_none (fun p hp e => by have := Subst.block_keys p hp; omega)
    simp [PTy.instR, RTy.subst, this, Ty.toRTy]
  | bound i =>
    simp only [varBlock, PTy.instR, Ty.toRTy_subst, List.getD_eq_getElem?_getD,
      List.getElem?_map]
    by_cases hi : i < τs.length
    · simp [hi, Ty.subst, Subst.block_find]
    · simp [hi]
  | self j => rfl
  | app c args ih =>
    simp only [PTy.ftv_app, List.mem_flatMap] at hm
    simp only [PTy.instR_app, RTy.subst_app, List.map_map, RTy.app.injEq, true_and]
    exact List.map_congr_left (fun p hp => ih p hp (fun a ha => hm a ⟨p, hp, ha⟩))
  | mu i sys ih =>
    simp only [PTy.ftv_mu, List.mem_flatMap] at hm
    simp only [PTy.instR_mu, RTy.subst_mu, List.map_map, RTy.mu.injEq, true_and]
    exact List.map_congr_left (fun p hp => ih p hp (fun a ha => hm a ⟨p, hp, ha⟩))

/-- Opening above the free variables, then substituting, is instantiation. -/
theorem PTy.open_block (p : PTy) {m : Nat} {τs : List Ty}
    (hm : ∀ a ∈ p.ftv, a < m) :
    (p.inst (varBlock m τs.length)).subst (Subst.block m τs) = p.inst τs := by
  induction p using PTy.ind with
  | free a =>
    have ha := hm a (by simp [PTy.ftv])
    have : (Subst.block m τs).find a = none :=
      Subst.find_none (fun p hp e => by have := Subst.block_keys p hp; omega)
    simp [PTy.inst, Ty.subst, this]
  | bound i =>
    simp only [varBlock, PTy.inst, List.getD_eq_getElem?_getD, List.getElem?_map]
    by_cases hi : i < τs.length
    · simp [hi, Ty.subst, Subst.block_find]
    · simp [hi]
  | self j => rfl
  | app c args ih =>
    simp only [PTy.ftv_app, List.mem_flatMap] at hm
    simp only [PTy.inst_app, Ty.subst_app, List.map_map, Ty.app.injEq, true_and]
    exact List.map_congr_left (fun p hp => ih p hp (fun a ha => hm a ⟨p, hp, ha⟩))
  | mu i sys _ =>
    simp only [PTy.ftv_mu, List.mem_flatMap] at hm
    simp only [PTy.inst_mu, Ty.subst_mu, List.map_map, Ty.mu.injEq, true_and]
    exact List.map_congr_left (fun p hp => PTy.instR_open_block p (fun a ha => hm a ⟨p, hp, ha⟩))

theorem Scheme.open_block (s : Scheme) {m : Nat} {τs : List Ty}
    (hm : ∀ a ∈ s.ftv, a < m) (hlen : τs.length = s.arity) :
    (s.open m).subst (Subst.block m τs) = s.inst τs := by
  simp only [Scheme.open, Scheme.inst, ← hlen]
  exact PTy.open_block _ (fun a ha => hm a (List.mem_append_left _ ha))

theorem PPred.open_block (p : PPred) {m : Nat} {τs : List Ty}
    (hm : ∀ a ∈ p.ftv, a < m) :
    (p.inst (varBlock m τs.length)).subst (Subst.block m τs) = p.inst τs := by
  simp only [PPred.inst, Pred.subst, List.map_map, Pred.mk.injEq, true_and]
  exact List.map_congr_left (fun q hq =>
    PTy.open_block q (fun a ha => hm a (List.mem_flatMap.mpr ⟨q, hq, ha⟩)))

theorem Scheme.openPreds_block (s : Scheme) {m : Nat} {τs : List Ty}
    (hm : ∀ a ∈ s.ftv, a < m) (hlen : τs.length = s.arity) :
    (s.openPreds m).map (·.subst (Subst.block m τs)) = s.instPreds τs := by
  simp only [Scheme.openPreds, Scheme.instPreds, List.map_map, ← hlen]
  exact List.map_congr_left (fun p hp => PPred.open_block p (fun a ha =>
    hm a (List.mem_append_right _ (List.mem_flatMap.mpr ⟨p, hp, ha⟩))))

/-- A bound above every element of a list. -/
def maxPlusOne (l : List Nat) : Nat := l.foldr (fun a m => max (a + 1) m) 0

theorem lt_maxPlusOne {l : List Nat} : ∀ a ∈ l, a < maxPlusOne l := by
  induction l with
  | nil => simp
  | cons b l ih =>
    intro a ha
    simp only [maxPlusOne, List.foldr_cons] at *
    rcases List.mem_cons.mp ha with rfl | ha
    · omega
    · have := ih a ha; omega

/-- The type of a tag field holding the tag `t`. -/
def Tag.ty : Tag → Ty
  | .str s => .strLit s
  | .bool b => .boolLit b

end Inty
