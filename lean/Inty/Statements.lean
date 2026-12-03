import Inty.Builtins
import Inty.InferComplete
import Inty.Principal
import Inty.Textbook
import Inty.PolyAnn
import Inty.NoTimeout
import Inty.AssignSub
import Inty.MergeScheme
import Inty.LabelWeaken
import Inty.PinCount

/-!
# Pinned statements

The theorems' proofs are checked by Lean, but a theorem can be weakened
without anyone noticing: a hypothesis added, a conclusion dropped. Each
`example` here restates a headline theorem in full, so changing its
statement breaks the build until the statement here is changed too, in the
same diff, where a reviewer sees it.

The rejected programs pin the other direction: the typing rules must not
quietly become too permissive. And the last two sections restate every
typing rule and every equation of the interpreter, where a wrong model
would hide: a theorem about the wrong rules is still a theorem.
-/

namespace Inty.Statements

open Inty

/-! ## Headline theorems -/

example : ∀ (clock : Nat) {L : List String} {C : List Pred} {Γ : Ctx} {R : Option Ty} {rm md : Mode}
    {W : World} {env : Env} {h : Heap} {e : Expr} {τ : Ty}, HasType L C Γ R rm md e τ → HoldsOrVar C →
      e.awaits false = true → G W (Γ.map Scheme.toW) env → HeapOK clock W h →
      (run clock env h e).2.1 ≤ clock ∧
      ((run clock env h e).1 = .timeout ∨ ∃ W', W <+: W' ∧
        HeapOK (run clock env h e).2.1 W' (run clock env h e).2.2 ∧
        ((∃ v, (run clock env h e).1 = .ok v ∧ V (run clock env h e).2.1 W' τ v) ∨
          (run clock env h e).1.Abrupt ∨
          (∃ v, (run clock env h e).1 = .returned v ∧
            ∃ τr, R = some τr ∧ V (run clock env h e).2.1 W' τr v))) :=
  fun clock _ _ _ _ _ _ _ _ _ _ _ ht hC hA hG hH => eval_sound clock ht hC hA hG hH

example : ∀ {L : List String} {C : List Pred} {rm md : Mode} {e : Expr} {τ : Ty},
    HasType L C [] none rm md e τ → HoldsOrVar C → e.awaits false = true →
      ∀ (clock : Nat) (s : Stuck),
      eval clock [] [] e ≠ .stuck s :=
  never_stuck

/-- A program's promises' jobs, run after it in any order, never get stuck
either. -/
example : ∀ {L : List String} {C : List Pred} {rm md : Mode} {e : Expr} {τ : Ty},
    HasType L C [] none rm md e τ → HoldsOrVar C → e.awaits false = true →
    ∀ {clock c : Nat} {r : Result} {h : Heap}, run clock [] [] e = (r, c, h) → r ≠ .timeout →
      ∀ (js : List (Nat × Nat)) (s : Stuck), (runJobs c h js).1 ≠ .stuck s :=
  never_stuck_jobs

/-- The clock counts calls and loop iterations only: a program that makes no
call, runs no loop and defines no getter never runs out of it, whatever it
is. -/
example : ∀ {e : Expr}, e.noClock = true → ∀ (clock : Nat), eval clock [] [] e ≠ .timeout :=
  eval_noClock

example : ∀ {L : List String} {C : List Pred} {rm md : Mode} {e : Expr} {τ : Ty},
    HasType L C builtinCtx none rm md e τ → HoldsOrVar C → e.awaits false = true →
    ∀ (clock : Nat) (s : Stuck), eval clock builtinEnv builtinHeap e ≠ .stuck s :=
  never_stuck_with_builtins

example : ∀ {L : List String} {C : List Pred} {Γ : Ctx} {R : Option Ty} {rm md : Mode} {e : Expr}
    {τ : Ty} (σ : Subst), HasType L C Γ R rm md e τ →
      HasType L (C.map (·.subst σ)) (Γ.map (Scheme.subst σ)) (R.map (·.subst σ)) rm md e
        (τ.subst σ) :=
  fun σ h => h.subst Sys.narrow_substable σ

example : ∀ {τ₁ τ₂ : Ty} {σ : Subst}, unify τ₁ τ₂ = some σ → TyEq (τ₁.subst σ) (τ₂.subst σ) :=
  unify_sound

example : ∀ {τ₁ τ₂ : Ty} {ψ : Subst}, TyEq (τ₁.subst ψ) (τ₂.subst ψ) →
    ∃ σ, unify τ₁ τ₂ = some σ ∧ ∀ τ : Ty, TyEq ((τ.subst σ).subst ψ) (τ.subst ψ) :=
  unify_mgu

example : ∀ {L : List String} {e : Expr} {Γ : Ctx} {R : Option Ty} {rm : Mode} {ex : Option Ty}
    {n : Nat} {o : Out}, infer L Γ R rm ex e n = some o →
    (rm = .check → ∀ τ ∈ R, τ.ftv = []) → (∀ T ∈ ex, T.ftv = []) →
    ∀ φ C, (∀ c ∈ o.preds, Entails C (c.subst φ)) →
      HasType L C (Ctx.subst φ (Ctx.subst o.σ Γ)) (Ret.subst φ (Ret.subst o.σ R)) rm (exMode ex e) e
        (o.τ.subst φ) :=
  infer_sound

example : exMode ex e = if ∃ T ∈ ex, e.pushes T then .check else .synth := by
  cases ex <;> simp [exMode]

example : ∀ {e : Expr} {τ : Ty}, inferProgram e = some τ →
    ∃ C, HoldsOrVar C ∧ HasType e.labels.eraseDups C [] none .synth .synth e τ :=
  inferProgram_sound

example : ∀ {e : Expr} {τ : Ty}, inferProgram e = some τ →
    ∀ (clock : Nat) (s : Stuck), eval clock [] [] e ≠ .stuck s :=
  inferProgram_never_stuck

example : ∀ {L : List String} {e : Expr} {τ : Ty}, inferIn L [] e = some τ →
    ∀ clock s, eval clock [] [] e ≠ .stuck s :=
  inferIn_never_stuck

example : ∀ {L : List String} {e : Expr} {τ : Ty}, inferIn L builtinCtx e = some τ →
    ∀ (clock : Nat) (s : Stuck), eval clock builtinEnv builtinHeap e ≠ .stuck s :=
  inferIn_builtins_never_stuck

/-- With declared globals: typed assumptions, of their declarations'
types, the library's values in any environment that has them. -/
example : ∀ {L : List String} {e : Expr} {τ : Ty} {Δ : Ctx}, ctxFtv (builtinCtx ++ Δ) = [] →
    inferIn L (builtinCtx ++ Δ) e = some τ →
    ∀ {clock : Nat} {W : World} {env : Env} {heap : Heap},
      G W ((builtinCtx ++ Δ).map Scheme.toW) env → HeapOK clock W heap →
        ∀ s, eval clock env heap e ≠ .stuck s :=
  inferIn_declared_never_stuck

example : ∀ (L : List String) (e : Expr), e.monoAnn = true → ∀ {Γ : Ctx} {R : Option Ty} {rm : Mode}
    {ex : Option Ty} {n : Nat} {ψ : Subst} {C : List Pred} {md : Mode} {τ' : Ty} {Γ' : Ctx} {R' : Option Ty},
    (rm = .check → ∀ τ ∈ R, τ.ftv = []) → (rm = .check → R' = R) → (∀ T ∈ ex, T.ftv = []) →
    md = exMode ex e ∧ (∀ T ∈ ex, e.pushes T → τ' = T) →
    Ctx.Below n Γ → Ret.Below n R → (∀ p ∈ C, p.AssumableAt false) →
    CtxEq Γ' (Ctx.subst ψ Γ) → RetEq R' (Ret.subst ψ R) → HasType L C Γ' R' rm md e τ' →
    ∃ o, infer L Γ R rm ex e n = some o ∧ ∃ φ, Agree n o.σ φ ψ ∧ TyEq (o.τ.subst φ) τ' ∧
      Sat C o.preds φ :=
  infer_complete

example : ∀ {L : List String} {Γ : Ctx} {e : Expr} {τ' : Ty} {C : List Pred}, ctxFtv Γ = [] →
    (∀ p ∈ C, p.OnVarShaped) → e.scoped (Γ.map fun _ => false) = true → e.monoAnn = true →
    HasType L C Γ none .synth .synth e τ' →
    ∃ τ, inferIn L Γ e = some τ ∧ ∃ φ, TyEq (τ.subst φ) τ' :=
  inferIn_complete

/-- Principal constrained types: inference's type and constraints `(τ, P)`
characterise every typing of the program, under assumptions on type
variables, as an instance whose constraints the assumptions entail. -/
example : ∀ {L : List String} {Γ : Ctx} {e : Expr} {τ : Ty} {P C : List Pred}, ctxFtv Γ = [] →
    (∀ p ∈ C, p.OnVarShaped) → e.scoped (Γ.map fun _ => false) = true → e.monoAnn = true →
    inferInC L Γ e = some (τ, P) → ∀ τ' : Ty,
    (HasType L C Γ none .synth .synth e τ' ↔ ∃ φ, TyEq (τ.subst φ) τ' ∧ Sat C P φ) :=
  inferInC_principal

example : ∀ {L : List String} {Γ : Ctx} {e : Expr} {τ : Ty} {P : List Pred}, ctxFtv Γ = [] →
    inferInC L Γ e = some (τ, P) → HoldsOrVar P ∧ HasType L P Γ none .synth .synth e τ :=
  inferInC_sound

example : ∀ {e : Expr} {τ : Ty} {P C : List Pred}, (∀ p ∈ C, p.OnVarShaped) → e.scoped [] = true →
    e.monoAnn = true → inferProgramC e = some (τ, P) → ∀ τ' : Ty,
    (HasType e.labels.eraseDups C [] none .synth .synth e τ' ↔
      ∃ φ, TyEq (τ.subst φ) τ' ∧ Sat C P φ) :=
  inferProgramC_principal

/-- `inferInC` is `inferIn` keeping the constraints. -/
example : ∀ (L : List String) (Γ : Ctx) (e : Expr), inferIn L Γ e = (inferInC L Γ e).map Prod.fst :=
  inferIn_eq_inferInC

/-- The cut rule: a typing under assumptions holds under any that entail
them. -/
example : ∀ {S : Sys} {L : List String} {D : List Pred} {Γ : Ctx} {R : Option Ty} {rm md : Mode}
    {e : Expr} {τ : Ty}, HasTypeS S L D Γ R rm md e τ →
    ∀ {C : List Pred}, (∀ d ∈ D, EntailsS S C d) → HasTypeS S L C Γ R rm md e τ :=
  fun h => h.cutC

example : Sat C P φ ↔ ∀ c ∈ P, Entails C (c.subst φ) := Iff.rfl

/-- Jones's `let` rule: `HasType` is the system whose schemes have their
constraints on their quantified variables; with any constraints, the system
is still sound and types strictly more. -/
example : Sys.jones = { Sys.narrow with anyScheme := true } := rfl

example : Sys.narrow.anyScheme = false := rfl

example : ∀ {L : List String} {C : List Pred} {Γ : Ctx} {R : Option Ty} {rm md : Mode} {e : Expr}
    {τ : Ty}, HasType L C Γ R rm md e τ → HasTypeJ L C Γ R rm md e τ :=
  HasType.toJones

example : ∀ {L : List String} {C : List Pred} {rm md : Mode} {e : Expr} {τ : Ty},
    HasTypeJ L C [] none rm md e τ → HoldsOrVar C → e.awaits false = true →
      ∀ (clock : Nat) (s : Stuck),
      eval clock [] [] e ≠ .stuck s :=
  jones_never_stuck

example : ∀ {L : List String},
    HasTypeJ L [] [] none .synth .synth jonesExample .number ∧
      ∀ τ, ¬ HasType L [] [] none .synth .synth jonesExample τ :=
  jones_separates

example : jonesExample = .let_ false none
    (.func 1 (.binop .plus (.lit (.boolean true)) (.lit (.boolean true)))) (.lit (.number 1)) := rfl

/-- inty's assignment rule: `HasType` doesn't subsume an assignment's value
into the variable's type (`Sys.narrow.assignSub` is off); the system that
does is sound and types strictly more. -/
example : Sys.inty = { Sys.narrow with assignSub := true } := rfl

example : Sys.narrow.assignSub = false := rfl

example : ∀ {L : List String} {C : List Pred} {Γ : Ctx} {R : Option Ty} {rm md : Mode} {e : Expr}
    {τ : Ty}, HasType L C Γ R rm md e τ → HasTypeI L C Γ R rm md e τ :=
  HasType.toInty

example : ∀ {L : List String} {C : List Pred} {rm md : Mode} {e : Expr} {τ : Ty},
    HasTypeI L C [] none rm md e τ → HoldsOrVar C → e.awaits false = true →
      ∀ (clock : Nat) (s : Stuck),
      eval clock [] [] e ≠ .stuck s :=
  inty_never_stuck

example : HasTypeI [] [] [] none .synth .synth assignSubExample (.maybe .null .number) ∧
    ∀ τ, ¬ HasType [] [] [] none .synth .synth assignSubExample τ :=
  assignSub_separates

example : assignSubExample = .let_ true (some ⟨0, .app (.maybe .null) [.app .number []], []⟩)
    (.lit .null) (.seq (.assign 0 (.lit (.number 5))) (.var 0)) := rfl

/-- Checking mode: an expression that doesn't take the expected type in is
synthesised and injected; the rules for those that do type what synthesis
and injection can't. -/
example : ∀ {L : List String} {C : List Pred} {Γ : Ctx} {R : Option Ty} {rm : Mode} {e : Expr}
    {T : Ty}, HasType L C Γ R rm .check e T → e.pushes T = false →
    ∃ τ₀, HasType L C Γ R rm .synth e τ₀ ∧ (T = .unknown ∨ Entails C ⟨.inject T, [τ₀]⟩) :=
  check_of_not_pushes

example : ∀ {L : List String},
    HasType L [] [] none .synth .check (.func 1 (.lit .null)) (.fn .undefined [.number] (.nullable .number)) ∧
      ∀ τ, HasType L [] [] none .synth .synth (.func 1 (.lit .null)) τ →
        ¬ TyEq τ (.fn .undefined [.number] (.nullable .number)) ∧
          ¬ Entails [] ⟨.inject (.fn .undefined [.number] (.nullable .number)), [τ]⟩ :=
  funcCheck_needed

example : ∀ {L : List String},
    HasType L [] [] none .synth .check (.arr [.lit .null]) (.array (.nullable .number)) ∧
      ∀ τ, HasType L [] [] none .synth .synth (.arr [.lit .null]) τ →
        ¬ TyEq τ (.array (.nullable .number)) ∧
          ¬ Entails [] ⟨.inject (.array (.nullable .number)), [τ]⟩ :=
  arrCheck_needed

example : ∀ {L : List String},
    HasType L [] [] none .synth .check (.lit (.string "a")) (.strLit "a") ∧
      ∀ τ, HasType L [] [] none .synth .synth (.lit (.string "a")) τ →
        ¬ TyEq τ (.strLit "a") ∧ ¬ Entails [] ⟨.inject (.strLit "a"), [τ]⟩ :=
  litStr_needed

/-- A scheme that keeps a `Merge`: every typing of `spreadMerge` gives its
binding one, so deciding each `Merge` at the binding loses the program. -/
example : HasType ["a"] [] [] none .synth .synth spreadMerge (.record ["a"] [.absSlot]) :=
  spreadMerge_typed

example : ∀ {s : Scheme} {F : List Nat} {τ₂ : Ty},
    (∀ m, (∀ a ∈ F, a < m) →
      HasType ["a"] ([] ++ s.openPreds m) [] none .synth .synth spreadFn (s.open m)) →
    HasType ["a"] [] [s] none .synth .synth spreadUses τ₂ → ∃ p ∈ s.preds, p.cls = .merge :=
  spreadMerge_needed

/-- Records are over the program's labels; with fresh labels, every typing
is one over the new labels, each record over the old ones given an absent
slot for each new label. -/
example : ∀ {L L' : List String} {C : List Pred} {Γ : Ctx} {R : Option Ty} {rm md : Mode}
    {e : Expr} {τ : Ty}, (∀ l ∈ L', l ∉ L) → HasType L C Γ R rm md e τ →
    HasType (L ++ L') (C.map (Pred.ext L L')) (Γ.map (Scheme.ext L L')) (R.map (Ty.ext L L'))
      rm md (e.extAnn L L') (τ.ext L L') :=
  HasType.extLabels

example : (Ty.record ["a"] [.slot .pre .data .number]).ext ["a"] ["b"] =
    .record ["a", "b"] [.slot .pre .data .number, .absSlot] := by decide

example : (Ty.record ["c"] [.record ["a"] [.absSlot]]).ext ["a"] ["b"] =
    .record ["c"] [.record ["a", "b"] [.absSlot, .absSlot]] := by decide

example : spreadMerge = .let_ false none (.func 1 (.spread (.obj [] [] []) (.var 0)))
    (.seq (.app (.var 0) [.obj ["a"] [.lit (.number 1)] [.data]]) (.app (.var 0) [.obj [] [] []])) :=
  rfl

example : ∀ {e : Expr} {τ' : Ty}, e.scoped [] = true → e.monoAnn = true →
    HasType e.labels.eraseDups [] [] none .synth .synth e τ' →
    ∃ τ, inferProgram e = some τ ∧ ∃ φ, TyEq (τ.subst φ) τ' :=
  inferProgram_complete

/-- A statement's value is dropped: an expression is checked against
`unknown`, whatever type it synthesises, and `e₁` of `e₁; e₂` is so checked. -/
example : HasType L C Γ R rm .synth e τ → HasType L C Γ R rm .check e .unknown := .drop

example : HasType L C Γ R rm .check e₁ .unknown → HasType L C Γ R rm md e₂ τ →
    HasType L C Γ R rm md (.seq e₁ e₂) τ := .seq

/-- Completeness is for programs whose annotations are all monomorphic. -/
example : (Expr.let_ m ann e₁ e₂).monoAnn =
    ((ann.all fun a => a.arity == 0) && e₁.monoAnn && e₂.monoAnn) := by
  simp [Expr.monoAnn]

/-- With polymorphic annotations, completeness holds where no constraint
left at an annotation mentions its rigid variables, in every context the
rules type the initialiser in (`RigidStays`): inference rejects a program
where one does, and `polyGap` is typed but rejected. (The other half of the
escape check, the rigid variables in the tree of a context variable's
instance, never fires where the rules type the initialiser.) -/
example : RigidStays L a e₁ ↔
    ∀ {Γ : Ctx} {R : Option Ty} {rm : Mode} {n : Nat} {ψ : Subst} {C : List Pred} {Γ' : Ctx}
      {R' : Option Ty} {K : List Nat} {o₁ : Out} {σi : Subst} {preds₁ : List Pred},
      RetOk rm R → (rm = .check → R' = R) → Ctx.Below n Γ → Ret.Below n R →
      (∀ p ∈ C, p.AssumableAt false) → CtxEq Γ' (Ctx.subst ψ Γ) → RetEq R' (Ret.subst ψ R) →
      (∀ k, k ∉ K → HasType L C Γ' R' rm .check e₁ (a.inst (rigids k a.arity))) →
      (infer L Γ R rm (some (a.inst (rigids (maxPlusOne (ctxRkeys Γ ++ Ret.rkeys R)) a.arity))) e₁
        n).map (checkEx (some (a.inst (rigids (maxPlusOne (ctxRkeys Γ ++ Ret.rkeys R)) a.arity)))
          e₁) = some o₁ →
      improveAll false o₁.preds.length o₁.preds = some (σi, preds₁) →
      maxPlusOne (ctxRkeys Γ ++ Ret.rkeys R) ∉ preds₁.flatMap Pred.rkeys := Iff.rfl

example : (Expr.let_ m ann e₁ e₂).PolyOK L ↔
    ((∀ a ∈ ann, 0 < a.arity → RigidStays L a e₁) ∧ e₁.PolyOK L) ∧ e₂.PolyOK L := Iff.rfl

example : ∀ (L : List String) {e : Expr}, e.monoAnn = true → e.PolyOK L := Expr.polyOK_of_monoAnn

example : ∀ (L : List String) (e : Expr), e.PolyOK L → InferComplete L e := infer_complete_polyOK

example : ∀ {L : List String} {Γ : Ctx} {e : Expr} {τ' : Ty} {C : List Pred}, ctxFtv Γ = [] →
    (∀ p ∈ C, p.OnVarShaped) → e.scoped (Γ.map fun _ => false) = true → e.PolyOK L →
    HasType L C Γ none .synth .synth e τ' →
    ∃ τ, inferIn L Γ e = some τ ∧ ∃ φ, TyEq (τ.subst φ) τ' :=
  inferIn_complete_polyOK

example : ∀ {e : Expr} {τ' : Ty}, e.scoped [] = true → e.PolyOK e.labels.eraseDups →
    HasType e.labels.eraseDups [] [] none .synth .synth e τ' →
    ∃ τ, inferProgram e = some τ ∧ ∃ φ, TyEq (τ.subst φ) τ' :=
  inferProgram_complete_polyOK

example : ∀ {e : Expr} {τ : Ty} {P C : List Pred}, (∀ p ∈ C, p.OnVarShaped) → e.scoped [] = true →
    e.PolyOK e.labels.eraseDups → inferProgramC e = some (τ, P) → ∀ τ' : Ty,
    (HasType e.labels.eraseDups C [] none .synth .synth e τ' ↔
      ∃ φ, TyEq (τ.subst φ) τ' ∧ Sat C P φ) :=
  inferProgramC_principal_polyOK

example : HasType polyGap.labels.eraseDups [] [] none .synth .synth polyGap .number ∧
    inferProgram polyGap = none :=
  polyGap_separates

example : ¬ polyGap.PolyOK polyGap.labels.eraseDups := polyGap_not_polyOK

example : polyGap = .let_ false (some ⟨1, .fn .undefined [.bound 0] (.bound 0), []⟩)
    (.func 1 (.let_ false none
      (.cond (.lit (.boolean true)) (.func 1 (.get (.var 0) "l")) (.func 1 (.var 3)))
      (.ret (.var 1))))
    (.lit (.number 1)) := rfl

example : ∀ L, polyId.PolyOK L := polyId_polyOK

example : polyId = .let_ false (some ⟨1, .fn .undefined [.bound 0] (.bound 0), []⟩)
    (.func 1 (.var 0)) (.app (.var 0) [.lit (.number 1)]) := rfl

example : Agree n σ φ ψ ↔ ∀ a < n, TyEq (((Ty.var a).subst σ).subst φ) ((Ty.var a).subst ψ) :=
  Iff.rfl

example : SchemeEq s s' ↔ s.arity = s'.arity ∧ s.preds.length = s'.preds.length ∧
    ∀ τs, τs.length = s.arity → TyEq (s.inst τs) (s'.inst τs) ∧
      ∀ x ∈ (s.instPreds τs).zip (s'.instPreds τs), PredEq x.1 x.2 := Iff.rfl

example : Pred.OnVarShaped p ↔
    (p.cls ≠ .merge ∧ p.args.length = p.cls.arity ∧ ∃ a rest, p.args = .var a :: rest) ∨
      ∃ q k τ s r, p = ⟨.merge, [q, k, τ, s, r]⟩ ∧ ((∃ a, q = .var a) ∨ p.MergeOnVar) := Iff.rfl

example : Pred.AssumableAt top p ↔
    (p.cls ≠ .merge ∧ p.args.length = p.cls.arity ∧ ∃ a rest, p.args = .var a :: rest) ∨
      ∃ q k τ s r, p = ⟨.merge, [q, k, τ, s, r]⟩ ∧
        (top = true → (∃ a, q = .var a) ∨ p.MergeOnVar) := Iff.rfl

example : Cls.arity c = match c with
    | .plus | .indexWrite | .notNew | .testable | .stringable | .inject _ => 1
    | .strip | .injectW | .awaited => 2
    | .hasProp _ | .optProp _ | .indexable | .caseTag _ _ => 3
    | .merge => 5 := by
  cases c <;> rfl

example : ∀ (c : Nat) (env : Env) (h : Heap) (e : Expr), (run c env h e).2.1 ≤ c :=
  run_clock_le

example : ∀ (c : Nat) (env : Env) (h : Heap) (e : Expr) (k : Nat), (run c env h e).1 ≠ .timeout →
    run (c + k) env h e = ((run c env h e).1, (run c env h e).2.1 + k, (run c env h e).2.2) :=
  run_mono

example : ∀ (n : Nat) {env : Env} {h : Heap} {e : Expr} (k : Nat), eval n env h e ≠ .timeout →
    eval (n + k) env h e = eval n env h e :=
  eval_mono

/-! ## The value relation

`eval_sound` is only as strong as `V`: a `V` that holds of everything would
make it trivial. So its clauses are pinned too. -/

example : V k W .number v ↔ ∃ n, v = .number n := V_number
example : V k W .string v ↔ ∃ s, v = .string s := V_string
example : V k W .boolean v ↔ ∃ b, v = .boolean b := V_boolean
example : V k W .undefined v ↔ v = .undefined := V_undefined
example : V k W .null v ↔ v = .null := V_null
example : V k W .unknown v ↔ v.isPcell = false := V_unknown
example : V k W .newTarget v ↔ v.isPcell = false := V_newTarget
example : V k W (.var a) v ↔ False := V_var
example : V k W (.record ls slots) v ↔ ∃ ℓ τc, v = .obj ℓ ∧
    W[ℓ]? = some (.obj τc) ∧ TyEq (.record ls slots) τc := V_record
example : V k W (.array τ) v ↔ ∃ ℓ τc, v = .arr ℓ ∧ W[ℓ]? = some (.arr τc) ∧ TyEq τ τc :=
  V_array
example : V k W (.mu i sys) v ↔
    ∃ c args, (Ty.mu i sys).view = some (.app c args) ∧ V k W (.app c args) v := V_mu
example : CellV k W (.obj (.record ls slots)) v ↔ ∃ fs, v = .fields fs ∧
    (∀ l s, Ty.field l ls slots = some s → MemberP (V k W) (.record ls slots) fs l s) ∧
    ∀ l, Ty.field l ls slots = none → fs.lookup l = none := CellV_obj
example : MemberP P T fs l s ↔
    (∃ σ, TyEq s (.slot .pre .data σ) ∧ ∃ v, fs.lookup l = some (.data, v) ∧ P σ v) ∨
    (∃ σ, TyEq s (.slot .pre .getter σ) ∧ ∃ g, fs.lookup l = some (.getter, g) ∧
      P (.fn T [] σ) g) ∨
    (∃ σ, TyEq s (.slot .pre .proto σ) ∧
      ((∃ v, fs.lookup l = some (.method, v) ∧ P σ v) ∨
       (∃ g, fs.lookup l = some (.protoGetter, g) ∧ P (.fn T [] σ) g))) ∨
    (∃ k σ, TyEq s (.slot .abs k σ) ∧ fs.lookup l = none) := Iff.rfl
example : CellV k W (.obj (.var a)) v ↔ False := Iff.rfl
example : CellV k W (.arr τ) v ↔ ∃ vs, v = .items vs ∧ ∀ w ∈ vs, V k W τ w := CellV_arr
example : CellV k W (.scheme s) v ↔ v.isPcell = false ∧
    ∀ τs, τs.length = s.arity → HoldsOrVarW (s.instPreds τs) → V k W (s.inst τs) v := Iff.rfl
example : V k W (.promise σ) v ↔ ∃ ℓ σc, v = .prom ℓ ∧ W[ℓ]? = some (.prom σc) ∧ TyEq σ σc :=
  V_promise
example : CellV k W (.prom ρ) v ↔ ∃ st ws, v = .pcell st ws ∧
    (∀ w, st = some (true, w) → V k W ρ w ∧ w.isProm = false) ∧
    (∀ w, st = some (false, w) → w.isPcell = false) ∧
    ∀ x ∈ ws, WaiterOK (V k W) W ρ x := CellV_prom
example : Value.isPcell v = true ↔ ∃ st ws, v = .pcell st ws := by
  cases v <;> simp [Value.isPcell]
example : Result.Abrupt r ↔
    (∃ v, r = .thrown v ∧ v.isPcell = false) ∨ r = .broke ∨ r = .continued ∨
      ∃ f, r = .fault f := by
  cases r <;> simp [Result.Abrupt] <;> exact ⟨.outOfBounds, trivial⟩
example : V k W (.fn θ τs ρ) f ↔ (f.typeString = "function" ∧ (TyEq θ .newTarget → f.isCtor = true)) ∧
    ∀ j ≤ k, ∀ W', W <+: W' → ∀ h thisv args,
    args.length = τs.length → (∀ i < j, HeapOK i W' h) → (∀ i < j, V i W' θ thisv) →
    (∀ i < j, VList i W' τs args) →
    (call j h f thisv args).2.1 ≤ j ∧ ((call j h f thisv args).1 = .timeout ∨
      ((call j h f thisv args).2.1 < j ∧ ∃ W'', W' <+: W'' ∧
        HeapOK (call j h f thisv args).2.1 W'' (call j h f thisv args).2.2 ∧
        ((∃ v, (call j h f thisv args).1 = .ok v ∧ V (call j h f thisv args).2.1 W'' ρ v) ∨
          (call j h f thisv args).1.Abrupt))) := by
  rw [V_fn]
  constructor
  · rintro ⟨hn, H⟩
    refine ⟨hn, ?_⟩
    intro j hj W' hW h thisv args hl hh ht ha
    obtain ⟨hc, H | ⟨hlt, W'', hW'', hH, hr⟩⟩ := H j hj W' hW h thisv args hl hh ht ha
    · exact ⟨hc, .inl H⟩
    · exact ⟨hc, .inr ⟨hlt, W'', hW'', hH hlt, hr.imp (fun ⟨v, e, hv⟩ => ⟨v, e, hv hlt⟩) id⟩⟩
  · rintro ⟨hn, H⟩
    refine ⟨hn, ?_⟩
    intro j hj W' hW h thisv args hl hh ht ha
    obtain ⟨hc, H | ⟨hlt, W'', hW'', hH, hr⟩⟩ := H j hj W' hW h thisv args hl hh ht ha
    · exact ⟨hc, .inl H⟩
    · exact ⟨hc, .inr ⟨hlt, W'', hW'', fun _ => hH,
        hr.imp (fun ⟨v, e, hv⟩ => ⟨v, e, fun _ => hv⟩) id⟩⟩
example : VList k W [] vs ↔ vs = [] := by cases vs <;> simp
example : VList k W (τ :: τs) vs ↔ ∃ v vs', vs = v :: vs' ∧ V k W τ v ∧ VList k W τs vs' := by
  cases vs with
  | nil => simp
  | cons v vs =>
    simp only [VList_cons]
    exact ⟨fun ⟨h₁, h₂⟩ => ⟨v, vs, rfl, h₁, h₂⟩, fun ⟨_, _, e, h₁, h₂⟩ => by
      cases e; exact ⟨h₁, h₂⟩⟩
example : HeapOK k W h ↔ h.length = W.length ∧ ∀ (ℓ : Nat) c, W[ℓ]? = some c →
    ∃ v, h[ℓ]? = some v ∧ CellV k W c v := Iff.rfl
example : G W (s :: Γ) (ℓ :: env) ↔ W[ℓ]? = some (.scheme s) ∧ G W Γ env := Iff.rfl
example : G W [] env ↔ env = [] := by cases env <;> simp [G]

/-! ## The class instances

As with `V`, a larger instance table weakens what `eval_sound` says. -/

example : Entails C p ↔ (∃ q, PredEq p q ∧ Inst q) ∨ ∃ q ∈ C, PredEq p q := Iff.rfl
example : PredEq p q ↔ p.cls = q.cls ∧ p.args.length = q.args.length ∧
    ∀ x ∈ p.args.zip q.args, TyEq x.1 x.2 := Iff.rfl
example : TyEq s t ↔ ∀ n, s.approx n = t.approx n := Iff.rfl

example : SlotCopy s r ↔ (∃ τ, s = .slot .pre .data τ ∧ r = .slot .pre .data τ) ∨
    (∃ τ, s = .slot .pre .getter τ ∧ r = .slot .pre .data τ) ∨
    (∃ τ, s = .slot .pre .proto τ ∧ r = .absSlot) ∨ (∃ k τ, s = .slot .abs k τ ∧ r = s) :=
  ⟨fun h => by
    cases h with
    | data => exact .inl ⟨_, rfl, rfl⟩
    | getter => exact .inr (.inl ⟨_, rfl, rfl⟩)
    | proto => exact .inr (.inr (.inl ⟨_, rfl, rfl⟩))
    | abs => exact .inr (.inr (.inr ⟨_, _, rfl, rfl⟩)),
   fun h => by
    rcases h with ⟨τ, rfl, rfl⟩ | ⟨τ, rfl, rfl⟩ | ⟨τ, rfl, rfl⟩ | ⟨k, τ, rfl, rfl⟩
    · exact .data
    · exact .getter
    · exact .proto
    · exact .abs⟩

example : Inst p ↔ p = ⟨.plus, [.number]⟩ ∨ p = ⟨.plus, [.string]⟩ ∨
    (∃ l ls fs k σ, Ty.field l ls fs = some (.slot .pre k σ) ∧
      p = ⟨.hasProp l, [.record ls fs, k, σ]⟩) ∨
    (∃ τ s, p = ⟨.merge, [.pre, .data, τ, s, .slot .pre .data τ]⟩) ∨
    (∃ τ s, p = ⟨.merge, [.pre, .getter, τ, s, .slot .pre .data τ]⟩) ∨
    (∃ k τ s r, SlotCopy s r ∧ p = ⟨.merge, [.abs, k, τ, s, r]⟩) ∨
    (∃ τ s r, SlotCopy s r ∧ p = ⟨.merge, [.pre, .proto, τ, s, r]⟩) ∨
    (∃ τ, p = ⟨.hasProp "length", [.array τ, .getter, .number]⟩) ∨
    p = ⟨.hasProp "length", [.string, .getter, .number]⟩ ∨
    (∃ τ, p = ⟨.indexable, [.array τ, .number, τ]⟩) ∨
    p = ⟨.indexable, [.string, .number, .string]⟩ ∨
    (∃ τ, p = ⟨.indexWrite, [.array τ]⟩) ∨
    (∃ c args, ¬ (c = .newTarget ∨ c.isRigid) ∧ p = ⟨.notNew, [.app c args]⟩) ∨
    (∃ T, T.ftv = [] ∧ p = ⟨.inject T, [T]⟩) ∨
    (∃ T z σ, TyEq T (.maybe z σ) ∧ T.ftv = [] ∧ p = ⟨.inject T, [z.ty]⟩) ∨
    (∃ T z c args, TyEq T (.maybe z (.app c args)) ∧ T.ftv = [] ∧ (Ty.app c args).ftv = [] ∧
      c ≠ .maybe z ∧ ¬ (c = z.con ∧ args = []) ∧ p = ⟨.inject T, [.app c args]⟩) ∨
    (∃ z σ, p = ⟨.strip, [.maybe z σ, σ]⟩) ∨
    (∃ c args, (∀ z, c ≠ .maybe z) ∧ c ≠ .null ∧ c ≠ .undefined ∧
      p = ⟨.strip, [.app c args, .app c args]⟩) ∨
    (∃ d ts Rs t R, ∃ i : Nat, ts.Nodup ∧ ts[i]? = some t ∧ Rs[i]? = some R ∧
      p = ⟨.caseTag d t, [.variant d ts Rs, R, variantRest d (ts.eraseIdx i) (Rs.eraseIdx i)]⟩) ∨
    (∃ T ts Rs c t R args, ∃ i : Nat, T.ftv = [] ∧ T.whnf = .variant .typeOf ts Rs ∧ ts.Nodup ∧
      c.typeTag = some t ∧ ts[i]? = some t ∧ Rs[i]? = some R ∧ TyEq (.app c args) R ∧
      (Ty.app c args).ftv = [] ∧ p = ⟨.inject T, [.app c args]⟩) ∨
    (∃ T x s, Inst ⟨.inject T, [x]⟩ ∧ TyEq x .string ∧ p = ⟨.inject T, [.strLit s]⟩) ∨
    (∃ l σ, stringMethod l = some σ ∧ p = ⟨.hasProp l, [.string, .proto, σ]⟩) ∨
    (∃ τ l σ, arrayMethod τ l = some σ ∧ p = ⟨.hasProp l, [.array τ, .proto, σ]⟩) ∨
    (∃ c args, ¬ (c = .fn ∨ c = .promise ∨ c.isRigid) ∧ p = ⟨.testable, [.app c args]⟩) ∨
    (∃ c args, c.isPrim = true ∧ p = ⟨.stringable, [.app c args]⟩) ∨
    (∃ l ls fs π σ, Ty.field l ls fs = some (.slot π .data σ) ∧
      p = ⟨.optProp l, [.record ls fs, π, σ]⟩) ∨
    (∃ τ, p = ⟨.awaited, [.promise τ, τ]⟩) ∨
    ∃ c args, c.promFreeHead = true ∧ p = ⟨.awaited, [.app c args, .app c args]⟩ :=
  ⟨fun h => by
    cases h with
    | plusNumber => exact .inl rfl
    | plusString => exact .inr (.inl rfl)
    | hasProp hf => exact .inr (.inr (.inl ⟨_, _, _, _, _, hf, rfl⟩))
    | mergeData => exact .inr (.inr (.inr (.inl ⟨_, _, rfl⟩)))
    | mergeGetter => exact .inr (.inr (.inr (.inr (.inl ⟨_, _, rfl⟩))))
    | mergeAbs hc => exact .inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, hc, rfl⟩)))))
    | mergeProto hc => exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, hc, rfl⟩))))))
    | lengthArray => exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, rfl⟩)))))))
    | lengthString => exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))
    | indexArray =>
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, rfl⟩)))))))))
    | indexString =>
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))
    | writeArray =>
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, rfl⟩)))))))))))
    | notNew hc =>
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, hc, rfl⟩))))))))))))
    | injectSelf hT =>
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, hT, rfl⟩)))))))))))))
    | injectNothing he hT =>
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, he, hT, rfl⟩))))))))))))))
    | injectSome he hT ha hc hn =>
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, he, hT, ha, hc, hn, rfl⟩)))))))))))))))
    | stripSome =>
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, rfl⟩))))))))))))))))
    | stripSelf hm hn hu =>
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, hm, hn, hu, rfl⟩)))))))))))))))))
    | caseHit hn hi hR =>
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, _, _, hn, hi, hR, rfl⟩))))))))))))))))))
    | injectArm hT hw hn htag hi hR he ha =>
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, _, _, _, _, hT, hw, hn, htag, hi, hR, he, ha, rfl⟩)))))))))))))))))))
    | injectLit h hx =>
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, h, hx, rfl⟩))))))))))))))))))))
    | methodString h =>
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, h, rfl⟩)))))))))))))))))))))
    | methodArray h =>
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, h, rfl⟩))))))))))))))))))))))
    | testable hc =>
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, hc, rfl⟩)))))))))))))))))))))))
    | stringable hc =>
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, hc, rfl⟩))))))))))))))))))))))))
    | optProp hf =>
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, _, hf, rfl⟩)))))))))))))))))))))))))
    | awaitedProm =>
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, rfl⟩))))))))))))))))))))))))))
    | awaitedSelf hc =>
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨_, _, hc, rfl⟩)))))))))))))))))))))))))),
   fun h => by
    rcases h with rfl | rfl | ⟨l, ls, fs, k, σ, hf, rfl⟩ | ⟨τ, s, rfl⟩ | ⟨τ, s, rfl⟩ |
      ⟨k, τ, s, r, hc, rfl⟩ | ⟨τ, s, r, hc, rfl⟩ | ⟨τ, rfl⟩ | rfl | ⟨τ, rfl⟩ | rfl | ⟨τ, rfl⟩ |
      ⟨c, args, hc, rfl⟩ | ⟨T, hT, rfl⟩ | ⟨T, z, σ, he, hT, rfl⟩ |
      ⟨T, z, c, args, he, hT, ha, hc, hn, rfl⟩ | ⟨z, σ, rfl⟩ | ⟨c, args, hm, hn, hu, rfl⟩ |
      ⟨l, ts, Rs, t, R, i, hnd, hi, hR, rfl⟩ |
      ⟨T, ts, Rs, c, t, R, args, i, hT, hw, hn, htag, hti, hR', he, ha, rfl⟩ |
      ⟨T, x, s, h, hx, rfl⟩ | ⟨l, σ, hm, rfl⟩ | ⟨τ, l, σ, hm, rfl⟩ | ⟨c, args, hc, rfl⟩ |
      ⟨c, args, hc, rfl⟩ | ⟨l, ls, fs, π, σ, hf, rfl⟩ | ⟨τ, rfl⟩ | ⟨c, args, hc, rfl⟩
    · exact .plusNumber
    · exact .plusString
    · exact .hasProp hf
    · exact .mergeData
    · exact .mergeGetter
    · exact .mergeAbs hc
    · exact .mergeProto hc
    · exact .lengthArray
    · exact .lengthString
    · exact .indexArray
    · exact .indexString
    · exact .writeArray
    · exact .notNew hc
    · exact .injectSelf hT
    · exact .injectNothing he hT
    · exact .injectSome he hT ha hc hn
    · exact .stripSome
    · exact .stripSelf hm hn hu
    · exact .caseHit hnd hi hR
    · exact .injectArm hT hw hn htag hti hR' he ha
    · exact .injectLit h hx
    · exact .methodString hm
    · exact .methodArray hm
    · exact .testable hc
    · exact .stringable hc
    · exact .optProp hf
    · exact .awaitedProm
    · exact .awaitedSelf hc⟩

/-- A constraint left on a type variable, or a `Merge` waiting on one (each
looked at unfolded), is all `HoldsOrVar` allows beside the instances. -/
example : HoldsOrVar C ↔ ∀ p ∈ C, (∃ q, PredEq p q ∧ Inst q) ∨
    (∃ t a rest, p.args = t :: rest ∧ t.whnf = .var a) ∨ p.MergeOnVar :=
  Iff.rfl

example : Pred.MergeOnVar p ↔ match p with
    | ⟨.merge, [q, k, _, s, _]⟩ =>
      (q.whnf = .pre ∧ ∃ a, k.whnf = .var a) ∨
        (((q.whnf = .pre ∧ k.whnf = .proto) ∨ q.whnf = .abs) ∧ s.SlotOnVar)
    | _ => False := Iff.rfl

example : Ty.SlotOnVar s ↔ match s.whnf with
    | .var _ => True
    | .slot p k _ => (∃ a, p.whnf = .var a) ∨ (p.whnf = .pre ∧ ∃ a, k.whnf = .var a)
    | _ => False := Iff.rfl

/-- A simple scheme's constraint is on one of its variables, or is a `Merge`
with one of them in the trees of its determining arguments. -/
example : Scheme.Simple s ↔ ∀ p ∈ s.preds, (p.cls ≠ .merge ∧ p.args.length = p.cls.arity ∧
      ∃ i < s.arity, ∃ rest, p.args = .bound i :: rest) ∨
    ∃ q k τ t r, p = ⟨.merge, [q, k, τ, t, r]⟩ ∧
      ∃ i < s.arity, ∃ x ∈ [q, k, τ, t], x.TreeBound s.arity i := Iff.rfl

example : PTy.TreeBound k p i ↔
    (p.inst (varBlock (maxPlusOne p.ftv) k)).TV (maxPlusOne p.ftv + i) := Iff.rfl

example : Ty.TV τ a ↔ ∃ n, (τ.approx n).HasVar a := Iff.rfl

example : ∀ {τ : Ty} {a : Nat}, a ∈ τ.tv ↔ τ.TV a := Ty.mem_tv

/-- The builtins' types, which their soundness proofs establish: `Boolean`,
`Math.abs`, the array's iteration methods as functions of the array and
the callback, as inty types them, then `Math.floor`, `ceil`, `round`,
`trunc`, `sign` and `sqrt` of a number and `Math.max` and `Math.min` of
two. -/
example : builtinCtx =
    [⟨1, .fn .undefined [.bound 0] .boolean, []⟩, .mono (.fn .undefined [.number] .number),
      ⟨2, .fn .undefined [.app .array [.bound 0], .fn .undefined [.bound 0] (.bound 1)]
        (.app .array [.bound 1]), []⟩,
      ⟨1, .fn .undefined [.app .array [.bound 0], .fn .undefined [.bound 0] .boolean]
        (.app .array [.bound 0]), []⟩,
      ⟨1, .fn .undefined [.app .array [.bound 0], .fn .undefined [.bound 0] .boolean]
        (.app (.maybe .undefined) [.bound 0]), []⟩,
      ⟨1, .fn .undefined [.app .array [.bound 0], .fn .undefined [.bound 0] .boolean] .boolean, []⟩,
      ⟨1, .fn .undefined [.app .array [.bound 0], .fn .undefined [.bound 0] .boolean] .boolean, []⟩,
      ⟨1, .fn .undefined [.app .array [.bound 0], .fn .undefined [.bound 0] .undefined]
        .undefined, []⟩,
      .mono (.fn .undefined [.number] .number), .mono (.fn .undefined [.number] .number),
      .mono (.fn .undefined [.number] .number), .mono (.fn .undefined [.number] .number),
      .mono (.fn .undefined [.number] .number), .mono (.fn .undefined [.number] .number),
      .mono (.fn .undefined [.number, .number] .number),
      .mono (.fn .undefined [.number, .number] .number)] :=
  rfl

/-- The `Math` natives' soundness: each has its type. -/
example : ∀ (op : Num1) (k : Nat) (W : World) (θ : Ty), ¬ TyEq θ .newTarget →
    V k W (.fn θ [.number] .number) (.prim (.num1 op)) := Prim.num1_sound
example : ∀ (op : Num2) (k : Nat) (W : World) (θ : Ty), ¬ TyEq θ .newTarget →
    V k W (.fn θ [.number, .number] .number) (.prim (.num2 op)) := Prim.num2_sound

/-- The iteration methods' soundness: the native of each kind has its type,
on an array of `a` and a callback from `a` to the kind's type. -/
example : ∀ {k : IterKind} {a b : Ty} {kk : Nat} {W : World},
    V kk W (.fn .undefined [.array a, .fn .undefined [a] (k.cbTy b)] (k.retTy a b))
      (.prim (.arrIter k)) :=
  Prim.arrIter_sound

/-- What each kind wants of its callback and gives. -/
example : (IterKind.cbTy .map b, IterKind.cbTy .filter b, IterKind.cbTy .find b,
    IterKind.cbTy .some b, IterKind.cbTy .every b, IterKind.cbTy .forEach b) =
    (b, .boolean, .boolean, .boolean, .boolean, .undefined) := rfl
example : (IterKind.retTy .map a b, IterKind.retTy .filter a b, IterKind.retTy .find a b,
    IterKind.retTy .some a b, IterKind.retTy .every a b, IterKind.retTy .forEach a b) =
    (.array b, .array a, .optional a, .boolean, .boolean, .undefined) := rfl

/-- An object literal's field written as a method is a function expression
whose `this` is the literal's type, up to unfolding; a getter's is too, of
no parameters, and its slot is what it gives. -/
example : FieldSlot T k e τ s ↔ (k = .data ∧ s = .slot .pre .data τ) ∨
    (k = .method ∧ ∃ n b θ ps ρ, e = .func n b ∧ τ = .fn θ ps ρ ∧ s = .slot .pre .data τ ∧
      TyEq θ T) ∨
    (k = .getter ∧ ∃ b θ σ, e = .func 0 b ∧ τ = .fn θ [] σ ∧ s = .slot .pre .getter σ ∧
      TyEq θ T) :=
  ⟨fun h => by
    cases h with
    | data => exact .inl ⟨rfl, rfl⟩
    | method he => exact .inr (.inl ⟨rfl, _, _, _, _, _, rfl, rfl, rfl, he⟩)
    | getter he => exact .inr (.inr ⟨rfl, _, _, _, rfl, rfl, rfl, he⟩),
   fun h => by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, n, b, θ, ps, ρ, rfl, rfl, rfl, he⟩ |
      ⟨rfl, b, θ, σ, rfl, rfl, rfl, he⟩
    · exact .data
    · exact .method he
    · exact .getter he⟩

/-- A class's member: a field holds a value; an arrow field is a function
of the instance's `this`, bound to it, so callable with any, but not by
`new`; a method and a getter are on the prototype, of the instance's
`this`. -/
example : MemberSlot C T k e τ s ↔ (k = .data ∧ s = .slot .pre .data τ) ∨
    (k = .arrow ∧ ∃ n b θ θ' ps ρ, e = .func n b ∧ τ = .fn θ ps ρ ∧
      s = .slot .pre .data (.fn θ' ps ρ) ∧ TyEq θ T ∧ Entails C ⟨.notNew, [θ']⟩) ∨
    (k = .method ∧ ∃ n b θ ps ρ, e = .func n b ∧ τ = .fn θ ps ρ ∧
      s = .slot .pre .proto τ ∧ TyEq θ T) ∨
    (k = .getter ∧ ∃ b θ σ, e = .func 0 b ∧ τ = .fn θ [] σ ∧ s = .slot .pre .proto σ ∧
      TyEq θ T) :=
  ⟨fun h => by
    cases h with
    | data => exact .inl ⟨rfl, rfl⟩
    | arrow he hn => exact .inr (.inl ⟨rfl, _, _, _, _, _, _, rfl, rfl, rfl, he, hn⟩)
    | method he => exact .inr (.inr (.inl ⟨rfl, _, _, _, _, _, rfl, rfl, rfl, he⟩))
    | getter he => exact .inr (.inr (.inr ⟨rfl, _, _, _, rfl, rfl, rfl, he⟩)),
   fun h => by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, n, b, θ, θ', ps, ρ, rfl, rfl, rfl, he, hn⟩ |
      ⟨rfl, n, b, θ, ps, ρ, rfl, rfl, rfl, he⟩ | ⟨rfl, b, θ, σ, rfl, rfl, rfl, he⟩
    · exact .data
    · exact .arrow he hn
    · exact .method he
    · exact .getter he⟩

/-! ## Programs the typing rules reject -/

private def num (n : Float) : Expr := .lit (.number n)
private def str (s : String) : Expr := .lit (.string s)

/-- `break;` outside a loop is rejected, by the scope check, as JavaScript
rejects it. -/
example : Expr.break_.scoped [] = false := rfl

/-- `const x = 1; x = 2`: assigning to a `const` is rejected, by the scope
check beside the typing rules. -/
example : (Expr.let_ false none (num 1) (.assign 0 (num 2))).assignsMutable [] = false := rfl

/-- Distinct constructors make distinct types. -/
private theorem ne_con {c c' : Con} {ts ts' : List Ty} (h : c ≠ c') :
    ¬ TyEq (.app c ts) (.app c' ts') := fun e => h (TyEq.con e)

/-- `x = 1` for a variable whose scheme is polymorphic: an assigned variable
is a monotype. -/
example : ¬ HasType L [] [⟨1, .bound 0, []⟩] none .synth .synth (.assign 0 (num 1)) τ := by
  intro h
  obtain ⟨_, -, h⟩ := h.top_synth
  cases h with
  | assign hi ha _ _ => simp at hi; subst hi; simp at ha
  | assignCheck hs => simp [Sys.narrow] at hs

/-- An unbound variable. -/
example : ¬ HasType L [] [] none .synth .synth (.var 0) τ := by
  intro h; obtain ⟨_, -, h⟩ := h.top_synth; cases h with | var hi _ _ => simp at hi

/-- `1 + "a"`: `+` never mixes a `Number` with a `String`. -/
example : ¬ HasType L [] [] none .synth .synth (.binop .plus (num 1) (str "a")) τ := by
  intro h
  obtain ⟨_, -, h⟩ := h.top_synth
  cases h with
  | binop hop h₁ h₂ =>
    cases hop with
    | num h => simp [BinOp.numeric] at h
    | cmp h => simp [BinOp.compare] at h
    | plus _ =>
      obtain ⟨_, e₁, h₁⟩ := h₁.top_synth
      obtain ⟨_, e₂, h₂⟩ := h₂.top_synth
      cases h₁ with
      | lit hl =>
        cases hl
        cases h₂ with
        | lit hl => cases hl; exact ne_con (by decide) (e₁.trans e₂.symm)

/-- `"a" < 1`: a comparison never mixes a `String` with a `Number`
(JavaScript would coerce the string to a number). -/
example : ¬ HasType L [] [] none .synth .synth (.binop .lt (str "a") (num 1)) τ := by
  intro h
  obtain ⟨_, -, h⟩ := h.top_synth
  cases h with
  | binop hop h₁ h₂ =>
    cases hop with
    | num h => simp [BinOp.numeric] at h
    | cmp _ _ =>
      obtain ⟨_, e₁, h₁⟩ := h₁.top_synth
      obtain ⟨_, e₂, h₂⟩ := h₂.top_synth
      cases h₁ with
      | lit hl =>
        cases hl
        cases h₂ with
        | lit hl => cases hl; exact ne_con (by decide) (e₁.trans e₂.symm)

/-- `true < false`: a comparison is of numbers or strings only (JavaScript
would coerce the booleans to numbers). -/
example : ¬ HasType L [] [] none .synth .synth
    (.binop .lt (.lit (.boolean true)) (.lit (.boolean false))) τ := by
  intro h
  obtain ⟨_, -, h⟩ := h.top_synth
  cases h with
  | binop hop h₁ _ =>
    cases hop with
    | num h => simp [BinOp.numeric] at h
    | cmp _ hc =>
      obtain ⟨_, e₁, h₁⟩ := h₁.top_synth
      cases h₁ with
      | lit hl =>
        cases hl
        rcases hc with ⟨q, hq, hi⟩ | hc
        · cases hi
          case plusNumber => exact ne_con (by decide) (e₁.trans (PredEq.one hq).2)
          case plusString => exact ne_con (by decide) (e₁.trans (PredEq.one hq).2)
          all_goals (obtain ⟨hcls, -, -⟩ := hq; cases hcls)
        · obtain ⟨_, hm, -⟩ := hc; cases hm

/-- `true + true`: `Boolean` is not a `Plus` instance, and nothing assumes it. -/
example : ¬ HasType L [] [] none .synth .synth (.binop .plus (.lit (.boolean true)) (.lit (.boolean true))) τ := by
  intro h
  obtain ⟨_, -, h⟩ := h.top_synth
  cases h with
  | binop hop h₁ _ =>
    cases hop with
    | num h => simp [BinOp.numeric] at h
    | cmp h => simp [BinOp.compare] at h
    | plus hc =>
      obtain ⟨_, e₁, h₁⟩ := h₁.top_synth
      cases h₁ with
      | lit hl =>
        cases hl
        rcases hc with ⟨q, hq, hi⟩ | hc
        · cases hi
          case plusNumber => exact ne_con (by decide) (e₁.trans (PredEq.one hq).2)
          case plusString => exact ne_con (by decide) (e₁.trans (PredEq.one hq).2)
          all_goals (obtain ⟨hcls, -, -⟩ := hq; cases hcls)
        · obtain ⟨_, hm, -⟩ := hc; cases hm

/-- `"a" - 1`: `-` is `Number` only. -/
example : ¬ HasType L [] [] none .synth .synth (.binop .minus (str "a") (num 1)) τ := by
  intro h
  obtain ⟨_, -, h⟩ := h.top_synth
  cases h with
  | binop hop h₁ _ =>
    cases hop with
    | cmp h => simp [BinOp.compare] at h
    | num =>
      obtain ⟨_, e₁, h₁⟩ := h₁.top_synth
      cases h₁ with | lit hl => cases hl; exact ne_con (by decide) e₁

/-- `-"a"`: unary `-` is `Number` only. -/
example : ¬ HasType L [] [] none .synth .synth (.unop .neg (str "a")) τ := by
  intro h
  obtain ⟨_, -, h⟩ := h.top_synth
  cases h with
  | unop hop _ h₁ =>
    cases hop
    obtain ⟨_, e₁, h₁⟩ := h₁.top_synth
    cases h₁ with | lit hl => cases hl; exact ne_con (by decide) e₁

/-- `({x: 1}).y`: an object literal has only its own fields. -/
example : ¬ HasType L [] [] none .synth .synth (.get (.obj ["x"] [num 1] [.data]) "y") τ := by
  intro h
  obtain ⟨_, -, h⟩ := h.top_synth
  cases h with
  | get he hp =>
    obtain ⟨_, e₁, he⟩ := he.top_synth
    cases he with
    | obj _ _ _ hss _ _ _ =>
      rcases hp with ⟨q, hq, hi⟩ | hi
      · cases hi
        case hasProp l ls fs k σ' hf =>
          obtain ⟨hcls, hτ, -, -⟩ := PredEq.three hq
          cases hcls
          obtain ⟨hc, hl, hz⟩ := TyEq.app_iff.mp (e₁.trans hτ)
          cases hc
          obtain ⟨s, hs, hss'⟩ := Ty.field_tyEq hl.symm (zip_tyEq_symm hz) hf
          have := objSlotsF_field hs (by rw [hss])
          obtain ⟨_, rfl⟩ := List.length_eq_one_iff.mp hss
          simp at this; subst this
          exact absurd (TyEq.slot hss').1 TyEq.pre_abs
        case lengthArray =>
          exact ne_con (by simp) (e₁.trans (PredEq.three hq).2.1)
        case lengthString =>
          exact ne_con (by simp) (e₁.trans (PredEq.three hq).2.1)
        case methodString =>
          exact ne_con (by simp) (e₁.trans (PredEq.three hq).2.1)
        case methodArray =>
          exact ne_con (by simp) (e₁.trans (PredEq.three hq).2.1)
        all_goals (obtain ⟨hcls, -, -⟩ := hq; cases hcls)
      · obtain ⟨_, hm, -⟩ := hi; cases hm

/-- `({get x() { return 1; }}).x = 2`: a getter takes no store. -/
example : ¬ HasType L [] [] none .synth .synth
    (.set (.obj ["x"] [.func 0 (.ret (num 1))] [.getter]) "x" (num 2)) τ := by
  intro h
  obtain ⟨_, -, h⟩ := h.top_synth
  cases h with
  | set he hp _ =>
    obtain ⟨_, e₁, he⟩ := he.top_synth
    cases he with
    | obj _ hks hτs hss _ _ hfs =>
      rcases hp with ⟨q, hq, hi⟩ | hi
      · cases hi
        case hasProp l ls fs k σ' hf =>
          obtain ⟨hcls, hτ, hk, -⟩ := PredEq.three hq
          cases hcls
          obtain ⟨hc, hl, hz⟩ := TyEq.app_iff.mp (e₁.trans hτ)
          cases hc
          obtain ⟨s, hs, hss'⟩ := Ty.field_tyEq hl.symm (zip_tyEq_symm hz) hf
          have := objSlotsF_field hs (by rw [hss])
          obtain ⟨τ₁, rfl⟩ := List.length_eq_one_iff.mp hτs
          obtain ⟨s₁, rfl⟩ := List.length_eq_one_iff.mp hss
          simp at this; subst this
          have hfs₁ := hfs (.getter, .func 0 (.ret (num 1)), τ₁, s) (by simp)
          cases hfs₁
          exact ne_con (by decide) (hk.trans (TyEq.slot hss').2.1)
        case lengthArray => exact ne_con (by simp) (e₁.trans (PredEq.three hq).2.1)
        case lengthString => exact ne_con (by simp) (e₁.trans (PredEq.three hq).2.1)
        case methodString => exact ne_con (by simp) (e₁.trans (PredEq.three hq).2.1)
        case methodArray => exact ne_con (by simp) (e₁.trans (PredEq.three hq).2.1)
        all_goals (obtain ⟨hcls, -, -⟩ := hq; cases hcls)
      · obtain ⟨_, hm, -⟩ := hi; cases hm

/-- `(1).x`: a number has no fields. -/
example : ¬ HasType L [] [] none .synth .synth (.get (num 1) "x") τ := by
  intro h
  obtain ⟨_, -, h⟩ := h.top_synth
  cases h with
  | get he hp =>
    obtain ⟨_, e₁, he⟩ := he.top_synth
    cases he with
    | lit hl =>
      cases hl
      rcases hp with ⟨q, hq, hi⟩ | hi
      · cases hi
        case hasProp => exact ne_con (by simp) (e₁.trans (PredEq.three hq).2.1)
        case lengthArray => exact ne_con (by simp) (e₁.trans (PredEq.three hq).2.1)
        case lengthString => exact ne_con (by simp) (e₁.trans (PredEq.three hq).2.1)
        case methodString => exact ne_con (by simp) (e₁.trans (PredEq.three hq).2.1)
        case methodArray => exact ne_con (by simp) (e₁.trans (PredEq.three hq).2.1)
        all_goals (obtain ⟨hcls, -, -⟩ := hq; cases hcls)
      · obtain ⟨_, hm, -⟩ := hi; cases hm

/-- `1(2)`: a number is not a function. -/
example : ¬ HasType L [] [] none .synth .synth (.app (num 1) [num 2]) τ := by
  intro h
  obtain ⟨_, -, h⟩ := h.top_synth
  cases h with
  | app hf _ _ =>
    obtain ⟨_, e₁, hf⟩ := hf.top_synth
    cases hf with | lit hl => cases hl; exact ne_con (by simp) e₁

/-- `"ab"[0] = "c"`: strings take no stores. -/
example : ¬ HasType L [] [] none .synth .synth (.setIndex (str "ab") (num 0) (str "c")) τ := by
  intro h
  obtain ⟨_, -, h⟩ := h.top_synth
  cases h with
  | setIndex he _ _ hw _ =>
    obtain ⟨_, e₁, he⟩ := he.top_synth
    cases he with
    | lit hl =>
      cases hl
      rcases hw with ⟨q, hq, hi⟩ | hi
      · cases hi
        case writeArray => exact ne_con (by simp) (e₁.trans (PredEq.one hq).2)
        all_goals (obtain ⟨hcls, -, -⟩ := hq; cases hcls)
      · obtain ⟨_, hm, -⟩ := hi; cases hm

/-- `(function f(x) { return x; })(1, 2)`: one argument per parameter. -/
example : ¬ HasType L [] [] none .synth .synth (.app (.func 1 (.var 0)) [num 1, num 2]) τ := by
  intro h
  obtain ⟨_, -, h⟩ := h.top_synth
  cases h with
  | app hf hlen _ =>
    obtain ⟨_, e₁, hf⟩ := hf.top_synth
    cases hf with
    | func hn _ =>
      have := (TyEq.app_iff.mp e₁).2.1
      simp at hlen this; omega

/-- `(function f() { return -this; })()`: a call outside a receiver makes
`this` `undefined`, which `-` doesn't take. -/
example : ¬ HasType L [] [] none .synth .synth (.app (.func 0 (.unop .neg (.var 1))) []) τ := by
  intro h
  obtain ⟨_, -, h⟩ := h.top_synth
  cases h with
  | app hf _ _ =>
    obtain ⟨_, e₁, hf⟩ := hf.top_synth
    cases hf with
    | func hn hb =>
      rw [List.length_eq_zero_iff] at hn; subst hn
      have hθ := (TyEq.app_iff.mp e₁).2.2 _ (List.mem_cons_self)
      obtain ⟨_, e₂, hb⟩ := hb.top_synth
      cases hb with
      | unop hop _ he =>
        cases hop
        obtain ⟨_, e₃, he⟩ := he.top_synth
        cases he with
        | var hi _ _ =>
          simp at hi; subst hi
          simp only [Scheme.mono_inst] at e₃
          exact ne_con (by simp) (hθ.symm.trans e₃)

/-! ## Variants tagged by a field -/

/-- A variant's values: one of its cases, a record with its tag. -/
example : V k W (.variant (.field l) ts Rs) v ↔ ∃ i : Nat, ∃ R t ls slots ℓ τc,
    Rs[i]? = some R ∧ ts[i]? = some t ∧ R.tagOf l = some t ∧ TyEq R (.record ls slots) ∧
      v = .obj ℓ ∧ W[ℓ]? = some (.obj τc) ∧ TyEq (.record ls slots) τc := V_variant_def

/-- A variant told apart by `typeof`'s values: those of a case whose
`typeof` is its tag, the case's head of a `typeof`. -/
example : V k W (.variant .typeOf ts Rs) v ↔ ∃ i : Nat, ∃ R t,
    Rs[i]? = some R ∧ ts[i]? = some t ∧ .str v.typeString = t ∧ R.whnf.rank = 0 ∧
      V k W R.whnf v := V_tsum_def

/-- The `typeof` of a type's head's values. -/
example : Con.typeTag c = match c with
    | .number => some (.str "number")
    | .string | .strLit _ => some (.str "string")
    | .boolean | .boolLit _ => some (.str "boolean")
    | .undefined => some (.str "undefined")
    | .null | .record _ | .array | .variant (.field _) _ => some (.str "object")
    | .fn => some (.str "function")
    | _ => none := by
  cases c <;> rfl

/-- What an object literal checked against `T` is checked against: `T`, a
case of the variant `T`, or, `T` a sum with nothing (`σ | Null`), `σ` or a
case of the variant `σ`. -/
example : ObjCase ls es T P ↔ P = T ∨ (∃ l ts Ps t, ∃ i : Nat, T.whnf = .variant (.field l) ts Ps ∧
    litTag l ls es = some t ∧ firstIdx t ts = some i ∧ Ps[i]? = some P ∧ P.tagOf l = some t) ∨
    (∃ z, T.whnf = .maybe z P) ∨
    (∃ z σ l ts Ps t, ∃ i : Nat, T.whnf = .maybe z σ ∧ σ.whnf = .variant (.field l) ts Ps ∧
      litTag l ls es = some t ∧ firstIdx t ts = some i ∧ Ps[i]? = some P ∧ P.tagOf l = some t) :=
  ⟨fun h => by
    cases h with
    | self => exact .inl rfl
    | variant hw hl hi hP ht => exact .inr (.inl ⟨_, _, _, _, _, hw, hl, hi, hP, ht⟩)
    | maybeSelf hw => exact .inr (.inr (.inl ⟨_, hw⟩))
    | maybeVariant hw hσ hl hi hP ht =>
      exact .inr (.inr (.inr ⟨_, _, _, _, _, _, _, hw, hσ, hl, hi, hP, ht⟩)),
   fun h => by
    rcases h with rfl | ⟨l, ts, Ps, t, i, hw, hl, hi, hP, ht⟩ | ⟨z, hw⟩ |
      ⟨z, σ, l, ts, Ps, t, i, hw, hσ, hl, hi, hP, ht⟩
    · exact .self
    · exact .variant hw hl hi hP ht
    · exact .maybeSelf hw
    · exact .maybeVariant hw hσ hl hi hP ht⟩

section Generated

-- (The printed binders keep their names, used or not.)
set_option linter.unusedVariables false

/-! ## The typing rules and the interpreter

Every rule of the typing judgement (`HasTypeS`), of literals' and
operators' types (`LitTy`, `UnOpTy`, `BinOpTyS`), of an object literal's
case (`ObjCase`) and of syntactic values (`Expr.IsValue`); every defining
equation of the interpreter (`run` and the functions it calls, down to a
literal's and an operator's value) and of what the rules' side conditions
are made of (`Expr.writes`, `Annotated`, `EntailsS`, `Ty.whnf`, the scope
checks, ...), restated; and how many rules each family has and equations
each function, so a rule or an equation changed, added or dropped breaks
the build here until this section changes too, where a review sees it.
(Printed by `scripts/PrintPins.lean`; `scripts/update_pins.py` puts it
here.) -/

example : ∀ {S : Sys} {L : List String} {l : Lit} {τ : Ty} {C : List Pred} {Γ : Ctx} {R : Option Ty} {rm : Mode},
      LitTy l τ → HasTypeS S L C Γ R rm Mode.synth (Inty.Expr.lit l) τ :=
  @HasTypeS.lit
example : ∀ {S : Sys} {L : List String} {Γ : Ctx} {i : Nat} {s : Scheme} {C : List Pred} {R : Option Ty} {rm : Mode}
      {τs : List Ty},
      Γ[i]? = some s →
        List.length τs = Scheme.arity s →
          (∀ (c : Pred), c ∈ Scheme.instPreds s τs → EntailsS S C c) →
            HasTypeS S L C Γ R rm Mode.synth (Expr.var i) (Scheme.inst s τs) :=
  @HasTypeS.var
example : ∀ {S : Sys} {L : List String} {n : Nat} {C : List Pred} {Γ : List Scheme} {ρ : Ty} {body : Inty.Expr} {R : Option Ty}
      {rm : Mode} {θ : Ty} {τs : List Ty},
      List.length τs = n →
        HasTypeS S L C (List.map Scheme.mono τs ++ Scheme.mono (Ty.fn θ τs ρ) :: Scheme.mono θ :: Γ) (some ρ) Mode.synth
            Mode.synth body ρ →
          HasTypeS S L C Γ R rm Mode.synth (Expr.func n body) (Ty.fn θ τs ρ) :=
  @HasTypeS.func
example : ∀ {S : Sys} {L : List String} {T : Ty} {n : Nat} {C : List Pred} {Γ : List Scheme} {θ : Ty} {τs : List Ty} {ρ : Ty}
      {body : Inty.Expr} {R : Option Ty} {rm : Mode},
      Ty.whnf T = Ty.fn θ τs ρ →
        Sys.closed S T →
          List.length τs = n →
            HasTypeS S L C (List.map Scheme.mono τs ++ Scheme.mono (Ty.fn θ τs ρ) :: Scheme.mono θ :: Γ) (some ρ) Mode.check
                Mode.check body ρ →
              HasTypeS S L C Γ R rm Mode.check (Expr.func n body) T :=
  @HasTypeS.funcCheck
example : ∀ {S : Sys} {L : List String} {C : List Pred} {Γ : Ctx} {R : Option Ty} {rm : Mode} {f : Inty.Expr} {τs : List Ty}
      {ρ : Ty} {args : List Inty.Expr},
      HasTypeS S L C Γ R rm Mode.synth f (Ty.fn Ty.undefined τs ρ) →
        List.length args = List.length τs →
          (∀ (p : Inty.Expr × Ty), p ∈ List.zip args τs → HasTypeS S L C Γ R rm Mode.synth (Prod.fst p) (Prod.snd p)) →
            HasTypeS S L C Γ R rm Mode.synth (Inty.Expr.app f args) ρ :=
  @HasTypeS.app
example : ∀ {S : Sys} {L : List String} {C : List Pred} {Γ : Ctx} {R : Option Ty} {rm : Mode} {f : Inty.Expr} {τs : List Ty}
      {ρ : Ty} {r n : Nat} {args : List Inty.Expr} {σs : List Ty},
      HasTypeS S L C Γ R rm Mode.synth f (Ty.fn Ty.undefined (τs ++ List.map (Ty.maybe Nothing.undefined) σs) ρ) →
        List.length τs = r →
          List.length τs + List.length σs = n →
            r ≤ List.length args →
              List.length args ≤ n →
                (∀ (p : Inty.Expr × Ty),
                    p ∈ List.zip args (τs ++ σs) → HasTypeS S L C Γ R rm Mode.synth (Prod.fst p) (Prod.snd p)) →
                  HasTypeS S L C Γ R rm Mode.synth (Expr.appOpt r n f args) ρ :=
  @HasTypeS.appOpt
example : ∀ {S : Sys} {L : List String} {C : List Pred} {Γ : Ctx} {R : Option Ty} {rm : Mode} {ann : Option Scheme}
      {e₁ : Inty.Expr} {md : Mode} {e₂ : Inty.Expr} {τ₂ : Ty} {mb : Bool} (s : Scheme) (F : List Nat),
      (∀ (m : Nat),
          (∀ (a : Nat), a ∈ F → a < m) →
            HasTypeS S L (C ++ Scheme.openPreds s m) Γ R rm (annMode ann) e₁ (Scheme.open s m)) →
        Scheme.arity s = 0 ∧ Scheme.preds s = [] ∨ Expr.IsValue e₁ ∧ Expr.writes 0 e₂ = false →
          Sys.anyScheme S = true ∨ Scheme.Simple s →
            Annotated ann s → HasTypeS S L C (s :: Γ) R rm md e₂ τ₂ → HasTypeS S L C Γ R rm md (Expr.let_ mb ann e₁ e₂) τ₂ :=
  @HasTypeS.let_
example : ∀ {S : Sys} {L : List String} {C : List Pred} {Γ : Ctx} {R : Option Ty} {rm : Mode} {e₁ : Inty.Expr} {md : Mode}
      {e₂ : Inty.Expr} {τ₂ : Ty} {mb : Bool} (a : Scheme) (K : List Nat),
      0 < Scheme.arity a →
        Scheme.preds a = [] →
          Scheme.ftv a = [] →
            Scheme.rkeys a = [] →
              (∀ (k : Nat), ¬k ∈ K → HasTypeS S L C Γ R rm Mode.check e₁ (Scheme.inst a (rigids k (Scheme.arity a)))) →
                Expr.IsValue e₁ →
                  Expr.writes 0 e₂ = false →
                    HasTypeS S L C (a :: Γ) R rm md e₂ τ₂ → HasTypeS S L C Γ R rm md (Expr.let_ mb (some a) e₁ e₂) τ₂ :=
  @HasTypeS.letPoly
example : ∀ {S : Sys} {L : List String} {Γ : Ctx} {i : Nat} {s : Scheme} {C : List Pred} {R : Option Ty} {rm : Mode}
      {e : Inty.Expr},
      Γ[i]? = some s →
        Scheme.arity s = 0 →
          Scheme.preds s = [] →
            HasTypeS S L C Γ R rm Mode.synth e (Scheme.inst s []) →
              HasTypeS S L C Γ R rm Mode.synth (Expr.assign i e) (Scheme.inst s []) :=
  @HasTypeS.assign
example : ∀ {S : Sys} {L : List String} {Γ : Ctx} {i : Nat} {s : Scheme} {T : Ty} {C : List Pred} {R : Option Ty} {rm : Mode}
      {e : Inty.Expr},
      Sys.assignSub S = true →
        Γ[i]? = some s →
          Scheme.arity s = 0 →
            Scheme.preds s = [] →
              TyEq (Scheme.inst s []) T →
                Sys.closed S T → HasTypeS S L C Γ R rm Mode.check e T → HasTypeS S L C Γ R rm Mode.synth (Expr.assign i e) T :=
  @HasTypeS.assignCheck
example : ∀ {S : Sys} {L : List String} {C : List Pred} {Γ : Ctx} {R : Option Ty} {rm : Mode} {c : Inty.Expr} {τc : Ty}
      {md : Mode} {t : Inty.Expr} {τ : Ty} {e : Inty.Expr},
      HasTypeS S L C Γ R rm Mode.synth c τc →
        EntailsS S C { cls := Cls.testable, args := [τc] } →
          HasTypeS S L C Γ R rm md t τ → HasTypeS S L C Γ R rm md e τ → HasTypeS S L C Γ R rm md (Expr.cond c t e) τ :=
  @HasTypeS.cond
example : ∀ {S : Sys} {L : List String} {op : UnOp} {τ₁ τ : Ty} {C : List Pred} {Γ : Ctx} {R : Option Ty} {rm : Mode}
      {e : Inty.Expr},
      UnOpTy op τ₁ τ →
        (op = UnOp.not → EntailsS S C { cls := Cls.testable, args := [τ₁] }) →
          HasTypeS S L C Γ R rm Mode.synth e τ₁ → HasTypeS S L C Γ R rm Mode.synth (Expr.unop op e) τ :=
  @HasTypeS.unop
example : ∀ {S : Sys} {L : List String} {C : List Pred} {op : BinOp} {τ₁ τ₂ τ : Ty} {Γ : Ctx} {R : Option Ty} {rm : Mode}
      {e₁ e₂ : Inty.Expr},
      BinOpTyS S C op τ₁ τ₂ τ →
        HasTypeS S L C Γ R rm Mode.synth e₁ τ₁ →
          HasTypeS S L C Γ R rm Mode.synth e₂ τ₂ → HasTypeS S L C Γ R rm Mode.synth (Expr.binop op e₁ e₂) τ :=
  @HasTypeS.binop
example : ∀ {S : Sys} {L : List String} {C : List Pred} {Γ : Ctx} {τr : Ty} {rm : Mode} {e : Inty.Expr} {md : Mode} {τ : Ty},
      HasTypeS S L C Γ (some τr) rm rm e τr → HasTypeS S L C Γ (some τr) rm md (Expr.ret e) τ :=
  @HasTypeS.ret
example : ∀ {S : Sys} {L : List String} {C : List Pred} {Γ : Ctx} {R : Option Ty} {rm : Mode} {e : Inty.Expr} {τe τ : Ty},
      HasTypeS S L C Γ R rm Mode.synth e τe → HasTypeS S L C Γ R rm Mode.synth (Expr.throw_ e) τ :=
  @HasTypeS.throw_
example : ∀ {S : Sys} {L : List String} {C : List Pred} {Γ : Ctx} {R : Option Ty} {rm : Mode} {e₁ : Inty.Expr} {md : Mode}
      {e₂ : Inty.Expr} {τ : Ty},
      HasTypeS S L C Γ R rm Mode.check e₁ Ty.unknown →
        HasTypeS S L C Γ R rm md e₂ τ → HasTypeS S L C Γ R rm md (Expr.seq e₁ e₂) τ :=
  @HasTypeS.seq
example : ∀ {S : Sys} {L : List String} {C : List Pred} {Γ : Ctx} {R : Option Ty} {rm : Mode} {c : Inty.Expr} {τc : Ty}
      {body : Inty.Expr},
      HasTypeS S L C Γ R rm Mode.synth c τc →
        EntailsS S C { cls := Cls.testable, args := [τc] } →
          HasTypeS S L C Γ R rm Mode.check body Ty.unknown →
            HasTypeS S L C Γ R rm Mode.synth (Expr.while_ c body) Ty.undefined :=
  @HasTypeS.while_
example : ∀ {S : Sys} {L : List String} {n : Nat} {C : List Pred} {Γ : List Scheme} {τb : Ty} {body : Inty.Expr} {ρ θ : Ty}
      {R : Option Ty} {rm : Mode} {τs : List Ty},
      List.length τs = n →
        HasTypeS S L C (List.map Scheme.mono τs ++ Scheme.mono (Ty.fn θ τs (Ty.promise ρ)) :: Scheme.mono θ :: Γ) (some τb)
            Mode.synth Mode.synth body τb →
          EntailsS S C { cls := Cls.awaited, args := [τb, ρ] } →
            EntailsS S C { cls := Cls.notNew, args := [θ] } →
              HasTypeS S L C Γ R rm Mode.synth (Expr.funcAsync n body) (Ty.fn θ τs (Ty.promise ρ)) :=
  @HasTypeS.funcAsync
example : ∀ {S : Sys} {L : List String} {C : List Pred} {Γ : Ctx} {R : Option Ty} {rm : Mode} {e : Inty.Expr} {σ : Ty} {md : Mode}
      {body : Inty.Expr} {τ : Ty},
      HasTypeS S L C Γ R rm Mode.synth e (Ty.promise σ) →
        HasTypeS S L C (Scheme.mono σ :: Γ) R rm md body τ → HasTypeS S L C Γ R rm md (Expr.await_ e body) τ :=
  @HasTypeS.await_
example : ∀ {S : Sys} {L : List String} {C : List Pred} {Γ : Ctx} {R : Option Ty} {rm : Mode} {e : Inty.Expr} {σ : Ty}
      {body : Inty.Expr} {m : Bool},
      HasTypeS S L C Γ R rm Mode.synth e (Ty.array σ) →
        HasTypeS S L C (Scheme.mono σ :: Γ) R rm Mode.check body Ty.unknown →
          HasTypeS S L C Γ R rm Mode.synth (Expr.forOf m e body) Ty.undefined :=
  @HasTypeS.forOf
example : ∀ {S : Sys} {L : List String} {C : List Pred} {τ : Ty} {Γ : List Scheme} {R : Option Ty} {rm : Mode} {body : Inty.Expr}
      {τ' : Ty},
      HasTypeS S L C (Scheme.mono (Ty.maybe Nothing.undefined τ) :: Γ) R rm Mode.synth body τ' →
        HasTypeS S L C Γ R rm Mode.synth (Expr.letOpt body) τ' :=
  @HasTypeS.letOpt
example : ∀ {S : Sys} {L : List String} {Γ : Ctx} {i : Nat} {s : Scheme} {τ : Ty} {C : List Pred} {R : Option Ty} {rm : Mode}
      {e : Inty.Expr},
      Γ[i]? = some s →
        Scheme.arity s = 0 →
          Scheme.preds s = [] →
            TyEq (Scheme.inst s []) (Ty.maybe Nothing.undefined τ) →
              HasTypeS S L C Γ R rm Mode.synth e τ → HasTypeS S L C Γ R rm Mode.synth (Expr.assignOpt i e) τ :=
  @HasTypeS.assignOpt
example : ∀ {S : Sys} {L : List String} {C : List Pred} {Γ : Ctx} {R : Option Ty} {rm : Mode} {e : Inty.Expr} {τ : Ty}
      {l : String} {p σ : Ty},
      HasTypeS S L C Γ R rm Mode.synth e τ →
        EntailsS S C { cls := Cls.optProp l, args := [τ, p, σ] } →
          HasTypeS S L C Γ R rm Mode.synth (Expr.getOpt e l) (Ty.maybe Nothing.undefined σ) :=
  @HasTypeS.getOpt
example : ∀ {S : Sys} {L : List String} {C : List Pred} {Γ : Ctx} {R : Option Ty} {rm md : Mode} {τ : Ty},
      HasTypeS S L C Γ R rm md Expr.break_ τ :=
  @HasTypeS.break_
example : ∀ {S : Sys} {L : List String} {C : List Pred} {Γ : Ctx} {R : Option Ty} {rm md : Mode} {τ : Ty},
      HasTypeS S L C Γ R rm md Expr.continue_ τ :=
  @HasTypeS.continue_
example : ∀ {S : Sys} {L : List String} {C : List Pred} {Γ : Ctx} {R : Option Ty} {rm md : Mode} {body : Inty.Expr} {τ : Ty}
      {handler : Inty.Expr},
      HasTypeS S L C Γ R rm md body τ →
        HasTypeS S L C (Scheme.mono Ty.unknown :: Γ) R rm md handler τ →
          HasTypeS S L C Γ R rm md (Expr.tryCatch body handler) τ :=
  @HasTypeS.tryCatch
example : ∀ {S : Sys} {L : List String} {C : List Pred} {Γ : Ctx} {R : Option Ty} {rm md : Mode} {body : Inty.Expr} {τ : Ty}
      {fin : Inty.Expr},
      HasTypeS S L C Γ R rm md body τ →
        HasTypeS S L C Γ R rm Mode.check fin Ty.unknown → HasTypeS S L C Γ R rm md (Expr.tryFinally body fin) τ :=
  @HasTypeS.tryFinally
example : ∀ {S : Sys} {L ls : List String} {C : List Pred} {Γ : Ctx} {R : Option Ty} {rm : Mode} {ss : List Ty} {a : String → Ty}
      {es : List Inty.Expr} {ks : List FieldKind} {τs : List Ty},
      List.length es = List.length ls →
        List.length ks = List.length ls →
          List.length τs = List.length ls →
            List.length ss = List.length ls →
              (∀ (l : String), l ∈ ls → l ∈ L) →
                (∀ (p : Inty.Expr × Ty), p ∈ List.zip es τs → HasTypeS S L C Γ R rm Mode.synth (Prod.fst p) (Prod.snd p)) →
                  (∀ (x : FieldKind × Inty.Expr × Ty × Ty),
                      x ∈ List.zip ks (List.zip es (List.zip τs ss)) →
                        FieldSlot (Ty.record L (objSlotsF L ls ss a)) (Prod.fst x) (Prod.fst (Prod.snd x))
                          (Prod.fst (Prod.snd (Prod.snd x))) (Prod.snd (Prod.snd (Prod.snd x)))) →
                    HasTypeS S L C Γ R rm Mode.synth (Expr.obj ls es ks) (Ty.record L (objSlotsF L ls ss a)) :=
  @HasTypeS.obj
example : ∀ {S : Sys} {L ls : List String} {es : List Inty.Expr} {ks : List ClassKind} {τs : List Ty} {C : List Pred} {Γ : Ctx}
      {ss : List Ty} {R : Option Ty} {rm : Mode},
      List.length es = List.length ls →
        List.length ks = List.length ls →
          List.length τs = List.length ls →
            List.length ss = List.length ls →
              List.Nodup ls →
                (∀ (l : String), l ∈ ls → l ∈ L) →
                  (∀ (i : Nat) (e : Inty.Expr) (k : ClassKind) (τ : Ty),
                      es[i]? = some e →
                        ks[i]? = some k →
                          τs[i]? = some τ → HasTypeS S L C (memberCtx Γ ks τs i k) none Mode.synth Mode.synth e τ) →
                    (∀ (x : ClassKind × Inty.Expr × Ty × Ty),
                        x ∈ List.zip ks (List.zip es (List.zip τs ss)) →
                          MemberSlotS S C (Ty.record L (objSlots L ls ss)) (Prod.fst x) (Prod.fst (Prod.snd x))
                            (Prod.fst (Prod.snd (Prod.snd x))) (Prod.snd (Prod.snd (Prod.snd x)))) →
                      HasTypeS S L C Γ R rm Mode.synth (Expr.cls ls es ks) (Ty.record L (objSlots L ls ss)) :=
  @HasTypeS.cls
example : ∀ {S : Sys} {L : List String} {n : Nat} {C : List Pred} {Γ : List Scheme} {ρ : Ty} {body : Inty.Expr} {R : Option Ty}
      {rm : Mode} {τs : List Ty},
      List.length τs = n →
        HasTypeS S L C (List.map Scheme.mono τs ++ Scheme.mono (Ty.fn Ty.newTarget τs ρ) :: Scheme.mono Ty.newTarget :: Γ)
            (some ρ) Mode.synth Mode.synth body ρ →
          HasTypeS S L C Γ R rm Mode.synth (Expr.ctor n body) (Ty.fn Ty.newTarget τs ρ) :=
  @HasTypeS.ctor
example : ∀ {S : Sys} {L : List String} {C : List Pred} {Γ : Ctx} {R : Option Ty} {rm : Mode} {f : Inty.Expr} {τs : List Ty}
      {ρ : Ty} {ss : List Ty} {args : List Inty.Expr},
      HasTypeS S L C Γ R rm Mode.synth f (Ty.fn Ty.newTarget τs ρ) →
        List.length args = List.length τs →
          (∀ (p : Inty.Expr × Ty), p ∈ List.zip args τs → HasTypeS S L C Γ R rm Mode.synth (Prod.fst p) (Prod.snd p)) →
            TyEq ρ (Ty.record L ss) → List.length ss = List.length L → HasTypeS S L C Γ R rm Mode.synth (Expr.new_ f args) ρ :=
  @HasTypeS.new_
example : ∀ {S : Sys} {L : List String} {C : List Pred} {Γ : Ctx} {R : Option Ty} {rm : Mode} {e : Inty.Expr} {τ : Ty}
      {l : String} {k σ : Ty},
      HasTypeS S L C Γ R rm Mode.synth e τ →
        EntailsS S C { cls := Cls.hasProp l, args := [τ, k, σ] } → HasTypeS S L C Γ R rm Mode.synth (Expr.get e l) σ :=
  @HasTypeS.get
example : ∀ {S : Sys} {L : List String} {C : List Pred} {Γ : Ctx} {R : Option Ty} {rm : Mode} {e : Inty.Expr} {τ : Ty}
      {l : String} {σ : Ty} {v : Inty.Expr},
      HasTypeS S L C Γ R rm Mode.synth e τ →
        EntailsS S C { cls := Cls.hasProp l, args := [τ, Ty.data, σ] } →
          HasTypeS S L C Γ R rm Mode.synth v σ → HasTypeS S L C Γ R rm Mode.synth (Expr.set e l v) σ :=
  @HasTypeS.set
example : ∀ {S : Sys} {L : List String} {C : List Pred} {Γ : Ctx} {R : Option Ty} {rm : Mode} {e₁ : Inty.Expr} {ss : List Ty}
      {e₂ : Inty.Expr} {ps ks τs rs : List Ty},
      List.length ps = List.length L →
        List.length ks = List.length L →
          List.length τs = List.length L →
            List.length ss = List.length L →
              List.length rs = List.length L →
                HasTypeS S L C Γ R rm Mode.synth e₁ (Ty.record L ss) →
                  HasTypeS S L C Γ R rm Mode.synth e₂ (Ty.record L (slots3 ps ks τs)) →
                    (∀ (p : Pred), p ∈ mergePreds ps ks τs ss rs → EntailsS S C p) →
                      HasTypeS S L C Γ R rm Mode.synth (Expr.spread e₁ e₂) (Ty.record L rs) :=
  @HasTypeS.spread
example : ∀ {S : Sys} {L : List String} {es : List Inty.Expr} {C : List Pred} {Γ : Ctx} {R : Option Ty} {rm : Mode} {τ : Ty},
      (∀ (e : Inty.Expr), e ∈ es → HasTypeS S L C Γ R rm Mode.synth e τ) →
        HasTypeS S L C Γ R rm Mode.synth (Expr.arr es) (Ty.array τ) :=
  @HasTypeS.arr
example : ∀ {S : Sys} {L : List String} {T : Ty} {es : List Inty.Expr} {C : List Pred} {Γ : Ctx} {R : Option Ty} {rm : Mode}
      {σ : Ty},
      Ty.whnf T = Ty.array σ →
        Sys.closed S T →
          (∀ (e : Inty.Expr), e ∈ es → HasTypeS S L C Γ R rm Mode.check e σ) →
            HasTypeS S L C Γ R rm Mode.check (Expr.arr es) T :=
  @HasTypeS.arrCheck
example : ∀ {S : Sys} {L : List String} {C : List Pred} {Γ : Ctx} {R : Option Ty} {rm : Mode} {e : Inty.Expr} {τ : Ty}
      {i : Inty.Expr} {ι σ : Ty},
      HasTypeS S L C Γ R rm Mode.synth e τ →
        HasTypeS S L C Γ R rm Mode.synth i ι →
          EntailsS S C { cls := Cls.indexable, args := [τ, ι, σ] } → HasTypeS S L C Γ R rm Mode.synth (Expr.index e i) σ :=
  @HasTypeS.index
example : ∀ {S : Sys} {L : List String} {C : List Pred} {Γ : Ctx} {R : Option Ty} {rm : Mode} {e : Inty.Expr} {τ : Ty}
      {i : Inty.Expr} {ι σ : Ty} {v : Inty.Expr},
      HasTypeS S L C Γ R rm Mode.synth e τ →
        HasTypeS S L C Γ R rm Mode.synth i ι →
          EntailsS S C { cls := Cls.indexable, args := [τ, ι, σ] } →
            EntailsS S C { cls := Cls.indexWrite, args := [τ] } →
              HasTypeS S L C Γ R rm Mode.synth v σ → HasTypeS S L C Γ R rm Mode.synth (Expr.setIndex e i v) σ :=
  @HasTypeS.setIndex
example : ∀ {S : Sys} {L : List String} {C : List Pred} {Γ : Ctx} {R : Option Ty} {rm : Mode} {e : Inty.Expr} {τ : Ty}
      {l : String} {k : Ty} {τs : List Ty} {ρ : Ty} {args : List Inty.Expr},
      HasTypeS S L C Γ R rm Mode.synth e τ →
        EntailsS S C { cls := Cls.hasProp l, args := [τ, k, Ty.fn τ τs ρ] } →
          List.length args = List.length τs →
            (∀ (p : Inty.Expr × Ty), p ∈ List.zip args τs → HasTypeS S L C Γ R rm Mode.synth (Prod.fst p) (Prod.snd p)) →
              HasTypeS S L C Γ R rm Mode.synth (Expr.mcall e l args) ρ :=
  @HasTypeS.mcall
example : ∀ {S : Sys} {L : List String} {C : List Pred} {Γ : Ctx} {R : Option Ty} {rm : Mode} {e₁ : Inty.Expr} {τ₁ σ : Ty}
      {md : Mode} {e₂ : Inty.Expr} {τ : Ty} {e₃ : Inty.Expr},
      HasTypeS S L C Γ R rm Mode.synth e₁ τ₁ →
        EntailsS S C { cls := Cls.strip, args := [τ₁, σ] } →
          HasTypeS S L C Γ R rm md e₂ τ →
            HasTypeS S L C (Scheme.mono σ :: Γ) R rm md e₃ τ → HasTypeS S L C Γ R rm md (Expr.unwrap e₁ e₂ e₃) τ :=
  @HasTypeS.unwrap
example : ∀ {S : Sys} {L : List String} {C : List Pred} {Γ : Ctx} {R : Option Ty} {rm : Mode} {s : String} {T : Ty},
      Ty.whnf T = Ty.strLit s → HasTypeS S L C Γ R rm Mode.check (Inty.Expr.lit (Lit.string s)) T :=
  @HasTypeS.litStr
example : ∀ {S : Sys} {L : List String} {C : List Pred} {Γ : Ctx} {R : Option Ty} {rm : Mode} {b : Bool} {T : Ty},
      Ty.whnf T = Ty.boolLit b → HasTypeS S L C Γ R rm Mode.check (Inty.Expr.lit (Lit.boolean b)) T :=
  @HasTypeS.litBool
example : ∀ {S : Sys} {L ls : List String} {es : List Inty.Expr} {T P : Ty} {ks : List FieldKind} {τs : List Ty} {a : String → Ty}
      {C : List Pred} {Γ : Ctx} {R : Option Ty} {rm : Mode},
      ObjCase ls es T P →
        List.Nodup ls →
          ks = List.map (fun x => FieldKind.data) ls →
            List.length es = List.length ls →
              (∀ (l : String), l ∈ ls → l ∈ L) →
                Ty.dataFields P ls = some τs →
                  TyEq P (Ty.record L (objSlotsF L ls (List.map (fun τ => Ty.slot Ty.pre Ty.data τ) τs) a)) →
                    (∀ (p : Inty.Expr × Ty),
                        p ∈ List.zip es τs → HasTypeS S L C Γ R rm Mode.check (Prod.fst p) (Prod.snd p)) →
                      HasTypeS S L C Γ R rm Mode.check (Expr.obj ls es ks) T :=
  @HasTypeS.objCheck
example : ∀ {S : Sys} {L : List String} {C : List Pred} {Γ : Ctx} {R : Option Ty} {rm : Mode} {e₁ : Inty.Expr} {τ₁ : Ty}
      {d : Disc} {t : Tag} {σ ρ : Ty} {md : Mode} {e₂ : Inty.Expr} {τ : Ty} {e₃ : Inty.Expr},
      HasTypeS S L C Γ R rm Mode.synth e₁ τ₁ →
        EntailsS S C { cls := Cls.caseTag d t, args := [τ₁, σ, ρ] } →
          HasTypeS S L C (Scheme.mono ρ :: Γ) R rm md e₂ τ →
            HasTypeS S L C (Scheme.mono σ :: Γ) R rm md e₃ τ → HasTypeS S L C Γ R rm md (Expr.caseTag e₁ d t e₂ e₃) τ :=
  @HasTypeS.caseTag
example : ∀ {S : Sys} {L : List String} {fs : List Inty.Expr} {C : List Pred} {Γ : Ctx} {R : Option Ty} {rm md : Mode}
      {e : Inty.Expr} {τ : Ty} (ss : List Scheme) (a : Nat) (P : List PPred) (F : List Nat),
      List.length ss = List.length fs →
        (∀ (s : Scheme), s ∈ ss → Scheme.arity s = a ∧ Scheme.preds s = P) →
          (∀ (f : Inty.Expr), f ∈ fs → ∃ n b, f = Expr.func n b) →
            (∀ (m : Nat),
                (∀ (x : Nat), x ∈ F → x < m) →
                  ∀ (p : Inty.Expr × Scheme),
                    p ∈ List.zip fs ss →
                      HasTypeS S L (C ++ List.map (fun x => PPred.inst (varBlock m a) x) P)
                        (List.map (fun s => Scheme.mono (Scheme.open s m)) ss ++ Γ) R rm Mode.synth (Prod.fst p)
                        (Scheme.open (Prod.snd p) m)) →
              (a = 0 ∧ P = [] ∨ ∀ (j : Nat), j < List.length fs → Expr.writesList j fs = false ∧ Expr.writes j e = false) →
                (Sys.anyScheme S = true ∨ ∀ (s : Scheme), s ∈ ss → Scheme.Simple s) →
                  HasTypeS S L C (ss ++ Γ) R rm md e τ → HasTypeS S L C Γ R rm md (Expr.letrec fs e) τ :=
  @HasTypeS.letrec
example : ∀ {S : Sys} {L : List String} {C : List Pred} {Γ : Ctx} {R : Option Ty} {rm : Mode} {e : Inty.Expr} {τ τ' : Ty},
      HasTypeS S L C Γ R rm Mode.synth e τ → TyEq τ τ' → HasTypeS S L C Γ R rm Mode.synth e τ' :=
  @HasTypeS.conv
example : ∀ {S : Sys} {L : List String} {C : List Pred} {Γ : Ctx} {R : Option Ty} {rm : Mode} {e : Inty.Expr} {τ T : Ty},
      HasTypeS S L C Γ R rm Mode.synth e τ →
        Sys.closed S T → EntailsS S C (Sys.injPred S τ T) → HasTypeS S L C Γ R rm Mode.check e T :=
  @HasTypeS.inj
example : ∀ {S : Sys} {L : List String} {C : List Pred} {Γ : Ctx} {R : Option Ty} {rm : Mode} {e : Inty.Expr} {τ : Ty},
      HasTypeS S L C Γ R rm Mode.synth e τ → HasTypeS S L C Γ R rm Mode.check e Ty.unknown :=
  @HasTypeS.drop
example : ∀ {n : Float}, LitTy (Lit.number n) Ty.number :=
  @LitTy.number
example : ∀ {s : String}, LitTy (Lit.string s) Ty.string :=
  @LitTy.string
example : ∀ {b : Bool}, LitTy (Lit.boolean b) Ty.boolean :=
  @LitTy.boolean
example : LitTy Lit.undefined Ty.undefined :=
  @LitTy.undefined
example : LitTy Lit.null Ty.null :=
  @LitTy.null
example : ∀ {τ : Ty}, UnOpTy UnOp.not τ Ty.boolean :=
  @UnOpTy.not
example : ∀ {τ : Ty}, UnOpTy UnOp.typeof τ Ty.string :=
  @UnOpTy.typeof
example : UnOpTy UnOp.neg Ty.number Ty.number :=
  @UnOpTy.neg
example : ∀ {S : Sys} {C : List Pred} {τ : Ty}, EntailsS S C { cls := Cls.plus, args := [τ] } → BinOpTyS S C BinOp.plus τ τ τ :=
  @BinOpTyS.plus
example : ∀ {S : Sys} {C : List Pred} {op : BinOp}, BinOp.numeric op = true → BinOpTyS S C op Ty.number Ty.number Ty.number :=
  @BinOpTyS.num
example : ∀ {S : Sys} {C : List Pred} {τ : Ty} {op : BinOp},
      BinOp.compare op = true → EntailsS S C { cls := Cls.plus, args := [τ] } → BinOpTyS S C op τ τ Ty.boolean :=
  @BinOpTyS.cmp
example : ∀ {S : Sys} {C : List Pred} {neg : Bool} {τ₁ τ₂ : Ty}, BinOpTyS S C (BinOp.strictEq neg) τ₁ τ₂ Ty.boolean :=
  @BinOpTyS.strictEq
example : ∀ {S : Sys} {C : List Pred} {τ : Ty},
      EntailsS S C { cls := Cls.stringable, args := [τ] } → BinOpTyS S C BinOp.strcat Ty.string τ Ty.string :=
  @BinOpTyS.strcat
example : ∀ {ls : List String} {es : List Inty.Expr} {T : Ty}, ObjCase ls es T T :=
  @ObjCase.self
example : ∀ {ls : List String} {es : List Inty.Expr} {l : String} {t : Tag} {ts : List Tag} {i : Nat} {Ps : List Ty} {P T : Ty},
      Ty.whnf T = Ty.variant (Disc.field l) ts Ps →
        litTag l ls es = some t → firstIdx t ts = some i → Ps[i]? = some P → Ty.tagOf l P = some t → ObjCase ls es T P :=
  @ObjCase.variant
example : ∀ {ls : List String} {es : List Inty.Expr} {T P : Ty} {z : Nothing}, Ty.whnf T = Ty.maybe z P → ObjCase ls es T P :=
  @ObjCase.maybeSelf
example : ∀ {ls : List String} {es : List Inty.Expr} {l : String} {t : Tag} {ts : List Tag} {i : Nat} {Ps : List Ty} {P T : Ty}
      {z : Nothing} {σ : Ty},
      Ty.whnf T = Ty.maybe z σ →
        Ty.whnf σ = Ty.variant (Disc.field l) ts Ps →
          litTag l ls es = some t → firstIdx t ts = some i → Ps[i]? = some P → Ty.tagOf l P = some t → ObjCase ls es T P :=
  @ObjCase.maybeVariant
example : ∀ {l : Lit}, Expr.IsValue (Inty.Expr.lit l) :=
  @Expr.IsValue.lit
example : ∀ {i : Nat}, Expr.IsValue (Expr.var i) :=
  @Expr.IsValue.var
example : ∀ {n : Nat} {body : Inty.Expr}, Expr.IsValue (Expr.func n body) :=
  @Expr.IsValue.func
example : ∀ {n : Nat} {body : Inty.Expr}, Expr.IsValue (Expr.ctor n body) :=
  @Expr.IsValue.ctor
example : ∀ {n : Nat} {body : Inty.Expr}, Expr.IsValue (Expr.funcAsync n body) :=
  @Expr.IsValue.funcAsync
example : ∀ (clock : Nat) (env : Env) (heap : Heap) (l : Lit),
      run clock env heap (Inty.Expr.lit l) = (Result.ok (Lit.eval l), clock, heap) :=
  @run.eq_1
example : ∀ (clock : Nat) (env : Env) (heap : Heap) (i : Nat),
      run clock env heap (Expr.var i) =
        match env[i]? with
        | some ℓ =>
          match heap[ℓ]? with
          | some v => (Result.ok v, clock, heap)
          | none => (Result.stuck Stuck.undefinedVariable, clock, heap)
        | none => (Result.stuck Stuck.undefinedVariable, clock, heap) :=
  @run.eq_2
example : ∀ (clock : Nat) (env : Env) (heap : Heap) (n : Nat) (body : Inty.Expr),
      run clock env heap (Expr.func n body) = (Result.ok (Value.closure env n body), clock, heap) :=
  @run.eq_3
example : ∀ (clock : Nat) (env : Env) (heap : Heap) (n : Nat) (body : Inty.Expr),
      run clock env heap (Expr.ctor n body) = (Result.ok (Value.closure env n body), clock, heap) :=
  @run.eq_4
example : ∀ (clock : Nat) (env : Env) (heap : Heap) (n : Nat) (body : Inty.Expr),
      run clock env heap (Expr.funcAsync n body) = (Result.ok (Value.aclosure env n body), clock, heap) :=
  @run.eq_5
example : ∀ (clock : Nat) (env : Env) (heap : Heap) (e_2 body : Inty.Expr),
      run clock env heap (Expr.await_ e_2 body) = (Result.stuck Stuck.notAsync, clock, heap) :=
  @run.eq_6
example : ∀ (clock : Nat) (env : Env) (heap : Heap) (f : Inty.Expr) (args : List Inty.Expr),
      run clock env heap (Inty.Expr.app f args) =
        bindC (run clock env heap f) fun vf c₁ h₁ =>
          bindArgs (runArgs (min c₁ clock) env h₁ args) fun vs c₂ h₂ => call (min c₂ clock) h₂ vf Value.undefined vs :=
  @run.eq_7
example : ∀ (clock : Nat) (env : Env) (heap : Heap) (r n : Nat) (f : Inty.Expr) (args : List Inty.Expr),
      run clock env heap (Expr.appOpt r n f args) =
        bindC (run clock env heap f) fun vf c₁ h₁ =>
          bindArgs (runArgs (min c₁ clock) env h₁ args) fun vs c₂ h₂ =>
            call (min c₂ clock) h₂ vf Value.undefined (vs ++ List.replicate (n - List.length vs) Value.undefined) :=
  @run.eq_8
example : ∀ (clock : Nat) (env : Env) (heap : Heap) (f : Inty.Expr) (args : List Inty.Expr),
      run clock env heap (Expr.new_ f args) =
        bindC (run clock env heap f) fun vf c₁ h₁ =>
          bindArgs (runArgs (min c₁ clock) env h₁ args) fun vs c₂ h₂ =>
            match call (min c₂ clock) (h₂ ++ [Value.fields []]) (Value.asCtor vf) (Value.obj (List.length h₂)) vs with
            | (Result.ok v, c₃, h₃) =>
              (Result.ok (if Value.isObject v = true then v else Value.obj (List.length h₂)), c₃, h₃)
            | p => p :=
  @run.eq_9
example : ∀ (clock : Nat) (env : Env) (heap : Heap) (mutable : Bool) (ann : Option Scheme) (e₁ e₂ : Inty.Expr),
      run clock env heap (Expr.let_ mutable ann e₁ e₂) =
        bindC (run clock env heap e₁) fun v c₁ h₁ => run (min c₁ clock) (List.length h₁ :: env) (h₁ ++ [v]) e₂ :=
  @run.eq_10
example : ∀ (clock : Nat) (env : Env) (heap : Heap) (i : Nat) (e_2 : Inty.Expr),
      run clock env heap (Expr.assign i e_2) =
        bindC (run clock env heap e_2) fun v c₁ h₁ =>
          match env[i]? with
          | some ℓ =>
            if ℓ < List.length h₁ then (Result.ok v, c₁, List.set h₁ ℓ v)
            else (Result.stuck Stuck.undefinedVariable, c₁, h₁)
          | none => (Result.stuck Stuck.undefinedVariable, c₁, h₁) :=
  @run.eq_11
example : ∀ (clock : Nat) (env : Env) (heap : Heap) (body : Inty.Expr),
      run clock env heap (Expr.letOpt body) = run clock (List.length heap :: env) (heap ++ [Value.undefined]) body :=
  @run.eq_12
example : ∀ (clock : Nat) (env : Env) (heap : Heap) (i : Nat) (e_2 : Inty.Expr),
      run clock env heap (Expr.assignOpt i e_2) =
        bindC (run clock env heap e_2) fun v c₁ h₁ =>
          match env[i]? with
          | some ℓ =>
            if ℓ < List.length h₁ then (Result.ok v, c₁, List.set h₁ ℓ v)
            else (Result.stuck Stuck.undefinedVariable, c₁, h₁)
          | none => (Result.stuck Stuck.undefinedVariable, c₁, h₁) :=
  @run.eq_13
example : ∀ (clock : Nat) (env : Env) (heap : Heap) (c t e_2 : Inty.Expr),
      run clock env heap (Expr.cond c t e_2) =
        bindC (run clock env heap c) fun v c₁ h₁ =>
          if Value.truthy v = true then run (min c₁ clock) env h₁ t else run (min c₁ clock) env h₁ e_2 :=
  @run.eq_14
example : ∀ (clock : Nat) (env : Env) (heap : Heap) (op : UnOp) (e_2 : Inty.Expr),
      run clock env heap (Expr.unop op e_2) = bindC (run clock env heap e_2) fun v c₁ h₁ => (UnOp.eval op v, c₁, h₁) :=
  @run.eq_15
example : ∀ (clock : Nat) (env : Env) (heap : Heap) (op : BinOp) (e₁ e₂ : Inty.Expr),
      run clock env heap (Expr.binop op e₁ e₂) =
        bindC (run clock env heap e₁) fun v₁ c₁ h₁ =>
          bindC (run (min c₁ clock) env h₁ e₂) fun v₂ c₂ h₂ => (BinOp.eval op v₁ v₂, c₂, h₂) :=
  @run.eq_16
example : ∀ (clock : Nat) (env : Env) (heap : Heap) (e_2 : Inty.Expr),
      run clock env heap (Expr.ret e_2) = bindC (run clock env heap e_2) fun v c₁ h₁ => (Result.returned v, c₁, h₁) :=
  @run.eq_17
example : ∀ (clock : Nat) (env : Env) (heap : Heap) (e_2 : Inty.Expr),
      run clock env heap (Expr.throw_ e_2) = bindC (run clock env heap e_2) fun v c₁ h₁ => (Result.thrown v, c₁, h₁) :=
  @run.eq_18
example : ∀ (clock : Nat) (env : Env) (heap : Heap) (e₁ e₂ : Inty.Expr),
      run clock env heap (Expr.seq e₁ e₂) = bindC (run clock env heap e₁) fun x c₁ h₁ => run (min c₁ clock) env h₁ e₂ :=
  @run.eq_19
example : ∀ (clock : Nat) (env : Env) (heap : Heap) (test body : Inty.Expr),
      run clock env heap (Expr.while_ test body) =
        bindC (run clock env heap test) fun v c₁ h₁ =>
          if Value.truthy v = true then
            match run (min c₁ clock) env h₁ body with
            | (Result.ok v, c₂, h₂) =>
              match _h : min c₂ clock with
              | 0 => (Result.timeout, 0, h₂)
              | Nat.succ c => run c env h₂ (Expr.while_ test body)
            | (Result.continued, c₂, h₂) =>
              match _h : min c₂ clock with
              | 0 => (Result.timeout, 0, h₂)
              | Nat.succ c => run c env h₂ (Expr.while_ test body)
            | (Result.broke, c₂, h₂) => (Result.ok Value.undefined, c₂, h₂)
            | p => p
          else (Result.ok Value.undefined, c₁, h₁) :=
  @run.eq_20
example : ∀ (clock : Nat) (env : Env) (heap : Heap), run clock env heap Expr.break_ = (Result.broke, clock, heap) :=
  @run.eq_21
example : ∀ (clock : Nat) (env : Env) (heap : Heap), run clock env heap Expr.continue_ = (Result.continued, clock, heap) :=
  @run.eq_22
example : ∀ (clock : Nat) (env : Env) (heap : Heap) (e₁ e₂ e₃ : Inty.Expr),
      run clock env heap (Expr.unwrap e₁ e₂ e₃) =
        bindC (run clock env heap e₁) fun v c₁ h₁ =>
          if Value.isNothing v = true then run (min c₁ clock) env h₁ e₂
          else run (min c₁ clock) (List.length h₁ :: env) (h₁ ++ [v]) e₃ :=
  @run.eq_23
example : ∀ (clock : Nat) (env : Env) (heap : Heap) (mutable : Bool) (e_2 body : Inty.Expr),
      run clock env heap (Expr.forOf mutable e_2 body) =
        bindC (run clock env heap e_2) fun v c₁ h₁ => ofLoop (min c₁ clock) env h₁ v 0 body :=
  @run.eq_24
example : ∀ (clock : Nat) (env : Env) (heap : Heap) (fs : List Inty.Expr) (e_2 : Inty.Expr),
      run clock env heap (Expr.letrec fs e_2) =
        run clock (recEnv heap (List.length fs) env) (heap ++ List.map (recClosure (recEnv heap (List.length fs) env)) fs)
          e_2 :=
  @run.eq_25
example : ∀ (clock : Nat) (env : Env) (heap : Heap) (e₁ : Inty.Expr) (d : Disc) (t : Tag) (e₂ e₃ : Inty.Expr),
      run clock env heap (Expr.caseTag e₁ d t e₂ e₃) =
        bindC (run clock env heap e₁) fun v c₁ h₁ =>
          bindC
            (match d with
            | Disc.field l => getter (min c₁ clock) h₁ v (Value.read h₁ l v)
            | Disc.typeOf => (Result.ok (Value.string (Value.typeString v)), min c₁ clock, h₁))
            fun w c₂ h₂ =>
            if Value.isTag w t = true then run (min c₂ clock) (List.length h₂ :: env) (h₂ ++ [v]) e₃
            else run (min c₂ clock) (List.length h₂ :: env) (h₂ ++ [v]) e₂ :=
  @run.eq_26
example : ∀ (clock : Nat) (env : Env) (heap : Heap) (body handler : Inty.Expr),
      run clock env heap (Expr.tryCatch body handler) =
        match run clock env heap body with
        | (Result.thrown v, c₁, h₁) => run (min c₁ clock) (List.length h₁ :: env) (h₁ ++ [v]) handler
        | p => p :=
  @run.eq_27
example : ∀ (clock : Nat) (env : Env) (heap : Heap) (body fin : Inty.Expr),
      run clock env heap (Expr.tryFinally body fin) =
        match run clock env heap body with
        | (Result.timeout, c₁, h₁) => (Result.timeout, c₁, h₁)
        | (Result.stuck s, c₁, h₁) => (Result.stuck s, c₁, h₁)
        | (Result.fault f, c₁, h₁) => (Result.fault f, c₁, h₁)
        | (r, c₁, h₁) =>
          match run (min c₁ clock) env h₁ fin with
          | (Result.ok v, c₂, h₂) => (r, c₂, h₂)
          | p => p :=
  @run.eq_28
example : ∀ (clock : Nat) (env : Env) (heap : Heap) (ls : List String) (es : List Inty.Expr) (ks : List FieldKind),
      run clock env heap (Expr.obj ls es ks) =
        bindArgs (runArgs clock env heap es) fun vs c₁ h₁ =>
          (Result.ok (Value.obj (List.length h₁)), c₁, h₁ ++ [objFields ls ks vs]) :=
  @run.eq_29
example : ∀ (clock : Nat) (env : Env) (heap : Heap) (ls : List String) (es : List Inty.Expr) (ks : List ClassKind),
      run clock env heap (Expr.cls ls es ks) =
        bindArgs (runInits clock env heap es ks) fun vs c₁ h₁ =>
          match clsMembers env (Value.obj (List.length h₁)) ls es ks vs with
          | some fs => (Result.ok (Value.obj (List.length h₁)), c₁, h₁ ++ [Value.fields (List.reverse fs)])
          | none => (Result.stuck Stuck.typeMismatch, c₁, h₁) :=
  @run.eq_30
example : ∀ (clock : Nat) (env : Env) (heap : Heap) (e_2 : Inty.Expr) (l : String),
      run clock env heap (Expr.get e_2 l) =
        bindC (run clock env heap e_2) fun vo c₁ h₁ => getter (min c₁ clock) h₁ vo (Value.read h₁ l vo) :=
  @run.eq_31
example : ∀ (clock : Nat) (env : Env) (heap : Heap) (e_2 : Inty.Expr) (l : String),
      run clock env heap (Expr.getOpt e_2 l) =
        bindC (run clock env heap e_2) fun vo c₁ h₁ => getter (min c₁ clock) h₁ vo (Value.readOpt h₁ l vo) :=
  @run.eq_32
example : ∀ (clock : Nat) (env : Env) (heap : Heap) (e_2 : Inty.Expr) (l : String) (v : Inty.Expr),
      run clock env heap (Expr.set e_2 l v) =
        bindC (run clock env heap e_2) fun vo c₁ h₁ =>
          bindC (run (min c₁ clock) env h₁ v) fun vv c₂ h₂ =>
            have p := Value.setProp vo h₂ l vv;
            (Prod.fst p, c₂, Prod.snd p) :=
  @run.eq_33
example : ∀ (clock : Nat) (env : Env) (heap : Heap) (e₁ e₂ : Inty.Expr),
      run clock env heap (Expr.spread e₁ e₂) =
        bindC (run clock env heap e₁) fun v₁ c₁ h₁ =>
          bindFields (own (min c₁ clock) h₁ v₁) fun fs₁ c₂ h₂ =>
            bindC (run (min c₂ clock) env h₂ e₂) fun v₂ c₃ h₃ =>
              bindFields (own (min c₃ clock) h₃ v₂) fun fs₂ c₄ h₄ =>
                (Result.ok (Value.obj (List.length h₄)), c₄, h₄ ++ [Value.fields (fs₂ ++ fs₁)]) :=
  @run.eq_34
example : ∀ (clock : Nat) (env : Env) (heap : Heap) (es : List Inty.Expr),
      run clock env heap (Expr.arr es) =
        bindArgs (runArgs clock env heap es) fun vs c₁ h₁ =>
          (Result.ok (Value.arr (List.length h₁)), c₁, h₁ ++ [Value.items vs]) :=
  @run.eq_35
example : ∀ (clock : Nat) (env : Env) (heap : Heap) (e_2 i : Inty.Expr),
      run clock env heap (Expr.index e_2 i) =
        bindC (run clock env heap e_2) fun vo c₁ h₁ =>
          bindC (run (min c₁ clock) env h₁ i) fun vi c₂ h₂ => getter (min c₂ clock) h₂ vo (Value.index h₂ vo vi) :=
  @run.eq_36
example : ∀ (clock : Nat) (env : Env) (heap : Heap) (e_2 i v : Inty.Expr),
      run clock env heap (Expr.setIndex e_2 i v) =
        bindC (run clock env heap e_2) fun vo c₁ h₁ =>
          bindC (run (min c₁ clock) env h₁ i) fun vi c₂ h₂ =>
            bindC (run (min c₂ clock) env h₂ v) fun vv c₃ h₃ =>
              have p := Value.setIndex vo h₃ vi vv;
              (Prod.fst p, c₃, Prod.snd p) :=
  @run.eq_37
example : ∀ (clock : Nat) (env : Env) (heap : Heap) (e_2 : Inty.Expr) (l : String) (args : List Inty.Expr),
      run clock env heap (Expr.mcall e_2 l args) =
        bindC (run clock env heap e_2) fun vo c₁ h₁ =>
          bindC (getter (min c₁ clock) h₁ vo (Value.read h₁ l vo)) fun vf c₂ h₂ =>
            bindArgs (runArgs (min c₂ clock) env h₂ args) fun vs c₃ h₃ => call (min c₃ clock) h₃ vf vo vs :=
  @run.eq_38
example : ∀ (clock : Nat) (h : Heap) (thisv : Value) (args : List Value) (cenv : List Nat) (n : Nat) (body : Inty.Expr),
      call clock h (Value.closure cenv n body) thisv args =
        callClosure clock h (Value.closure cenv n body) cenv n body thisv args :=
  @call.eq_1
example : ∀ (clock : Nat) (h : Heap) (thisv : Value) (args : List Value) (cenv : List Nat) (n : Nat) (body : Inty.Expr)
      (t : Value),
      call clock h (Value.bound (Value.closure cenv n body) t) thisv args =
        callClosure clock h (Value.closure cenv n body) cenv n body t args :=
  @call.eq_2
example : ∀ (clock : Nat) (h : Heap) (thisv : Value) (args : List Value) (cenv : List Nat) (n : Nat) (body : Inty.Expr),
      call clock h (Value.aclosure cenv n body) thisv args =
        callAsync clock h (Value.aclosure cenv n body) cenv n body thisv args :=
  @call.eq_3
example : ∀ (h : Heap) (thisv : Value) (args : List Value) (k : IterKind),
      call 0 h (Value.prim (Prim.arrIter k)) thisv args = (Result.timeout, 0, h) :=
  @call.eq_4
example : ∀ (h : Heap) (thisv : Value) (k : IterKind) (n ℓ : Nat) (f : Value),
      call (Nat.succ n) h (Value.prim (Prim.arrIter k)) thisv [Value.arr ℓ, f] =
        match h[ℓ]? with
        | some (Value.items vs) =>
          bindArgs (iterLoop k n h f vs []) fun xs c' h' =>
            (Prod.fst (IterKind.finish k xs h'), c', Prod.snd (IterKind.finish k xs h'))
        | x => (Result.stuck Stuck.typeMismatch, n, h) :=
  @call.eq_5
example : ∀ (h : Heap) (thisv : Value) (args : List Value) (k : IterKind) (n : Nat),
      (∀ (ℓ : Nat) (f : Value), args = [Value.arr ℓ, f] → False) →
        call (Nat.succ n) h (Value.prim (Prim.arrIter k)) thisv args = (Result.stuck Stuck.typeMismatch, n, h) :=
  @call.eq_6
example : ∀ (h : Heap) (thisv : Value) (args : List Value) (p : Prim),
      (∀ (k : IterKind), p = Prim.arrIter k → False) → call 0 h (Value.prim p) thisv args = (Result.timeout, 0, h) :=
  @call.eq_7
example : ∀ (h : Heap) (thisv : Value) (args : List Value) (p : Prim) (n : Nat),
      (∀ (k : IterKind), p = Prim.arrIter k → False) →
        call (Nat.succ n) h (Value.prim p) thisv args =
          (Prod.fst (Prim.apply p h thisv args), n, Prod.snd (Prim.apply p h thisv args)) :=
  @call.eq_8
example : ∀ (clock : Nat) (h : Heap) (vf thisv : Value) (args : List Value),
      (∀ (cenv : List Nat) (n : Nat) (body : Inty.Expr), vf = Value.closure cenv n body → False) →
        (∀ (cenv : List Nat) (n : Nat) (body : Inty.Expr) (t : Value),
            vf = Value.bound (Value.closure cenv n body) t → False) →
          (∀ (cenv : List Nat) (n : Nat) (body : Inty.Expr), vf = Value.aclosure cenv n body → False) →
            (∀ (k : IterKind), vf = Value.prim (Prim.arrIter k) → False) →
              (∀ (p : Prim), vf = Value.prim p → False) →
                call clock h vf thisv args = (Result.stuck Stuck.notCallable, clock, h) :=
  @call.eq_9
example : ∀ (h : Heap) (vf : Value) (cenv : Env) (n : Nat) (body : Inty.Expr) (thisv : Value) (args : List Value),
      callClosure 0 h vf cenv n body thisv args =
        if n ≤ List.length args then (Result.timeout, 0, h) else (Result.stuck Stuck.arityMismatch, 0, h) :=
  @callClosure.eq_1
example : ∀ (h : Heap) (vf : Value) (cenv : Env) (n : Nat) (body : Inty.Expr) (thisv : Value) (args : List Value) (n_1 : Nat),
      callClosure (Nat.succ n_1) h vf cenv n body thisv args =
        if n ≤ List.length args then
          have p := run n_1 (callEnv h n cenv) (h ++ List.take n args ++ [vf, thisv]) body;
          (Result.catchReturn (Prod.fst p), Prod.snd p)
        else (Result.stuck Stuck.arityMismatch, Nat.succ n_1, h) :=
  @callClosure.eq_2
example : ∀ (clock : Nat) (h : Heap) (vo v : Value), getter clock h vo (Read.value v) = (Result.ok v, clock, h) :=
  @getter.eq_1
example : ∀ (clock : Nat) (h : Heap) (vo g : Value), getter clock h vo (Read.getter g) = call clock h g vo [] :=
  @getter.eq_2
example : ∀ (clock : Nat) (h : Heap) (vo : Value) (r : Result), getter clock h vo (Read.fail r) = (r, clock, h) :=
  @getter.eq_3
example : ∀ (clock : Nat) (h : Heap) (ℓ : Nat),
      own clock h (Value.obj ℓ) =
        match h[ℓ]? with
        | some (Value.fields fs) =>
          match copyOwn clock h (Value.obj ℓ) (List.reverse (dedupLabels fs)) with
          | (Except.ok cs, c, h') => (Except.ok (List.reverse cs), c, h')
          | p => p
        | x => (Except.error (Result.stuck Stuck.notSpreadable), clock, h) :=
  @own.eq_1
example : ∀ (clock : Nat) (h : Heap) (v : Value),
      (∀ (ℓ : Nat), v = Value.obj ℓ → False) → own clock h v = (Except.error (Result.stuck Stuck.notSpreadable), clock, h) :=
  @own.eq_2
example : ∀ (clock : Nat) (h : Heap) (vo : Value), copyOwn clock h vo [] = (Except.ok [], clock, h) :=
  @copyOwn.eq_1
example : ∀ (clock : Nat) (h : Heap) (vo : Value) (l : String) (m : MemberKind) (snd : Value)
      (fs_2 : List (String × MemberKind × Value)),
      copyOwn clock h vo ((l, m, snd) :: fs_2) =
        if MemberKind.isOwn m = true then
          match getter clock h vo (Value.read h l vo) with
          | (Result.ok v, c₁, h₁) =>
            match copyOwn (min c₁ clock) h₁ vo fs_2 with
            | (Except.ok cs, c, h') => (Except.ok ((l, MemberKind.data, v) :: cs), c, h')
            | p => p
          | (r, c₁, h₁) => (Except.error r, c₁, h₁)
        else copyOwn clock h vo fs_2 :=
  @copyOwn.eq_2
example : ∀ (clock : Nat) (env : Env) (heap : Heap), runArgs clock env heap [] = (Except.ok [], clock, heap) :=
  @runArgs.eq_1
example : ∀ (clock : Nat) (env : Env) (heap : Heap) (e : Inty.Expr) (es : List Inty.Expr),
      runArgs clock env heap (e :: es) =
        match run clock env heap e with
        | (Result.ok v, c₁, h₁) =>
          match runArgs (min c₁ clock) env h₁ es with
          | (Except.ok vs, c₂, h₂) => (Except.ok (v :: vs), c₂, h₂)
          | (Except.error r, c₂, h₂) => (Except.error r, c₂, h₂)
        | (r, c₁, h₁) => (Except.error r, c₁, h₁) :=
  @runArgs.eq_2
example : ∀ (clock : Nat) (env : Env) (heap : Heap) (e : Inty.Expr) (es_2 : List Inty.Expr) (ks_2 : List ClassKind),
      runInits clock env heap (e :: es_2) (ClassKind.data :: ks_2) =
        match run clock env heap e with
        | (Result.ok v, c₁, h₁) =>
          match runInits (min c₁ clock) (List.length h₁ :: env) (h₁ ++ [v]) es_2 ks_2 with
          | (Except.ok vs, c₂, h₂) => (Except.ok (v :: vs), c₂, h₂)
          | (Except.error r, c₂, h₂) => (Except.error r, c₂, h₂)
        | (r, c₁, h₁) => (Except.error r, c₁, h₁) :=
  @runInits.eq_1
example : ∀ (clock : Nat) (env : Env) (heap : Heap) (head : Inty.Expr) (es_2 : List Inty.Expr) (head_1 : ClassKind)
      (ks_2 : List ClassKind),
      (head_1 = ClassKind.data → False) →
        runInits clock env heap (head :: es_2) (head_1 :: ks_2) = runInits clock env heap es_2 ks_2 :=
  @runInits.eq_2
example : ∀ (clock : Nat) (env : Env) (heap : Heap) (es : List Inty.Expr) (ks : List ClassKind),
      (∀ (e : Inty.Expr) (es_1 : List Inty.Expr) (ks_1 : List ClassKind),
          es = e :: es_1 → ks = ClassKind.data :: ks_1 → False) →
        (∀ (head : Inty.Expr) (es_1 : List Inty.Expr) (head_1 : ClassKind) (ks_1 : List ClassKind),
            es = head :: es_1 → ks = head_1 :: ks_1 → False) →
          runInits clock env heap es ks = (Except.ok [], clock, heap) :=
  @runInits.eq_3
example : ∀ (k : IterKind) (clock : Nat) (h : Heap) (f : Value) (acc : List Value),
      iterLoop k clock h f [] acc = (Except.ok (List.reverse acc), clock, h) :=
  @iterLoop.eq_1
example : ∀ (k : IterKind) (clock : Nat) (h : Heap) (f : Value) (acc : List Value) (v : Value) (vs_2 : List Value),
      iterLoop k clock h f (v :: vs_2) acc =
        match call clock h f Value.undefined [v] with
        | (Result.ok w, c₁, h₁) =>
          if IterKind.stops k w = true then (Except.ok [v], c₁, h₁)
          else iterLoop k (min c₁ clock) h₁ f vs_2 (List.reverse (IterKind.keep k v w) ++ acc)
        | (r, c₁, h₁) => (Except.error r, c₁, h₁) :=
  @iterLoop.eq_2
example : ∀ (clock : Nat) (env : Env) (heap : Heap) (v : Value) (i : Nat) (body : Inty.Expr),
      ofLoop clock env heap v i body =
        match Value.elemAt heap v i with
        | some (some x) =>
          match run clock (List.length heap :: env) (heap ++ [x]) body with
          | (Result.ok v_1, c₂, h₂) =>
            match _h : min c₂ clock with
            | 0 => (Result.timeout, 0, h₂)
            | Nat.succ c => ofLoop c env h₂ v (i + 1) body
          | (Result.continued, c₂, h₂) =>
            match _h : min c₂ clock with
            | 0 => (Result.timeout, 0, h₂)
            | Nat.succ c => ofLoop c env h₂ v (i + 1) body
          | (Result.broke, c₂, h₂) => (Result.ok Value.undefined, c₂, h₂)
          | p => p
        | some none => (Result.ok Value.undefined, clock, heap)
        | none => (Result.stuck Stuck.typeMismatch, clock, heap) :=
  @ofLoop.eq_1
example : ∀ (clock : Nat) (env : Env) (heap : Heap) (e_2 body : Inty.Expr),
      runA clock env heap (Expr.await_ e_2 body) =
        bindC (run clock env heap e_2) fun v c₁ h₁ => (Result.awaiting v [Frame.bind body env], c₁, h₁) :=
  @runA.eq_1
example : ∀ (clock : Nat) (env : Env) (heap : Heap) (e₁ e₂ : Inty.Expr),
      runA clock env heap (Expr.seq e₁ e₂) =
        match runA clock env heap e₁ with
        | (Result.ok v, c₁, h₁) => runA (min c₁ clock) env h₁ e₂
        | (Result.awaiting p fs, c₁, h₁) => (Result.awaiting p (fs ++ [Frame.seq e₂ env]), c₁, h₁)
        | p => p :=
  @runA.eq_2
example : ∀ (clock : Nat) (env : Env) (heap : Heap) (test body : Inty.Expr),
      runA clock env heap (Expr.while_ test body) =
        bindC (run clock env heap test) fun v c₁ h₁ =>
          if Value.truthy v = true then
            match runA (min c₁ clock) env h₁ body with
            | (Result.ok v, c₂, h₂) =>
              match _h : min c₂ clock with
              | 0 => (Result.timeout, 0, h₂)
              | Nat.succ c => runA c env h₂ (Expr.while_ test body)
            | (Result.continued, c₂, h₂) =>
              match _h : min c₂ clock with
              | 0 => (Result.timeout, 0, h₂)
              | Nat.succ c => runA c env h₂ (Expr.while_ test body)
            | (Result.broke, c₂, h₂) => (Result.ok Value.undefined, c₂, h₂)
            | (Result.awaiting p fs, c₂, h₂) => (Result.awaiting p (fs ++ [Frame.loop test body env]), c₂, h₂)
            | p => p
          else (Result.ok Value.undefined, c₁, h₁) :=
  @runA.eq_3
example : ∀ (clock : Nat) (env : Env) (heap : Heap) (mutable : Bool) (e_2 body : Inty.Expr),
      runA clock env heap (Expr.forOf mutable e_2 body) =
        bindC (run clock env heap e_2) fun v c₁ h₁ => ofLoopA (min c₁ clock) env h₁ v 0 body :=
  @runA.eq_4
example : ∀ (clock : Nat) (env : Env) (heap : Heap) (body handler : Inty.Expr),
      runA clock env heap (Expr.tryCatch body handler) =
        match runA clock env heap body with
        | (Result.thrown v, c₁, h₁) => runA (min c₁ clock) (List.length h₁ :: env) (h₁ ++ [v]) handler
        | (Result.awaiting p fs, c₁, h₁) => (Result.awaiting p (fs ++ [Frame.catch_ handler env]), c₁, h₁)
        | p => p :=
  @runA.eq_5
example : ∀ (clock : Nat) (env : Env) (heap : Heap) (body fin : Inty.Expr),
      runA clock env heap (Expr.tryFinally body fin) =
        match runA clock env heap body with
        | (Result.timeout, c₁, h₁) => (Result.timeout, c₁, h₁)
        | (Result.stuck s, c₁, h₁) => (Result.stuck s, c₁, h₁)
        | (Result.fault f, c₁, h₁) => (Result.fault f, c₁, h₁)
        | (Result.awaiting p fs, c₁, h₁) => (Result.awaiting p (fs ++ [Frame.finally_ fin env]), c₁, h₁)
        | (r, c₁, h₁) =>
          match run (min c₁ clock) env h₁ fin with
          | (Result.ok v, c₂, h₂) => (r, c₂, h₂)
          | p => p :=
  @runA.eq_6
example : ∀ (clock : Nat) (env : Env) (heap : Heap) (c t e_2 : Inty.Expr),
      runA clock env heap (Expr.cond c t e_2) =
        bindC (run clock env heap c) fun v c₁ h₁ =>
          if Value.truthy v = true then runA (min c₁ clock) env h₁ t else runA (min c₁ clock) env h₁ e_2 :=
  @runA.eq_7
example : ∀ (clock : Nat) (env : Env) (heap : Heap) (mutable : Bool) (ann : Option Scheme) (e₁ e₂ : Inty.Expr),
      runA clock env heap (Expr.let_ mutable ann e₁ e₂) =
        bindC (run clock env heap e₁) fun v c₁ h₁ => runA (min c₁ clock) (List.length h₁ :: env) (h₁ ++ [v]) e₂ :=
  @runA.eq_8
example : ∀ (clock : Nat) (env : Env) (heap : Heap) (body : Inty.Expr),
      runA clock env heap (Expr.letOpt body) = runA clock (List.length heap :: env) (heap ++ [Value.undefined]) body :=
  @runA.eq_9
example : ∀ (clock : Nat) (env : Env) (heap : Heap) (fs : List Inty.Expr) (e_2 : Inty.Expr),
      runA clock env heap (Expr.letrec fs e_2) =
        runA clock (recEnv heap (List.length fs) env) (heap ++ List.map (recClosure (recEnv heap (List.length fs) env)) fs)
          e_2 :=
  @runA.eq_10
example : ∀ (clock : Nat) (env : Env) (heap : Heap) (e₁ e₂ e₃ : Inty.Expr),
      runA clock env heap (Expr.unwrap e₁ e₂ e₃) =
        bindC (run clock env heap e₁) fun v c₁ h₁ =>
          if Value.isNothing v = true then runA (min c₁ clock) env h₁ e₂
          else runA (min c₁ clock) (List.length h₁ :: env) (h₁ ++ [v]) e₃ :=
  @runA.eq_11
example : ∀ (clock : Nat) (env : Env) (heap : Heap) (e₁ : Inty.Expr) (d : Disc) (t : Tag) (e₂ e₃ : Inty.Expr),
      runA clock env heap (Expr.caseTag e₁ d t e₂ e₃) =
        bindC (run clock env heap e₁) fun v c₁ h₁ =>
          bindC
            (match d with
            | Disc.field l => getter (min c₁ clock) h₁ v (Value.read h₁ l v)
            | Disc.typeOf => (Result.ok (Value.string (Value.typeString v)), min c₁ clock, h₁))
            fun w c₂ h₂ =>
            if Value.isTag w t = true then runA (min c₂ clock) (List.length h₂ :: env) (h₂ ++ [v]) e₃
            else runA (min c₂ clock) (List.length h₂ :: env) (h₂ ++ [v]) e₂ :=
  @runA.eq_12
example : ∀ (clock : Nat) (env : Env) (heap : Heap) (e : Inty.Expr),
      (∀ (e_1 body : Inty.Expr), e = Expr.await_ e_1 body → False) →
        (∀ (e₁ e₂ : Inty.Expr), e = Expr.seq e₁ e₂ → False) →
          (∀ (test body : Inty.Expr), e = Expr.while_ test body → False) →
            (∀ (mutable : Bool) (e_1 body : Inty.Expr), e = Expr.forOf mutable e_1 body → False) →
              (∀ (body handler : Inty.Expr), e = Expr.tryCatch body handler → False) →
                (∀ (body fin : Inty.Expr), e = Expr.tryFinally body fin → False) →
                  (∀ (c t e_1 : Inty.Expr), e = Expr.cond c t e_1 → False) →
                    (∀ (mutable : Bool) (ann : Option Scheme) (e₁ e₂ : Inty.Expr),
                        e = Expr.let_ mutable ann e₁ e₂ → False) →
                      (∀ (body : Inty.Expr), e = Expr.letOpt body → False) →
                        (∀ (fs : List Inty.Expr) (e_1 : Inty.Expr), e = Expr.letrec fs e_1 → False) →
                          (∀ (e₁ e₂ e₃ : Inty.Expr), e = Expr.unwrap e₁ e₂ e₃ → False) →
                            (∀ (e₁ : Inty.Expr) (d : Disc) (t : Tag) (e₂ e₃ : Inty.Expr),
                                e = Expr.caseTag e₁ d t e₂ e₃ → False) →
                              runA clock env heap e = run clock env heap e :=
  @runA.eq_13
example : ∀ (clock : Nat) (env : Env) (heap : Heap) (v : Value) (i : Nat) (body : Inty.Expr),
      ofLoopA clock env heap v i body =
        match Value.elemAt heap v i with
        | some (some x) =>
          match runA clock (List.length heap :: env) (heap ++ [x]) body with
          | (Result.ok v_1, c₂, h₂) =>
            match _h : min c₂ clock with
            | 0 => (Result.timeout, 0, h₂)
            | Nat.succ c => ofLoopA c env h₂ v (i + 1) body
          | (Result.continued, c₂, h₂) =>
            match _h : min c₂ clock with
            | 0 => (Result.timeout, 0, h₂)
            | Nat.succ c => ofLoopA c env h₂ v (i + 1) body
          | (Result.broke, c₂, h₂) => (Result.ok Value.undefined, c₂, h₂)
          | (Result.awaiting p fs, c₂, h₂) => (Result.awaiting p (fs ++ [Frame.ofLoop v i body env]), c₂, h₂)
          | p => p
        | some none => (Result.ok Value.undefined, clock, heap)
        | none => (Result.stuck Stuck.typeMismatch, clock, heap) :=
  @ofLoopA.eq_1
example : ∀ (h : Heap) (vf : Value) (cenv : Env) (n : Nat) (body : Inty.Expr) (thisv : Value) (args : List Value),
      callAsync 0 h vf cenv n body thisv args =
        if n ≤ List.length args then (Result.timeout, 0, h) else (Result.stuck Stuck.arityMismatch, 0, h) :=
  @callAsync.eq_1
example : ∀ (h : Heap) (vf : Value) (cenv : Env) (n : Nat) (body : Inty.Expr) (thisv : Value) (args : List Value) (n_1 : Nat),
      callAsync (Nat.succ n_1) h vf cenv n body thisv args =
        if n ≤ List.length args then settleCall (runA n_1 (callEnv h n cenv) (h ++ List.take n args ++ [vf, thisv]) body)
        else (Result.stuck Stuck.arityMismatch, Nat.succ n_1, h) :=
  @callAsync.eq_2
example : ∀ (c : Nat) (h : Heap), settleCall (Result.timeout, c, h) = (Result.timeout, c, h) :=
  @settleCall.eq_1
example : ∀ (s : Stuck) (c : Nat) (h : Heap), settleCall (Result.stuck s, c, h) = (Result.stuck s, c, h) :=
  @settleCall.eq_2
example : ∀ (f : Fault) (c : Nat) (h : Heap), settleCall (Result.fault f, c, h) = (Result.fault f, c, h) :=
  @settleCall.eq_3
example : ∀ (r : Result) (c : Nat) (h : Heap),
      (r = Result.timeout → False) →
        (∀ (s : Stuck), r = Result.stuck s → False) →
          (∀ (f : Fault), r = Result.fault f → False) →
            settleCall (r, c, h) =
              match settle (h ++ [Value.pcell none []]) (List.length h) r with
              | some h' => (Result.ok (Value.prom (List.length h)), c, h')
              | none => (Result.stuck Stuck.typeMismatch, c, h) :=
  @settleCall.eq_4
example : ∀ (h : Heap) (q : Nat) (v : Value), settle h q (Result.ok v) = resolveP h q v :=
  @settle.eq_1
example : ∀ (h : Heap) (q : Nat) (v : Value), settle h q (Result.returned v) = resolveP h q v :=
  @settle.eq_2
example : ∀ (h : Heap) (q : Nat) (v : Value), settle h q (Result.thrown v) = setState h q (false, v) :=
  @settle.eq_3
example : ∀ (h : Heap) (q : Nat) (p : Value) (fs : List (Frame Value)), settle h q (Result.awaiting p fs) = addWaiter h p (fs, q) :=
  @settle.eq_4
example : ∀ (h : Heap) (q : Nat) (x : Result),
      (∀ (v : Value), x = Result.ok v → False) →
        (∀ (v : Value), x = Result.returned v → False) →
          (∀ (v : Value), x = Result.thrown v → False) →
            (∀ (p : Value) (fs : List (Frame Value)), x = Result.awaiting p fs → False) → settle h q x = some h :=
  @settle.eq_5
example : ∀ (h : Heap) (q ℓ : Nat), resolveP h q (Value.prom ℓ) = addWaiter h (Value.prom ℓ) ([], q) :=
  @resolveP.eq_1
example : ∀ (h : Heap) (q : Nat) (v : Value), (∀ (ℓ : Nat), v = Value.prom ℓ → False) → resolveP h q v = setState h q (true, v) :=
  @resolveP.eq_2
example : ∀ (h : Heap) (w : List (Frame Value) × Nat) (ℓ : Nat),
      addWaiter h (Value.prom ℓ) w =
        match h[ℓ]? with
        | some (Value.pcell st ws) => some (List.set h ℓ (Value.pcell st (ws ++ [w])))
        | x => none :=
  @addWaiter.eq_1
example : ∀ (h : Heap) (p : Value) (w : List (Frame Value) × Nat),
      (∀ (ℓ : Nat), p = Value.prom ℓ → False) → addWaiter h p w = none :=
  @addWaiter.eq_2
example : ∀ (h : Heap) (q : Nat) (st : Bool × Value),
      setState h q st =
        match h[q]? with
        | some (Value.pcell none ws) => some (List.set h q (Value.pcell (some st) ws))
        | some (Value.pcell (some val) ws) => some h
        | x => none :=
  @setState.eq_1
example : ∀ (clock : Nat) (h : Heap) (body : Inty.Expr) (env : List Nat) (v : Value),
      Frame.step clock h (Result.ok v) (Frame.bind body env) = runA clock (List.length h :: env) (h ++ [v]) body :=
  @Frame.step.eq_1
example : ∀ (clock : Nat) (h : Heap) (r : Result) (body : Inty.Expr) (env : List Nat),
      (∀ (v : Value), r = Result.ok v → False) → Frame.step clock h r (Frame.bind body env) = (r, clock, h) :=
  @Frame.step.eq_2
example : ∀ (clock : Nat) (h : Heap) (e : Inty.Expr) (env : List Nat) (v : Value),
      Frame.step clock h (Result.ok v) (Frame.seq e env) = runA clock env h e :=
  @Frame.step.eq_3
example : ∀ (clock : Nat) (h : Heap) (r : Result) (e : Inty.Expr) (env : List Nat),
      (∀ (v : Value), r = Result.ok v → False) → Frame.step clock h r (Frame.seq e env) = (r, clock, h) :=
  @Frame.step.eq_4
example : ∀ (h : Heap) (test body : Inty.Expr) (env : List Nat) (v : Value),
      Frame.step 0 h (Result.ok v) (Frame.loop test body env) = (Result.timeout, 0, h) :=
  @Frame.step.eq_5
example : ∀ (h : Heap) (test body : Inty.Expr) (env : List Nat) (v : Value) (n : Nat),
      Frame.step (Nat.succ n) h (Result.ok v) (Frame.loop test body env) = runA n env h (Expr.while_ test body) :=
  @Frame.step.eq_6
example : ∀ (h : Heap) (test body : Inty.Expr) (env : List Nat),
      Frame.step 0 h Result.continued (Frame.loop test body env) = (Result.timeout, 0, h) :=
  @Frame.step.eq_7
example : ∀ (h : Heap) (test body : Inty.Expr) (env : List Nat) (n : Nat),
      Frame.step (Nat.succ n) h Result.continued (Frame.loop test body env) = runA n env h (Expr.while_ test body) :=
  @Frame.step.eq_8
example : ∀ (clock : Nat) (h : Heap) (test body : Inty.Expr) (env : List Nat),
      Frame.step clock h Result.broke (Frame.loop test body env) = (Result.ok Value.undefined, clock, h) :=
  @Frame.step.eq_9
example : ∀ (clock : Nat) (h : Heap) (r : Result) (test body : Inty.Expr) (env : List Nat),
      (∀ (v : Value), r = Result.ok v → False) →
        (r = Result.continued → False) →
          (r = Result.broke → False) → Frame.step clock h r (Frame.loop test body env) = (r, clock, h) :=
  @Frame.step.eq_10
example : ∀ (h : Heap) (v : Value) (i : Nat) (body : Inty.Expr) (env : List Nat) (v_1 : Value),
      Frame.step 0 h (Result.ok v_1) (Frame.ofLoop v i body env) = (Result.timeout, 0, h) :=
  @Frame.step.eq_11
example : ∀ (h : Heap) (v : Value) (i : Nat) (body : Inty.Expr) (env : List Nat) (v_1 : Value) (n : Nat),
      Frame.step (Nat.succ n) h (Result.ok v_1) (Frame.ofLoop v i body env) = ofLoopA n env h v (i + 1) body :=
  @Frame.step.eq_12
example : ∀ (h : Heap) (v : Value) (i : Nat) (body : Inty.Expr) (env : List Nat),
      Frame.step 0 h Result.continued (Frame.ofLoop v i body env) = (Result.timeout, 0, h) :=
  @Frame.step.eq_13
example : ∀ (h : Heap) (v : Value) (i : Nat) (body : Inty.Expr) (env : List Nat) (n : Nat),
      Frame.step (Nat.succ n) h Result.continued (Frame.ofLoop v i body env) = ofLoopA n env h v (i + 1) body :=
  @Frame.step.eq_14
example : ∀ (clock : Nat) (h : Heap) (v : Value) (i : Nat) (body : Inty.Expr) (env : List Nat),
      Frame.step clock h Result.broke (Frame.ofLoop v i body env) = (Result.ok Value.undefined, clock, h) :=
  @Frame.step.eq_15
example : ∀ (clock : Nat) (h : Heap) (r : Result) (v : Value) (i : Nat) (body : Inty.Expr) (env : List Nat),
      (∀ (v : Value), r = Result.ok v → False) →
        (r = Result.continued → False) →
          (r = Result.broke → False) → Frame.step clock h r (Frame.ofLoop v i body env) = (r, clock, h) :=
  @Frame.step.eq_16
example : ∀ (clock : Nat) (h : Heap) (handler : Inty.Expr) (env : List Nat) (v : Value),
      Frame.step clock h (Result.thrown v) (Frame.catch_ handler env) = runA clock (List.length h :: env) (h ++ [v]) handler :=
  @Frame.step.eq_17
example : ∀ (clock : Nat) (h : Heap) (r : Result) (handler : Inty.Expr) (env : List Nat),
      (∀ (v : Value), r = Result.thrown v → False) → Frame.step clock h r (Frame.catch_ handler env) = (r, clock, h) :=
  @Frame.step.eq_18
example : ∀ (clock : Nat) (h : Heap) (fin : Inty.Expr) (env : List Nat),
      Frame.step clock h Result.timeout (Frame.finally_ fin env) = (Result.timeout, clock, h) :=
  @Frame.step.eq_19
example : ∀ (clock : Nat) (h : Heap) (fin : Inty.Expr) (env : List Nat) (s : Stuck),
      Frame.step clock h (Result.stuck s) (Frame.finally_ fin env) = (Result.stuck s, clock, h) :=
  @Frame.step.eq_20
example : ∀ (clock : Nat) (h : Heap) (fin : Inty.Expr) (env : List Nat) (f : Fault),
      Frame.step clock h (Result.fault f) (Frame.finally_ fin env) = (Result.fault f, clock, h) :=
  @Frame.step.eq_21
example : ∀ (clock : Nat) (h : Heap) (r : Result) (fin : Inty.Expr) (env : List Nat),
      (r = Result.timeout → False) →
        (∀ (s : Stuck), r = Result.stuck s → False) →
          (∀ (f : Fault), r = Result.fault f → False) →
            Frame.step clock h r (Frame.finally_ fin env) =
              match run clock env h fin with
              | (Result.ok v, c, h') => (r, c, h')
              | p => p :=
  @Frame.step.eq_22
example : ∀ (clock : Nat) (h : Heap) (r : Result), resume clock h r [] = (r, clock, h) :=
  @resume.eq_1
example : ∀ (clock : Nat) (h : Heap) (r : Result) (f : Frame Value) (fs : List (Frame Value)),
      resume clock h r (f :: fs) =
        match Frame.step clock h r f with
        | (Result.awaiting p fs', c, h') => (Result.awaiting p (fs' ++ fs), c, h')
        | (r', c, h') => resume c h' r' fs :=
  @resume.eq_2
example : ∀ (q c : Nat) (h : Heap), settleJob q (Result.timeout, c, h) = (Result.timeout, c, h) :=
  @settleJob.eq_1
example : ∀ (q : Nat) (s : Stuck) (c : Nat) (h : Heap), settleJob q (Result.stuck s, c, h) = (Result.stuck s, c, h) :=
  @settleJob.eq_2
example : ∀ (q : Nat) (f : Fault) (c : Nat) (h : Heap), settleJob q (Result.fault f, c, h) = (Result.fault f, c, h) :=
  @settleJob.eq_3
example : ∀ (q : Nat) (r : Result) (c : Nat) (h : Heap),
      (r = Result.timeout → False) →
        (∀ (s : Stuck), r = Result.stuck s → False) →
          (∀ (f : Fault), r = Result.fault f → False) →
            settleJob q (r, c, h) =
              match settle h q r with
              | some h' => (Result.ok Value.undefined, c, h')
              | none => (Result.stuck Stuck.typeMismatch, c, h) :=
  @settleJob.eq_4
example : ∀ (clock : Nat) (h : Heap) (ℓ i : Nat),
      runJob clock h ℓ i =
        match h[ℓ]? with
        | some (Value.pcell (some (ok, v)) ws) =>
          match ws[i]? with
          | some (fs, q) =>
            have h₁ := List.set h ℓ (Value.pcell (some (ok, v)) (List.eraseIdx ws i));
            match clock with
            | 0 => some (Result.timeout, 0, h₁)
            | Nat.succ c => some (settleJob q (resume c h₁ (if ok = true then Result.ok v else Result.thrown v) fs))
          | none => none
        | x => none :=
  @runJob.eq_1
example : ∀ (clock : Nat) (h : Heap), runJobs clock h [] = (Result.ok Value.undefined, clock, h) :=
  @runJobs.eq_1
example : ∀ (clock : Nat) (h : Heap) (ℓ i : Nat) (js : List (Nat × Nat)),
      runJobs clock h ((ℓ, i) :: js) =
        match runJob clock h ℓ i with
        | none => runJobs clock h js
        | some (Result.ok v, c, h') => runJobs c h' js
        | some p => p :=
  @runJobs.eq_2
example : ∀ (clock : Nat) (fr : Frame Value) (k : Nat → Heap → Ran) (q : Value) (fs : List (Frame Value)) (c₂ : Nat) (h₂ : Heap),
      loopNextA clock (Result.awaiting q fs, c₂, h₂) fr k = (Result.awaiting q (fs ++ [fr]), c₂, h₂) :=
  @loopNextA.eq_1
example : ∀ (clock : Nat) (p : Ran) (fr : Frame Value) (k : Nat → Heap → Ran),
      (∀ (q : Value) (fs : List (Frame Value)) (c₂ : Nat) (h₂ : Heap), p = (Result.awaiting q fs, c₂, h₂) → False) →
        loopNextA clock p fr k = loopNext clock p k :=
  @loopNextA.eq_2
example : ∀ (inAsync : Bool) (l : Lit), Expr.awaits inAsync (Inty.Expr.lit l) = true :=
  @Expr.awaits.eq_1
example : ∀ (inAsync : Bool) (i : Nat), Expr.awaits inAsync (Expr.var i) = true :=
  @Expr.awaits.eq_2
example : ∀ (inAsync : Bool), Expr.awaits inAsync Expr.break_ = true :=
  @Expr.awaits.eq_3
example : ∀ (inAsync : Bool), Expr.awaits inAsync Expr.continue_ = true :=
  @Expr.awaits.eq_4
example : ∀ (inAsync : Bool) (arity : Nat) (body : Inty.Expr), Expr.awaits inAsync (Expr.func arity body) = Expr.awaits false body :=
  @Expr.awaits.eq_5
example : ∀ (inAsync : Bool) (arity : Nat) (body : Inty.Expr), Expr.awaits inAsync (Expr.ctor arity body) = Expr.awaits false body :=
  @Expr.awaits.eq_6
example : ∀ (inAsync : Bool) (arity : Nat) (body : Inty.Expr),
      Expr.awaits inAsync (Expr.funcAsync arity body) = Expr.awaits true body :=
  @Expr.awaits.eq_7
example : ∀ (inAsync : Bool) (e body : Inty.Expr),
      Expr.awaits inAsync (Expr.await_ e body) = (inAsync && Expr.awaits false e && Expr.awaits inAsync body) :=
  @Expr.awaits.eq_8
example : ∀ (inAsync : Bool) (e₁ e₂ : Inty.Expr),
      Expr.awaits inAsync (Expr.seq e₁ e₂) = (Expr.awaits inAsync e₁ && Expr.awaits inAsync e₂) :=
  @Expr.awaits.eq_9
example : ∀ (inAsync : Bool) (e₁ e₂ : Inty.Expr),
      Expr.awaits inAsync (Expr.tryCatch e₁ e₂) = (Expr.awaits inAsync e₁ && Expr.awaits inAsync e₂) :=
  @Expr.awaits.eq_10
example : ∀ (inAsync : Bool) (body fin : Inty.Expr),
      Expr.awaits inAsync (Expr.tryFinally body fin) = (Expr.awaits inAsync body && Expr.awaits false fin) :=
  @Expr.awaits.eq_11
example : ∀ (inAsync : Bool) (c body : Inty.Expr),
      Expr.awaits inAsync (Expr.while_ c body) = (Expr.awaits false c && Expr.awaits inAsync body) :=
  @Expr.awaits.eq_12
example : ∀ (inAsync mutable : Bool) (c body : Inty.Expr),
      Expr.awaits inAsync (Expr.forOf mutable c body) = (Expr.awaits false c && Expr.awaits inAsync body) :=
  @Expr.awaits.eq_13
example : ∀ (inAsync mutable : Bool) (ann : Option Scheme) (e₁ e₂ : Inty.Expr),
      Expr.awaits inAsync (Expr.let_ mutable ann e₁ e₂) = (Expr.awaits false e₁ && Expr.awaits inAsync e₂) :=
  @Expr.awaits.eq_14
example : ∀ (inAsync : Bool) (c t e : Inty.Expr),
      Expr.awaits inAsync (Expr.cond c t e) = (Expr.awaits false c && Expr.awaits inAsync t && Expr.awaits inAsync e) :=
  @Expr.awaits.eq_15
example : ∀ (inAsync : Bool) (c t e : Inty.Expr),
      Expr.awaits inAsync (Expr.unwrap c t e) = (Expr.awaits false c && Expr.awaits inAsync t && Expr.awaits inAsync e) :=
  @Expr.awaits.eq_16
example : ∀ (inAsync : Bool) (c : Inty.Expr) (d : Disc) (t : Tag) (t_1 e : Inty.Expr),
      Expr.awaits inAsync (Expr.caseTag c d t t_1 e) =
        (Expr.awaits false c && Expr.awaits inAsync t_1 && Expr.awaits inAsync e) :=
  @Expr.awaits.eq_17
example : ∀ (inAsync : Bool) (body : Inty.Expr), Expr.awaits inAsync (Expr.letOpt body) = Expr.awaits inAsync body :=
  @Expr.awaits.eq_18
example : ∀ (inAsync : Bool) (fs : List Inty.Expr) (e : Inty.Expr),
      Expr.awaits inAsync (Expr.letrec fs e) = (Expr.awaitsList fs && Expr.awaits inAsync e) :=
  @Expr.awaits.eq_19
example : ∀ (inAsync : Bool) (f : Inty.Expr) (args : List Inty.Expr),
      Expr.awaits inAsync (Inty.Expr.app f args) = (Expr.awaits false f && Expr.awaitsList args) :=
  @Expr.awaits.eq_20
example : ∀ (inAsync : Bool) (r n : Nat) (f : Inty.Expr) (args : List Inty.Expr),
      Expr.awaits inAsync (Expr.appOpt r n f args) = (Expr.awaits false f && Expr.awaitsList args) :=
  @Expr.awaits.eq_21
example : ∀ (inAsync : Bool) (f : Inty.Expr) (l : String) (args : List Inty.Expr),
      Expr.awaits inAsync (Expr.mcall f l args) = (Expr.awaits false f && Expr.awaitsList args) :=
  @Expr.awaits.eq_22
example : ∀ (inAsync : Bool) (f : Inty.Expr) (args : List Inty.Expr),
      Expr.awaits inAsync (Expr.new_ f args) = (Expr.awaits false f && Expr.awaitsList args) :=
  @Expr.awaits.eq_23
example : ∀ (inAsync : Bool) (i : Nat) (e : Inty.Expr), Expr.awaits inAsync (Expr.assign i e) = Expr.awaits false e :=
  @Expr.awaits.eq_24
example : ∀ (inAsync : Bool) (op : UnOp) (e : Inty.Expr), Expr.awaits inAsync (Expr.unop op e) = Expr.awaits false e :=
  @Expr.awaits.eq_25
example : ∀ (inAsync : Bool) (e : Inty.Expr), Expr.awaits inAsync (Expr.ret e) = Expr.awaits false e :=
  @Expr.awaits.eq_26
example : ∀ (inAsync : Bool) (e : Inty.Expr), Expr.awaits inAsync (Expr.throw_ e) = Expr.awaits false e :=
  @Expr.awaits.eq_27
example : ∀ (inAsync : Bool) (e : Inty.Expr) (l : String), Expr.awaits inAsync (Expr.get e l) = Expr.awaits false e :=
  @Expr.awaits.eq_28
example : ∀ (inAsync : Bool) (e : Inty.Expr) (l : String), Expr.awaits inAsync (Expr.getOpt e l) = Expr.awaits false e :=
  @Expr.awaits.eq_29
example : ∀ (inAsync : Bool) (i : Nat) (e : Inty.Expr), Expr.awaits inAsync (Expr.assignOpt i e) = Expr.awaits false e :=
  @Expr.awaits.eq_30
example : ∀ (inAsync : Bool) (op : BinOp) (e₁ e₂ : Inty.Expr),
      Expr.awaits inAsync (Expr.binop op e₁ e₂) = (Expr.awaits false e₁ && Expr.awaits false e₂) :=
  @Expr.awaits.eq_31
example : ∀ (inAsync : Bool) (e₁ e₂ : Inty.Expr),
      Expr.awaits inAsync (Expr.spread e₁ e₂) = (Expr.awaits false e₁ && Expr.awaits false e₂) :=
  @Expr.awaits.eq_32
example : ∀ (inAsync : Bool) (e₁ e₂ : Inty.Expr),
      Expr.awaits inAsync (Expr.index e₁ e₂) = (Expr.awaits false e₁ && Expr.awaits false e₂) :=
  @Expr.awaits.eq_33
example : ∀ (inAsync : Bool) (e₁ : Inty.Expr) (l : String) (e₂ : Inty.Expr),
      Expr.awaits inAsync (Expr.set e₁ l e₂) = (Expr.awaits false e₁ && Expr.awaits false e₂) :=
  @Expr.awaits.eq_34
example : ∀ (inAsync : Bool) (e i v : Inty.Expr),
      Expr.awaits inAsync (Expr.setIndex e i v) = (Expr.awaits false e && Expr.awaits false i && Expr.awaits false v) :=
  @Expr.awaits.eq_35
example : ∀ (inAsync : Bool) (labels : List String) (es : List Inty.Expr) (kinds : List FieldKind),
      Expr.awaits inAsync (Expr.obj labels es kinds) = Expr.awaitsList es :=
  @Expr.awaits.eq_36
example : ∀ (inAsync : Bool) (es : List Inty.Expr), Expr.awaits inAsync (Expr.arr es) = Expr.awaitsList es :=
  @Expr.awaits.eq_37
example : ∀ (inAsync : Bool) (labels : List String) (es : List Inty.Expr) (kinds : List ClassKind),
      Expr.awaits inAsync (Expr.cls labels es kinds) = Expr.awaitsList es :=
  @Expr.awaits.eq_38
example : Expr.awaitsList [] = true :=
  @Expr.awaitsList.eq_1
example : ∀ (e : Inty.Expr) (es : List Inty.Expr), Expr.awaitsList (e :: es) = (Expr.awaits false e && Expr.awaitsList es) :=
  @Expr.awaitsList.eq_2
example : ∀ (h : Heap) (x ℓ : Nat),
      Value.elemAt h (Value.arr ℓ) x =
        match h[ℓ]? with
        | some (Value.items vs) => some vs[x]?
        | x => none :=
  @Value.elemAt.eq_1
example : ∀ (h : Heap) (x : Nat) (s : String),
      Value.elemAt h (Value.string s) x =
        some (Option.map (fun c => Value.string (String.singleton c)) (String.toList s)[x]?) :=
  @Value.elemAt.eq_2
example : ∀ (h : Heap) (x : Value) (x_1 : Nat),
      (∀ (ℓ : Nat), x = Value.arr ℓ → False) → (∀ (s : String), x = Value.string s → False) → Value.elemAt h x x_1 = none :=
  @Value.elemAt.eq_3
example : ∀ (x : Value), IterKind.stops IterKind.find x = Value.truthy x :=
  @IterKind.stops.eq_1
example : ∀ (x : Value), IterKind.stops IterKind.some x = Value.truthy x :=
  @IterKind.stops.eq_2
example : ∀ (x : Value), IterKind.stops IterKind.every x = !Value.truthy x :=
  @IterKind.stops.eq_3
example : ∀ (x : IterKind) (x_1 : Value),
      (x = IterKind.find → False) →
        (x = IterKind.some → False) → (x = IterKind.every → False) → IterKind.stops x x_1 = false :=
  @IterKind.stops.eq_4
example : ∀ (x x_1 : Value), IterKind.keep IterKind.map x x_1 = [x_1] :=
  @IterKind.keep.eq_1
example : ∀ (x x_1 : Value), IterKind.keep IterKind.filter x x_1 = if Value.truthy x_1 = true then [x] else [] :=
  @IterKind.keep.eq_2
example : ∀ (x : IterKind) (x_1 x_2 : Value),
      (x = IterKind.map → False) → (x = IterKind.filter → False) → IterKind.keep x x_1 x_2 = [] :=
  @IterKind.keep.eq_3
example : ∀ (x : List Value) (x_1 : Heap),
      IterKind.finish IterKind.map x x_1 = (Result.ok (Value.arr (List.length x_1)), x_1 ++ [Value.items x]) :=
  @IterKind.finish.eq_1
example : ∀ (x : List Value) (x_1 : Heap),
      IterKind.finish IterKind.filter x x_1 = (Result.ok (Value.arr (List.length x_1)), x_1 ++ [Value.items x]) :=
  @IterKind.finish.eq_2
example : ∀ (x : List Value) (x_1 : Heap),
      IterKind.finish IterKind.find x x_1 = (Result.ok (Option.getD (List.head? x) Value.undefined), x_1) :=
  @IterKind.finish.eq_3
example : ∀ (x : List Value) (x_1 : Heap), IterKind.finish IterKind.some x x_1 = (Result.ok (Value.boolean !List.isEmpty x), x_1) :=
  @IterKind.finish.eq_4
example : ∀ (x : List Value) (x_1 : Heap),
      IterKind.finish IterKind.every x x_1 = (Result.ok (Value.boolean (List.isEmpty x)), x_1) :=
  @IterKind.finish.eq_5
example : ∀ (x : List Value) (x_1 : Heap), IterKind.finish IterKind.forEach x x_1 = (Result.ok Value.undefined, x_1) :=
  @IterKind.finish.eq_6
example : ∀ (k : Value → Nat → Heap → Ran) (v : Value) (c : Nat) (h : Heap), bindC (Result.ok v, c, h) k = k v c h :=
  @bindC.eq_1
example : ∀ (p : Ran) (k : Value → Nat → Heap → Ran),
      (∀ (v : Value) (c : Nat) (h : Heap), p = (Result.ok v, c, h) → False) → bindC p k = p :=
  @bindC.eq_2
example : ∀ (k : List Value → Nat → Heap → Ran) (vs : List Value) (c : Nat) (h : Heap), bindArgs (Except.ok vs, c, h) k = k vs c h :=
  @bindArgs.eq_1
example : ∀ (k : List Value → Nat → Heap → Ran) (r : Result) (c : Nat) (h : Heap), bindArgs (Except.error r, c, h) k = (r, c, h) :=
  @bindArgs.eq_2
example : ∀ (k : List (String × MemberKind × Value) → Nat → Heap → Ran) (fs : List (String × MemberKind × Value)) (c : Nat)
      (h : Heap), bindFields (Except.ok fs, c, h) k = k fs c h :=
  @bindFields.eq_1
example : ∀ (k : List (String × MemberKind × Value) → Nat → Heap → Ran) (r : Result) (c : Nat) (h : Heap),
      bindFields (Except.error r, c, h) k = (r, c, h) :=
  @bindFields.eq_2
example : ∀ (h : Heap) (n : Nat) (cenv : Env), callEnv h n cenv = List.range' (List.length h) (n + 2) ++ cenv :=
  @callEnv.eq_1
example : ∀ (h : Heap) (k : Nat) (env : Env), recEnv h k env = List.range' (List.length h) k ++ env :=
  @recEnv.eq_1
example : ∀ (env : Env) (n : Nat) (body : Inty.Expr), recClosure env (Expr.func n body) = Value.closure env n body :=
  @recClosure.eq_1
example : ∀ (env : Env) (x : Inty.Expr),
      (∀ (n : Nat) (body : Inty.Expr), x = Expr.func n body → False) → recClosure env x = Value.undefined :=
  @recClosure.eq_2
example : ∀ (clock : Nat) (k : Nat → Heap → Ran) (v : Value) (c₂ : Nat) (h₂ : Heap),
      loopNext clock (Result.ok v, c₂, h₂) k =
        match min c₂ clock with
        | 0 => (Result.timeout, 0, h₂)
        | Nat.succ c => k c h₂ :=
  @loopNext.eq_1
example : ∀ (clock : Nat) (k : Nat → Heap → Ran) (c₂ : Nat) (h₂ : Heap),
      loopNext clock (Result.continued, c₂, h₂) k =
        match min c₂ clock with
        | 0 => (Result.timeout, 0, h₂)
        | Nat.succ c => k c h₂ :=
  @loopNext.eq_2
example : ∀ (clock : Nat) (k : Nat → Heap → Ran) (c₂ : Nat) (h₂ : Heap),
      loopNext clock (Result.broke, c₂, h₂) k = (Result.ok Value.undefined, c₂, h₂) :=
  @loopNext.eq_3
example : ∀ (clock : Nat) (p : Ran) (k : Nat → Heap → Ran),
      (∀ (v : Value) (c₂ : Nat) (h₂ : Heap), p = (Result.ok v, c₂, h₂) → False) →
        (∀ (c₂ : Nat) (h₂ : Heap), p = (Result.continued, c₂, h₂) → False) →
          (∀ (c₂ : Nat) (h₂ : Heap), p = (Result.broke, c₂, h₂) → False) → loopNext clock p k = p :=
  @loopNext.eq_4
example : ∀ (h : Heap) (l : String) (ℓ : Nat),
      Value.read h l (Value.obj ℓ) =
        match h[ℓ]? with
        | some (Value.fields fs) => Option.getD (readMember fs l) (Read.fail (Result.stuck Stuck.propertyNotFound))
        | x => Read.fail (Result.stuck Stuck.notIndexable) :=
  @Value.read.eq_1
example : ∀ (h : Heap) (l : String) (ℓ : Nat),
      Value.read h l (Value.arr ℓ) =
        match h[ℓ]? with
        | some (Value.items vs) =>
          if l = "length" then Read.value (Value.number (Nat.toFloat (List.length vs)))
          else
            match Prim.ofArray l with
            | some p => Read.value (Value.prim p)
            | none => Read.fail (Result.stuck Stuck.propertyNotFound)
        | x => Read.fail (Result.stuck Stuck.notIndexable) :=
  @Value.read.eq_2
example : ∀ (h : Heap) (l s : String),
      Value.read h l (Value.string s) =
        if l = "length" then Read.value (Value.number (Nat.toFloat (String.length s)))
        else
          match Prim.ofString l with
          | some p => Read.value (Value.prim p)
          | none => Read.fail (Result.stuck Stuck.propertyNotFound) :=
  @Value.read.eq_3
example : ∀ (h : Heap) (l : String) (x : Value),
      (∀ (ℓ : Nat), x = Value.obj ℓ → False) →
        (∀ (ℓ : Nat), x = Value.arr ℓ → False) →
          (∀ (s : String), x = Value.string s → False) → Value.read h l x = Read.fail (Result.stuck Stuck.notIndexable) :=
  @Value.read.eq_4
example : ∀ (n : Float), Value.typeString (Value.number n) = "number" :=
  @Value.typeString.eq_1
example : ∀ (s : String), Value.typeString (Value.string s) = "string" :=
  @Value.typeString.eq_2
example : ∀ (b : Bool), Value.typeString (Value.boolean b) = "boolean" :=
  @Value.typeString.eq_3
example : Value.typeString Value.undefined = "undefined" :=
  @Value.typeString.eq_4
example : Value.typeString Value.null = "object" :=
  @Value.typeString.eq_5
example : ∀ (ℓ : Nat), Value.typeString (Value.obj ℓ) = "object" :=
  @Value.typeString.eq_6
example : ∀ (fs : List (String × MemberKind × Value)), Value.typeString (Value.fields fs) = "object" :=
  @Value.typeString.eq_7
example : ∀ (ℓ : Nat), Value.typeString (Value.arr ℓ) = "object" :=
  @Value.typeString.eq_8
example : ∀ (vs : List Value), Value.typeString (Value.items vs) = "object" :=
  @Value.typeString.eq_9
example : ∀ (ℓ : Nat), Value.typeString (Value.prom ℓ) = "object" :=
  @Value.typeString.eq_10
example : ∀ (st : Option (Bool × Value)) (ws : List (List (Frame Value) × Nat)), Value.typeString (Value.pcell st ws) = "object" :=
  @Value.typeString.eq_11
example : ∀ (env : List Nat) (arity : Nat) (body : Inty.Expr), Value.typeString (Value.closure env arity body) = "function" :=
  @Value.typeString.eq_12
example : ∀ (p : Prim), Value.typeString (Value.prim p) = "function" :=
  @Value.typeString.eq_13
example : ∀ (f thisv : Value), Value.typeString (Value.bound f thisv) = "function" :=
  @Value.typeString.eq_14
example : ∀ (env : List Nat) (arity : Nat) (body : Inty.Expr), Value.typeString (Value.aclosure env arity body) = "function" :=
  @Value.typeString.eq_15
example : ∀ (n : Float), Lit.eval (Lit.number n) = Value.number n :=
  @Lit.eval.eq_1
example : ∀ (s : String), Lit.eval (Lit.string s) = Value.string s :=
  @Lit.eval.eq_2
example : ∀ (b : Bool), Lit.eval (Lit.boolean b) = Value.boolean b :=
  @Lit.eval.eq_3
example : Lit.eval Lit.undefined = Value.undefined :=
  @Lit.eval.eq_4
example : Lit.eval Lit.null = Value.null :=
  @Lit.eval.eq_5
example : ∀ (x : Float), Num1.eval Num1.floor x = Float.floor x :=
  @Num1.eval.eq_1
example : ∀ (x : Float), Num1.eval Num1.ceil x = Float.ceil x :=
  @Num1.eval.eq_2
example : ∀ (x : Float),
      Num1.eval Num1.round x =
        if ((if x - Float.floor x ≥ 0.5 then Float.floor x + 1 else Float.floor x) == 0 && decide (x < 0)) = true then -0
        else if x - Float.floor x ≥ 0.5 then Float.floor x + 1 else Float.floor x :=
  @Num1.eval.eq_3
example : ∀ (x : Float), Num1.eval Num1.trunc x = if x < 0 then Float.ceil x else Float.floor x :=
  @Num1.eval.eq_4
example : ∀ (x : Float), Num1.eval Num1.sign x = if x > 0 then 1 else if x < 0 then -1 else x :=
  @Num1.eval.eq_5
example : ∀ (x : Float), Num1.eval Num1.sqrt x = Float.sqrt x :=
  @Num1.eval.eq_6
example : ∀ (x x_1 : Float),
      Num2.eval Num2.max x x_1 =
        if (Float.isNaN x || Float.isNaN x_1) = true then 0 / 0
        else if x > x_1 then x else if x_1 > x then x_1 else if isNegZero x = true then x_1 else x :=
  @Num2.eval.eq_1
example : ∀ (x x_1 : Float),
      Num2.eval Num2.min x x_1 =
        if (Float.isNaN x || Float.isNaN x_1) = true then 0 / 0
        else if x < x_1 then x else if x_1 < x then x_1 else if isNegZero x = true then x else x_1 :=
  @Num2.eval.eq_2
example : ∀ (x : Float), isNegZero x = (x == 0 && decide (1 / x < 0)) :=
  @isNegZero.eq_1
example : ∀ (x : Heap) (x_1 : Value) (n : Float),
      Prim.apply Prim.abs x x_1 [Value.number n] = (Result.ok (Value.number (Float.abs n)), x) :=
  @Prim.apply.eq_1
example : ∀ (x : Heap) (x_1 head : Value),
      (∀ (n : Float), head = Value.number n → False) →
        Prim.apply Prim.abs x x_1 [head] = (Result.stuck Stuck.typeMismatch, x) :=
  @Prim.apply.eq_2
example : ∀ (x : Heap) (x_1 : Value) (op : Num1) (x_5 : Float),
      Prim.apply (Prim.num1 op) x x_1 [Value.number x_5] = (Result.ok (Value.number (Num1.eval op x_5)), x) :=
  @Prim.apply.eq_3
example : ∀ (x : Heap) (x_1 : Value) (op : Num1) (head : Value),
      (∀ (x : Float), head = Value.number x → False) →
        Prim.apply (Prim.num1 op) x x_1 [head] = (Result.stuck Stuck.typeMismatch, x) :=
  @Prim.apply.eq_4
example : ∀ (x : Heap) (x_1 : Value) (op : Num2) (a b : Float),
      Prim.apply (Prim.num2 op) x x_1 [Value.number a, Value.number b] = (Result.ok (Value.number (Num2.eval op a b)), x) :=
  @Prim.apply.eq_5
example : ∀ (x : Heap) (x_1 : Value) (op : Num2) (head head_1 : Value),
      (∀ (a b : Float), head = Value.number a → head_1 = Value.number b → False) →
        Prim.apply (Prim.num2 op) x x_1 [head, head_1] = (Result.stuck Stuck.typeMismatch, x) :=
  @Prim.apply.eq_6
example : ∀ (x : Heap) (x_1 v : Value), Prim.apply Prim.truthy x x_1 [v] = (Result.ok (Value.boolean (Value.truthy v)), x) :=
  @Prim.apply.eq_7
example : ∀ (x : Heap) (x_1 : List Value) (n : Nat) (s : String),
      Prim.apply (Prim.strSlice n) x (Value.string s) x_1 =
        match numberArgs x_1 with
        | some ns =>
          if List.length ns = n ∧ n ≤ 2 then
            (Result.ok (Value.string (String.ofList (sliceOf (String.toList s) (sliceBounds (String.length s) ns)))), x)
          else (Result.stuck Stuck.arityMismatch, x)
        | none => (Result.stuck Stuck.typeMismatch, x) :=
  @Prim.apply.eq_8
example : ∀ (x : Heap) (s : String),
      Prim.apply Prim.toUpperCase x (Value.string s) [] = (Result.ok (Value.string (String.map Char.toUpper s)), x) :=
  @Prim.apply.eq_9
example : ∀ (x : Heap) (s : String) (i : Float),
      Prim.apply Prim.charCodeAt x (Value.string s) [Value.number i] =
        (Result.ok (Value.number (charCodeAtOf (String.toList s) i)), x) :=
  @Prim.apply.eq_10
example : ∀ (x : Heap) (s t : String),
      Prim.apply Prim.strIndexOf x (Value.string s) [Value.string t] =
        (Result.ok (Value.number (indexOfSub (String.toList s) (String.toList t))), x) :=
  @Prim.apply.eq_11
example : ∀ (x : Heap) (x_1 : List Value) (n ℓ : Nat),
      Prim.apply (Prim.arrSlice n) x (Value.arr ℓ) x_1 =
        match x[ℓ]?, numberArgs x_1 with
        | some (Value.items vs), some ns =>
          if List.length ns = n ∧ n ≤ 2 then
            (Result.ok (Value.arr (List.length x)), x ++ [Value.items (sliceOf vs (sliceBounds (List.length vs) ns))])
          else (Result.stuck Stuck.arityMismatch, x)
        | x_2, x_3 => (Result.stuck Stuck.typeMismatch, x) :=
  @Prim.apply.eq_12
example : ∀ (x : Heap) (ℓ ℓ' : Nat),
      Prim.apply Prim.arrConcat x (Value.arr ℓ) [Value.arr ℓ'] =
        match x[ℓ]?, x[ℓ']? with
        | some (Value.items vs), some (Value.items ws) =>
          (Result.ok (Value.arr (List.length x)), x ++ [Value.items (vs ++ ws)])
        | x_1, x_2 => (Result.stuck Stuck.typeMismatch, x) :=
  @Prim.apply.eq_13
example : ∀ (x : Heap) (ℓ : Nat) (v : Value),
      Prim.apply Prim.arrIndexOf x (Value.arr ℓ) [v] =
        match x[ℓ]? with
        | some (Value.items vs) =>
          (Result.ok
              (Value.number
                (match List.findIdx? (fun x => Value.strictEq x v) vs with
                | some i => Nat.toFloat i
                | none => -1)),
            x)
        | x_1 => (Result.stuck Stuck.typeMismatch, x) :=
  @Prim.apply.eq_14
example : ∀ (x : Prim) (x_1 : Heap) (x_2 : Value) (x_3 : List Value),
      (∀ (n : Nat) (s : String), x = Prim.strSlice n → x_2 = Value.string s → False) →
        (∀ (n ℓ : Nat), x = Prim.arrSlice n → x_2 = Value.arr ℓ → False) →
          (∀ (n : Float), x = Prim.abs → x_3 = [Value.number n] → False) →
            (∀ (head : Value), x = Prim.abs → x_3 = [head] → False) →
              (∀ (op : Num1) (x_4 : Float), x = Prim.num1 op → x_3 = [Value.number x_4] → False) →
                (∀ (op : Num1) (head : Value), x = Prim.num1 op → x_3 = [head] → False) →
                  (∀ (op : Num2) (a b : Float), x = Prim.num2 op → x_3 = [Value.number a, Value.number b] → False) →
                    (∀ (op : Num2) (head head_1 : Value), x = Prim.num2 op → x_3 = [head, head_1] → False) →
                      (∀ (v : Value), x = Prim.truthy → x_3 = [v] → False) →
                        (∀ (s : String), x = Prim.toUpperCase → x_2 = Value.string s → x_3 = [] → False) →
                          (∀ (s : String) (i : Float),
                              x = Prim.charCodeAt → x_2 = Value.string s → x_3 = [Value.number i] → False) →
                            (∀ (s t : String),
                                x = Prim.strIndexOf → x_2 = Value.string s → x_3 = [Value.string t] → False) →
                              (∀ (ℓ ℓ' : Nat), x = Prim.arrConcat → x_2 = Value.arr ℓ → x_3 = [Value.arr ℓ'] → False) →
                                (∀ (ℓ : Nat) (v : Value), x = Prim.arrIndexOf → x_2 = Value.arr ℓ → x_3 = [v] → False) →
                                  Prim.apply x x_1 x_2 x_3 = (Result.stuck Stuck.arityMismatch, x_1) :=
  @Prim.apply.eq_15
example : ∀ (x : Value), UnOp.eval UnOp.not x = Result.ok (Value.boolean !Value.truthy x) :=
  @UnOp.eval.eq_1
example : ∀ (x : Value), UnOp.eval UnOp.typeof x = Result.ok (Value.string (Value.typeString x)) :=
  @UnOp.eval.eq_2
example : ∀ (n : Float), UnOp.eval UnOp.neg (Value.number n) = Result.ok (Value.number (-n)) :=
  @UnOp.eval.eq_3
example : ∀ (x : Value), (∀ (n : Float), x = Value.number n → False) → UnOp.eval UnOp.neg x = Result.stuck Stuck.typeMismatch :=
  @UnOp.eval.eq_4
example : ∀ (a b : Float), BinOp.eval BinOp.plus (Value.number a) (Value.number b) = Result.ok (Value.number (a + b)) :=
  @BinOp.eval.eq_1
example : ∀ (a b : String), BinOp.eval BinOp.plus (Value.string a) (Value.string b) = Result.ok (Value.string (a ++ b)) :=
  @BinOp.eval.eq_2
example : ∀ (a b : Float), BinOp.eval BinOp.minus (Value.number a) (Value.number b) = Result.ok (Value.number (a - b)) :=
  @BinOp.eval.eq_3
example : ∀ (a b : Float), BinOp.eval BinOp.times (Value.number a) (Value.number b) = Result.ok (Value.number (a * b)) :=
  @BinOp.eval.eq_4
example : ∀ (a b : Float), BinOp.eval BinOp.div (Value.number a) (Value.number b) = Result.ok (Value.number (a / b)) :=
  @BinOp.eval.eq_5
example : ∀ (a b : Float), BinOp.eval BinOp.mod (Value.number a) (Value.number b) = Result.ok (Value.number (Float.jsRem a b)) :=
  @BinOp.eval.eq_6
example : ∀ (a b : Float), BinOp.eval BinOp.lt (Value.number a) (Value.number b) = Result.ok (Value.boolean (decide (a < b))) :=
  @BinOp.eval.eq_7
example : ∀ (a b : Float), BinOp.eval BinOp.le (Value.number a) (Value.number b) = Result.ok (Value.boolean (decide (a ≤ b))) :=
  @BinOp.eval.eq_8
example : ∀ (a b : Float), BinOp.eval BinOp.gt (Value.number a) (Value.number b) = Result.ok (Value.boolean (decide (b < a))) :=
  @BinOp.eval.eq_9
example : ∀ (a b : Float), BinOp.eval BinOp.ge (Value.number a) (Value.number b) = Result.ok (Value.boolean (decide (b ≤ a))) :=
  @BinOp.eval.eq_10
example : ∀ (a b : String),
      BinOp.eval BinOp.lt (Value.string a) (Value.string b) =
        Result.ok (Value.boolean (unitsLt (String.utf16 a) (String.utf16 b))) :=
  @BinOp.eval.eq_11
example : ∀ (a b : String),
      BinOp.eval BinOp.le (Value.string a) (Value.string b) =
        Result.ok (Value.boolean !unitsLt (String.utf16 b) (String.utf16 a)) :=
  @BinOp.eval.eq_12
example : ∀ (a b : String),
      BinOp.eval BinOp.gt (Value.string a) (Value.string b) =
        Result.ok (Value.boolean (unitsLt (String.utf16 b) (String.utf16 a))) :=
  @BinOp.eval.eq_13
example : ∀ (a b : String),
      BinOp.eval BinOp.ge (Value.string a) (Value.string b) =
        Result.ok (Value.boolean !unitsLt (String.utf16 a) (String.utf16 b)) :=
  @BinOp.eval.eq_14
example : ∀ (x x_1 : Value) (neg : Bool),
      BinOp.eval (BinOp.strictEq neg) x x_1 = Result.ok (Value.boolean (Value.strictEq x x_1 != neg)) :=
  @BinOp.eval.eq_15
example : ∀ (x : Value) (a : String),
      BinOp.eval BinOp.strcat (Value.string a) x =
        match Value.toPrimString x with
        | some s => Result.ok (Value.string (a ++ s))
        | none => Result.stuck Stuck.typeMismatch :=
  @BinOp.eval.eq_16
example : ∀ (x : BinOp) (x_1 x_2 : Value),
      (∀ (neg : Bool), x = BinOp.strictEq neg → False) →
        (∀ (a : String), x = BinOp.strcat → x_1 = Value.string a → False) →
          (∀ (a b : Float), x = BinOp.plus → x_1 = Value.number a → x_2 = Value.number b → False) →
            (∀ (a b : String), x = BinOp.plus → x_1 = Value.string a → x_2 = Value.string b → False) →
              (∀ (a b : Float), x = BinOp.minus → x_1 = Value.number a → x_2 = Value.number b → False) →
                (∀ (a b : Float), x = BinOp.times → x_1 = Value.number a → x_2 = Value.number b → False) →
                  (∀ (a b : Float), x = BinOp.div → x_1 = Value.number a → x_2 = Value.number b → False) →
                    (∀ (a b : Float), x = BinOp.mod → x_1 = Value.number a → x_2 = Value.number b → False) →
                      (∀ (a b : Float), x = BinOp.lt → x_1 = Value.number a → x_2 = Value.number b → False) →
                        (∀ (a b : Float), x = BinOp.le → x_1 = Value.number a → x_2 = Value.number b → False) →
                          (∀ (a b : Float), x = BinOp.gt → x_1 = Value.number a → x_2 = Value.number b → False) →
                            (∀ (a b : Float), x = BinOp.ge → x_1 = Value.number a → x_2 = Value.number b → False) →
                              (∀ (a b : String), x = BinOp.lt → x_1 = Value.string a → x_2 = Value.string b → False) →
                                (∀ (a b : String), x = BinOp.le → x_1 = Value.string a → x_2 = Value.string b → False) →
                                  (∀ (a b : String), x = BinOp.gt → x_1 = Value.string a → x_2 = Value.string b → False) →
                                    (∀ (a b : String), x = BinOp.ge → x_1 = Value.string a → x_2 = Value.string b → False) →
                                      BinOp.eval x x_1 x_2 = Result.stuck Stuck.typeMismatch :=
  @BinOp.eval.eq_17
example : BinOp.numeric BinOp.minus = true :=
  @BinOp.numeric.eq_1
example : BinOp.numeric BinOp.times = true :=
  @BinOp.numeric.eq_2
example : BinOp.numeric BinOp.div = true :=
  @BinOp.numeric.eq_3
example : BinOp.numeric BinOp.mod = true :=
  @BinOp.numeric.eq_4
example : BinOp.numeric BinOp.plus = false :=
  @BinOp.numeric.eq_5
example : BinOp.numeric BinOp.lt = false :=
  @BinOp.numeric.eq_6
example : BinOp.numeric BinOp.le = false :=
  @BinOp.numeric.eq_7
example : BinOp.numeric BinOp.gt = false :=
  @BinOp.numeric.eq_8
example : BinOp.numeric BinOp.ge = false :=
  @BinOp.numeric.eq_9
example : ∀ (negated : Bool), BinOp.numeric (BinOp.strictEq negated) = false :=
  @BinOp.numeric.eq_10
example : BinOp.numeric BinOp.strcat = false :=
  @BinOp.numeric.eq_11
example : BinOp.compare BinOp.lt = true :=
  @BinOp.compare.eq_1
example : BinOp.compare BinOp.le = true :=
  @BinOp.compare.eq_2
example : BinOp.compare BinOp.gt = true :=
  @BinOp.compare.eq_3
example : BinOp.compare BinOp.ge = true :=
  @BinOp.compare.eq_4
example : BinOp.compare BinOp.plus = false :=
  @BinOp.compare.eq_5
example : BinOp.compare BinOp.minus = false :=
  @BinOp.compare.eq_6
example : BinOp.compare BinOp.times = false :=
  @BinOp.compare.eq_7
example : BinOp.compare BinOp.div = false :=
  @BinOp.compare.eq_8
example : BinOp.compare BinOp.mod = false :=
  @BinOp.compare.eq_9
example : ∀ (negated : Bool), BinOp.compare (BinOp.strictEq negated) = false :=
  @BinOp.compare.eq_10
example : BinOp.compare BinOp.strcat = false :=
  @BinOp.compare.eq_11
example : ∀ (n : Float), Value.toPrimString (Value.number n) = some (Float.jsToString n) :=
  @Value.toPrimString.eq_1
example : ∀ (s : String), Value.toPrimString (Value.string s) = some s :=
  @Value.toPrimString.eq_2
example : ∀ (b : Bool), Value.toPrimString (Value.boolean b) = some (if b = true then "true" else "false") :=
  @Value.toPrimString.eq_3
example : Value.toPrimString Value.undefined = some "undefined" :=
  @Value.toPrimString.eq_4
example : Value.toPrimString Value.null = some "null" :=
  @Value.toPrimString.eq_5
example : ∀ (x : Value),
      (∀ (n : Float), x = Value.number n → False) →
        (∀ (s : String), x = Value.string s → False) →
          (∀ (b : Bool), x = Value.boolean b → False) →
            (x = Value.undefined → False) → (x = Value.null → False) → Value.toPrimString x = none :=
  @Value.toPrimString.eq_6
example : ∀ (x : Float),
      Float.jsToString x =
        if Float.isNaN x = true then "NaN"
        else
          if (x == 0) = true then "0"
          else
            have bits := UInt64.toNat (Float.toBits x);
            let neg := bits ≥ 2 ^ 63;
            have sign := if neg then "-" else "";
            have expBits := bits / 2 ^ 52 % 2048;
            have frac := bits % 2 ^ 52;
            if (expBits == 2047) = true then sign ++ "Infinity"
            else
              match if (expBits == 0) = true then (frac, -1074) else (frac + 2 ^ 52, ↑expBits - 1075) with
              | (m, e) =>
                match JsNumber.shortest m e (frac == 0 && decide (expBits > 1)) with
                | (s, n) => sign ++ JsNumber.layout s n :=
  @Float.jsToString.eq_1
example : ∀ (a : Nat) (b : Int) (s : Nat) (t : Int),
      JsNumber.cmp a b s t = compare (a * 2 ^ Int.toNat b * 10 ^ Int.toNat (-t)) (s * 10 ^ Int.toNat t * 2 ^ Int.toNat (-b)) :=
  @JsNumber.cmp.eq_1
example : ∀ (a : Nat) (b t : Int),
      JsNumber.quot a b t = a * 2 ^ Int.toNat b * 10 ^ Int.toNat (-t) / (10 ^ Int.toNat t * 2 ^ Int.toNat (-b)) :=
  @JsNumber.quot.eq_1
example : ∀ (a : Nat) (b x : Int), JsNumber.decExp a b 0 x = x :=
  @JsNumber.decExp.eq_1
example : ∀ (a : Nat) (b x : Int) (fuel : Nat),
      JsNumber.decExp a b (Nat.succ fuel) x =
        if (JsNumber.cmp a b 1 x != Ordering.lt) = true then JsNumber.decExp a b fuel (x + 1)
        else if (JsNumber.cmp a b 1 (x - 1) == Ordering.lt) = true then JsNumber.decExp a b fuel (x - 1) else x :=
  @JsNumber.decExp.eq_2
example : ∀ (m : Nat) (e : Int) (lowerHalf : Bool),
      JsNumber.shortest m e lowerHalf =
        JsNumber.shortest.go (e - 2) (4 * m) (JsNumber.decExp (4 * m) (e - 2) 700 ((e + 53) * 30103 / 100000))
          (fun s t =>
            have above := JsNumber.cmp (if lowerHalf = true then 4 * m - 1 else 4 * m - 2) (e - 2) s t;
            have below := JsNumber.cmp (4 * m + 2) (e - 2) s t;
            (above == Ordering.lt || m % 2 == 0 && above == Ordering.eq) &&
              (below == Ordering.gt || m % 2 == 0 && below == Ordering.eq))
          17 1 :=
  @JsNumber.shortest.eq_1
example : ∀ (b : Int) (x : Nat) (n : Int) (inside : Nat → Int → Bool) (a : Nat),
      JsNumber.shortest.go b x n inside 0 a = (JsNumber.quot x b (n - 17), n) :=
  @JsNumber.shortest.go.eq_1
example : ∀ (b : Int) (x : Nat) (n : Int) (inside : Nat → Int → Bool) (a fuel : Nat),
      JsNumber.shortest.go b x n inside (Nat.succ fuel) a =
        match
          if (JsNumber.cmp x b (JsNumber.quot x b (n - ↑a)) (n - ↑a) == Ordering.eq) = true then
            some (JsNumber.quot x b (n - ↑a))
          else
            match inside (JsNumber.quot x b (n - ↑a)) (n - ↑a), inside (JsNumber.quot x b (n - ↑a) + 1) (n - ↑a) with
            | true, true =>
              match JsNumber.cmp (2 * x) b (2 * JsNumber.quot x b (n - ↑a) + 1) (n - ↑a) with
              | Ordering.lt => some (JsNumber.quot x b (n - ↑a))
              | Ordering.gt => some (JsNumber.quot x b (n - ↑a) + 1)
              | Ordering.eq =>
                some
                  (if (JsNumber.quot x b (n - ↑a) % 2 == 0) = true then JsNumber.quot x b (n - ↑a)
                  else JsNumber.quot x b (n - ↑a) + 1)
            | true, false => some (JsNumber.quot x b (n - ↑a))
            | false, true => some (JsNumber.quot x b (n - ↑a) + 1)
            | false, false => none with
        | some s => if (s == 10 ^ a) = true then (1, n + 1) else (s, n)
        | none => JsNumber.shortest.go b x n inside fuel (a + 1) :=
  @JsNumber.shortest.go.eq_2
example : ∀ (s : Nat) (n : Int),
      JsNumber.layout s n =
        if ↑(String.length (toString s)) ≤ n ∧ n ≤ 21 then
          toString s ++ String.ofList (List.replicate (Int.toNat (n - ↑(String.length (toString s)))) '0')
        else
          if 0 < n ∧ n ≤ 21 then
            String.ofList (List.take (Int.toNat n) (String.toList (toString s))) ++ "." ++
              String.ofList (List.drop (Int.toNat n) (String.toList (toString s)))
          else
            if -6 < n ∧ n ≤ 0 then "0." ++ String.ofList (List.replicate (Int.toNat (-n)) '0') ++ toString s
            else
              have x := n - 1;
              have exp := (if 0 ≤ x then "+" else "-") ++ toString (Int.natAbs x);
              match String.toList (toString s) with
              | [d] => String.ofList [d] ++ "e" ++ exp
              | d :: rest => String.ofList [d] ++ "." ++ String.ofList rest ++ "e" ++ exp
              | [] => "0" :=
  @JsNumber.layout.eq_1
example : ∀ (c : Char),
      Char.utf16 c =
        if Char.toNat c < 65536 then [Char.toNat c]
        else [55296 + (Char.toNat c - 65536) / 1024, 56320 + (Char.toNat c - 65536) % 1024] :=
  @Char.utf16.eq_1
example : ∀ (s : String), String.utf16 s = List.flatMap Char.utf16 (String.toList s) :=
  @String.utf16.eq_1
example : unitsLt [] [] = false :=
  @unitsLt.eq_1
example : ∀ (head : Nat) (tail : List Nat), unitsLt [] (head :: tail) = true :=
  @unitsLt.eq_2
example : ∀ (head : Nat) (tail : List Nat), unitsLt (head :: tail) [] = false :=
  @unitsLt.eq_3
example : ∀ (x_2 : Nat) (xs : List Nat) (y : Nat) (ys : List Nat),
      unitsLt (x_2 :: xs) (y :: ys) = (decide (x_2 < y) || x_2 == y && unitsLt xs ys) :=
  @unitsLt.eq_4
example : ∀ (a b : Float), Value.strictEq (Value.number a) (Value.number b) = (a == b) :=
  @Value.strictEq.eq_1
example : ∀ (a b : String), Value.strictEq (Value.string a) (Value.string b) = (a == b) :=
  @Value.strictEq.eq_2
example : ∀ (a b : Bool), Value.strictEq (Value.boolean a) (Value.boolean b) = (a == b) :=
  @Value.strictEq.eq_3
example : Value.strictEq Value.undefined Value.undefined = true :=
  @Value.strictEq.eq_4
example : Value.strictEq Value.null Value.null = true :=
  @Value.strictEq.eq_5
example : ∀ (a b : Nat), Value.strictEq (Value.obj a) (Value.obj b) = (a == b) :=
  @Value.strictEq.eq_6
example : ∀ (a b : Nat), Value.strictEq (Value.arr a) (Value.arr b) = (a == b) :=
  @Value.strictEq.eq_7
example : ∀ (a b : Nat), Value.strictEq (Value.prom a) (Value.prom b) = (a == b) :=
  @Value.strictEq.eq_8
example : ∀ (x x_1 : Value),
      (∀ (a b : Float), x = Value.number a → x_1 = Value.number b → False) →
        (∀ (a b : String), x = Value.string a → x_1 = Value.string b → False) →
          (∀ (a b : Bool), x = Value.boolean a → x_1 = Value.boolean b → False) →
            (x = Value.undefined → x_1 = Value.undefined → False) →
              (x = Value.null → x_1 = Value.null → False) →
                (∀ (a b : Nat), x = Value.obj a → x_1 = Value.obj b → False) →
                  (∀ (a b : Nat), x = Value.arr a → x_1 = Value.arr b → False) →
                    (∀ (a b : Nat), x = Value.prom a → x_1 = Value.prom b → False) → Value.strictEq x x_1 = false :=
  @Value.strictEq.eq_9
example : ∀ (i : Nat) (l : Lit), Expr.writes i (Inty.Expr.lit l) = false :=
  @Expr.writes.eq_1
example : ∀ (i i_1 : Nat), Expr.writes i (Expr.var i_1) = false :=
  @Expr.writes.eq_2
example : ∀ (i n : Nat) (body : Inty.Expr), Expr.writes i (Expr.func n body) = Expr.writes (i + n + 2) body :=
  @Expr.writes.eq_3
example : ∀ (i : Nat) (f : Inty.Expr) (args : List Inty.Expr),
      Expr.writes i (Inty.Expr.app f args) = (Expr.writes i f || Expr.writesList i args) :=
  @Expr.writes.eq_4
example : ∀ (i r n : Nat) (f : Inty.Expr) (args : List Inty.Expr),
      Expr.writes i (Expr.appOpt r n f args) = (Expr.writes i f || Expr.writesList i args) :=
  @Expr.writes.eq_5
example : ∀ (i : Nat) (mutable : Bool) (ann : Option Scheme) (e₁ e₂ : Inty.Expr),
      Expr.writes i (Expr.let_ mutable ann e₁ e₂) = (Expr.writes i e₁ || Expr.writes (i + 1) e₂) :=
  @Expr.writes.eq_6
example : ∀ (i j : Nat) (e : Inty.Expr), Expr.writes i (Expr.assign j e) = (j == i || Expr.writes i e) :=
  @Expr.writes.eq_7
example : ∀ (i : Nat) (c t e : Inty.Expr),
      Expr.writes i (Expr.cond c t e) = (Expr.writes i c || Expr.writes i t || Expr.writes i e) :=
  @Expr.writes.eq_8
example : ∀ (i : Nat) (op : UnOp) (e : Inty.Expr), Expr.writes i (Expr.unop op e) = Expr.writes i e :=
  @Expr.writes.eq_9
example : ∀ (i : Nat) (e : Inty.Expr), Expr.writes i (Expr.ret e) = Expr.writes i e :=
  @Expr.writes.eq_10
example : ∀ (i : Nat) (e : Inty.Expr), Expr.writes i (Expr.throw_ e) = Expr.writes i e :=
  @Expr.writes.eq_11
example : ∀ (i : Nat) (op : BinOp) (e₁ e₂ : Inty.Expr),
      Expr.writes i (Expr.binop op e₁ e₂) = (Expr.writes i e₁ || Expr.writes i e₂) :=
  @Expr.writes.eq_12
example : ∀ (i : Nat) (e₁ e₂ : Inty.Expr), Expr.writes i (Expr.seq e₁ e₂) = (Expr.writes i e₁ || Expr.writes i e₂) :=
  @Expr.writes.eq_13
example : ∀ (i : Nat) (e₁ e₂ : Inty.Expr), Expr.writes i (Expr.while_ e₁ e₂) = (Expr.writes i e₁ || Expr.writes i e₂) :=
  @Expr.writes.eq_14
example : ∀ (i : Nat) (e₁ e₂ : Inty.Expr), Expr.writes i (Expr.tryFinally e₁ e₂) = (Expr.writes i e₁ || Expr.writes i e₂) :=
  @Expr.writes.eq_15
example : ∀ (i : Nat) (e₁ e₂ : Inty.Expr), Expr.writes i (Expr.spread e₁ e₂) = (Expr.writes i e₁ || Expr.writes i e₂) :=
  @Expr.writes.eq_16
example : ∀ (i : Nat) (e₁ e₂ : Inty.Expr), Expr.writes i (Expr.index e₁ e₂) = (Expr.writes i e₁ || Expr.writes i e₂) :=
  @Expr.writes.eq_17
example : ∀ (i : Nat), Expr.writes i Expr.break_ = false :=
  @Expr.writes.eq_18
example : ∀ (i : Nat), Expr.writes i Expr.continue_ = false :=
  @Expr.writes.eq_19
example : ∀ (i : Nat) (body handler : Inty.Expr),
      Expr.writes i (Expr.tryCatch body handler) = (Expr.writes i body || Expr.writes (i + 1) handler) :=
  @Expr.writes.eq_20
example : ∀ (i : Nat) (labels : List String) (es : List Inty.Expr) (kinds : List FieldKind),
      Expr.writes i (Expr.obj labels es kinds) = Expr.writesList i es :=
  @Expr.writes.eq_21
example : ∀ (i : Nat) (es : List Inty.Expr), Expr.writes i (Expr.arr es) = Expr.writesList i es :=
  @Expr.writes.eq_22
example : ∀ (i : Nat) (e j v : Inty.Expr),
      Expr.writes i (Expr.setIndex e j v) = (Expr.writes i e || Expr.writes i j || Expr.writes i v) :=
  @Expr.writes.eq_23
example : ∀ (i : Nat) (e : Inty.Expr) (l : String), Expr.writes i (Expr.get e l) = Expr.writes i e :=
  @Expr.writes.eq_24
example : ∀ (i : Nat) (e : Inty.Expr) (l : String), Expr.writes i (Expr.getOpt e l) = Expr.writes i e :=
  @Expr.writes.eq_25
example : ∀ (i : Nat) (e : Inty.Expr) (l : String) (v : Inty.Expr),
      Expr.writes i (Expr.set e l v) = (Expr.writes i e || Expr.writes i v) :=
  @Expr.writes.eq_26
example : ∀ (i : Nat) (e : Inty.Expr) (l : String) (args : List Inty.Expr),
      Expr.writes i (Expr.mcall e l args) = (Expr.writes i e || Expr.writesList i args) :=
  @Expr.writes.eq_27
example : ∀ (i : Nat) (e : Inty.Expr) (args : List Inty.Expr),
      Expr.writes i (Expr.new_ e args) = (Expr.writes i e || Expr.writesList i args) :=
  @Expr.writes.eq_28
example : ∀ (i : Nat) (labels : List String) (es : List Inty.Expr) (ks : List ClassKind),
      Expr.writes i (Expr.cls labels es ks) = Expr.writesCls i 0 es ks :=
  @Expr.writes.eq_29
example : ∀ (i n : Nat) (body : Inty.Expr), Expr.writes i (Expr.ctor n body) = Expr.writes (i + n + 2) body :=
  @Expr.writes.eq_30
example : ∀ (i : Nat) (e₁ e₂ e₃ : Inty.Expr),
      Expr.writes i (Expr.unwrap e₁ e₂ e₃) = (Expr.writes i e₁ || Expr.writes i e₂ || Expr.writes (i + 1) e₃) :=
  @Expr.writes.eq_31
example : ∀ (i : Nat) (e₁ : Inty.Expr) (d : Disc) (t : Tag) (e₂ e₃ : Inty.Expr),
      Expr.writes i (Expr.caseTag e₁ d t e₂ e₃) = (Expr.writes i e₁ || Expr.writes (i + 1) e₂ || Expr.writes (i + 1) e₃) :=
  @Expr.writes.eq_32
example : ∀ (i : Nat) (fs : List Inty.Expr) (e : Inty.Expr),
      Expr.writes i (Expr.letrec fs e) = (Expr.writesList (i + List.length fs) fs || Expr.writes (i + List.length fs) e) :=
  @Expr.writes.eq_33
example : ∀ (i : Nat) (mutable : Bool) (e body : Inty.Expr),
      Expr.writes i (Expr.forOf mutable e body) = (Expr.writes i e || Expr.writes (i + 1) body) :=
  @Expr.writes.eq_34
example : ∀ (i : Nat) (body : Inty.Expr), Expr.writes i (Expr.letOpt body) = Expr.writes (i + 1) body :=
  @Expr.writes.eq_35
example : ∀ (i j : Nat) (e : Inty.Expr), Expr.writes i (Expr.assignOpt j e) = (j == i || Expr.writes i e) :=
  @Expr.writes.eq_36
example : ∀ (i n : Nat) (body : Inty.Expr), Expr.writes i (Expr.funcAsync n body) = Expr.writes (i + n + 2) body :=
  @Expr.writes.eq_37
example : ∀ (i : Nat) (e body : Inty.Expr), Expr.writes i (Expr.await_ e body) = (Expr.writes i e || Expr.writes (i + 1) body) :=
  @Expr.writes.eq_38
example : ∀ (i : Nat), Expr.writesList i [] = false :=
  @Expr.writesList.eq_1
example : ∀ (i : Nat) (e : Inty.Expr) (es : List Inty.Expr),
      Expr.writesList i (e :: es) = (Expr.writes i e || Expr.writesList i es) :=
  @Expr.writesList.eq_2
example : ∀ (i x : Nat) (e : Inty.Expr) (es : List Inty.Expr) (ks : List ClassKind),
      Expr.writesCls i x (e :: es) (ClassKind.data :: ks) = (Expr.writes (i + x) e || Expr.writesCls i (x + 1) es ks) :=
  @Expr.writesCls.eq_1
example : ∀ (i x : Nat) (e : Inty.Expr) (es : List Inty.Expr) (head : ClassKind) (ks : List ClassKind),
      (head = ClassKind.data → False) →
        Expr.writesCls i x (e :: es) (head :: ks) = (Expr.writes i e || Expr.writesCls i x es ks) :=
  @Expr.writesCls.eq_2
example : ∀ (i x : Nat) (x_1 : List Inty.Expr) (x_2 : List ClassKind),
      (∀ (e : Inty.Expr) (es : List Inty.Expr) (ks : List ClassKind), x_1 = e :: es → x_2 = ClassKind.data :: ks → False) →
        (∀ (e : Inty.Expr) (es : List Inty.Expr) (head : ClassKind) (ks : List ClassKind),
            x_1 = e :: es → x_2 = head :: ks → False) →
          Expr.writesCls i x x_1 x_2 = false :=
  @Expr.writesCls.eq_3
example : ∀ (ann : Option Scheme) (s : Scheme),
      Annotated ann s =
        ∀ (a : Scheme),
          ann = some a → a = s ∧ Scheme.arity s = 0 ∧ Scheme.preds s = [] ∧ Scheme.ftv s = [] ∧ Scheme.rkeys s = [] :=
  @Annotated.eq_1
example : annMode none = Mode.synth :=
  @annMode.eq_1
example : ∀ (val : Scheme), annMode (some val) = Mode.check :=
  @annMode.eq_2
example : ∀ (S : Sys) (C : List Pred) (p : Pred), EntailsS S C p = (Sys.inst S p ∨ ∃ q, q ∈ C ∧ PredEq p q) :=
  @EntailsS.eq_1
example : ∀ (τ : Ty), Ty.whnf τ = Option.getD (Ty.view τ) τ :=
  @Ty.whnf.eq_1
example : ∀ (T : Ty), Ty.dataFields T [] = some [] :=
  @Ty.dataFields.eq_1
example : ∀ (T : Ty) (l : String) (ls : List String),
      Ty.dataFields T (l :: ls) =
        match Ty.dataField T l, Ty.dataFields T ls with
        | some τ, some τs => some (τ :: τs)
        | x, x_1 => none :=
  @Ty.dataFields.eq_2
example : ∀ (mutables : List Bool) (e : Inty.Expr),
      Expr.scoped mutables e = (Expr.assignsMutable mutables e && Expr.jumpsInLoop false e && Expr.awaits false e) :=
  @Expr.scoped.eq_1
example : ∀ (mutables : List Bool) (l : Lit), Expr.assignsMutable mutables (Inty.Expr.lit l) = true :=
  @Expr.assignsMutable.eq_1
example : ∀ (mutables : List Bool) (i : Nat), Expr.assignsMutable mutables (Expr.var i) = true :=
  @Expr.assignsMutable.eq_2
example : ∀ (mutables : List Bool) (n : Nat) (body : Inty.Expr),
      Expr.assignsMutable mutables (Expr.func n body) =
        Expr.assignsMutable (List.replicate n true ++ false :: false :: mutables) body :=
  @Expr.assignsMutable.eq_3
example : ∀ (mutables : List Bool) (f : Inty.Expr) (args : List Inty.Expr),
      Expr.assignsMutable mutables (Inty.Expr.app f args) =
        (Expr.assignsMutable mutables f && Expr.assignsMutableList mutables args) :=
  @Expr.assignsMutable.eq_4
example : ∀ (mutables : List Bool) (r n : Nat) (f : Inty.Expr) (args : List Inty.Expr),
      Expr.assignsMutable mutables (Expr.appOpt r n f args) =
        (Expr.assignsMutable mutables f && Expr.assignsMutableList mutables args) :=
  @Expr.assignsMutable.eq_5
example : ∀ (mutables : List Bool) (mutable : Bool) (ann : Option Scheme) (e₁ e₂ : Inty.Expr),
      Expr.assignsMutable mutables (Expr.let_ mutable ann e₁ e₂) =
        (Expr.assignsMutable mutables e₁ && Expr.assignsMutable (mutable :: mutables) e₂) :=
  @Expr.assignsMutable.eq_6
example : ∀ (mutables : List Bool) (j : Nat) (e : Inty.Expr),
      Expr.assignsMutable mutables (Expr.assign j e) = (mutables[j]? == some true && Expr.assignsMutable mutables e) :=
  @Expr.assignsMutable.eq_7
example : ∀ (mutables : List Bool) (c t e : Inty.Expr),
      Expr.assignsMutable mutables (Expr.cond c t e) =
        (Expr.assignsMutable mutables c && Expr.assignsMutable mutables t && Expr.assignsMutable mutables e) :=
  @Expr.assignsMutable.eq_8
example : ∀ (mutables : List Bool) (op : UnOp) (e : Inty.Expr),
      Expr.assignsMutable mutables (Expr.unop op e) = Expr.assignsMutable mutables e :=
  @Expr.assignsMutable.eq_9
example : ∀ (mutables : List Bool) (e : Inty.Expr), Expr.assignsMutable mutables (Expr.ret e) = Expr.assignsMutable mutables e :=
  @Expr.assignsMutable.eq_10
example : ∀ (mutables : List Bool) (e : Inty.Expr), Expr.assignsMutable mutables (Expr.throw_ e) = Expr.assignsMutable mutables e :=
  @Expr.assignsMutable.eq_11
example : ∀ (mutables : List Bool) (op : BinOp) (e₁ e₂ : Inty.Expr),
      Expr.assignsMutable mutables (Expr.binop op e₁ e₂) =
        (Expr.assignsMutable mutables e₁ && Expr.assignsMutable mutables e₂) :=
  @Expr.assignsMutable.eq_12
example : ∀ (mutables : List Bool) (e₁ e₂ : Inty.Expr),
      Expr.assignsMutable mutables (Expr.seq e₁ e₂) = (Expr.assignsMutable mutables e₁ && Expr.assignsMutable mutables e₂) :=
  @Expr.assignsMutable.eq_13
example : ∀ (mutables : List Bool) (e₁ e₂ : Inty.Expr),
      Expr.assignsMutable mutables (Expr.while_ e₁ e₂) =
        (Expr.assignsMutable mutables e₁ && Expr.assignsMutable mutables e₂) :=
  @Expr.assignsMutable.eq_14
example : ∀ (mutables : List Bool) (e₁ e₂ : Inty.Expr),
      Expr.assignsMutable mutables (Expr.tryFinally e₁ e₂) =
        (Expr.assignsMutable mutables e₁ && Expr.assignsMutable mutables e₂) :=
  @Expr.assignsMutable.eq_15
example : ∀ (mutables : List Bool) (e₁ e₂ : Inty.Expr),
      Expr.assignsMutable mutables (Expr.spread e₁ e₂) =
        (Expr.assignsMutable mutables e₁ && Expr.assignsMutable mutables e₂) :=
  @Expr.assignsMutable.eq_16
example : ∀ (mutables : List Bool) (e₁ e₂ : Inty.Expr),
      Expr.assignsMutable mutables (Expr.index e₁ e₂) = (Expr.assignsMutable mutables e₁ && Expr.assignsMutable mutables e₂) :=
  @Expr.assignsMutable.eq_17
example : ∀ (mutables : List Bool), Expr.assignsMutable mutables Expr.break_ = true :=
  @Expr.assignsMutable.eq_18
example : ∀ (mutables : List Bool), Expr.assignsMutable mutables Expr.continue_ = true :=
  @Expr.assignsMutable.eq_19
example : ∀ (mutables : List Bool) (body handler : Inty.Expr),
      Expr.assignsMutable mutables (Expr.tryCatch body handler) =
        (Expr.assignsMutable mutables body && Expr.assignsMutable (true :: mutables) handler) :=
  @Expr.assignsMutable.eq_20
example : ∀ (mutables : List Bool) (labels : List String) (es : List Inty.Expr) (kinds : List FieldKind),
      Expr.assignsMutable mutables (Expr.obj labels es kinds) = Expr.assignsMutableList mutables es :=
  @Expr.assignsMutable.eq_21
example : ∀ (mutables : List Bool) (es : List Inty.Expr),
      Expr.assignsMutable mutables (Expr.arr es) = Expr.assignsMutableList mutables es :=
  @Expr.assignsMutable.eq_22
example : ∀ (mutables : List Bool) (e j v : Inty.Expr),
      Expr.assignsMutable mutables (Expr.setIndex e j v) =
        (Expr.assignsMutable mutables e && Expr.assignsMutable mutables j && Expr.assignsMutable mutables v) :=
  @Expr.assignsMutable.eq_23
example : ∀ (mutables : List Bool) (e : Inty.Expr) (l : String),
      Expr.assignsMutable mutables (Expr.get e l) = Expr.assignsMutable mutables e :=
  @Expr.assignsMutable.eq_24
example : ∀ (mutables : List Bool) (e : Inty.Expr) (l : String),
      Expr.assignsMutable mutables (Expr.getOpt e l) = Expr.assignsMutable mutables e :=
  @Expr.assignsMutable.eq_25
example : ∀ (mutables : List Bool) (e : Inty.Expr) (l : String) (v : Inty.Expr),
      Expr.assignsMutable mutables (Expr.set e l v) = (Expr.assignsMutable mutables e && Expr.assignsMutable mutables v) :=
  @Expr.assignsMutable.eq_26
example : ∀ (mutables : List Bool) (e : Inty.Expr) (l : String) (args : List Inty.Expr),
      Expr.assignsMutable mutables (Expr.mcall e l args) =
        (Expr.assignsMutable mutables e && Expr.assignsMutableList mutables args) :=
  @Expr.assignsMutable.eq_27
example : ∀ (mutables : List Bool) (e : Inty.Expr) (args : List Inty.Expr),
      Expr.assignsMutable mutables (Expr.new_ e args) =
        (Expr.assignsMutable mutables e && Expr.assignsMutableList mutables args) :=
  @Expr.assignsMutable.eq_28
example : ∀ (mutables : List Bool) (labels : List String) (es : List Inty.Expr) (ks : List ClassKind),
      Expr.assignsMutable mutables (Expr.cls labels es ks) = Expr.assignsMutableCls mutables 0 es ks :=
  @Expr.assignsMutable.eq_29
example : ∀ (mutables : List Bool) (n : Nat) (body : Inty.Expr),
      Expr.assignsMutable mutables (Expr.ctor n body) =
        Expr.assignsMutable (List.replicate n true ++ false :: false :: mutables) body :=
  @Expr.assignsMutable.eq_30
example : ∀ (mutables : List Bool) (e₁ e₂ e₃ : Inty.Expr),
      Expr.assignsMutable mutables (Expr.unwrap e₁ e₂ e₃) =
        (Expr.assignsMutable mutables e₁ && Expr.assignsMutable mutables e₂ && Expr.assignsMutable (false :: mutables) e₃) :=
  @Expr.assignsMutable.eq_31
example : ∀ (mutables : List Bool) (e₁ : Inty.Expr) (d : Disc) (t : Tag) (e₂ e₃ : Inty.Expr),
      Expr.assignsMutable mutables (Expr.caseTag e₁ d t e₂ e₃) =
        (Expr.assignsMutable mutables e₁ && Expr.assignsMutable (false :: mutables) e₂ &&
          Expr.assignsMutable (false :: mutables) e₃) :=
  @Expr.assignsMutable.eq_32
example : ∀ (mutables : List Bool) (fs : List Inty.Expr) (e : Inty.Expr),
      Expr.assignsMutable mutables (Expr.letrec fs e) =
        (Expr.assignsMutableList (List.replicate (List.length fs) false ++ mutables) fs &&
          Expr.assignsMutable (List.replicate (List.length fs) false ++ mutables) e) :=
  @Expr.assignsMutable.eq_33
example : ∀ (mutables : List Bool) (mutable : Bool) (e body : Inty.Expr),
      Expr.assignsMutable mutables (Expr.forOf mutable e body) =
        (Expr.assignsMutable mutables e && Expr.assignsMutable (mutable :: mutables) body) :=
  @Expr.assignsMutable.eq_34
example : ∀ (mutables : List Bool) (body : Inty.Expr),
      Expr.assignsMutable mutables (Expr.letOpt body) = Expr.assignsMutable (true :: mutables) body :=
  @Expr.assignsMutable.eq_35
example : ∀ (mutables : List Bool) (j : Nat) (e : Inty.Expr),
      Expr.assignsMutable mutables (Expr.assignOpt j e) = (mutables[j]? == some true && Expr.assignsMutable mutables e) :=
  @Expr.assignsMutable.eq_36
example : ∀ (mutables : List Bool) (n : Nat) (body : Inty.Expr),
      Expr.assignsMutable mutables (Expr.funcAsync n body) =
        Expr.assignsMutable (List.replicate n true ++ false :: false :: mutables) body :=
  @Expr.assignsMutable.eq_37
example : ∀ (mutables : List Bool) (e body : Inty.Expr),
      Expr.assignsMutable mutables (Expr.await_ e body) =
        (Expr.assignsMutable mutables e && Expr.assignsMutable (false :: mutables) body) :=
  @Expr.assignsMutable.eq_38
example : ∀ (mutables : List Bool), Expr.assignsMutableList mutables [] = true :=
  @Expr.assignsMutableList.eq_1
example : ∀ (mutables : List Bool) (e : Inty.Expr) (es : List Inty.Expr),
      Expr.assignsMutableList mutables (e :: es) = (Expr.assignsMutable mutables e && Expr.assignsMutableList mutables es) :=
  @Expr.assignsMutableList.eq_2
example : ∀ (mutables : List Bool) (x : Nat) (e : Inty.Expr) (es : List Inty.Expr) (ks : List ClassKind),
      Expr.assignsMutableCls mutables x (e :: es) (ClassKind.data :: ks) =
        (Expr.assignsMutable (List.replicate x false ++ mutables) e && Expr.assignsMutableCls mutables (x + 1) es ks) :=
  @Expr.assignsMutableCls.eq_1
example : ∀ (mutables : List Bool) (x : Nat) (e : Inty.Expr) (es : List Inty.Expr) (head : ClassKind) (ks : List ClassKind),
      (head = ClassKind.data → False) →
        Expr.assignsMutableCls mutables x (e :: es) (head :: ks) =
          (Expr.assignsMutable mutables e && Expr.assignsMutableCls mutables x es ks) :=
  @Expr.assignsMutableCls.eq_2
example : ∀ (mutables : List Bool) (x : Nat) (x_1 : List Inty.Expr) (x_2 : List ClassKind),
      (∀ (e : Inty.Expr) (es : List Inty.Expr) (ks : List ClassKind), x_1 = e :: es → x_2 = ClassKind.data :: ks → False) →
        (∀ (e : Inty.Expr) (es : List Inty.Expr) (head : ClassKind) (ks : List ClassKind),
            x_1 = e :: es → x_2 = head :: ks → False) →
          Expr.assignsMutableCls mutables x x_1 x_2 = true :=
  @Expr.assignsMutableCls.eq_3
example : ∀ (inLoop : Bool) (l : Lit), Expr.jumpsInLoop inLoop (Inty.Expr.lit l) = true :=
  @Expr.jumpsInLoop.eq_1
example : ∀ (inLoop : Bool) (i : Nat), Expr.jumpsInLoop inLoop (Expr.var i) = true :=
  @Expr.jumpsInLoop.eq_2
example : ∀ (inLoop : Bool) (arity : Nat) (body : Inty.Expr),
      Expr.jumpsInLoop inLoop (Expr.func arity body) = Expr.jumpsInLoop false body :=
  @Expr.jumpsInLoop.eq_3
example : ∀ (inLoop : Bool) (f : Inty.Expr) (args : List Inty.Expr),
      Expr.jumpsInLoop inLoop (Inty.Expr.app f args) = (Expr.jumpsInLoop inLoop f && Expr.jumpsInLoopList inLoop args) :=
  @Expr.jumpsInLoop.eq_4
example : ∀ (inLoop : Bool) (r n : Nat) (f : Inty.Expr) (args : List Inty.Expr),
      Expr.jumpsInLoop inLoop (Expr.appOpt r n f args) = (Expr.jumpsInLoop inLoop f && Expr.jumpsInLoopList inLoop args) :=
  @Expr.jumpsInLoop.eq_5
example : ∀ (inLoop mutable : Bool) (ann : Option Scheme) (e₁ e₂ : Inty.Expr),
      Expr.jumpsInLoop inLoop (Expr.let_ mutable ann e₁ e₂) = (Expr.jumpsInLoop inLoop e₁ && Expr.jumpsInLoop inLoop e₂) :=
  @Expr.jumpsInLoop.eq_6
example : ∀ (inLoop : Bool) (op : BinOp) (e₁ e₂ : Inty.Expr),
      Expr.jumpsInLoop inLoop (Expr.binop op e₁ e₂) = (Expr.jumpsInLoop inLoop e₁ && Expr.jumpsInLoop inLoop e₂) :=
  @Expr.jumpsInLoop.eq_7
example : ∀ (inLoop : Bool) (e₁ e₂ : Inty.Expr),
      Expr.jumpsInLoop inLoop (Expr.seq e₁ e₂) = (Expr.jumpsInLoop inLoop e₁ && Expr.jumpsInLoop inLoop e₂) :=
  @Expr.jumpsInLoop.eq_8
example : ∀ (inLoop : Bool) (e₁ e₂ : Inty.Expr),
      Expr.jumpsInLoop inLoop (Expr.tryCatch e₁ e₂) = (Expr.jumpsInLoop inLoop e₁ && Expr.jumpsInLoop inLoop e₂) :=
  @Expr.jumpsInLoop.eq_9
example : ∀ (inLoop : Bool) (e₁ e₂ : Inty.Expr),
      Expr.jumpsInLoop inLoop (Expr.tryFinally e₁ e₂) = (Expr.jumpsInLoop inLoop e₁ && Expr.jumpsInLoop inLoop e₂) :=
  @Expr.jumpsInLoop.eq_10
example : ∀ (inLoop : Bool) (e₁ e₂ : Inty.Expr),
      Expr.jumpsInLoop inLoop (Expr.spread e₁ e₂) = (Expr.jumpsInLoop inLoop e₁ && Expr.jumpsInLoop inLoop e₂) :=
  @Expr.jumpsInLoop.eq_11
example : ∀ (inLoop : Bool) (e₁ e₂ : Inty.Expr),
      Expr.jumpsInLoop inLoop (Expr.index e₁ e₂) = (Expr.jumpsInLoop inLoop e₁ && Expr.jumpsInLoop inLoop e₂) :=
  @Expr.jumpsInLoop.eq_12
example : ∀ (inLoop : Bool) (i : Nat) (e : Inty.Expr), Expr.jumpsInLoop inLoop (Expr.assign i e) = Expr.jumpsInLoop inLoop e :=
  @Expr.jumpsInLoop.eq_13
example : ∀ (inLoop : Bool) (op : UnOp) (e : Inty.Expr), Expr.jumpsInLoop inLoop (Expr.unop op e) = Expr.jumpsInLoop inLoop e :=
  @Expr.jumpsInLoop.eq_14
example : ∀ (inLoop : Bool) (e : Inty.Expr), Expr.jumpsInLoop inLoop (Expr.ret e) = Expr.jumpsInLoop inLoop e :=
  @Expr.jumpsInLoop.eq_15
example : ∀ (inLoop : Bool) (e : Inty.Expr), Expr.jumpsInLoop inLoop (Expr.throw_ e) = Expr.jumpsInLoop inLoop e :=
  @Expr.jumpsInLoop.eq_16
example : ∀ (inLoop : Bool) (c t e : Inty.Expr),
      Expr.jumpsInLoop inLoop (Expr.cond c t e) =
        (Expr.jumpsInLoop inLoop c && Expr.jumpsInLoop inLoop t && Expr.jumpsInLoop inLoop e) :=
  @Expr.jumpsInLoop.eq_17
example : ∀ (inLoop : Bool) (c body : Inty.Expr),
      Expr.jumpsInLoop inLoop (Expr.while_ c body) = (Expr.jumpsInLoop inLoop c && Expr.jumpsInLoop true body) :=
  @Expr.jumpsInLoop.eq_18
example : ∀ (inLoop : Bool), Expr.jumpsInLoop inLoop Expr.break_ = inLoop :=
  @Expr.jumpsInLoop.eq_19
example : ∀ (inLoop : Bool), Expr.jumpsInLoop inLoop Expr.continue_ = inLoop :=
  @Expr.jumpsInLoop.eq_20
example : ∀ (inLoop : Bool) (labels : List String) (es : List Inty.Expr) (kinds : List FieldKind),
      Expr.jumpsInLoop inLoop (Expr.obj labels es kinds) = Expr.jumpsInLoopList inLoop es :=
  @Expr.jumpsInLoop.eq_21
example : ∀ (inLoop : Bool) (es : List Inty.Expr), Expr.jumpsInLoop inLoop (Expr.arr es) = Expr.jumpsInLoopList inLoop es :=
  @Expr.jumpsInLoop.eq_22
example : ∀ (inLoop : Bool) (e i v : Inty.Expr),
      Expr.jumpsInLoop inLoop (Expr.setIndex e i v) =
        (Expr.jumpsInLoop inLoop e && Expr.jumpsInLoop inLoop i && Expr.jumpsInLoop inLoop v) :=
  @Expr.jumpsInLoop.eq_23
example : ∀ (inLoop : Bool) (e : Inty.Expr) (l : String), Expr.jumpsInLoop inLoop (Expr.get e l) = Expr.jumpsInLoop inLoop e :=
  @Expr.jumpsInLoop.eq_24
example : ∀ (inLoop : Bool) (e : Inty.Expr) (l : String), Expr.jumpsInLoop inLoop (Expr.getOpt e l) = Expr.jumpsInLoop inLoop e :=
  @Expr.jumpsInLoop.eq_25
example : ∀ (inLoop : Bool) (e : Inty.Expr) (l : String) (v : Inty.Expr),
      Expr.jumpsInLoop inLoop (Expr.set e l v) = (Expr.jumpsInLoop inLoop e && Expr.jumpsInLoop inLoop v) :=
  @Expr.jumpsInLoop.eq_26
example : ∀ (inLoop : Bool) (e : Inty.Expr) (l : String) (args : List Inty.Expr),
      Expr.jumpsInLoop inLoop (Expr.mcall e l args) = (Expr.jumpsInLoop inLoop e && Expr.jumpsInLoopList inLoop args) :=
  @Expr.jumpsInLoop.eq_27
example : ∀ (inLoop : Bool) (e : Inty.Expr) (args : List Inty.Expr),
      Expr.jumpsInLoop inLoop (Expr.new_ e args) = (Expr.jumpsInLoop inLoop e && Expr.jumpsInLoopList inLoop args) :=
  @Expr.jumpsInLoop.eq_28
example : ∀ (inLoop : Bool) (labels : List String) (es : List Inty.Expr) (kinds : List ClassKind),
      Expr.jumpsInLoop inLoop (Expr.cls labels es kinds) = Expr.jumpsInLoopList false es :=
  @Expr.jumpsInLoop.eq_29
example : ∀ (inLoop : Bool) (arity : Nat) (body : Inty.Expr),
      Expr.jumpsInLoop inLoop (Expr.ctor arity body) = Expr.jumpsInLoop false body :=
  @Expr.jumpsInLoop.eq_30
example : ∀ (inLoop : Bool) (e₁ e₂ e₃ : Inty.Expr),
      Expr.jumpsInLoop inLoop (Expr.unwrap e₁ e₂ e₃) =
        (Expr.jumpsInLoop inLoop e₁ && Expr.jumpsInLoop inLoop e₂ && Expr.jumpsInLoop inLoop e₃) :=
  @Expr.jumpsInLoop.eq_31
example : ∀ (inLoop : Bool) (e₁ : Inty.Expr) (d : Disc) (t : Tag) (e₂ e₃ : Inty.Expr),
      Expr.jumpsInLoop inLoop (Expr.caseTag e₁ d t e₂ e₃) =
        (Expr.jumpsInLoop inLoop e₁ && Expr.jumpsInLoop inLoop e₂ && Expr.jumpsInLoop inLoop e₃) :=
  @Expr.jumpsInLoop.eq_32
example : ∀ (inLoop : Bool) (fs : List Inty.Expr) (e : Inty.Expr),
      Expr.jumpsInLoop inLoop (Expr.letrec fs e) = (Expr.jumpsInLoopList false fs && Expr.jumpsInLoop inLoop e) :=
  @Expr.jumpsInLoop.eq_33
example : ∀ (inLoop mutable : Bool) (e body : Inty.Expr),
      Expr.jumpsInLoop inLoop (Expr.forOf mutable e body) = (Expr.jumpsInLoop inLoop e && Expr.jumpsInLoop true body) :=
  @Expr.jumpsInLoop.eq_34
example : ∀ (inLoop : Bool) (body : Inty.Expr), Expr.jumpsInLoop inLoop (Expr.letOpt body) = Expr.jumpsInLoop inLoop body :=
  @Expr.jumpsInLoop.eq_35
example : ∀ (inLoop : Bool) (i : Nat) (body : Inty.Expr),
      Expr.jumpsInLoop inLoop (Expr.assignOpt i body) = Expr.jumpsInLoop inLoop body :=
  @Expr.jumpsInLoop.eq_36
example : ∀ (inLoop : Bool) (arity : Nat) (body : Inty.Expr),
      Expr.jumpsInLoop inLoop (Expr.funcAsync arity body) = Expr.jumpsInLoop false body :=
  @Expr.jumpsInLoop.eq_37
example : ∀ (inLoop : Bool) (e body : Inty.Expr),
      Expr.jumpsInLoop inLoop (Expr.await_ e body) = (Expr.jumpsInLoop inLoop e && Expr.jumpsInLoop inLoop body) :=
  @Expr.jumpsInLoop.eq_38
example : ∀ (inLoop : Bool), Expr.jumpsInLoopList inLoop [] = true :=
  @Expr.jumpsInLoopList.eq_1
example : ∀ (inLoop : Bool) (e : Inty.Expr) (es : List Inty.Expr),
      Expr.jumpsInLoopList inLoop (e :: es) = (Expr.jumpsInLoop inLoop e && Expr.jumpsInLoopList inLoop es) :=
  @Expr.jumpsInLoopList.eq_2
example : ∀ (a : Float), Value.truthy (Value.number a) = (a != 0 && !Float.isNaN a) :=
  @Value.truthy.eq_1
example : ∀ (a : String), Value.truthy (Value.string a) = !String.isEmpty a :=
  @Value.truthy.eq_2
example : ∀ (a : Bool), Value.truthy (Value.boolean a) = a :=
  @Value.truthy.eq_3
example : Value.truthy Value.undefined = false :=
  @Value.truthy.eq_4
example : Value.truthy Value.null = false :=
  @Value.truthy.eq_5
example : ∀ (a : List Nat) (a_1 : Nat) (a_2 : Inty.Expr), Value.truthy (Value.closure a a_1 a_2) = true :=
  @Value.truthy.eq_6
example : ∀ (a : Prim), Value.truthy (Value.prim a) = true :=
  @Value.truthy.eq_7
example : ∀ (a a_1 : Value), Value.truthy (Value.bound a a_1) = true :=
  @Value.truthy.eq_8
example : ∀ (a : Nat), Value.truthy (Value.obj a) = true :=
  @Value.truthy.eq_9
example : ∀ (a : List (String × MemberKind × Value)), Value.truthy (Value.fields a) = true :=
  @Value.truthy.eq_10
example : ∀ (a : Nat), Value.truthy (Value.arr a) = true :=
  @Value.truthy.eq_11
example : ∀ (a : List Value), Value.truthy (Value.items a) = true :=
  @Value.truthy.eq_12
example : ∀ (a : List Nat) (a_1 : Nat) (a_2 : Inty.Expr), Value.truthy (Value.aclosure a a_1 a_2) = true :=
  @Value.truthy.eq_13
example : ∀ (a : Nat), Value.truthy (Value.prom a) = true :=
  @Value.truthy.eq_14
example : ∀ (a : Option (Bool × Value)) (a_1 : List (List (Frame Value) × Nat)), Value.truthy (Value.pcell a a_1) = true :=
  @Value.truthy.eq_15
#rules HasTypeS 48
#rules LitTy 5
#rules UnOpTy 3
#rules BinOpTyS 5
#rules ObjCase 4
#rules Expr.IsValue 5
#equations run 38
#equations call 9
#equations callClosure 2
#equations getter 3
#equations own 2
#equations copyOwn 2
#equations runArgs 2
#equations runInits 3
#equations iterLoop 2
#equations ofLoop 1
#equations runA 13
#equations ofLoopA 1
#equations callAsync 2
#equations settleCall 4
#equations settle 5
#equations resolveP 2
#equations addWaiter 2
#equations setState 1
#equations Frame.step 22
#equations resume 2
#equations settleJob 4
#equations runJob 1
#equations runJobs 2
#equations loopNextA 2
#equations Expr.awaits 38
#equations Expr.awaitsList 2
#equations Value.elemAt 3
#equations IterKind.stops 4
#equations IterKind.keep 3
#equations IterKind.finish 6
#equations bindC 2
#equations bindArgs 2
#equations bindFields 2
#equations callEnv 1
#equations recEnv 1
#equations recClosure 2
#equations loopNext 4
#equations Value.read 4
#equations Value.typeString 15
#equations Lit.eval 5
#equations Num1.eval 6
#equations Num2.eval 2
#equations isNegZero 1
#equations Prim.apply 15
#equations UnOp.eval 4
#equations BinOp.eval 17
#equations BinOp.numeric 11
#equations BinOp.compare 11
#equations Value.toPrimString 6
#equations Float.jsToString 1
#equations JsNumber.cmp 1
#equations JsNumber.quot 1
#equations JsNumber.decExp 2
#equations JsNumber.shortest 1
#equations JsNumber.shortest.go 2
#equations JsNumber.layout 1
#equations Char.utf16 1
#equations String.utf16 1
#equations unitsLt 4
#equations Value.strictEq 9
#equations Expr.writes 38
#equations Expr.writesList 2
#equations Expr.writesCls 3
#equations Expr.assignsMutable 38
#equations Expr.assignsMutableList 2
#equations Expr.assignsMutableCls 3
#equations Expr.jumpsInLoop 38
#equations Expr.jumpsInLoopList 2
#equations Value.truthy 15
#equations Annotated 1
#equations annMode 2
#equations EntailsS 1
#equations Ty.whnf 1
#equations Ty.dataFields 2
#equations Expr.scoped 1

end Generated

end Inty.Statements
