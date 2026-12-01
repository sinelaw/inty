import Inty.InferSound

/-!
# Builtins

Native functions have types because of what they do, which is what the
semantic typing of `Inty.Soundness` is for: no typing derivation describes
`Math.abs`, but `V` relates it to `number → number` all the same, by its
definition (`Prim.apply`). Programs then run with the builtins in scope:
those inference accepts in the builtins' context never get stuck in their
environment. This is the shape `src/builtins` will take in the model, one
native function at a time, each with its proof.
-/

namespace Inty

/-- A native function isn't a constructor, so its `this` type isn't
`newTarget`; called outside a receiver, it is `undefined`. -/
theorem undefined_ne_newTarget : ¬ TyEq .undefined .newTarget := fun h =>
  nomatch (TyEq.app_iff.mp h).1

/-- `Math.abs : (number) => number`, called with any `this` but `newTarget`. A native call
takes a tick and leaves the heap alone. -/
theorem Prim.abs_sound (k : Nat) (W : World) (θ : Ty) (hθ : ¬ TyEq θ .newTarget) :
    V k W (.fn θ [.number] .number) (.prim .abs) := by
  rw [V_fn]
  refine ⟨⟨rfl, fun h => absurd h hθ⟩, ?_⟩
  intro j _ W' _ h _ args _ hh _ hargs
  cases j with
  | zero => simp only [call]; exact ⟨Nat.le_refl 0, .inl rfl⟩
  | succ j =>
    simp only [call]
    have hargs := hargs j (by omega)
    match args, hargs with
    | [_], hargs =>
      simp only [VList_cons, V_number, VList_nil, and_true] at hargs
      obtain ⟨n, rfl⟩ := hargs
      exact ⟨by simp, .inr ⟨by simp, W', List.prefix_refl _,
        fun _ => hh j (by omega), .inl ⟨_, rfl, fun _ => by simp⟩⟩⟩
    | [], hargs | _ :: _ :: _, hargs => simp at hargs

/-- `Boolean : <a>(a) => boolean`: it takes any value. -/
theorem Prim.truthy_sound (k : Nat) (W : World) (θ τ : Ty) (hθ : ¬ TyEq θ .newTarget) :
    V k W (.fn θ [τ] .boolean) (.prim .truthy) := by
  rw [V_fn]
  refine ⟨⟨rfl, fun h => absurd h hθ⟩, ?_⟩
  intro j _ W' _ h _ args _ hh _ hargs
  cases j with
  | zero => simp only [call]; exact ⟨Nat.le_refl 0, .inl rfl⟩
  | succ j =>
    simp only [call]
    have hargs := hargs j (by omega)
    match args, hargs with
    | [_], _ =>
      exact ⟨by simp, .inr ⟨by simp, W', List.prefix_refl _,
        fun _ => hh j (by omega), .inl ⟨_, rfl, fun _ => by simp⟩⟩⟩
    | [], hargs | _ :: _ :: _, hargs => simp at hargs

/-- `map(xs, f)` with `xs` an array and `f` anything else at all: a tick,
then what the array's cell holds decides. -/
theorem call_arrMap (c : Nat) (h : Heap) (thisv : Value) (ℓ : Nat) (f : Value) :
    call (c + 1) h (.prim .arrMap) thisv [.arr ℓ, f] =
      match h[ℓ]? with
      | some (.items vs) =>
        bindArgs (mapLoop c h f vs []) fun ws c' h' => (.ok (.arr h'.length), c', h' ++ [.items ws])
      | _ => (.stuck .typeMismatch, c, h) := by
  rw [call.eq_def]; rfl

/-- `map`'s loop, with a callback from `a` to `b`, on elements of `a` and
after results of `b`: a value of `b` for each element, or it stops as the
callback did; never stuck, and the heap after is one a larger world
describes. -/
theorem mapLoop_sound {a b : Ty} {f : Value} : ∀ (vs acc : List Value) (c : Nat) (W : World)
    (h : Heap), HeapOK c W h → V c W (.fn .undefined [a] b) f →
    (∀ w ∈ vs, V c W a w) → (∀ w ∈ acc, V c W b w) →
    (mapLoop c h f vs acc).2.1 ≤ c ∧
      ((mapLoop c h f vs acc).1 = .error .timeout ∨
        ∃ W', W <+: W' ∧ HeapOK (mapLoop c h f vs acc).2.1 W' (mapLoop c h f vs acc).2.2 ∧
          ((∃ ws, (mapLoop c h f vs acc).1 = .ok ws ∧
              ∀ w ∈ ws, V (mapLoop c h f vs acc).2.1 W' b w) ∨
            ∃ r, (mapLoop c h f vs acc).1 = .error r ∧ r.Abrupt))
  | [], acc, c, W, h, hH, _, _, hacc => by
    simp only [mapLoop]
    exact ⟨Nat.le_refl _, .inr ⟨W, List.prefix_refl _, hH,
      .inl ⟨_, rfl, fun w hw => hacc w (List.mem_reverse.mp hw)⟩⟩⟩
  | v :: vs, acc, c, W, h, hH, hf, hvs, hacc => by
    have hcall := (V_fn.mp hf).2 c (Nat.le_refl c) W (List.prefix_refl _) h .undefined [v] rfl
      (fun i hi => hH.mono (Nat.le_of_lt hi)) (fun i _ => V_undefined.mpr rfl)
      (fun i hi => by
        simpa [VList_cons, VList_nil] using
          (hvs v (by simp)).mono (Nat.le_of_lt hi) (List.prefix_refl _))
    rw [mapLoop]
    generalize call c h f .undefined [v] = q at hcall ⊢
    obtain ⟨r, c₁, h₁⟩ := q
    obtain ⟨hc₁, hl⟩ := hcall
    simp only at hc₁ hl
    rcases hl with rfl | ⟨hlt, W₁, hW₁, hH₁, hres⟩
    · exact ⟨hc₁, .inl rfl⟩
    · rcases hres with ⟨w, rfl, hw⟩ | hab
      · simp only [Nat.min_eq_left hc₁]
        obtain ⟨hle, ih⟩ := mapLoop_sound vs (w :: acc) c₁ W₁ h₁ (hH₁ hlt)
          (hf.mono (Nat.le_of_lt hlt) hW₁)
          (fun x hx => (hvs x (by simp [hx])).mono (Nat.le_of_lt hlt) hW₁)
          (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx
            · exact hw hlt
            · exact (hacc x hx).mono (Nat.le_of_lt hlt) hW₁)
        refine ⟨Nat.le_trans hle hc₁, ?_⟩
        rcases ih with h' | ⟨W₂, hW₂, rest⟩
        · exact .inl h'
        · exact .inr ⟨W₂, hW₁.trans hW₂, rest⟩
      · cases r
        case ok => simp [Result.Abrupt] at hab
        all_goals exact ⟨hc₁, .inr ⟨W₁, hW₁, hH₁ hlt, .inr ⟨_, rfl, hab⟩⟩⟩

/-- `map : <a, b>(a[], (a) => b) => b[]`: on an array of `a` and a function
from `a` to `b`, a new array of `b`, or it stops as the callback did. -/
theorem Prim.arrMap_sound {a b : Ty} {k : Nat} {W : World} :
    V k W (.fn .undefined [.array a, .fn .undefined [a] b] (.array b)) (.prim .arrMap) := by
  rw [V_fn]
  refine ⟨⟨rfl, fun h => absurd h undefined_ne_newTarget⟩, ?_⟩
  intro j _ W' _ h thisv args _ hh _ hargs
  cases j with
  | zero => rw [call_prim_zero]; exact ⟨Nat.le_refl 0, .inl rfl⟩
  | succ j =>
    have hH := hh j (by omega)
    match args, hargs j (by omega) with
    | [x, f], hxs =>
      simp only [VList_cons, VList_nil, and_true] at hxs
      obtain ⟨hx, hf⟩ := hxs
      rw [V_array] at hx
      obtain ⟨ℓ, τc, rfl, hℓ, hτc⟩ := hx
      obtain ⟨cv, hcv, hsv⟩ := hH.2 ℓ _ hℓ
      obtain ⟨vs, rfl, hvs⟩ := CellV_arr.mp hsv
      rw [call_arrMap, hcv]
      simp only
      obtain ⟨hle, hres⟩ := mapLoop_sound (a := a) (b := b) vs [] j W' h hH hf
        (fun w hw => V.tyEq _ hτc.symm (hvs w hw)) (by simp)
      generalize mapLoop j h f vs [] = q at hle hres ⊢
      obtain ⟨r, c', h'⟩ := q
      simp only at hle hres
      rcases hres with rfl | ⟨W'', hW'', hH'', hout⟩
      · exact ⟨by simp [bindArgs]; omega, .inl rfl⟩
      · rcases hout with ⟨ws, rfl, hws⟩ | ⟨r, rfl, hab⟩
        · have hb : h'.length = W''.length := hH''.1
          have hW₃ := List.prefix_append W'' [Cell.arr b]
          refine ⟨by simp [bindArgs]; omega, .inr ⟨by simp [bindArgs]; omega, W'' ++ [Cell.arr b],
            hW''.trans hW₃, fun _ => ?_, .inl ⟨_, rfl, fun _ => ?_⟩⟩⟩
          · exact hH''.alloc (by simp) (fun i s' v' hs hv' => by
              match i, hs, hv' with
              | 0, hs, hv' =>
                simp at hs hv'; subst hs hv'
                exact CellV_arr.mpr ⟨_, rfl, fun w hw => (hws w hw).mono (Nat.le_refl _) hW₃⟩
              | _ + 1, hs, _ => simp at hs)
          · rw [V_array, hb]
            exact ⟨_, _, rfl, by simp, TyEq.refl _⟩
        · exact ⟨by simp [bindArgs]; omega, .inr ⟨by simp [bindArgs]; omega, W'', hW'', fun _ => hH'',
            .inr hab⟩⟩
    | [], hxs | [_], hxs | _ :: _ :: _ :: _, hxs => simp at hxs

/-- The builtins' types, innermost first: `Boolean` is variable 0,
`Math.abs` variable 1 and `map` (`Array.prototype.map`, as a function of
the array and the callback) variable 2 of a program run with them. Called
outside a receiver, their `this` is `undefined`. -/
def builtinCtx : Ctx :=
  [⟨1, .fn .undefined [.bound 0] .boolean, []⟩, .mono (.fn .undefined [.number] .number),
    ⟨2, .fn .undefined [.app .array [.bound 0], .fn .undefined [.bound 0] (.bound 1)]
      (.app .array [.bound 1]), []⟩]

/-- The builtins' cells, and the variables bound to them. -/
def builtinHeap : Heap := [.prim .truthy, .prim .abs, .prim .arrMap]
def builtinEnv : Env := [0, 1, 2]

/-- The builtins have their types, in the world of their schemes. -/
theorem builtins_sound (k : Nat) :
    G (builtinCtx.map .scheme) builtinCtx builtinEnv ∧
      HeapOK k (builtinCtx.map .scheme) builtinHeap := by
  refine ⟨by simp [G, builtinCtx, builtinEnv], rfl, fun ℓ s hs => ?_⟩
  match ℓ, hs with
  | 0, hs =>
    simp [builtinCtx] at hs; subst hs
    exact ⟨_, rfl, fun τs _ _ => by
      simpa [Scheme.inst, PTy.inst] using Prim.truthy_sound k _ _ _ undefined_ne_newTarget⟩
  | 1, hs =>
    simp [builtinCtx] at hs; subst hs
    exact ⟨_, rfl, SchemeV.mono_iff.mpr (Prim.abs_sound k _ _ undefined_ne_newTarget)⟩
  | 2, hs =>
    simp [builtinCtx] at hs; subst hs
    exact ⟨_, rfl, fun τs hl _ => by
      match τs, hl with
      | [a, b], _ => simpa [Scheme.inst, PTy.inst] using Prim.arrMap_sound (a := a) (b := b)⟩
  | _ + 3, hs => simp [builtinCtx] at hs

/-- A program well typed in the builtins' context never gets stuck in their
environment, whatever the clock. -/
theorem never_stuck_with_builtins (h : HasType L C builtinCtx none rm md e τ) (hC : HoldsOrVar C)
    (clock : Nat) (s : Stuck) : eval clock builtinEnv builtinHeap e ≠ .stuck s :=
  Safe.not_stuck (run_sound L e h.toWide hC.toW (builtins_sound clock).1 (builtins_sound clock).2)

/-- A program inference accepts with the builtins never gets stuck with them. -/
theorem inferIn_builtins_never_stuck {L : List String} {e : Expr} {τ : Ty}
    (h : inferIn L builtinCtx e = some τ) (clock : Nat) (s : Stuck) :
    eval clock builtinEnv builtinHeap e ≠ .stuck s := by
  obtain ⟨C, hC, ht⟩ := inferIn_sound rfl h
  exact never_stuck_with_builtins ht hC clock s

end Inty
