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

/-- `Math.floor` and the others of one number: `(number) => number`. -/
theorem Prim.num1_sound (op : Num1) (k : Nat) (W : World) (θ : Ty) (hθ : ¬ TyEq θ .newTarget) :
    V k W (.fn θ [.number] .number) (.prim (.num1 op)) := by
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

/-- `Math.max` and `Math.min`: `(number, number) => number`. -/
theorem Prim.num2_sound (op : Num2) (k : Nat) (W : World) (θ : Ty) (hθ : ¬ TyEq θ .newTarget) :
    V k W (.fn θ [.number, .number] .number) (.prim (.num2 op)) := by
  rw [V_fn]
  refine ⟨⟨rfl, fun h => absurd h hθ⟩, ?_⟩
  intro j _ W' _ h _ args _ hh _ hargs
  cases j with
  | zero => simp only [call]; exact ⟨Nat.le_refl 0, .inl rfl⟩
  | succ j =>
    simp only [call]
    have hargs := hargs j (by omega)
    match args, hargs with
    | [_, _], hargs =>
      simp only [VList_cons, V_number, VList_nil, and_true] at hargs
      obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := hargs
      exact ⟨by simp, .inr ⟨by simp, W', List.prefix_refl _,
        fun _ => hh j (by omega), .inl ⟨_, rfl, fun _ => by simp⟩⟩⟩
    | [], hargs | [_], hargs | _ :: _ :: _ :: _, hargs => simp at hargs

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

/-- An iteration's call (`map(xs, f)`, …) with `xs` an array and `f`
anything else at all: a tick, then what the array's cell holds decides. -/
theorem call_arrIter (k : IterKind) (c : Nat) (h : Heap) (thisv : Value) (ℓ : Nat) (f : Value) :
    call (c + 1) h (.prim (.arrIter k)) thisv [.arr ℓ, f] =
      match h[ℓ]? with
      | some (.items vs) =>
        bindArgs (iterLoop k c h f vs []) fun xs c' h' => ((k.finish xs h').1, c', (k.finish xs h').2)
      | _ => (.stuck .typeMismatch, c, h) := by
  rw [call.eq_def]; rfl

/-- What an iteration of the kind wants its callback to give: anything (`b`)
for `map`, a `Boolean` for the tests, `undefined` for `forEach`, as inty
types them (`js_array_method_type`). -/
def IterKind.cbTy : IterKind → Ty → Ty
  | .map, b => b
  | .forEach, _ => .undefined
  | _, _ => .boolean

/-- The type of what an iteration keeps, on an array of `a`: the callback's
results for `map`, elements for the others. -/
def IterKind.elemTy : IterKind → Ty → Ty → Ty
  | .map, _, b => b
  | _, a, _ => a

/-- What an iteration method gives, on an array of `a`. -/
def IterKind.retTy : IterKind → Ty → Ty → Ty
  | .map, _, b => .array b
  | .filter, a, _ => .array a
  | .find, a, _ => .optional a
  | .some, _, _ | .every, _, _ => .boolean
  | .forEach, _, _ => .undefined

/-- What an iteration keeps of an element of `a` and its callback's result
is of its element type. -/
theorem IterKind.keep_sound (k : IterKind) {a b : Ty} {c : Nat} {W : World} {v w : Value}
    (hv : V c W a v) (hw : V c W (k.cbTy b) w) : ∀ x ∈ k.keep v w, V c W (k.elemTy a b) x := by
  intro x hx
  cases k <;> simp only [IterKind.keep] at hx
  case map => simp at hx; subst hx; exact hw
  case filter =>
    split at hx
    · simp at hx; subst hx; exact hv
    · simp at hx
  all_goals simp at hx

/-- Where an iteration stops, its element type is the array's. -/
theorem IterKind.elemTy_of_stops {k : IterKind} {w : Value} (h : k.stops w = true) (a b : Ty) :
    k.elemTy a b = a := by
  cases k <;> simp_all [IterKind.stops, IterKind.elemTy]

/-- An iteration's loop, with a callback from `a` to the kind's type, on
elements of `a` and after what it kept: what it keeps, of its element type,
or it stops as the callback did; never stuck, and the heap after is one a
larger world describes. -/
theorem iterLoop_sound {k : IterKind} {a b : Ty} {f : Value} :
    ∀ (vs acc : List Value) (c : Nat) (W : World)
    (h : Heap), HeapOK c W h → V c W (.fn .undefined [a] (k.cbTy b)) f →
    (∀ w ∈ vs, V c W a w) → (∀ w ∈ acc, V c W (k.elemTy a b) w) →
    (iterLoop k c h f vs acc).2.1 ≤ c ∧
      ((iterLoop k c h f vs acc).1 = .error .timeout ∨
        ∃ W', W <+: W' ∧ HeapOK (iterLoop k c h f vs acc).2.1 W' (iterLoop k c h f vs acc).2.2 ∧
          ((∃ xs, (iterLoop k c h f vs acc).1 = .ok xs ∧
              ∀ x ∈ xs, V (iterLoop k c h f vs acc).2.1 W' (k.elemTy a b) x) ∨
            ∃ r, (iterLoop k c h f vs acc).1 = .error r ∧ r.Abrupt))
  | [], acc, c, W, h, hH, _, _, hacc => by
    simp only [iterLoop]
    exact ⟨Nat.le_refl _, .inr ⟨W, List.prefix_refl _, hH,
      .inl ⟨_, rfl, fun w hw => hacc w (List.mem_reverse.mp hw)⟩⟩⟩
  | v :: vs, acc, c, W, h, hH, hf, hvs, hacc => by
    have hcall := (V_fn.mp hf).2 c (Nat.le_refl c) W (List.prefix_refl _) h .undefined [v] rfl
      (fun i hi => hH.mono (Nat.le_of_lt hi)) (fun i _ => V_undefined.mpr rfl)
      (fun i hi => by
        simpa [VList_cons, VList_nil] using
          (hvs v (by simp)).mono (Nat.le_of_lt hi) (List.prefix_refl _))
    rw [iterLoop]
    generalize call c h f .undefined [v] = q at hcall ⊢
    obtain ⟨r, c₁, h₁⟩ := q
    obtain ⟨hc₁, hl⟩ := hcall
    simp only at hc₁ hl
    rcases hl with rfl | ⟨hlt, W₁, hW₁, hH₁, hres⟩
    · exact ⟨hc₁, .inl rfl⟩
    · have hv₁ : V c₁ W₁ a v := (hvs v (by simp)).mono (Nat.le_of_lt hlt) hW₁
      rcases hres with ⟨w, rfl, hw⟩ | hab
      · simp only
        split
        · rename_i hs
          refine ⟨hc₁, .inr ⟨W₁, hW₁, hH₁ hlt, .inl ⟨[v], rfl, fun x hx => ?_⟩⟩⟩
          simp at hx; subst hx
          rw [IterKind.elemTy_of_stops hs]; exact hv₁
        · simp only [Nat.min_eq_left hc₁]
          obtain ⟨hle, ih⟩ := iterLoop_sound vs ((k.keep v w).reverse ++ acc) c₁ W₁ h₁ (hH₁ hlt)
            (hf.mono (Nat.le_of_lt hlt) hW₁)
            (fun x hx => (hvs x (by simp [hx])).mono (Nat.le_of_lt hlt) hW₁)
            (fun x hx => by
              rcases List.mem_append.mp hx with hx | hx
              · exact k.keep_sound hv₁ (hw hlt) x (List.mem_reverse.mp hx)
              · exact (hacc x hx).mono (Nat.le_of_lt hlt) hW₁)
          refine ⟨Nat.le_trans hle hc₁, ?_⟩
          rcases ih with h' | ⟨W₂, hW₂, rest⟩
          · exact .inl h'
          · exact .inr ⟨W₂, hW₁.trans hW₂, rest⟩
      · cases r
        case ok => simp [Result.Abrupt] at hab
        all_goals exact ⟨hc₁, .inr ⟨W₁, hW₁, hH₁ hlt, .inr ⟨_, rfl, hab⟩⟩⟩

/-- What an iteration method makes of what its loop kept is of its return
type, in a world that has a new array's cell for `map` and `filter`. -/
theorem IterKind.finish_sound (k : IterKind) {a b : Ty} {c : Nat} {W : World} {h : Heap}
    {xs : List Value} (hH : HeapOK c W h) (hxs : ∀ x ∈ xs, V c W (k.elemTy a b) x) :
    ∃ v W', (k.finish xs h).1 = .ok v ∧ W <+: W' ∧ HeapOK c W' (k.finish xs h).2 ∧
      V c W' (k.retTy a b) v := by
  have hb : h.length = W.length := hH.1
  have hW₃ := List.prefix_append W [Cell.arr (k.elemTy a b)]
  have halloc : HeapOK c (W ++ [Cell.arr (k.elemTy a b)]) (h ++ [.items xs]) :=
    hH.alloc (by simp) (fun i s' v' hs hv' => by
      match i, hs, hv' with
      | 0, hs, hv' =>
        simp at hs hv'; subst hs hv'
        exact CellV_arr.mpr ⟨_, rfl, fun w hw => (hxs w hw).mono (Nat.le_refl _) hW₃⟩
      | _ + 1, hs, _ => simp at hs)
  have harr : V c (W ++ [Cell.arr (k.elemTy a b)]) (.array (k.elemTy a b)) (.arr h.length) := by
    rw [V_array, hb]; exact ⟨_, _, rfl, by simp, TyEq.refl _⟩
  cases k
  case map => exact ⟨_, _, rfl, hW₃, halloc, harr⟩
  case filter => exact ⟨_, _, rfl, hW₃, halloc, harr⟩
  case find =>
    refine ⟨_, W, rfl, List.prefix_refl _, hH, ?_⟩
    rw [IterKind.retTy, V_maybe]
    match xs, hxs with
    | [], _ => exact .inl rfl
    | x :: _, hxs => exact .inr (hxs x (by simp))
  case some =>
    exact ⟨_, W, rfl, List.prefix_refl _, hH, by rw [IterKind.retTy]; exact V_boolean.mpr ⟨_, rfl⟩⟩
  case every =>
    exact ⟨_, W, rfl, List.prefix_refl _, hH, by rw [IterKind.retTy]; exact V_boolean.mpr ⟨_, rfl⟩⟩
  case forEach =>
    exact ⟨_, W, rfl, List.prefix_refl _, hH, by rw [IterKind.retTy]; exact V_undefined.mpr rfl⟩

/-- An array's iteration method of the kind `k` (`map`, `filter`, `find`,
`some`, `every`, `forEach`), on an array of `a` and a callback from `a` to
the kind's type: a value of its return type, or it stops as the callback
did. -/
theorem Prim.arrIter_sound {k : IterKind} {a b : Ty} {kk : Nat} {W : World} :
    V kk W (.fn .undefined [.array a, .fn .undefined [a] (k.cbTy b)] (k.retTy a b))
      (.prim (.arrIter k)) := by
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
      rw [call_arrIter, hcv]
      simp only
      obtain ⟨hle, hres⟩ := iterLoop_sound (k := k) (a := a) (b := b) vs [] j W' h hH hf
        (fun w hw => V.tyEq _ hτc.symm (hvs w hw)) (by simp)
      generalize iterLoop k j h f vs [] = q at hle hres ⊢
      obtain ⟨r, c', h'⟩ := q
      simp only at hle hres
      rcases hres with rfl | ⟨W'', hW'', hH'', hout⟩
      · exact ⟨by simp [bindArgs]; omega, .inl rfl⟩
      · rcases hout with ⟨xs, rfl, hxs⟩ | ⟨r, rfl, hab⟩
        · obtain ⟨v, W₃, hv, hW₃, hH₃, hvt⟩ := k.finish_sound hH'' hxs
          refine ⟨by simp [bindArgs]; omega, .inr ⟨by simp [bindArgs]; omega, W₃, hW''.trans hW₃,
            fun _ => by simpa [bindArgs] using hH₃, .inl ⟨v, by simp [bindArgs, hv],
              fun _ => by simpa [bindArgs] using hvt⟩⟩⟩
        · exact ⟨by simp [bindArgs]; omega, .inr ⟨by simp [bindArgs]; omega, W'', hW'', fun _ => hH'',
            .inr hab⟩⟩
    | [], hxs | [_], hxs | _ :: _ :: _ :: _, hxs => simp at hxs

/-- `Boolean : <a>(a) => Boolean` and `Math.abs`, then the array's iteration
methods as functions of the array and the callback, as inty types them:
`map : <a, b>(a[], (a) => b) => b[]`, `filter : <a>(a[], (a) => Boolean)
=> a[]`, `find : <a>(a[], (a) => Boolean) => a | Undefined`, `some` and
`every : <a>(a[], (a) => Boolean) => Boolean`, `forEach : <a>(a[], (a) =>
Undefined) => Undefined`. -/
def iterScheme (k : IterKind) : Scheme :=
  match k with
  | .map => ⟨2, .fn .undefined [.app .array [.bound 0], .fn .undefined [.bound 0] (.bound 1)]
      (.app .array [.bound 1]), []⟩
  | .filter => ⟨1, .fn .undefined [.app .array [.bound 0], .fn .undefined [.bound 0] .boolean]
      (.app .array [.bound 0]), []⟩
  | .find => ⟨1, .fn .undefined [.app .array [.bound 0], .fn .undefined [.bound 0] .boolean]
      (.app (.maybe .undefined) [.bound 0]), []⟩
  | .some | .every => ⟨1, .fn .undefined [.app .array [.bound 0],
      .fn .undefined [.bound 0] .boolean] .boolean, []⟩
  | .forEach => ⟨1, .fn .undefined [.app .array [.bound 0], .fn .undefined [.bound 0] .undefined]
      .undefined, []⟩

/-- The `Math` functions of one number, in their order among the
builtins. -/
def num1s : List Num1 := [.floor, .ceil, .round, .trunc, .sign, .sqrt]

/-- The builtins' types, innermost first: `Boolean` is variable 0,
`Math.abs` variable 1, `map`, `filter`, `find`, `some`, `every` and
`forEach` variables 2 to 7, `Math.floor`, `ceil`, `round`, `trunc`,
`sign` and `sqrt` variables 8 to 13, and `Math.max` and `Math.min` 14 and
15 of a program run with them. Called outside a receiver, their `this` is
`undefined`. -/
def builtinCtx : Ctx :=
  [⟨1, .fn .undefined [.bound 0] .boolean, []⟩, .mono (.fn .undefined [.number] .number),
    iterScheme .map, iterScheme .filter, iterScheme .find, iterScheme .some, iterScheme .every,
    iterScheme .forEach] ++ num1s.map (fun _ => .mono (.fn .undefined [.number] .number)) ++
    [.mono (.fn .undefined [.number, .number] .number),
      .mono (.fn .undefined [.number, .number] .number)]

/-- The builtins' cells, and the variables bound to them. -/
def builtinHeap : Heap :=
  [.prim .truthy, .prim .abs, .prim (.arrIter .map), .prim (.arrIter .filter),
    .prim (.arrIter .find), .prim (.arrIter .some), .prim (.arrIter .every),
    .prim (.arrIter .forEach)] ++ num1s.map (fun op => .prim (.num1 op)) ++
    [.prim (.num2 .max), .prim (.num2 .min)]
def builtinEnv : Env := List.range 16

/-- An iteration's scheme is what its native has, at every instance. -/
theorem iterScheme_sound (it : IterKind) (k : Nat) (W : World) :
    SchemeV k W (iterScheme it) (.prim (.arrIter it)) := by
  refine ⟨rfl, fun τs hl _ => ?_⟩
  cases it
  case map =>
    match τs, hl with
    | [a, b], _ =>
      simpa [iterScheme, Scheme.inst, PTy.inst, IterKind.cbTy, IterKind.retTy] using
        Prim.arrIter_sound (k := .map) (a := a) (b := b) (kk := k) (W := W)
  case filter =>
    match τs, hl with
    | [a], _ =>
      simpa [iterScheme, Scheme.inst, PTy.inst, IterKind.cbTy, IterKind.retTy] using
        Prim.arrIter_sound (k := .filter) (a := a) (b := a) (kk := k) (W := W)
  case find =>
    match τs, hl with
    | [a], _ =>
      simpa [iterScheme, Scheme.inst, PTy.inst, IterKind.cbTy, IterKind.retTy] using
        Prim.arrIter_sound (k := .find) (a := a) (b := a) (kk := k) (W := W)
  case some =>
    match τs, hl with
    | [a], _ =>
      simpa [iterScheme, Scheme.inst, PTy.inst, IterKind.cbTy, IterKind.retTy] using
        Prim.arrIter_sound (k := .some) (a := a) (b := a) (kk := k) (W := W)
  case every =>
    match τs, hl with
    | [a], _ =>
      simpa [iterScheme, Scheme.inst, PTy.inst, IterKind.cbTy, IterKind.retTy] using
        Prim.arrIter_sound (k := .every) (a := a) (b := a) (kk := k) (W := W)
  case forEach =>
    match τs, hl with
    | [a], _ =>
      simpa [iterScheme, Scheme.inst, PTy.inst, IterKind.cbTy, IterKind.retTy] using
        Prim.arrIter_sound (k := .forEach) (a := a) (b := a) (kk := k) (W := W)

/-- The builtins have their types, in the world of their schemes. -/
theorem builtins_sound (k : Nat) :
    G (builtinCtx.map .scheme) builtinCtx builtinEnv ∧
      HeapOK k (builtinCtx.map .scheme) builtinHeap := by
  refine ⟨by simp [G, builtinCtx, builtinEnv, num1s, List.range, List.range.loop], rfl,
    fun ℓ s hs => ?_⟩
  match ℓ, hs with
  | 0, hs =>
    simp [builtinCtx] at hs; subst hs
    exact ⟨_, rfl, rfl, fun τs _ _ => by
      simpa [Scheme.inst, PTy.inst] using Prim.truthy_sound k _ _ _ undefined_ne_newTarget⟩
  | 1, hs =>
    simp [builtinCtx] at hs; subst hs
    exact ⟨_, rfl, SchemeV.mono_iff.mpr (Prim.abs_sound k _ _ undefined_ne_newTarget)⟩
  | 2, hs => simp [builtinCtx] at hs; subst hs; exact ⟨_, rfl, iterScheme_sound .map k _⟩
  | 3, hs => simp [builtinCtx] at hs; subst hs; exact ⟨_, rfl, iterScheme_sound .filter k _⟩
  | 4, hs => simp [builtinCtx] at hs; subst hs; exact ⟨_, rfl, iterScheme_sound .find k _⟩
  | 5, hs => simp [builtinCtx] at hs; subst hs; exact ⟨_, rfl, iterScheme_sound .some k _⟩
  | 6, hs => simp [builtinCtx] at hs; subst hs; exact ⟨_, rfl, iterScheme_sound .every k _⟩
  | 7, hs => simp [builtinCtx] at hs; subst hs; exact ⟨_, rfl, iterScheme_sound .forEach k _⟩
  | 8, hs | 9, hs | 10, hs | 11, hs | 12, hs | 13, hs =>
    simp [builtinCtx, num1s] at hs; subst hs
    exact ⟨_, rfl, SchemeV.mono_iff.mpr (Prim.num1_sound _ k _ _ undefined_ne_newTarget)⟩
  | 14, hs | 15, hs =>
    simp [builtinCtx, num1s] at hs; subst hs
    exact ⟨_, rfl, SchemeV.mono_iff.mpr (Prim.num2_sound _ k _ _ undefined_ne_newTarget)⟩
  | _ + 16, hs => simp [builtinCtx, num1s] at hs

/-- A program well typed in the builtins' context never gets stuck in their
environment, whatever the clock. -/
theorem never_stuck_with_builtins (h : HasType L C builtinCtx none rm md e τ) (hC : HoldsOrVar C)
    (hA : e.awaits false = true) (clock : Nat) (s : Stuck) : eval clock builtinEnv builtinHeap e ≠ .stuck s :=
  Safe.not_stuck (run_sound L e hA h.toWide hC.toW (builtins_sound clock).1 (builtins_sound clock).2)

/-- A program inference accepts with the builtins never gets stuck with them. -/
theorem inferIn_builtins_never_stuck {L : List String} {e : Expr} {τ : Ty}
    (h : inferIn L builtinCtx e = some τ) (clock : Nat) (s : Stuck) :
    eval clock builtinEnv builtinHeap e ≠ .stuck s := by
  obtain ⟨C, hC, ht⟩ := inferIn_sound rfl h
  exact never_stuck_with_builtins ht hC (inferIn_awaits h) clock s

/-- A program inference accepts with the builtins and declared globals `Δ`
in scope (typed assumptions: library values the model has no definition
of, of their declarations' types, the wire's `(declared …)`) never gets
stuck, in any environment whose values have their types: the guarantee
holds of the program as far as the library does what its declarations
say. -/
theorem inferIn_declared_never_stuck {L : List String} {e : Expr} {τ : Ty} {Δ : Ctx}
    (hΔ : ctxFtv (builtinCtx ++ Δ) = []) (h : inferIn L (builtinCtx ++ Δ) e = some τ)
    {clock : Nat} {W : World} {env : Env} {heap : Heap}
    (hG : G W ((builtinCtx ++ Δ).map Scheme.toW) env) (hH : HeapOK clock W heap) (s : Stuck) :
    eval clock env heap e ≠ .stuck s := by
  obtain ⟨C, hC, ht⟩ := inferIn_sound hΔ h
  exact Safe.not_stuck (run_sound L e (inferIn_awaits h) ht.toWide hC.toW hG hH)

end Inty
