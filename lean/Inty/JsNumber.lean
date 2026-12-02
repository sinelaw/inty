/-!
# JavaScript's Number-to-String

`Float.jsToString` writes a number as JavaScript's `Number::toString`
does (ECMA-262, 6.1.6.1.20), which a template literal's `${n}` and
`String(n)` use: the shortest decimal that reads back as the number,
the one nearest it among those, the even one on a tie, laid out in
positional form between `1e-7` and `1e21`, in exponential form outside.

It is exact: the number is decoded from its bits (`m · 2^e`), and every
comparison is of naturals. `dynamics::js_number_to_string` is the
reference interpreter's, and the differential test checks both against
Node.
-/

namespace Inty.JsNumber

/-- `a · 2^b` against `s · 10^t`, exactly. -/
def cmp (a : Nat) (b : Int) (s : Nat) (t : Int) : Ordering :=
  compare (a * 2 ^ b.toNat * 10 ^ (-t).toNat) (s * 10 ^ t.toNat * 2 ^ (-b).toNat)

/-- `⌊a · 2^b / 10^t⌋`. -/
def quot (a : Nat) (b : Int) (t : Int) : Nat :=
  a * 2 ^ b.toNat * 10 ^ (-t).toNat / (10 ^ t.toNat * 2 ^ (-b).toNat)

/-- The least `n` with `a · 2^b < 10^n` (so `10^(n-1) ≤ a · 2^b` for a
positive one), searched from `n` within `fuel` steps. -/
def decExp (a : Nat) (b : Int) : Nat → Int → Int
  | 0, n => n
  | fuel + 1, n =>
    if cmp a b 1 n != .lt then decExp a b fuel (n + 1)
    else if cmp a b 1 (n - 1) == .lt then decExp a b fuel (n - 1)
    else n

/-- The shortest digits `s` (and the exponent `n`, the number being
`s · 10^(n - k)` for `k` digits) of the positive finite number
`m · 2^e`, whose neighbours are `ulp` apart above and, at a power of
two (`lowerHalf`), half that below. A decimal reads back as it when
strictly between the midpoints to its neighbours, or on one when `m` is
even (round half to even). -/
def shortest (m : Nat) (e : Int) (lowerHalf : Bool) : Nat × Int :=
  -- Everything over `2^(e - 2)`: the number, and the midpoints.
  let b := e - 2
  let x := 4 * m
  let hi := 4 * m + 2
  let lo := if lowerHalf then 4 * m - 1 else 4 * m - 2
  let incl := m % 2 == 0
  let n := decExp x b 700 (((e + 53) * 30103) / 100000)
  let inside (s : Nat) (t : Int) : Bool :=
    let above := cmp lo b s t
    let below := cmp hi b s t
    (above == .lt || (incl && above == .eq)) && (below == .gt || (incl && below == .eq))
  let rec go : Nat → Nat → Nat × Int
    | 0, _ => (quot x b (n - 17), n)
    | fuel + 1, k =>
      let t := n - k
      let q := quot x b t
      let r := q + 1
      let pick : Option Nat :=
        if cmp x b q t == .eq then some q
        else match inside q t, inside r t with
          | true, true =>
            match cmp (2 * x) b (2 * q + 1) t with
            | .lt => some q
            | .gt => some r
            | .eq => some (if q % 2 == 0 then q else r)
          | true, false => some q
          | false, true => some r
          | false, false => none
      match pick with
      | some s => if s == 10 ^ k then (1, n + 1) else (s, n)
      | none => go fuel (k + 1)
  go 17 1

/-- `s`'s digits with exponent `n` laid out as `Number::toString` does. -/
def layout (s : Nat) (n : Int) : String :=
  let ds := toString s
  let k : Int := ds.length
  if k ≤ n ∧ n ≤ 21 then ds ++ String.ofList (List.replicate (n - k).toNat '0')
  else if 0 < n ∧ n ≤ 21 then
    String.ofList (ds.toList.take n.toNat) ++ "." ++ String.ofList (ds.toList.drop n.toNat)
  else if -6 < n ∧ n ≤ 0 then "0." ++ String.ofList (List.replicate (-n).toNat '0') ++ ds
  else
    let x := n - 1
    let exp := (if 0 ≤ x then "+" else "-") ++ toString x.natAbs
    match ds.toList with
    | [d] => String.ofList [d] ++ "e" ++ exp
    | d :: rest => String.ofList [d] ++ "." ++ String.ofList rest ++ "e" ++ exp
    | [] => "0"

end Inty.JsNumber

open Inty.JsNumber in
/-- JavaScript's `Number::toString(x)`: `NaN`, `0` for both zeros,
`Infinity`, a sign, and the shortest round-trip digits laid out
(`Inty.JsNumber`). -/
def Float.jsToString (x : Float) : String :=
  if x.isNaN then "NaN"
  else if x == 0 then "0"
  else
    let bits := x.toBits.toNat
    let neg := bits ≥ 2 ^ 63
    let sign := if neg then "-" else ""
    let expBits : Nat := (bits / 2 ^ 52) % 2048
    let frac : Nat := bits % 2 ^ 52
    if expBits == 2047 then sign ++ "Infinity"
    else
      let (m, e) : Nat × Int :=
        if expBits == 0 then (frac, -1074) else (frac + 2 ^ 52, (expBits : Int) - 1075)
      let (s, n) := shortest m e (frac == 0 && expBits > 1)
      sign ++ layout s n
