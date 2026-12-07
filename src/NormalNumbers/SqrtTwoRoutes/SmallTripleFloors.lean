/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.EightFloor
import NormalNumbers.SqrtTwoRoutes.TripleCountFive

/-!
# Floors for five and six recurrent triples under odd-prefix menus

`six_floor`: one irrational `x` has at most five
recurrent triples in every odd multiple `≤ 7`, so with `SixPrefixNine` the odd-prefix threshold for
six is exactly `9`.  `five_floor`: another irrational has at most four in `x` and `3x`, so with
`TripleCountFive.five_recurrent` the threshold for five is exactly `5`.  Witnesses are real block
numbers through `EightFloor.escape8`.

**Weight.**  Exact generic constants.  The odd-prefix thresholds are 5, 9, 23 and 101 for five, six,
seven and eight recurrent triples.  Nothing about `√2`.
-/

namespace NormalNumbers.SqrtTwoRoutes.SmallTripleFloors
open NormalNumbers NormalNumbers.SqrtTwoRoutes
open EightFloor TripleCountFive PowThreeCells PeriodicSound DiophantineControl

/-- A three-bit word excluded by both return walks cannot occur at any position. -/
def excluded (Q j p U V m : ℕ) : List ℕ → Bool
  | [a,b,c] => walkOK8 Q j p U m (4*a+2*b+c) && walkOK8 Q j p V m (4*a+2*b+c)
  | _ => false

theorem floor_of_walks {Q j p U V : ℕ} (hj : j < Q) (hp : 1 ≤ p) (hne : U ≠ V)
    (hU : U+2 ≤ 2^p) (hV : V+2 ≤ 2^p) (M : Finset ℕ) (K : ℕ)
    (hm : ∀ m ∈ M, 0 < m)
    (h : ∀ m ∈ M, (triples.filter (fun w => excluded Q j p U V m w = false)).card ≤ K) :
    ∃ x : ℝ, Irrational x ∧ ∀ m ∈ M, (recTriples ((m:ℝ)*x)).card ≤ K := by
  obtain ⟨hi,he⟩ := escape8 hj hp hne hU hV
  refine ⟨_, hi, fun m hM => le_trans (Finset.card_le_card ?_) (h m hM)⟩
  intro w hw
  obtain ⟨hw,hr⟩ := mem_recTriples.mp hw
  apply Finset.mem_filter.mpr
  refine ⟨hw,?_⟩
  obtain ⟨n,_,hn⟩ := hr 0
  match w with
  | [a,b,c] =>
    cases hb : excluded Q j p U V m [a,b,c] with
    | false => rfl
    | true =>
      obtain ⟨ha,hb'⟩ := Bool.and_eq_true_iff.mp hb
      exact False.elim (he m _ (hm m hM) ha hb' a b c rfl n hn)
  | [] | [_] | [_,_] | _ :: _ :: _ :: _ :: _ => rfl

/-- No odd multiplier through seven forces six recurrent triples. -/
theorem six_floor : ∃ x : ℝ, Irrational x ∧ ∀ m ∈ ({1,3,5,7} : Finset ℕ),
    (recTriples ((m:ℝ)*x)).card ≤ 5 :=
  floor_of_walks (Q:=4096) (j:=1096) (p:=28) (U:=152183880) (V:=143795272)
    (by decide) (by decide) (by decide) (by decide) (by decide) _ _ (by decide) (by decide)

/-- No odd multiplier through three forces five recurrent triples. -/
theorem five_floor : ∃ x : ℝ, Irrational x ∧ ∀ m ∈ ({1,3} : Finset ℕ),
    (recTriples ((m:ℝ)*x)).card ≤ 4 :=
  floor_of_walks (Q:=4096) (j:=660) (p:=20) (U:=676500) (V:=610964)
    (by decide) (by decide) (by decide) (by decide) (by decide) _ _ (by decide) (by decide)

end NormalNumbers.SqrtTwoRoutes.SmallTripleFloors
