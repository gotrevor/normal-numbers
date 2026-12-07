/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib
import NormalNumbers.LevinSparse
import NormalNumbers.SqrtTwoRoutes.PlasticRigidity

/-!
# The cofinite end of the E5 link: exactly the dyadic square-root family

Read `../../../MAZE.md` and `docs/sqrt-two-routes/square-runs.md` (E5).

`IntermittentSibling F` imposes the `√2 − 1` digit link `LinkedAt x i` outside a free set `F`.
At `F = univ` it is the E4 sibling, a theorem.  This file identifies the other end exactly:
for irrational `x`, the link holds at **every large position** iff `(x + 1)²` is
`2 + N / 2^k` for some integers `N`, `k` (`eventually_linked_iff`).  The link is digitwise
`x² ≡ 1 − 2x` mod 1, and two reals in `[0, 1)` whose binary tails agree differ by a dyadic
rational.

So the E5 family runs from E4 (proved) to the binary `11` problem for the numbers `√D − 1`,
`D ∈ 2 + ℤ[1/2]`, the family that already bounded the E4 scope.  `√2 − 1` is the instance
`N = 0`.  This is an equivalence that pins the endpoint, not progress toward it.
-/

namespace NormalNumbers.SqrtTwoRoutes.CofiniteLink

open NormalNumbers IntermittentLink PlasticRigidity

/-- **Dyadic shifts do not move late digits**: for `k ≤ i`, digit `i` of `y + m / 2^k` is digit
`i` of `y` (both nonnegative). -/
theorem digitOf_add_dyadic {y : ℝ} {m : ℤ} {k i : ℕ} (hki : k ≤ i) (hy : 0 ≤ y)
    (hy' : 0 ≤ y + m / 2 ^ k) : digitOf 2 (y + m / 2 ^ k) i = digitOf 2 y i := by
  unfold digitOf
  simp only [Nat.cast_ofNat]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hki
  have e : (y + m / 2 ^ k) * (2 : ℝ) ^ (k + j + 1) =
      y * 2 ^ (k + j + 1) + ((m * 2 ^ (j + 1) : ℤ) : ℝ) := by
    push_cast
    rw [show k + j + 1 = k + (j + 1) by ring, pow_add]
    field_simp
  rw [e, Int.floor_add_intCast]
  have h0 : 0 ≤ ⌊y * (2 : ℝ) ^ (k + j + 1)⌋ := Int.floor_nonneg.2 (by positivity)
  have h1 : 0 ≤ ⌊y * (2 : ℝ) ^ (k + j + 1)⌋ + m * 2 ^ (j + 1) := by
    rw [← Int.floor_add_intCast, ← e]; exact Int.floor_nonneg.2 (by positivity)
  have hev : (m * 2 ^ (j + 1) : ℤ) = 2 * (m * 2 ^ j) := by ring
  rw [hev] at h1 ⊢
  omega

/-- Digit `j` of `fract (a · 2^M)` is digit `M + j` of `a`. -/
theorem digitOf_fract_shift {a : ℝ} (ha : 0 ≤ a) (M j : ℕ) :
    digitOf 2 (Int.fract (a * 2 ^ M)) j = digitOf 2 a (M + j) := by
  have hf := Int.fract_nonneg (a * 2 ^ M)
  have h := digitOf_add_dyadic (y := Int.fract (a * 2 ^ M)) (m := ⌊a * 2 ^ M⌋) (k := 0) (i := j)
    (Nat.zero_le _) hf (by
      rw [pow_zero, div_one, Int.fract_add_floor]; positivity)
  rw [pow_zero, div_one, Int.fract_add_floor] at h
  rw [← h]
  unfold digitOf
  congr 3
  push_cast
  rw [pow_add, pow_succ, pow_succ]; ring

/-- **Equal binary tails differ by a dyadic rational**: nonnegative reals whose digits agree
from position `M` on have `2^M a − 2^M b ∈ ℤ`. -/
theorem dyadic_of_tail_eq {a b : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    {M : ℕ} (h : ∀ i, M ≤ i → digitOf 2 a i = digitOf 2 b i) :
    ∃ n : ℤ, a * 2 ^ M - b * 2 ^ M = n := by
  have hfa := LevinSparse.hasSum_digitOf_two (Int.fract (a * 2 ^ M)) (Int.fract_nonneg _)
    (Int.fract_lt_one _)
  have hfb := LevinSparse.hasSum_digitOf_two (Int.fract (b * 2 ^ M)) (Int.fract_nonneg _)
    (Int.fract_lt_one _)
  have hsame : (fun j => (digitOf 2 (Int.fract (a * 2 ^ M)) j : ℝ) / 2 ^ (j + 1)) =
      (fun j => (digitOf 2 (Int.fract (b * 2 ^ M)) j : ℝ) / 2 ^ (j + 1)) := by
    funext j
    rw [digitOf_fract_shift ha0, digitOf_fract_shift hb0, h (M + j) (by omega)]
  rw [hsame] at hfa
  have heq := hfa.unique hfb
  refine ⟨⌊a * 2 ^ M⌋ - ⌊b * 2 ^ M⌋, ?_⟩
  have ea := Int.floor_add_fract (a * 2 ^ M)
  have eb := Int.floor_add_fract (b * 2 ^ M)
  push_cast
  linarith

/-- The link at `i` compares digit `i` of `fract (x²)` with digit `i` of `1 − fract (2 fract x)`. -/
theorem linkedAt_iff {x : ℝ} (hx : Irrational x) (i : ℕ) :
    LinkedAt x i ↔
      digitOf 2 (Int.fract (x ^ 2)) i = digitOf 2 (1 - Int.fract (2 * Int.fract x)) i := by
  have hw : Irrational (Int.fract (2 * Int.fract x)) := by
    have : Int.fract (2 * Int.fract x) = 2 * x - (2 * ⌊x⌋ + ⌊2 * Int.fract x⌋ : ℤ) := by
      rw [Int.fract, Int.fract]; push_cast; ring
    rw [this]
    rintro ⟨q, hq⟩
    exact hx ⟨(q + (2 * ⌊x⌋ + ⌊2 * Int.fract x⌋ : ℤ)) / 2, by push_cast at hq ⊢; linarith⟩
  have hw0 : 0 < Int.fract (2 * Int.fract x) := by
    rcases (Int.fract_nonneg (2 * Int.fract x)).lt_or_eq with h | h
    · exact h
    · exact absurd ⟨0, by rw [← h]; simp⟩ hw
  rw [digitOf_one_sub hw hw0 (Int.fract_lt_one _)]
  have hshift := digitOf_add_dyadic (y := Int.fract (2 * Int.fract x))
    (m := ⌊2 * Int.fract x⌋) (k := 0) (i := i) (Nat.zero_le _) (Int.fract_nonneg _)
    (by rw [pow_zero, div_one, Int.fract_add_floor]; have := Int.fract_nonneg x; positivity)
  rw [pow_zero, div_one, Int.fract_add_floor, digitOf_two_mul] at hshift
  unfold LinkedAt
  rw [hshift]

/-- **The cofinite link is the dyadic square-root family**: for irrational `x`, the `√2 − 1`
link holds at every large position iff `(x + 1)² = 2 + N / 2^k` for integers `N`, `k`. -/
theorem eventually_linked_iff {x : ℝ} (hx : Irrational x) :
    (∃ M, ∀ i, M ≤ i → LinkedAt x i) ↔ ∃ (N : ℤ) (k : ℕ), (x + 1) ^ 2 = 2 + N / 2 ^ k := by
  set a := Int.fract (x ^ 2) with ha
  set w := 1 - Int.fract (2 * Int.fract x) with hwdef
  have hw0 : 0 ≤ w := by have := Int.fract_lt_one (2 * Int.fract x); linarith
  -- `a − w = x² + 2x − 1` up to an integer
  have hdiff : a - w = x ^ 2 + 2 * x - 1 -
      ((⌊x ^ 2⌋ + 2 * ⌊x⌋ + ⌊2 * Int.fract x⌋ : ℤ) : ℝ) := by
    rw [ha, hwdef, Int.fract, Int.fract, Int.fract]; push_cast; ring
  push_cast at hdiff
  have hsq : (x + 1) ^ 2 = x ^ 2 + 2 * x + 1 := by ring
  constructor
  · rintro ⟨M, hM⟩
    obtain ⟨n, hn⟩ := dyadic_of_tail_eq (Int.fract_nonneg _) hw0
      (M := M) fun i hi => (linkedAt_iff hx i).1 (hM i hi)
    refine ⟨n + (⌊x ^ 2⌋ + 2 * ⌊x⌋ + ⌊2 * Int.fract x⌋) * 2 ^ M, M, ?_⟩
    have hpos : (0 : ℝ) < 2 ^ M := by positivity
    have e : a - w = n / 2 ^ M := by
      rw [eq_div_iff hpos.ne']; linarith
    push_cast
    rw [add_div, mul_div_assoc, div_self hpos.ne', mul_one]
    linarith [hdiff, e]
  · rintro ⟨N, k, hNk⟩
    refine ⟨k, fun i hi => (linkedAt_iff hx i).2 ?_⟩
    have e : a = w + ((N - (⌊x ^ 2⌋ + 2 * ⌊x⌋ + ⌊2 * Int.fract x⌋) * 2 ^ k : ℤ) : ℝ) / 2 ^ k := by
      have hpos : (0 : ℝ) < 2 ^ k := by positivity
      push_cast
      rw [sub_div, mul_div_assoc, div_self hpos.ne', mul_one]
      linarith [hdiff, hNk]
    rw [ha] at e
    rw [e]
    exact digitOf_add_dyadic hi hw0 (by rw [← e]; exact Int.fract_nonneg _)

/-- **The E5 endpoint**: the intermittent sibling with no free positions is exactly an irrational
`x` with `(x + 1)² ∈ 2 + ℤ[1/2]`, eventually `11`-free, with `x²` eventually `00`-free. -/
theorem intermittentSibling_none_iff :
    IntermittentSibling (fun _ => False) ↔
      ∃ x : ℝ, Irrational x ∧ (∃ (N : ℤ) (k : ℕ), (x + 1) ^ 2 = 2 + N / 2 ^ k) ∧
        (∃ M, ∀ n, M ≤ n → ¬ OccursAt 2 x [1, 1] n) ∧
        (∃ M, ∀ n, M ≤ n → ¬ OccursAt 2 (x ^ 2) [0, 0] n) := by
  constructor
  · rintro ⟨x, hx, h1, h2, M, hM⟩
    exact ⟨x, hx, (eventually_linked_iff hx).1 ⟨M, fun i hi => hM i hi not_false⟩, h1, h2⟩
  · rintro ⟨x, hx, hd, h1, h2⟩
    obtain ⟨M, hM⟩ := (eventually_linked_iff hx).2 hd
    exact ⟨x, hx, h1, h2, M, fun i hi _ => hM i hi⟩

/-- **The negative side of E5 is the original problem**: if any intermittent sibling class is
empty, then binary `√2` contains `11` at arbitrarily late positions.  `√2 − 1` itself carries the
full link (`sqrtTwo_linkedAt`), so it witnesses every class unless it has `11` infinitely often. -/
theorem sqrtTwo_eleven_of_not_intermittentSibling {F : ℕ → Prop}
    (h : ¬ IntermittentSibling F) (M : ℕ) : ∃ n, M ≤ n ∧ OccursAt 2 (Real.sqrt 2) [1, 1] n := by
  by_contra hno
  push Not at hno
  have h1 : 1 < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hfr : Int.fract (Real.sqrt 2 - 1) = Int.fract (Real.sqrt 2) := by
    rw [show Real.sqrt 2 - 1 = Real.sqrt 2 + ((-1 : ℤ) : ℝ) by push_cast; ring, Int.fract_add_intCast]
  have hT : ∀ n, M ≤ n → ¬ OccursAt 2 (Real.sqrt 2 - 1) [1, 1] n := by
    intro n hn hocc
    exact hno n hn (by unfold OccursAt at hocc ⊢; rwa [hfr] at hocc)
  apply h
  refine ⟨Real.sqrt 2 - 1, ?_, ⟨M, hT⟩, ⟨M, fun n hn hocc => ?_⟩, 0,
    fun i _ _ => sqrtTwo_linkedAt i⟩
  · rintro ⟨q, hq⟩
    exact irrational_sqrt_two ⟨q + 1, by push_cast; linarith⟩
  · apply hT (n + 1) (by omega)
    intro j hj
    have hd := sqrtTwo_linkedAt (n + j)
    have hy := hocc j (by simpa using hj)
    have hlt := digitOf_two_lt (Int.fract (Real.sqrt 2 - 1)) (n + j + 1)
    unfold LinkedAt at hd
    rw [show n + 1 + j = n + j + 1 by ring]
    simp only [List.length_cons, List.length_nil] at hj
    interval_cases j <;>
      simp only [add_zero, List.getElem_cons_zero, List.getElem_cons_succ] at hy hd hlt ⊢ <;> omega

/-- `√2 − 1` is the instance `N = 0`. -/
theorem sqrtTwo_instance : ((Real.sqrt 2 - 1) + 1) ^ 2 = 2 + ((0 : ℤ) : ℝ) / 2 ^ 0 := by
  simp [Real.sq_sqrt]

end NormalNumbers.SqrtTwoRoutes.CofiniteLink
