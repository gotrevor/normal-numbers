/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.PowThreeCeiling
import NormalNumbers.SqrtTwoRoutes.PlasticRigidity

/-!
# The explicit ceiling `M(11100) = 11`, by reflection

`forced_eleven_11100`: apply `PowThreeCeiling.forced_eleven` to `−x`.  Each `3^m x` is
irrational, `frac(−z) = 1 − frac z`, and `PlasticRigidity.digitOf_one_sub` complements every
digit, so `00011` in `3^m (−x)` is `11100` in `3^m x` at the same position.  The lower bound is
`PowThreeFloor.not_forced_ten_11100` (the reflected witness).

Scope.  A statement about the finite family `{3^j : j ≤ 11}` and every irrational `x`.
-/

namespace NormalNumbers.SqrtTwoRoutes.PowThreeCeiling11100

open NormalNumbers

/-- **Reflection**: for irrational `z`, `00011` at `n` in `−z` is `11100` at `n` in `z`. -/
theorem occurs_11100_of_neg {z : ℝ} (hz : Irrational z) {n : ℕ}
    (h : OccursAt 2 (-z) [0, 0, 0, 1, 1] n) : OccursAt 2 z [1, 1, 1, 0, 0] n := by
  have hf : Irrational (Int.fract z) := by
    rw [Int.fract]; exact hz.sub_intCast _
  have hf0 : Int.fract z ≠ 0 := fun h0 => hf ⟨0, by simp [h0]⟩
  have hpos : 0 < Int.fract z := lt_of_le_of_ne (Int.fract_nonneg z) (Ne.symm hf0)
  have hneg : Int.fract (-z) = 1 - Int.fract z := Int.fract_neg hf0
  intro j hj
  have hj' := h j hj
  rw [hneg, PlasticRigidity.digitOf_one_sub hf hpos (Int.fract_lt_one z)] at hj'
  have hd : ∀ i, digitOf 2 (Int.fract z) i < 2 := fun i => by
    unfold digitOf; exact Nat.mod_lt _ (by norm_num)
  have d0 := hd n; have d1 := hd (n + 1); have d2 := hd (n + 2); have d3 := hd (n + 3)
  have d4 := hd (n + 4)
  simp only [List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp at hj' ⊢ <;> omega

/-- **Twelve powers of three force `11100`.** -/
theorem forced_eleven_11100 (x : ℝ) (hx : Irrational x) :
    ∃ m ≤ 11, ∀ N, ∃ n ≥ N, OccursAt 2 ((3 : ℝ) ^ m * x) [1, 1, 1, 0, 0] n := by
  obtain ⟨m, hm, hfreq⟩ := PowThreeCeiling.forced_eleven (-x) hx.neg
  refine ⟨m, hm, fun N => ?_⟩
  obtain ⟨n, hn, hocc⟩ := hfreq N
  have hz : Irrational ((3 : ℝ) ^ m * x) := by
    have : ((3 : ℝ) ^ m) = ((3 ^ m : ℕ) : ℝ) := by push_cast; rfl
    rw [this]; exact hx.natCast_mul (by positivity)
  refine ⟨n, hn, occurs_11100_of_neg hz ?_⟩
  simpa [mul_neg] using hocc

/-- **The explicit ceiling for `11100` is `11`.** -/
theorem ceiling_11100 :
    (∀ x : ℝ, Irrational x → ∃ m ≤ 11, ∀ N, ∃ n ≥ N, OccursAt 2 ((3 : ℝ) ^ m * x) [1, 1, 1, 0, 0] n) ∧
    ¬ ∀ x : ℝ, Irrational x → ∃ m ≤ 10, ∀ N, ∃ n ≥ N,
      OccursAt 2 ((3 : ℝ) ^ m * x) [1, 1, 1, 0, 0] n :=
  ⟨forced_eleven_11100, PowThreeFloor.not_forced_ten_11100⟩

end NormalNumbers.SqrtTwoRoutes.PowThreeCeiling11100
