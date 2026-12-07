/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
-- Checked 2026-11-24: tent_mass axioms [propext, Classical.choice, Quot.sound];
-- teeth: replacing 1/2 by 3/4 in wT_ge_half fails to compile.
import NormalNumbers.SqrtTwoRoutes.CantorTent
import NormalNumbers.SqrtTwoRoutes.CantorSubsetRotation
import NormalNumbers.SqrtTwoRoutes.CantorArcMass

/-!
# A positive tent mass for every fixed `m`

`tent_mass m`: with `η = 2^-(m+3)`, some `c_m > 0` has
`c_m 2^L ≤ Σ_{S ⊆ range L} CantorTent.wT η ((Σ_{i ∈ S} 4^i)/√2)` for all large `L`.
`wT_ge_half`: `wT η ≥ 1/2` on the arc centered at `1 - η/2` of radius `η/4`; then
`CantorArcMass.periodic_mass` at `α = 1/√2`, density from
`CantorSubsetRotation.dense_cantor_rotation` (defeq to `CantorArcMass.DenseSums (fourW α)`).
`c_m = (1/2)/2^J` with `J` from a finite subcover: positive, not explicit.
-/

/-! # Tent specialization (main-side; needs CantorTent, CantorSubsetRotation, CantorArcMass) -/

namespace NormalNumbers.SqrtTwoRoutes.CantorTentMass

open Finset NormalNumbers.SqrtTwoRoutes.CantorTent NormalNumbers.SqrtTwoRoutes.CantorArcMass

/-- On the arc centered at `1 - η/2` of radius `η/4`, the tent is at least `1/2`. -/
lemma wT_ge_half {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) {x : ℝ}
    (hx : x ∈ Set.Ioo (1 - 3 * η / 4) (1 - η / 4)) : 1 / 2 ≤ wT η x := by
  obtain ⟨h1, h2⟩ := hx
  unfold wT
  rw [Int.fract_eq_self.2 ⟨by linarith, by linarith⟩]
  have ha : |2 * x - (2 - η)| < η / 2 := by rw [abs_lt]; constructor <;> linarith
  have hb : |2 * x - (2 - η)| / η < 1 / 2 := by rw [div_lt_iff₀ hη]; linarith
  exact le_max_of_le_right (by linarith)

/-- **Positive tent mass.**  For every `m`, with `η = 2^-(m+3)`, some `c_m > 0` has
`c_m 2^L ≤ Σ_{S ⊆ range L} wT η ((Σ_{i ∈ S} 4^i)/√2)` for all large `L`. -/
theorem tent_mass (m : ℕ) : ∃ c : ℝ, 0 < c ∧ ∃ L0 : ℕ, ∀ L ≥ L0,
    c * 2 ^ L ≤ ∑ S ∈ (range L).powerset,
      wT ((1 / 2) ^ (m + 3)) (((∑ i ∈ S, (4 : ℕ) ^ i : ℕ) : ℝ) / √2) := by
  set η : ℝ := (1 / 2) ^ (m + 3)
  have hη : 0 < η := by positivity
  have hη1 : η ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hα : Irrational (√2)⁻¹ := irrational_sqrt_two.inv
  have hd : DenseSums (fourW (√2)⁻¹) := CantorSubsetRotation.dense_cantor_rotation hα 0
  obtain ⟨J, hJ⟩ := periodic_mass hd (wT_periodic η) (wT_nonneg η) (a := 1 - 3 * η / 4)
    (b := 1 - η / 4) (by linarith) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (fun x hx => wT_ge_half hη hη1 hx)
  refine ⟨1 / 2 / 2 ^ J, by positivity, J, fun L hL => ?_⟩
  have h := hJ L hL
  simp only [← div_eq_mul_inv] at h
  exact h

end NormalNumbers.SqrtTwoRoutes.CantorTentMass

#print axioms NormalNumbers.SqrtTwoRoutes.CantorTentMass.tent_mass
