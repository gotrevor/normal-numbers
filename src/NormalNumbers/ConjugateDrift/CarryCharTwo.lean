/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Architect
import NormalNumbers.ConjugateDrift.CollatzCarry
import NormalNumbers.ConjugateDrift.CharTwoCollatz

/-!
# The carry count needs characteristic `0`: its sibling fails over `𝔽₂⟦X⟧`

`CollatzCarry.oddStepPowerLaw` bounds below the number of odd steps of an algebraic irrational
by a power of `N`.  The proof rests on one archimedean fact: a nonzero carry lies in
`3^{-D t} ℤ` and so has absolute value at least `3^{-D t}`, while halving across every run of zero
coefficients.  This file runs the difficulty check the lane's rules ask for, on the carry-free
sibling of `CharTwoCollatz` (`ℤ₂ ↦ 𝔽₂⟦X⟧`, `2 ↦ X`).

At the shadow of the shift (`q = 1`, `d = 1`: step `f ↦ (f - f(0)) / X`) the itinerary of `f` is
its coefficient sequence (`itin_one`), and the quadratic irrational `F = ∑ X^(2^i)`
(`CharTwoCollatz.F_eq : F² = F + X`, `CharTwoCollatz.F_irrational`) has its odd steps exactly at
the powers of two (`itin_one_F`): at most `m` among the first `2^m` (`ones_itin_one_F`).  So the
characteristic-2 statement of the power law is false (`not_powerLaw_charTwo_shift`).  Over `ℤ₂`
the same carry count does prove a power law at `q = 1` (the 2-adic form of the
Bailey-Borwein-Crandall-Pomerance bound; not formalized here, the `q = 3` proof transfers with
`3` replaced by `1`).  What breaks is exactly the size bound: over `𝔽₂[X]` there is no
archimedean absolute value, and Frobenius makes `∑ X^(2^i)` algebraic.

**Weight.**  An explicit series and a counting bound.  It shows the mechanism of `CollatzCarry`
is not characteristic-free; it says nothing about the shadow of `3` (`q = 1 + X`), where the
power law in characteristic 2 is not decided here.
-/

namespace NormalNumbers.ConjugateDrift.CarryCharTwo

open Function PowerSeries Filter Topology
open NormalNumbers.ConjugateDrift.CharTwoCollatz NormalNumbers.ConjugateDrift.CollatzStammer

local notation "𝕊" => PowerSeries (ZMod 2)

/-- At `q = 1` the step is the shift of coefficients, whatever the parity. -/
theorem step_one (f : 𝕊) : step 1 f = shift f := by
  unfold step
  split_ifs
  · rfl
  · ext n
    simp [shift, coeff_one]

theorem coeff_orb_one (f : 𝕊) (k n : ℕ) : coeff n (orb 1 f k) = coeff (n + k) f := by
  induction k generalizing n with
  | zero => simp [orb_zero]
  | succ k ih =>
    rw [orb_succ, step_one, shift, coeff_mk, ih, show n + 1 + k = n + (k + 1) by omega]

/-- At `q = 1` the itinerary is the coefficient sequence. -/
theorem itin_one (f : 𝕊) (k : ℕ) : itin 1 f k = decide (coeff k f = 1) := by
  rw [itin, ← coeff_zero_eq_constantCoeff_apply, coeff_orb_one, zero_add]

/-- The odd steps of `F` under the shift are the powers of two. -/
theorem itin_one_F (k : ℕ) : itin 1 F k = true ↔ ∃ i, k = 2 ^ i := by
  rw [itin_one, decide_eq_true_iff, F]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [coeff_zero_eq_constantCoeff, map_mul, constantCoeff_X, zero_mul, zero_ne_one,
      false_iff, not_exists]
    intro i h
    exact absurd h.symm (pow_ne_zero i (by norm_num))
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [coeff_succ_X_mul, G, coeff_mk]
    split_ifs with h
    · simp only [true_iff]
      exact h
    · simp only [zero_ne_one, false_iff]
      exact h

/-- At most `m` odd steps among the first `2^m`. -/
theorem ones_itin_one_F (m : ℕ) : ones (itin 1 F) 0 (2 ^ m) ≤ m := by
  unfold ones
  have hsub : (Finset.Ico 0 (2 ^ m)).filter (fun k => itin 1 F k = true) ⊆
      (Finset.range m).image (fun i => 2 ^ i) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_Ico] at hk
    obtain ⟨i, rfl⟩ := (itin_one_F k).mp hk.2
    simp only [Finset.mem_image, Finset.mem_range]
    exact ⟨i, (Nat.pow_lt_pow_iff_right (by norm_num)).mp hk.1.2, rfl⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

/-- The orbit is an orbit of the `q = 1`, `d = 1` map with uniformizer `X`. -/
theorem isOrbitAt_one_F : IsOrbitAt (X : 𝕊) 1 1 (orb 1 F) (itin 1 F) :=
  isOrbitAt_orb 1 F (by simp)

/-- **The power law fails in characteristic 2.**  The algebraic irrational `F = ∑ X^(2^i)` takes no
power law of odd steps under the shadow of the shift. -/
@[blueprint (title := "Carry-free sibling: in characteristic 2 an algebraic irrational can have only log N odd steps")]
theorem not_powerLaw_charTwo_shift : ¬ ∃ (θ c : ℝ) (N₀ : ℕ), 0 < θ ∧ 0 < c ∧
    ∀ N ≥ N₀, c * (N : ℝ) ^ θ ≤ (ones (itin 1 F) 0 N : ℝ) := by
  rintro ⟨θ, c, N₀, hθ, hc, h⟩
  set r : ℝ := (2 : ℝ) ^ θ with hr
  have hr1 : 1 < r := Real.one_lt_rpow (by norm_num) hθ
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt 1 hr1
  have hev : ∀ᶠ m : ℕ in atTop, (m : ℝ) ^ 1 / r ^ m < c := hlim.eventually (gt_mem_nhds hc)
  obtain ⟨M, hM⟩ := eventually_atTop.mp hev
  set m := max M N₀
  have hm1 := hM m (le_max_left _ _)
  have hN : N₀ ≤ 2 ^ m := (le_max_right _ _).trans (Nat.lt_two_pow_self).le
  have h1 := h (2 ^ m) hN
  have h2 : (ones (itin 1 F) 0 (2 ^ m) : ℝ) ≤ m := by exact_mod_cast ones_itin_one_F m
  have e : ((2 ^ m : ℕ) : ℝ) ^ θ = r ^ m := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
  rw [e] at h1
  have hrm : 0 < r ^ m := pow_pos (by linarith) m
  rw [pow_one, div_lt_iff₀ hrm] at hm1
  linarith

end NormalNumbers.ConjugateDrift.CarryCharTwo
