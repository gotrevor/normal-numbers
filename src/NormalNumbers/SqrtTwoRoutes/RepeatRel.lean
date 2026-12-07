/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.TwoFrequency

/-!
# The inert-three relation in the shared interface form

The interface for `RepeatMarkers.repeats_of_rel`, with a
sign-safe normalization.

`P = ⌊2^h √2⌋`, `y = 2047/3 · orb √2 h`, `n = ⌊y⌋`, `v = fract y`, `T = 2047 P + 3 n`,
`J = 2047^2 (2 · 4^h) - T^2`.

* `sq_identity`: `(orb √2 h + P)^2 = 2 · 4^h`.
* `sq_T`: `(3 v + T)^2 = 2047^2 · 2 · 4^h`, since `3 v + T = 3 y + 2047 P = 2047 (z + P)`.
* `J_mod`: `J % 3 ≠ 0` (`T ≡ P`, `4 ≡ 2047 ≡ 1 (mod 3)`, `P^2 ≡ 0, 1`).
* **`rel_small`**: `∃ e a, 0 < a ∧ a < 3 ∧ Σ_(i < 3) e_i v^i = a / 3`, with
  `e = (-(J / 3), 2T, 3)` and `a = J % 3`.
* `rel_small_nd`: the same with `∀ m, ¬ 3 ∣ a · 2^m`, the `hnd` of `repeats_of_rel`.

**Weight.**  Elementary; the arithmetic hypothesis of `repeats_of_rel` for `x = √2` at every
`n₀ = h`.  It does not rule out the key `(2, 3, 0)`.
-/

namespace NormalNumbers.SqrtTwoRoutes.RepeatRel

open TwoFrequency

/-- `(z + P)^2 = 2 · 4^h` for `z = orb √2 h`, `P = ⌊2^h √2⌋`. -/
theorem sq_identity (h : ℕ) :
    (orb √2 h + ⌊(2 : ℝ) ^ h * √2⌋) ^ 2 = 2 * 4 ^ h := by
  unfold orb
  rw [add_comm, Int.floor_add_fract, mul_pow, Real.sq_sqrt (by norm_num), ← pow_mul,
    show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
  ring_nf

/-- `J % 3 ≠ 0` for `J = 2047^2 (2 · 4^h) - (2047 P + 3 n)^2`. -/
theorem J_mod (h : ℕ) (P n : ℤ) : (2047 ^ 2 * (2 * 4 ^ h) - (2047 * P + 3 * n) ^ 2) % 3 ≠ 0 := by
  have h4 : (4 : ℤ) ^ h % 3 = 1 := by
    induction h with
    | zero => norm_num
    | succ k ih => rw [pow_succ, Int.mul_emod, ih]; norm_num
  have hP2 : P ^ 2 % 3 = 0 ∨ P ^ 2 % 3 = 1 := by
    rcases (by omega : P % 3 = 0 ∨ P % 3 = 1 ∨ P % 3 = 2) with hp | hp | hp
    · left; rw [pow_two, Int.mul_emod, hp]; norm_num
    · right; rw [pow_two, Int.mul_emod, hp]; norm_num
    · right; rw [pow_two, Int.mul_emod, hp]; norm_num
  -- `2047^2 = 3 · 1396736 + 1`, `2 · 2047 · 3 = 3 · 4094`
  have key : 2047 ^ 2 * (2 * 4 ^ h) - (2047 * P + 3 * n) ^ 2 =
      3 * (1396736 * (2 * 4 ^ h - P ^ 2) - 4094 * P * n - 3 * n ^ 2) + (2 * 4 ^ h - P ^ 2) := by
    ring
  rw [key]
  generalize 1396736 * (2 * 4 ^ h - P ^ 2) - 4094 * P * n - 3 * n ^ 2 = K
  generalize (4 : ℤ) ^ h = F at h4
  generalize P ^ 2 = Q at hP2
  omega

/-- **The relation with a small constant** (the shared interface). -/
theorem rel_small (h : ℕ) : ∃ e : ℕ → ℤ, ∃ a : ℕ, 0 < a ∧ a < 3 ∧
    ∑ i ∈ Finset.range 3, (e i : ℝ) * Int.fract (2047 / 3 * orb √2 h) ^ i = (a : ℝ) / 3 := by
  set z := orb √2 h
  set P : ℤ := ⌊(2 : ℝ) ^ h * √2⌋
  set y := 2047 / 3 * z
  set n : ℤ := ⌊y⌋
  set v := Int.fract y
  set T : ℤ := 2047 * P + 3 * n
  set J : ℤ := 2047 ^ 2 * (2 * 4 ^ h) - T ^ 2
  have hyv : y = n + v := (Int.floor_add_fract y).symm
  have hsq : (3 * v + T) ^ 2 = (2047 : ℝ) ^ 2 * (2 * 4 ^ h) := by
    have hs := sq_identity h
    have e3 : 3 * v + (T : ℝ) = 2047 * (z + P) := by
      have : v = y - n := by rw [hyv]; ring
      simp only [T]; push_cast; rw [this]; simp only [y]; ring
    rw [e3, mul_pow, hs]
  have hJ : 3 * v ^ 2 + 2 * (T : ℝ) * v = (J : ℝ) / 3 := by
    simp only [J]; push_cast
    linear_combination hsq / 3
  have hJ3 : (J : ℝ) = 3 * ((J / 3 : ℤ) : ℝ) + ((J % 3 : ℤ) : ℝ) := by
    have := Int.emod_add_ediv_mul J 3
    have h' : J = 3 * (J / 3) + J % 3 := by linarith
    exact_mod_cast h'
  have hm0 : 0 ≤ J % 3 := Int.emod_nonneg _ (by norm_num)
  have hm3 : J % 3 < 3 := Int.emod_lt_of_pos _ (by norm_num)
  have hne : J % 3 ≠ 0 := J_mod h P n
  refine ⟨fun i => if i = 0 then -(J / 3) else if i = 1 then 2 * T else 3, (J % 3).toNat,
    by omega, by omega, ?_⟩
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have ha : (((J % 3).toNat : ℕ) : ℝ) = ((J % 3 : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hm0
  rw [ha]
  simp only [if_neg (show (1 : ℕ) ≠ 0 by norm_num),
    if_neg (show (2 : ℕ) ≠ 0 by norm_num), if_neg (show (2 : ℕ) ≠ 1 by norm_num)]
  push_cast
  linear_combination hJ + hJ3 / 3

/-- **With the non-dyadic condition** of `RepeatMarkers.repeats_of_rel`. -/
theorem rel_small_nd (h : ℕ) : ∃ e : ℕ → ℤ, ∃ a : ℕ, 0 < a ∧ a < 3 ∧
    ∑ i ∈ Finset.range 3, (e i : ℝ) * Int.fract (2047 / 3 * orb √2 h) ^ i = (a : ℝ) / 3 ∧
    ∀ m, ¬ 3 ∣ a * 2 ^ m := by
  obtain ⟨e, a, h0, h3, hrel⟩ := rel_small h
  refine ⟨e, a, h0, h3, hrel, fun m hdvd => ?_⟩
  rcases (Nat.Prime.dvd_mul Nat.prime_three).mp hdvd with h' | h'
  · have := Nat.le_of_dvd h0 h'; omega
  · have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h'; omega

end NormalNumbers.SqrtTwoRoutes.RepeatRel
