/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.ChangePoly

/-!
# The inert prime `3`: a quadratic relation for `fract (2047/3 · fract (2^h √2))`

The ARITHMETIC half of the repeated-choice argument, formalized here.  The combinatorial half
(`RepeatMarkers.repeats_of_rel`)
takes the relation below as its hypothesis.

Fix `h`, `P = ⌊2^h √2⌋`, `z = fract (2^h √2) = 2^h √2 - P`, `G = 2047`, `y = G z / 3`,
`n = ⌊y⌋`, `v = fract y = y - n`.

* `sq_identity`: `(z + P)^2 = 2 · 4^h`.
* `rel_y`: `3 y^2 + 2 G P y = G^2 (2 · 4^h - P^2) / 3`.
* **`rel`**: `3 v^2 + (6 n + 2 G P) v = a / 3` with `a : ℕ` and `3 ∤ a · 2^m` for every `m`
  (`not_three_dvd`: `a ≡ G^2 (2 · 4^h - P^2) ≡ 2 - P^2 ≢ 0 (mod 3)`, as `4 ≡ G ≡ 1` and
  `P^2 ≡ 0, 1`).  The constant is non-dyadic because `3` is inert, not because of `h`.
* **`changes`**: `ChangePoly.changes_of_poly` with `D = 2`: some `K` (depending on `h`) has
  `N ≤ K (changeCount v N + 1)^2` for every `N`, i.e. `Ω(√N)` binary digit changes in `v`.

**Weight.**  Elementary arithmetic feeding the signed-digit bridge; with it, a
quadratic avoider of the key `(2, 3, 0)` would need `Ω(√N)` repeated adjacent choices.
It does not rule out the key.  No literature premise, no axiom.
-/

namespace NormalNumbers.SqrtTwoRoutes.RepeatArithmetic

open NormalNumbers ChangeTransfer ChangePoly

/-- `(z + P)^2 = 2 · 4^h` for `z = fract (2^h √2)`, `P = ⌊2^h √2⌋`. -/
theorem sq_identity (h : ℕ) :
    (Int.fract ((2 : ℝ) ^ h * √2) + ⌊(2 : ℝ) ^ h * √2⌋) ^ 2 = 2 * 4 ^ h := by
  rw [add_comm, Int.floor_add_fract, mul_pow, Real.sq_sqrt (by norm_num), ← pow_mul,
    show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
  ring_nf

/-- `3 y^2 + 2 G P y = G^2 (2 · 4^h - P^2) / 3`, `y = G z / 3`. -/
theorem rel_y (h : ℕ) :
    3 * (2047 / 3 * Int.fract ((2 : ℝ) ^ h * √2)) ^ 2 +
      2 * 2047 * (⌊(2 : ℝ) ^ h * √2⌋ : ℝ) * (2047 / 3 * Int.fract ((2 : ℝ) ^ h * √2)) =
    2047 ^ 2 * (2 * 4 ^ h - (⌊(2 : ℝ) ^ h * √2⌋ : ℝ) ^ 2) / 3 := by
  have hs := sq_identity h
  set z := Int.fract ((2 : ℝ) ^ h * √2)
  set P : ℝ := (⌊(2 : ℝ) ^ h * √2⌋ : ℝ)
  have : z ^ 2 + 2 * P * z = 2 * 4 ^ h - P ^ 2 := by linear_combination hs
  linear_combination (2047 ^ 2 / 3 : ℝ) * this

/-- The numerator is prime to `3`. -/
theorem not_three_dvd (h : ℕ) (P n : ℤ) :
    ¬ (3 : ℤ) ∣ 2047 ^ 2 * (2 * 4 ^ h - P ^ 2) - 9 * n ^ 2 - 6 * 2047 * P * n := by
  have h4 : (4 : ℤ) ^ h % 3 = 1 := by
    induction h with
    | zero => norm_num
    | succ k ih => rw [pow_succ, Int.mul_emod, ih]; norm_num
  have hP2 : P ^ 2 % 3 = 0 ∨ P ^ 2 % 3 = 1 := by
    rcases (by omega : P % 3 = 0 ∨ P % 3 = 1 ∨ P % 3 = 2) with hp | hp | hp
    · left; rw [pow_two, Int.mul_emod, hp]; norm_num
    · right; rw [pow_two, Int.mul_emod, hp]; norm_num
    · right; rw [pow_two, Int.mul_emod, hp]; norm_num
  -- `2047^2 = 3 · 1396736 + 1` and `6 · 2047 = 3 · 4094`
  have key : 2047 ^ 2 * (2 * 4 ^ h - P ^ 2) - 9 * n ^ 2 - 6 * 2047 * P * n =
      3 * (1396736 * (2 * 4 ^ h - P ^ 2) - 3 * n ^ 2 - 4094 * P * n) + (2 * 4 ^ h - P ^ 2) := by
    ring
  rw [key]
  generalize 1396736 * (2 * 4 ^ h - P ^ 2) - 3 * n ^ 2 - 4094 * P * n = K
  generalize (4 : ℤ) ^ h = F at h4
  generalize P ^ 2 = Q at hP2
  omega

/-- **The relation for `v = fract y`**, with a non-dyadic constant `a / 3`. -/
theorem rel (h : ℕ) : ∃ e : ℕ → ℤ, ∃ a : ℕ,
    ∑ i ∈ Finset.range (2 + 1), (e i : ℝ) *
      Int.fract (2047 / 3 * Int.fract ((2 : ℝ) ^ h * √2)) ^ i = (a : ℝ) / 3 ∧
    ∀ m, ¬ 3 ∣ a * 2 ^ m := by
  set z := Int.fract ((2 : ℝ) ^ h * √2)
  set Pz : ℤ := ⌊(2 : ℝ) ^ h * √2⌋
  set y := 2047 / 3 * z
  set nz : ℤ := ⌊y⌋
  set v := Int.fract y
  have hz0 : 0 ≤ z := Int.fract_nonneg _
  have hy0 : 0 ≤ y := by positivity
  have hv0 : 0 ≤ v := Int.fract_nonneg _
  have hn0 : 0 ≤ nz := Int.floor_nonneg.mpr hy0
  have hP0 : 0 ≤ Pz := Int.floor_nonneg.mpr (by positivity)
  have hyv : y = nz + v := (Int.floor_add_fract y).symm
  set A : ℤ := 2047 ^ 2 * (2 * 4 ^ h - Pz ^ 2) - 9 * nz ^ 2 - 6 * 2047 * Pz * nz
  have hrelA : 3 * v ^ 2 + ((6 * nz + 2 * 2047 * Pz : ℤ) : ℝ) * v = (A : ℝ) / 3 := by
    have hy := rel_y h
    rw [← show y = 2047 / 3 * z from rfl, hyv] at hy
    simp only [A]; push_cast
    linear_combination hy
  have hA0 : 0 ≤ A := by
    have hlhs : (0 : ℝ) ≤ 3 * v ^ 2 + ((6 * nz + 2 * 2047 * Pz : ℤ) : ℝ) * v := by
      have : (0 : ℝ) ≤ ((6 * nz + 2 * 2047 * Pz : ℤ) : ℝ) := by
        exact_mod_cast (by omega : (0 : ℤ) ≤ 6 * nz + 2 * 2047 * Pz)
      positivity
    rw [hrelA] at hlhs
    have : (0 : ℝ) ≤ (A : ℝ) := by
      have := mul_nonneg hlhs (by norm_num : (0 : ℝ) ≤ 3)
      rwa [div_mul_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0)] at this
    exact_mod_cast this
  refine ⟨fun i => if i = 1 then 6 * nz + 2 * 2047 * Pz else if i = 2 then 3 else 0,
    A.toNat, ?_, ?_⟩
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    have hA : ((A.toNat : ℕ) : ℝ) = (A : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hA0
    rw [hA, ← hrelA]
    simp only [if_neg (show (0 : ℕ) ≠ 1 by norm_num), if_neg (show (0 : ℕ) ≠ 2 by norm_num),
      if_neg (show (2 : ℕ) ≠ 1 by norm_num)]
    push_cast; ring
  · intro m hdvd
    rcases (Nat.Prime.dvd_mul Nat.prime_three).mp hdvd with h3 | h3
    · apply not_three_dvd h Pz nz
      have : ((3 : ℕ) : ℤ) ∣ ((A.toNat : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr h3
      rwa [Int.toNat_of_nonneg hA0] at this
    · have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3
      omega

/-- **`Ω(√N)` changes**: for each `h`, some `K` has
`N ≤ K (changeCount (fract (2047/3 · fract (2^h √2))) N + 1)^2` for every `N`. -/
theorem changes (h : ℕ) : ∃ K : ℕ, ∀ N,
    N ≤ K * (changeCount (Int.fract (2047 / 3 * Int.fract ((2 : ℝ) ^ h * √2))) N + 1) ^ 2 := by
  obtain ⟨e, a, hrel, hnd⟩ := rel h
  exact changes_of_poly (Int.fract_nonneg _) (Int.fract_lt_one _) (by norm_num) e
    (by norm_num : (0 : ℕ) < 3) (by norm_num : (3 : ℕ) < 2 ^ 2) (by exact_mod_cast hrel) hnd

end NormalNumbers.SqrtTwoRoutes.RepeatArithmetic
