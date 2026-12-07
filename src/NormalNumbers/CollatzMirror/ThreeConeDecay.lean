/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.ThreeAxisDecayPow
import NormalNumbers.CollatzMirror.ConeDecay

/-!
# Every rate on the `3`-side of the lattice, and the `(x+y)^{-1/2}` law

Lane G, lap 23.  For `x < y` the lattice walk started at `(x, y)` (one `2` per step, one `3` with
probability `½`) can never empty its `3`-budget first, so it exits on the `3^y` axis, at height
`y' = y − Bin(x, ½)`.  Heights `y' < y/16` need `≥ 15x/16` successes, a binomial tail; all other
heights carry the every-rate axis decay `exists_norm_nuHat_three_pow_le_pow`.  So
**`‖ν̂(2^x 3^y)‖ ≤ C_A (y+1)^{-A}` for `x < y`** (`exists_norm_nuHat_three_cone_le_pow`).

With the `2`-side cone (`exists_norm_nuHat_cone_le_pow`, `16y < x`) and the lattice law
(`exists_norm_nuHat_lattice_le`, `C/√(x+1)` everywhere) this gives the law in the symmetric
variable: **`‖ν̂(2^x 3^y)‖ ≤ C/√(x+y+1)` for all `x, y`** (`exists_norm_nuHat_lattice_le_sum`).
-/

namespace NormalNumbers.CollatzMirror

open MeasureTheory Finset
open NormalNumbers.ConjecturePoolCollatzFourier

/-- **Every rate inside the `3`-side cone `x < y`.** -/
@[blueprint (title := "Collatz mirror: in the cone x < y the two-map transform at 2^x 3^y decays faster than every power of y")]
theorem exists_norm_nuHat_three_cone_le_pow (A : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {ν : Measure ℝ}, IsTwoMapMeasure ν → ∀ x y : ℕ, x < y →
      ‖nuHat ν ((2 : ℝ) ^ x * 3 ^ y)‖ ≤ C / ((y : ℝ) + 1) ^ A := by
  obtain ⟨C₃, hC₃, h3⟩ := exists_norm_nuHat_three_pow_le_pow (A + 1)
  obtain ⟨D, hD0, hD⟩ := choose_div_two_pow_le_small (A + 1)
  refine ⟨16 ^ (A + 1) * (C₃ + D), by positivity, fun {ν} hν x y hxy => ?_⟩
  have hy : 1 ≤ y := by omega
  have hyp : (0 : ℝ) < (y : ℝ) + 1 := by positivity
  have hexit := nuHat_int_exit_formula hν 1 x y hy
  simp only [Int.cast_one, one_mul] at hexit
  rw [hexit]
  have hfirst : ∑ x' ∈ range x, ((x - x' - 1).choose (y - 1) : ℂ) / 2 ^ (x - x') *
      nuHat ν ((2 : ℝ) ^ x' * 3 ^ 0) = 0 := by
    refine sum_eq_zero fun x' hx' => ?_
    rw [Nat.choose_eq_zero_of_lt (by have := mem_range.mp hx'; omega)]
    simp
  rw [hfirst, zero_add]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ y' ∈ Icc 1 y, ‖(x.choose (y - y') : ℂ) / 2 ^ x *
      nuHat ν ((2 : ℝ) ^ 0 * 3 ^ y')‖ ≤ 16 ^ (A + 1) * (C₃ + D) / ((y : ℝ) + 1) ^ (A + 1) := by
    intro y' hy'
    obtain ⟨hy'1, hy'y⟩ := mem_Icc.mp hy'
    rw [norm_mul, norm_cast_div_two_pow_lat, pow_zero, one_mul]
    have hmono : 16 ^ (A + 1) * C₃ / ((y : ℝ) + 1) ^ (A + 1) ≤
        16 ^ (A + 1) * (C₃ + D) / ((y : ℝ) + 1) ^ (A + 1) := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 16) (A + 1)]
    have hmono' : 16 ^ (A + 1) * D / ((y : ℝ) + 1) ^ (A + 1) ≤
        16 ^ (A + 1) * (C₃ + D) / ((y : ℝ) + 1) ^ (A + 1) := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 16) (A + 1)]
    by_cases hhigh : y ≤ 16 * y'
    · -- a high exit: the axis decay
      have hc1 : ((x.choose (y - y') : ℕ) : ℝ) / 2 ^ x ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact_mod_cast Nat.choose_le_two_pow x (y - y')
      have hb := (h3 hν y').trans (div_pow_le_of_le_mul (A + 1) (by positivity) hyp
        (by norm_num : (0 : ℝ) < 16) hC₃ (by push_cast; exact_mod_cast (by omega : y + 1 ≤ 16 * (y' + 1))))
      calc _ ≤ 1 * (16 ^ (A + 1) * C₃ / ((y : ℝ) + 1) ^ (A + 1)) :=
            mul_le_mul hc1 hb (norm_nonneg _) zero_le_one
        _ ≤ _ := by rw [one_mul]; exact hmono
    · -- a low exit: a binomial tail
      push_neg at hhigh
      by_cases hk : x < y - y'
      · rw [Nat.choose_eq_zero_of_lt hk]
        simp only [Nat.cast_zero, zero_div, zero_mul]
        positivity
      · push_neg at hk
        rw [← Nat.choose_symm hk]
        have hsmall := hD x (x - (y - y')) (by omega)
        have hx16 : y + 1 ≤ 16 * (x + 1) := by omega
        have hcD := hsmall.trans (div_pow_le_of_le_mul (A + 1) (by positivity) hyp
          (by norm_num : (0 : ℝ) < 16) hD0 (by push_cast; exact_mod_cast hx16))
        calc _ ≤ 16 ^ (A + 1) * D / ((y : ℝ) + 1) ^ (A + 1) * 1 :=
              mul_le_mul hcD (norm_nuHat_le_one hν _) (norm_nonneg _) (by positivity)
          _ ≤ _ := by rw [mul_one]; exact hmono'
  refine (sum_le_sum hterm).trans ?_
  rw [sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
  have hyy : (y : ℝ) ≤ (y : ℝ) + 1 := by linarith
  calc (y : ℝ) * (16 ^ (A + 1) * (C₃ + D) / ((y : ℝ) + 1) ^ (A + 1))
      ≤ ((y : ℝ) + 1) * (16 ^ (A + 1) * (C₃ + D) / ((y : ℝ) + 1) ^ (A + 1)) :=
        mul_le_mul_of_nonneg_right hyy (by positivity)
    _ = 16 ^ (A + 1) * (C₃ + D) / ((y : ℝ) + 1) ^ A := by
        rw [pow_succ]; field_simp; ring

/-- `C/√a ≤ 2C/√b` when `b ≤ 4a`. -/
theorem div_sqrt_le_two_mul {C a b : ℝ} (hC : 0 ≤ C) (ha : 0 < a) (hb : 0 < b) (hab : b ≤ 4 * a) :
    C / √a ≤ 2 * C / √b := by
  have hsa := Real.sqrt_pos.2 ha
  have hsb := Real.sqrt_pos.2 hb
  have h4 : √(4 * a) = 2 * √a := by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hle : √b ≤ 2 * √a := h4 ▸ Real.sqrt_le_sqrt hab
  rw [div_le_div_iff₀ hsa hsb]
  calc C * √b ≤ C * (2 * √a) := mul_le_mul_of_nonneg_left hle hC
    _ = 2 * C * √a := by ring

/-- **The lattice law in the symmetric variable**: `‖ν̂(2^x 3^y)‖ ≤ C/√(x+y+1)` for all `x, y`.
On `x ≥ y` this is `exists_norm_nuHat_lattice_le`; on `x < y` the `3`-side cone gives every
rate.  Sharp on the drift ray `x = 2y` when the drift constant is nonzero. -/
@[blueprint (title := "Collatz mirror: on the whole {2,3} lattice the two-map transform at 2^x 3^y is O((x+y+1)^(-1/2))")]
theorem exists_norm_nuHat_lattice_le_sum {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : ℕ,
      ‖nuHat ν ((2 : ℝ) ^ x * 3 ^ y)‖ ≤ C / √((x : ℝ) + y + 1) := by
  obtain ⟨CL, hCL, hL⟩ := exists_norm_nuHat_lattice_le hν
  obtain ⟨C₃, hC₃, h3⟩ := exists_norm_nuHat_three_cone_le_pow 1
  refine ⟨2 * CL + 2 * C₃, by positivity, fun x y => ?_⟩
  have hxy : (0 : ℝ) < (x : ℝ) + y + 1 := by positivity
  have hsq : (0 : ℝ) < √((x : ℝ) + y + 1) := Real.sqrt_pos.2 hxy
  rcases lt_or_ge x y with h | h
  · have hy : (0 : ℝ) < (y : ℝ) + 1 := by positivity
    have h1 := h3 hν x y h
    rw [pow_one] at h1
    have hs : √((y : ℝ) + 1) ≤ (y : ℝ) + 1 := by
      calc √((y : ℝ) + 1) ≤ √(((y : ℝ) + 1) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith)
        _ = (y : ℝ) + 1 := Real.sqrt_sq hy.le
    have h2 : C₃ / ((y : ℝ) + 1) ≤ C₃ / √((y : ℝ) + 1) :=
      div_le_div_of_nonneg_left hC₃ (Real.sqrt_pos.2 hy) hs
    have hxR : (x : ℝ) ≤ y := by exact_mod_cast h.le
    have h4 := div_sqrt_le_two_mul hC₃ hy hxy (by linarith)
    calc _ ≤ 2 * C₃ / √((x : ℝ) + y + 1) := h1.trans (h2.trans h4)
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hsq.le
  · have hx : (0 : ℝ) < (x : ℝ) + 1 := by positivity
    have hyR : (y : ℝ) ≤ x := by exact_mod_cast h
    have h4 := div_sqrt_le_two_mul hCL hx hxy (by linarith)
    calc _ ≤ 2 * CL / √((x : ℝ) + y + 1) := (hL x y).trans h4
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hsq.le

end NormalNumbers.CollatzMirror
