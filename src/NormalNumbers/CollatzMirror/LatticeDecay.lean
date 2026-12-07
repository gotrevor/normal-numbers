/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.AxisDecayPow

/-!
# The `x^{-1/2}` law on the whole `{2,3}` lattice

Lane G, review lap 22.

**`‖ν̂(2^x 3^y)‖ ≤ C (x+1)^{-1/2}` for every `x, y`** (`exists_norm_nuHat_lattice_le`), with `C`
depending only on `ν`.  On the ray `12^a` (`x = 2a`) this is `O(a^{-1/2})`, the exact order of
`exists_lower_bound_nuHat_twelve_pow` when the drift constant is nonzero: the drift ray is the
worst case of the lattice, uniformly in the `3`-exponent.

Route: the stopped lattice walk (`nuHat_exit_formula`) writes `ν̂(2^x 3^y)` as a binomial average
of the `3^y` axis (point masses `≤ (x+1)^{-1/2}`, `choose_div_two_pow_le`) plus a negative-binomial
average of the `2^x` axis.  If `x ≤ 16y`, the negative-binomial point masses are `≤ y^{-1/2}`,
which is `≤ 5(x+1)^{-1/2}`; both axes are absolutely summable (`summable_nuHat_two_pow`,
`summable_nuHat_three_pow`).  If `16y < x`, the walk exits on the `2^x` axis at `x' ≥ x/2`
except on an exponentially rare event (`sum_small_choose_le`), and there the pointwise axis decay
(`exists_norm_nuHat_two_pow_le_pow`) gives `O((x+1)^{-2})` per term.
-/

namespace NormalNumbers.CollatzMirror

open MeasureTheory Finset
open NormalNumbers.ConjecturePoolCollatzFourier

/-- `1/√a ≤ k/√b` when `b ≤ k² a`. -/
theorem one_div_sqrt_le {a b k : ℝ} (ha : 0 < a) (hb : 0 < b) (hk : 0 ≤ k) (hab : b ≤ k ^ 2 * a) :
    1 / √a ≤ k / √b := by
  have hsa : 0 < √a := Real.sqrt_pos.mpr ha
  have hsb : 0 < √b := Real.sqrt_pos.mpr hb
  rw [div_le_div_iff₀ hsa hsb, one_mul]
  calc √b ≤ √(k ^ 2 * a) := Real.sqrt_le_sqrt hab
    _ = k * √a := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hk]

/-- `‖(n : ℂ) / 2^m‖ = n / 2^m`. -/
theorem norm_cast_div_two_pow_lat (n m : ℕ) : ‖((n : ℂ) / 2 ^ m)‖ = (n : ℝ) / 2 ^ m := by
  rw [show ((n : ℂ) / 2 ^ m) = (((n : ℝ) / 2 ^ m : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- `1/(x+1) ≤ 1/√(x+1)`. -/
theorem one_div_le_one_div_sqrt (x : ℕ) : 1 / ((x : ℝ) + 1) ≤ 1 / √((x : ℝ) + 1) := by
  have h1 : (1 : ℝ) ≤ (x : ℝ) + 1 := by linarith [(Nat.cast_nonneg x : (0 : ℝ) ≤ x)]
  have hs : √((x : ℝ) + 1) ≤ (x : ℝ) + 1 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity)) hs

/-- **The `x^{-1/2}` law on the `{2,3}` lattice.**  For every two-map measure `ν` there is `C`
with `‖ν̂(2^x 3^y)‖ ≤ C/√(x+1)` for all `x, y`.  Sharp on the ray `12^a` when the drift constant
is nonzero (`exists_lower_bound_nuHat_twelve_pow`). -/
@[blueprint (title := "Collatz mirror: on the whole {2,3} lattice the two-map transform is O(x^(-1/2)) uniformly in the 3-exponent, the order of the drift ray")]
theorem exists_norm_nuHat_lattice_le {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : ℕ, ‖nuHat ν ((2 : ℝ) ^ x * 3 ^ y)‖ ≤ C / √((x : ℝ) + 1) := by
  obtain ⟨C₂, hC₂, h2⟩ := exists_norm_nuHat_two_pow_le_pow 2
  obtain ⟨D, hD0, hD⟩ := exists_pow_mul_small_le 2
  have hax : ∀ x : ℕ, ‖nuHat ν ((2 : ℝ) ^ x)‖ ≤ C₂ / ((x : ℝ) + 1) ^ 2 := by
    intro x
    have := h2 hν 1 (by norm_num) x
    simpa using this
  have hS2 := summable_nuHat_two_pow hν
  have hS3 := summable_nuHat_three_pow hν
  set S₂ := ∑' x : ℕ, ‖nuHat ν ((2 : ℝ) ^ x)‖ with hS₂
  set S₃ := ∑' y : ℕ, ‖nuHat ν ((3 : ℝ) ^ y)‖ with hS₃
  have hS₂0 : 0 ≤ S₂ := tsum_nonneg fun _ => norm_nonneg _
  have hS₃0 : 0 ≤ S₃ := tsum_nonneg fun _ => norm_nonneg _
  refine ⟨5 * S₂ + S₃ + 4 * (C₂ + D) + C₂ + 1, by positivity, fun x y => ?_⟩
  have hxpos : (0 : ℝ) < (x : ℝ) + 1 := by positivity
  have hsx : (0 : ℝ) < √((x : ℝ) + 1) := Real.sqrt_pos.mpr hxpos
  have hinv := one_div_le_one_div_sqrt x
  -- the axes
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp only [pow_zero, one_mul, Nat.cast_zero, zero_add, Real.sqrt_one, div_one]
    refine (norm_nuHat_le_one hν _).trans ?_
    nlinarith
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · simp only [pow_zero, mul_one]
    refine (hax x).trans ?_
    have h1 : C₂ / ((x : ℝ) + 1) ^ 2 ≤ C₂ / √((x : ℝ) + 1) := by
      have hsq : √((x : ℝ) + 1) ≤ ((x : ℝ) + 1) ^ 2 := by
        rw [Real.sqrt_le_left (by positivity)]
        have h1 : (1 : ℝ) ≤ (x : ℝ) + 1 := by linarith [(Nat.cast_nonneg x : (0 : ℝ) ≤ x)]
        calc (x : ℝ) + 1 = ((x : ℝ) + 1) ^ 1 := (pow_one _).symm
          _ ≤ ((x : ℝ) + 1) ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
          _ = (((x : ℝ) + 1) ^ 2) ^ 2 := by ring
      exact div_le_div_of_nonneg_left hC₂ hsx hsq
    refine h1.trans (div_le_div_of_nonneg_right ?_ hsx.le)
    nlinarith
  -- interior: the exit formula
  rw [nuHat_exit_formula hν x y hx hy]
  refine (norm_add_le _ _).trans ?_
  -- the `3^y` axis
  have hT2 : ‖∑ y' ∈ Icc 1 y, ((x.choose (y - y') : ℂ) / 2 ^ x * nuHat ν ((3 : ℝ) ^ y'))‖
      ≤ S₃ / √((x : ℝ) + 1) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ y' ∈ Icc 1 y, ‖(x.choose (y - y') : ℂ) / 2 ^ x * nuHat ν ((3 : ℝ) ^ y')‖
        ≤ ∑ y' ∈ Icc 1 y, 1 / √((x : ℝ) + 1) * ‖nuHat ν ((3 : ℝ) ^ y')‖ := by
          refine sum_le_sum fun y' _ => ?_
          rw [norm_mul, norm_cast_div_two_pow_lat]
          exact mul_le_mul_of_nonneg_right (BinomialLocal.choose_div_two_pow_le x _) (norm_nonneg _)
      _ = 1 / √((x : ℝ) + 1) * ∑ y' ∈ Icc 1 y, ‖nuHat ν ((3 : ℝ) ^ y')‖ := by rw [mul_sum]
      _ ≤ 1 / √((x : ℝ) + 1) * S₃ :=
          mul_le_mul_of_nonneg_left (hS3.sum_le_tsum _ fun _ _ => norm_nonneg _) (by positivity)
      _ = S₃ / √((x : ℝ) + 1) := by ring
  -- the `2^x` axis
  have hT1 : ‖∑ x' ∈ range x,
      (((x - x' - 1).choose (y - 1) : ℂ) / 2 ^ (x - x') * nuHat ν ((2 : ℝ) ^ x'))‖
      ≤ (5 * S₂ + 4 * (C₂ + D)) / √((x : ℝ) + 1) := by
    refine (norm_sum_le _ _).trans ?_
    simp_rw [norm_mul, norm_cast_div_two_pow_lat]
    -- the coefficient as a binomial point mass
    have hcoef : ∀ x' ∈ range x, ((x - x' - 1).choose (y - 1) : ℝ) / 2 ^ (x - x')
        ≤ (1 / 2 : ℝ) ^ (x - x' - 1) * ((x - x' - 1).choose (y - 1) : ℝ) := by
      intro x' hx'
      have hlt := mem_range.mp hx'
      obtain ⟨n, hn⟩ : ∃ n, x - x' = n + 1 := ⟨x - x' - 1, by omega⟩
      rw [hn, Nat.add_sub_cancel, pow_succ, one_div_pow, one_div_mul_eq_div]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) n])
    by_cases hcase : x ≤ 16 * y
    · -- negative-binomial point masses are `≤ 5/√(x+1)`
      have hpt : ∀ x' ∈ range x, ((x - x' - 1).choose (y - 1) : ℝ) / 2 ^ (x - x')
          ≤ 5 / √((x : ℝ) + 1) := by
        intro x' hx'
        have hlt := mem_range.mp hx'
        refine (hcoef x' hx').trans ?_
        by_cases hk : y - 1 ≤ x - x' - 1
        · have hb := BinomialLocal.choose_div_two_pow_le (x - x' - 1) (y - 1)
          rw [one_div_pow, one_div_mul_eq_div]
          refine hb.trans (one_div_sqrt_le (by positivity) hxpos (by norm_num) ?_)
          have : x + 1 ≤ 25 * ((x - x' - 1) + 1) := by omega
          have h' : ((x : ℝ) + 1) ≤ 25 * (((x - x' - 1 : ℕ) : ℝ) + 1) := by exact_mod_cast this
          nlinarith
        · rw [Nat.choose_eq_zero_of_lt (by omega)]
          simp only [Nat.cast_zero, mul_zero]
          positivity
      calc ∑ x' ∈ range x, ((x - x' - 1).choose (y - 1) : ℝ) / 2 ^ (x - x') *
            ‖nuHat ν ((2 : ℝ) ^ x')‖
          ≤ ∑ x' ∈ range x, 5 / √((x : ℝ) + 1) * ‖nuHat ν ((2 : ℝ) ^ x')‖ :=
            sum_le_sum fun x' hx' => mul_le_mul_of_nonneg_right (hpt x' hx') (norm_nonneg _)
        _ = 5 / √((x : ℝ) + 1) * ∑ x' ∈ range x, ‖nuHat ν ((2 : ℝ) ^ x')‖ := by rw [mul_sum]
        _ ≤ 5 / √((x : ℝ) + 1) * S₂ :=
            mul_le_mul_of_nonneg_left (hS2.sum_le_tsum _ fun _ _ => norm_nonneg _) (by positivity)
        _ ≤ (5 * S₂ + 4 * (C₂ + D)) / √((x : ℝ) + 1) := by
            rw [div_mul_eq_mul_div]
            exact div_le_div_of_nonneg_right (by nlinarith [hC₂, hD0]) hsx.le
    · -- the walk exits late on the `2^x` axis except on a rare event
      push_neg at hcase
      have hterm : ∀ x' ∈ range x, ((x - x' - 1).choose (y - 1) : ℝ) / 2 ^ (x - x') *
          ‖nuHat ν ((2 : ℝ) ^ x')‖ ≤ 4 * (C₂ + D) / ((x : ℝ) + 1) ^ 2 := by
        intro x' hx'
        have hlt := mem_range.mp hx'
        have hc0 : (0 : ℝ) ≤ ((x - x' - 1).choose (y - 1) : ℝ) / 2 ^ (x - x') := by positivity
        by_cases hhalf : x ≤ 2 * x'
        · -- late exit: the axis value is small
          have hc1 : ((x - x' - 1).choose (y - 1) : ℝ) / 2 ^ (x - x') ≤ 1 := by
            rw [div_le_one (by positivity)]
            have := Nat.choose_le_two_pow (x - x' - 1) (y - 1)
            have h2' : 2 ^ (x - x' - 1) ≤ 2 ^ (x - x') := Nat.pow_le_pow_right (by norm_num) (by omega)
            exact_mod_cast this.trans h2'
          have hx2 : (x : ℝ) + 1 ≤ 2 * ((x' : ℝ) + 1) := by
            have : x + 1 ≤ 2 * (x' + 1) := by omega
            exact_mod_cast this
          have hb : ‖nuHat ν ((2 : ℝ) ^ x')‖ ≤ 4 * C₂ / ((x : ℝ) + 1) ^ 2 := by
            refine (hax x').trans ?_
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have hp : ((x : ℝ) + 1) ^ 2 ≤ 4 * ((x' : ℝ) + 1) ^ 2 := by nlinarith [hx2, hxpos]
            nlinarith [mul_le_mul_of_nonneg_left hp hC₂]
          calc _ ≤ 1 * (4 * C₂ / ((x : ℝ) + 1) ^ 2) :=
                mul_le_mul hc1 hb (norm_nonneg _) zero_le_one
            _ ≤ 4 * (C₂ + D) / ((x : ℝ) + 1) ^ 2 := by
                rw [one_mul]
                exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
        · -- early exit: exponentially rare
          push_neg at hhalf
          set n := x - x' - 1 with hn
          have h8 : 8 * (y - 1) ≤ n := by omega
          have hmem : y - 1 ∈ (range (n + 1)).filter (fun k => 8 * k ≤ n) :=
            mem_filter.mpr ⟨mem_range.mpr (by omega), h8⟩
          have hsingle := (single_le_sum (f := fun k => (1 / 2 : ℝ) ^ n * (n.choose k : ℝ))
            (fun _ _ => by positivity) hmem).trans (sum_small_choose_le n)
          have hDn := hD n
          have hn2 : (x : ℝ) + 1 ≤ 2 * ((n : ℝ) + 1) := by
            have : x + 1 ≤ 2 * (n + 1) := by omega
            exact_mod_cast this
          have hcD : ((x - x' - 1).choose (y - 1) : ℝ) / 2 ^ (x - x') ≤ 4 * D / ((x : ℝ) + 1) ^ 2 := by
            refine (hcoef x' hx').trans ?_
            refine hsingle.trans ?_
            rw [le_div_iff₀ (by positivity)]
            have hp : ((x : ℝ) + 1) ^ 2 ≤ 4 * ((n : ℝ) + 1) ^ 2 := by nlinarith
            have h0 : (0 : ℝ) ≤ 2 ^ (n / 8) * (3 / 4 : ℝ) ^ n := by positivity
            nlinarith
          calc _ ≤ 4 * D / ((x : ℝ) + 1) ^ 2 * 1 :=
                mul_le_mul hcD (norm_nuHat_le_one hν _) (norm_nonneg _) (by positivity)
            _ ≤ 4 * (C₂ + D) / ((x : ℝ) + 1) ^ 2 := by
                rw [mul_one]
                exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
      refine (sum_le_sum hterm).trans ?_
      rw [sum_const, card_range, nsmul_eq_mul]
      have hE : (x : ℝ) * (4 * (C₂ + D) / ((x : ℝ) + 1) ^ 2) ≤ 4 * (C₂ + D) / ((x : ℝ) + 1) := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hxpos]
        have : (0 : ℝ) ≤ 4 * (C₂ + D) := by positivity
        nlinarith
      refine hE.trans ?_
      calc 4 * (C₂ + D) / ((x : ℝ) + 1) = 4 * (C₂ + D) * (1 / ((x : ℝ) + 1)) := by ring
        _ ≤ 4 * (C₂ + D) * (1 / √((x : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hinv (by positivity)
        _ ≤ (5 * S₂ + 4 * (C₂ + D)) / √((x : ℝ) + 1) := by
            rw [mul_one_div]
            exact div_le_div_of_nonneg_right (by nlinarith) hsx.le
  calc _ ≤ (5 * S₂ + 4 * (C₂ + D)) / √((x : ℝ) + 1) + S₃ / √((x : ℝ) + 1) := add_le_add hT1 hT2
    _ ≤ (5 * S₂ + S₃ + 4 * (C₂ + D) + C₂ + 1) / √((x : ℝ) + 1) := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by nlinarith) hsx.le

end NormalNumbers.CollatzMirror
