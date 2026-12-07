/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.LatticeDecay
import NormalNumbers.CollatzMirror.FourierMixedNormal

/-!
# Every rate off the drift ray, on the `2`-side cone

Lane G, review lap 22.

The drift ray of the lattice walk is `x = 2y`; on it `‖ν̂(2^x 3^y)‖ ≍ x^{-1/2}` when the drift
constant is nonzero.  Strictly inside the cone `16y < x` the walk started at `(x, y)` reaches the
`2^x` axis at height `≥ x/2` except on an exponentially rare event, and never reaches the `3^y`
axis except on an exponentially rare event.  So the pointwise axis decay
(`exists_norm_nuHat_two_pow_le_pow`) propagates into the cone with every rate:
**`‖ν̂(c 2^x 3^y)‖ ≤ C_A (x+1)^{-A}` for `16y < x`, one constant for every two-map `ν` and every
twist `3 ∤ c`** (`exists_norm_nuHat_cone_le_pow`).
-/

namespace NormalNumbers.CollatzMirror

open MeasureTheory Finset
open NormalNumbers.ConjecturePoolCollatzFourier

/-- A binomial point mass at a shallow level is `≤ D/(n+1)^A`. -/
theorem choose_div_two_pow_le_small (A : ℕ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ n k : ℕ, 8 * k ≤ n →
    (n.choose k : ℝ) / 2 ^ n ≤ D / ((n : ℝ) + 1) ^ A := by
  obtain ⟨D, hD0, hD⟩ := exists_pow_mul_small_le A
  refine ⟨D, hD0, fun n k hk => ?_⟩
  have hmem : k ∈ (range (n + 1)).filter (fun k => 8 * k ≤ n) :=
    mem_filter.mpr ⟨mem_range.mpr (by omega), hk⟩
  have hs := (single_le_sum (f := fun k => (1 / 2 : ℝ) ^ n * (n.choose k : ℝ))
    (fun _ _ => by positivity) hmem).trans (sum_small_choose_le n)
  have he : (n.choose k : ℝ) / 2 ^ n = (1 / 2 : ℝ) ^ n * (n.choose k : ℝ) := by
    rw [one_div_pow, one_div_mul_eq_div]
  rw [he, le_div_iff₀ (by positivity)]
  have h0 : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ A := by positivity
  calc (1 / 2 : ℝ) ^ n * (n.choose k : ℝ) * ((n : ℝ) + 1) ^ A
      ≤ 2 ^ (n / 8) * (3 / 4 : ℝ) ^ n * ((n : ℝ) + 1) ^ A := mul_le_mul_of_nonneg_right hs h0
    _ = ((n : ℝ) + 1) ^ A * (2 ^ (n / 8) * (3 / 4 : ℝ) ^ n) := by ring
    _ ≤ D := hD n

/-- `C/(m+1)^A ≤ 2^A C/(x+1)^A` when `x + 1 ≤ 2(m+1)`. -/
theorem div_pow_le_of_half {A : ℕ} {C : ℝ} (hC : 0 ≤ C) {m x : ℕ} (h : x + 1 ≤ 2 * (m + 1)) :
    C / ((m : ℝ) + 1) ^ A ≤ 2 ^ A * C / ((x : ℝ) + 1) ^ A := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hx : (x : ℝ) + 1 ≤ 2 * ((m : ℝ) + 1) := by exact_mod_cast h
  have hp : ((x : ℝ) + 1) ^ A ≤ 2 ^ A * ((m : ℝ) + 1) ^ A := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hx A
  calc C * ((x : ℝ) + 1) ^ A ≤ C * (2 ^ A * ((m : ℝ) + 1) ^ A) := mul_le_mul_of_nonneg_left hp hC
    _ = 2 ^ A * C * ((m : ℝ) + 1) ^ A := by ring

/-- **Every rate inside the `2`-side cone.**  For every `A` one constant `C_A` with
`‖ν̂(c 2^x 3^y)‖ ≤ C_A/(x+1)^A` whenever `16y < x`, for every two-map `ν` and every `3 ∤ c`. -/
@[blueprint (title := "Collatz mirror: off the drift ray, in the cone 16y < x, the two-map transform at c 2^x 3^y decays faster than every power of x")]
theorem exists_norm_nuHat_cone_le_pow (A : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {ν : Measure ℝ}, IsTwoMapMeasure ν → ∀ c : ℕ, ¬ 3 ∣ c → ∀ x y : ℕ, 16 * y < x →
      ‖nuHat ν ((c : ℝ) * 2 ^ x * 3 ^ y)‖ ≤ C / ((x : ℝ) + 1) ^ A := by
  obtain ⟨C₂, hC₂, h2⟩ := exists_norm_nuHat_two_pow_le_pow (A + 1)
  obtain ⟨D, hD0, hD⟩ := choose_div_two_pow_le_small (A + 1)
  refine ⟨2 ^ (A + 1) * (C₂ + D) + D + C₂, by positivity, fun {ν} hν c hc x y hxy => ?_⟩
  have hxpos : (0 : ℝ) < (x : ℝ) + 1 := by positivity
  have hxA : (0 : ℝ) < ((x : ℝ) + 1) ^ A := by positivity
  -- `(x+1) · B/(x+1)^(A+1) = B/(x+1)^A`
  have hcount : ∀ (n : ℕ) (B : ℝ), 0 ≤ B → n ≤ x + 1 →
      (n : ℝ) * (B / ((x : ℝ) + 1) ^ (A + 1)) ≤ B / ((x : ℝ) + 1) ^ A := by
    intro n B hB hn
    have hn' : (n : ℝ) ≤ (x : ℝ) + 1 := by exact_mod_cast hn
    calc (n : ℝ) * (B / ((x : ℝ) + 1) ^ (A + 1)) ≤ ((x : ℝ) + 1) * (B / ((x : ℝ) + 1) ^ (A + 1)) :=
          mul_le_mul_of_nonneg_right hn' (by positivity)
      _ = B / ((x : ℝ) + 1) ^ A := by
          rw [pow_succ]; field_simp
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · simp only [pow_zero, mul_one]
    refine (h2 hν c hc x).trans ?_
    calc C₂ / ((x : ℝ) + 1) ^ (A + 1) ≤ C₂ / ((x : ℝ) + 1) ^ A := by
          refine div_le_div_of_nonneg_left hC₂ hxA ?_
          rw [pow_succ]; nlinarith [hxA]
      _ ≤ _ := div_le_div_of_nonneg_right (by nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) (A + 1)])
          hxA.le
  have hexit := nuHat_int_exit_formula hν (c : ℤ) x y hy
  simp only [Int.cast_natCast] at hexit
  rw [hexit]
  refine (norm_add_le _ _).trans ?_
  -- the `2^x` axis
  have hT1 : ‖∑ x' ∈ range x, ((x - x' - 1).choose (y - 1) : ℂ) / 2 ^ (x - x') *
      nuHat ν ((c : ℝ) * 2 ^ x' * 3 ^ 0)‖ ≤ 2 ^ (A + 1) * (C₂ + D) / ((x : ℝ) + 1) ^ A := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ x' ∈ range x, ‖((x - x' - 1).choose (y - 1) : ℂ) / 2 ^ (x - x') *
        nuHat ν ((c : ℝ) * 2 ^ x' * 3 ^ 0)‖
          ≤ 2 ^ (A + 1) * (C₂ + D) / ((x : ℝ) + 1) ^ (A + 1) := by
      intro x' hx'
      have hlt := mem_range.mp hx'
      rw [norm_mul, norm_cast_div_two_pow_lat, pow_zero, mul_one]
      obtain ⟨n, hn⟩ : ∃ n, x - x' = n + 1 := ⟨x - x' - 1, by omega⟩
      have hn1 : x - x' - 1 = n := by omega
      rw [hn1, hn]
      have hcoef : ((n.choose (y - 1) : ℕ) : ℝ) / 2 ^ (n + 1) ≤ (n.choose (y - 1) : ℝ) / 2 ^ n :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (by rw [pow_succ]; nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) n])
      by_cases hhalf : x ≤ 2 * x'
      · have hc1 : ((n.choose (y - 1) : ℕ) : ℝ) / 2 ^ (n + 1) ≤ 1 := by
          refine hcoef.trans ?_
          rw [div_le_one (by positivity)]
          exact_mod_cast Nat.choose_le_two_pow n (y - 1)
        have hb := (h2 hν c hc x').trans (div_pow_le_of_half (A := A + 1) hC₂ (by omega : x + 1 ≤ 2 * (x' + 1)))
        calc _ ≤ 1 * (2 ^ (A + 1) * C₂ / ((x : ℝ) + 1) ^ (A + 1)) :=
              mul_le_mul hc1 hb (norm_nonneg _) zero_le_one
          _ ≤ _ := by
              rw [one_mul]
              exact div_le_div_of_nonneg_right (by nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) (A + 1)])
                (by positivity)
      · push_neg at hhalf
        have hcD := hcoef.trans ((hD n (y - 1) (by omega)).trans
          (div_pow_le_of_half (A := A + 1) hD0 (by omega : x + 1 ≤ 2 * (n + 1))))
        calc _ ≤ 2 ^ (A + 1) * D / ((x : ℝ) + 1) ^ (A + 1) * 1 :=
              mul_le_mul hcD (norm_nuHat_le_one hν _) (norm_nonneg _) (by positivity)
          _ ≤ _ := by
              rw [mul_one]
              exact div_le_div_of_nonneg_right (by nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) (A + 1)])
                (by positivity)
    refine (sum_le_sum hterm).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]
    exact hcount x _ (by positivity) (by omega)
  -- the `3^y` axis: an exponentially rare exit
  have hT2 : ‖∑ y' ∈ Icc 1 y, (x.choose (y - y') : ℂ) / 2 ^ x *
      nuHat ν ((c : ℝ) * 2 ^ 0 * 3 ^ y')‖ ≤ D / ((x : ℝ) + 1) ^ A := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ y' ∈ Icc 1 y, ‖(x.choose (y - y') : ℂ) / 2 ^ x *
        nuHat ν ((c : ℝ) * 2 ^ 0 * 3 ^ y')‖ ≤ D / ((x : ℝ) + 1) ^ (A + 1) := by
      intro y' _
      rw [norm_mul, norm_cast_div_two_pow_lat]
      calc _ ≤ D / ((x : ℝ) + 1) ^ (A + 1) * 1 :=
            mul_le_mul (hD x (y - y') (by omega)) (norm_nuHat_le_one hν _) (norm_nonneg _)
              (by positivity)
        _ = _ := mul_one _
    refine (sum_le_sum hterm).trans ?_
    rw [sum_const, Nat.card_Icc, nsmul_eq_mul]
    exact hcount _ _ hD0 (by omega)
  calc _ ≤ 2 ^ (A + 1) * (C₂ + D) / ((x : ℝ) + 1) ^ A + D / ((x : ℝ) + 1) ^ A := add_le_add hT1 hT2
    _ ≤ (2 ^ (A + 1) * (C₂ + D) + D + C₂) / ((x : ℝ) + 1) ^ A := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by linarith) hxA.le

end NormalNumbers.CollatzMirror
