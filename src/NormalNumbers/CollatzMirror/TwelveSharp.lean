/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.TwelveRate
import NormalNumbers.CollatzMirror.BinomialProfileSharp

/-!
# Base 12 is slow, unconditionally

Lane G, lap 25.  `TwelveRate.lean` proved that the base-12 fixed-time law of the mirror,
`fract(12^t x)` under a mirror measure, has Weyl coefficients `O(1/√t)`, and that the first one is
`≥ c/√t` *if* `K ≠ 0`.  With `driftDistributionNonzero` (some `K_k ≠ 0`,
`BinomialProfileSharp.lean`) the lower bound holds at the frequency `k`, unconditionally:

**`exists_lower_bound_twelve_weyl_uncond`**: for every two-map measure `ν` there are an integer
`k ≠ 0` and `c > 0` with `‖measWeyl(ν ∘ hMap⁻¹, fract(12^t ·), k)‖ ≥ c/√t` for all large `t`.

So the base-12 fixed-time equidistribution of mirrors has rate exactly of order `t^{-1/2}` at that
frequency: base 12 (and every base `2^{2q}3^q`) is genuinely slower than the bases `2^p 3^q`,
`p ≠ 2q`, which equidistribute at every polynomial rate (`mirror_fixedTime_smooth_rate`).
-/

namespace NormalNumbers.CollatzMirror

open MeasureTheory Finset Filter Topology
open NormalNumbers.ConjecturePoolCollatzFourier

/-- **Base 12, lower bound, unconditional.**  Some Weyl coefficient of the base-12 fixed-time law
of the mirror is `≥ c/√t` for all large `t`. -/
@[blueprint (title := "Collatz mirror: the base-12 fixed-time law of the mirror has a Weyl coefficient at least c/sqrt t (unconditional)")]
theorem exists_lower_bound_twelve_weyl_uncond {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) :
    ∃ k : ℤ, k ≠ 0 ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℕ in atTop,
      c / √(t : ℝ) ≤
        ‖PrimeModel.Quant.measWeyl (ν.map hMap) (fun x => Int.fract (12 ^ t * x)) k‖ := by
  obtain ⟨k, hk, hKk⟩ := driftDistributionNonzero hν
  have hk2 : (2 * k : ℤ) ≠ 0 := mul_ne_zero (by norm_num) hk
  have h4 : driftTwist ν (4 * k) = driftTwist ν k := by
    rw [show (4 : ℤ) * k = 2 * (2 * k) by ring, driftTwist_two_mul hν hk2,
      driftTwist_two_mul hν hk]
  have hk4 : (4 * k : ℤ) ≠ 0 := mul_ne_zero (by norm_num) hk
  obtain ⟨c, hc, hev⟩ := exists_lower_bound_nuHat_twist hν hk4 (by rw [h4]; exact hKk)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine ⟨k, hk, c, hc, eventually_atTop.2 ⟨N + 2, fun t ht => ?_⟩⟩
  obtain ⟨a, rfl⟩ : ∃ a, t = a + 1 := ⟨t - 1, by omega⟩
  have hlow := hN a (by omega)
  rw [norm_measWeyl_mirror_scale hν]
  have e : (k : ℝ) * 12 ^ (a + 1) / 3 = ((4 * k : ℤ) : ℝ) * 2 ^ (2 * a) * 3 ^ a := by
    push_cast
    rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, mul_pow, ← pow_mul]
    ring
  rw [e]
  refine le_trans ?_ hlow
  have ha : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  refine div_le_div_of_nonneg_left hc.le (Real.sqrt_pos.2 ha) (Real.sqrt_le_sqrt ?_)
  push_cast; linarith

/-- **The logarithmic rate is sharp** (unconditional): `ν̂(ξ)` is not `o((log ξ)^{-1/2})`.  Along
`ξ = |k| 12^a` with `K_k ≠ 0`, `‖ν̂(ξ)‖ ≥ c/√a ≥ c/√(log ξ)`. -/
@[blueprint (title := "Collatz mirror measure: |nu-hat(xi)| >= c/sqrt(log xi) for arbitrarily large xi (sharp logarithmic order, unconditional)")]
theorem exists_large_nuHat_log {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) :
    ∃ c : ℝ, 0 < c ∧ ∀ L : ℝ, ∃ ξ : ℝ, L ≤ ξ ∧ c / √(Real.log ξ) ≤ ‖nuHat ν ξ‖ := by
  obtain ⟨k, hk, hKk⟩ := driftDistributionNonzero hν
  obtain ⟨c, hc, hev⟩ := exists_lower_bound_nuHat_twist hν hk hKk
  refine ⟨c, hc, fun L => ?_⟩
  have hL := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 12)).eventually_ge_atTop L
  obtain ⟨a, hlow, ha1, haL⟩ := (hev.and ((eventually_ge_atTop 1).and hL)).exists
  have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk
  have h12 : (0 : ℝ) < 12 ^ a := by positivity
  have hfreq : (k : ℝ) * 2 ^ (2 * a) * 3 ^ a = (k : ℝ) * 12 ^ a := by
    rw [pow_mul, mul_assoc, ← mul_pow]; norm_num
  refine ⟨|(k : ℝ)| * 12 ^ a, ?_, ?_⟩
  · nlinarith
  · have hnorm : ‖nuHat ν (|(k : ℝ)| * 12 ^ a)‖ = ‖nuHat ν ((k : ℝ) * 2 ^ (2 * a) * 3 ^ a)‖ := by
      have e : |(k : ℝ)| * 12 ^ a = |(k : ℝ) * 12 ^ a| := by rw [abs_mul, abs_of_pos h12]
      rw [e, hfreq]
      rcases abs_choice ((k : ℝ) * 12 ^ a) with h | h
      · rw [h]
      · rw [h, norm_nuHat_neg]
    rw [hnorm]
    refine le_trans ?_ hlow
    have ha : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
    have hlog12 : 1 ≤ Real.log 12 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have := Real.exp_one_lt_d9
      linarith
    have hloga : (a : ℝ) ≤ Real.log (|(k : ℝ)| * 12 ^ a) := by
      have h1 : Real.log ((12 : ℝ) ^ a) ≤ Real.log (|(k : ℝ)| * 12 ^ a) :=
        Real.log_le_log h12 (by nlinarith)
      rw [Real.log_pow] at h1
      nlinarith
    exact div_le_div_of_nonneg_left hc.le (Real.sqrt_pos.2 ha) (Real.sqrt_le_sqrt hloga)

end NormalNumbers.CollatzMirror
