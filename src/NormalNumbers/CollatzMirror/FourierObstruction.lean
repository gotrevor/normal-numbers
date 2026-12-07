/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.FourierExit

/-!
# Fast logarithmic decay forces the drift constant to vanish

Unconditional: if the two-map measure had Fourier decay `O((log ξ)^(-A))` with `A > 1`, its axis
values would be summable, so `√(π a) ν̂(12^a)` would converge to `driftConstant ν`; the assumed
decay on `12^a` makes that limit `0`.  So a nonzero `driftConstant` (numerically
`-0.773 + 0.294 i`) rules out every logarithmic exponent above `1`.

**Weight.**  Reduces the sharpness of logarithmic decay for the Collatz mirror measure to the
nonvanishing of one explicit number, which is checked only numerically.  The phenomenon itself
(decay like `(log ξ)^(-1/2)` along a sequence, for some inhomogeneous self-similar measure) is
announced by Paukkonen, Sahlsten and Streck (cited in arXiv:2407.16699).
-/

namespace NormalNumbers.CollatzMirror

open MeasureTheory Filter Topology

private lemma summable_pow_axis {ν : Measure ℝ} (A : ℝ) (hA : 1 < A) (C : ℝ)
    (h : ∀ ξ : ℝ, 2 ≤ ξ → ‖nuHat ν ξ‖ ≤ C * (Real.log ξ) ^ (-A)) (b : ℝ) (hb : 2 ≤ b) :
    Summable fun x : ℕ => ‖nuHat ν (b ^ x)‖ := by
  have hb1 : 1 < b := by linarith
  have hlb : 0 < Real.log b := Real.log_pos hb1
  rw [← summable_nat_add_iff 1]
  have hs : Summable fun n : ℕ => |C| * Real.log b ^ (-A) * ((n + 1 : ℕ) : ℝ) ^ (-A) := by
    apply Summable.mul_left
    have := (Real.summable_nat_rpow (p := -A)).2 (by linarith)
    exact (summable_nat_add_iff 1).2 this
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hs
  have h2 : 2 ≤ b ^ (n + 1) := le_trans (by simpa using hb) (pow_le_pow_right₀ hb1.le
    (Nat.le_add_left 1 n))
  refine (h _ h2).trans ?_
  rw [Real.log_pow, Real.mul_rpow (by positivity) hlb.le]
  have : 0 ≤ ((n + 1 : ℕ) : ℝ) ^ (-A) * Real.log b ^ (-A) := by positivity
  calc C * (((n + 1 : ℕ) : ℝ) ^ (-A) * Real.log b ^ (-A))
      ≤ |C| * (((n + 1 : ℕ) : ℝ) ^ (-A) * Real.log b ^ (-A)) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) this
    _ = _ := by ring

/-- **FROZEN.**  Logarithmic decay with exponent above `1` gives summable axis values. -/
theorem axisSummable_of_log_decay {ν : Measure ℝ} (A : ℝ) (hA : 1 < A) (C : ℝ)
    (h : ∀ ξ : ℝ, 2 ≤ ξ → ‖nuHat ν ξ‖ ≤ C * (Real.log ξ) ^ (-A)) : AxisSummable ν := by
  exact ⟨summable_pow_axis A hA C h 2 le_rfl, summable_pow_axis A hA C h 3 (by norm_num)⟩

/-- **FROZEN.**  Logarithmic decay with exponent above `1` forces `driftConstant ν = 0`. -/
theorem driftConstant_eq_zero_of_log_decay {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) (A : ℝ)
    (hA : 1 < A) (C : ℝ)
    (h : ∀ ξ : ℝ, 2 ≤ ξ → ‖nuHat ν ξ‖ ≤ C * (Real.log ξ) ^ (-A)) : driftConstant ν = 0 := by
  have hT := tendsto_sqrt_mul_nuHat_drift hν (axisSummable_of_log_decay A hA C h)
  have hl : 0 < Real.log 12 := Real.log_pos (by norm_num)
  set K := |C| * Real.sqrt Real.pi * Real.log 12 ^ (-A)
  have hg : Tendsto (fun a : ℕ => K * (a : ℝ) ^ (-(A - 1 / 2))) atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop (y := A - 1 / 2) (by linarith)).comp
      tendsto_natCast_atTop_atTop
    simpa using this.const_mul K
  have h0 : Tendsto (fun a : ℕ => (Real.sqrt (Real.pi * a) : ℂ) *
      nuHat ν ((2 : ℝ) ^ (2 * a) * 3 ^ a)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hg
    filter_upwards [eventually_ge_atTop 1] with a ha
    have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have ha0 : (0 : ℝ) < a := by linarith
    have he : (2 : ℝ) ^ (2 * a) * 3 ^ a = 12 ^ a := by
      rw [pow_mul, ← mul_pow]; norm_num
    rw [he, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have h2 : (2 : ℝ) ≤ 12 ^ a := le_trans (by norm_num)
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 12) ha)
    have hb := (h _ h2).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _))
    rw [Real.log_pow, Real.mul_rpow ha0.le hl.le] at hb
    have hs : Real.sqrt (Real.pi * a) = Real.sqrt Real.pi * (a : ℝ) ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_mul Real.pi_pos.le, Real.sqrt_eq_rpow (a : ℝ)]
    have hr : (a : ℝ) ^ (-(A - 1 / 2)) = (a : ℝ) ^ (1 / 2 : ℝ) * (a : ℝ) ^ (-A) := by
      rw [← Real.rpow_add ha0]; ring_nf
    calc Real.sqrt (Real.pi * a) * ‖nuHat ν (12 ^ a)‖
        ≤ Real.sqrt (Real.pi * a) * (|C| * ((a : ℝ) ^ (-A) * Real.log 12 ^ (-A))) :=
          mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _)
      _ = K * (a : ℝ) ^ (-(A - 1 / 2)) := by rw [hs, hr]; ring
  exact tendsto_nhds_unique hT h0

/-- **FROZEN.**  Contrapositive: a nonzero drift constant rules out every exponent above `1`. -/
theorem not_log_decay_of_driftConstant_ne_zero {ν : Measure ℝ} (hν : IsTwoMapMeasure ν)
    (hK : driftConstant ν ≠ 0) (A : ℝ) (hA : 1 < A) (C : ℝ) :
    ¬ ∀ ξ : ℝ, 2 ≤ ξ → ‖nuHat ν ξ‖ ≤ C * (Real.log ξ) ^ (-A) := by
  exact fun h => hK (driftConstant_eq_zero_of_log_decay hν A hA C h)

end NormalNumbers.CollatzMirror
