/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.SlidingReflection

/-!
# The exact variance ledger of the sliding count

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", off-resonance sieve).

* `quadratic`: for a `1`-periodic profile `g` (three products interval-integrable on the period),
  `∫₀¹ (g t + g (t - a))² = 2∫₀¹ g² + 2∫₀¹ g(t) g(t - a)`.  No reflection is needed (compare
  `SlidingReflection.quartic`).
* `cloud_quadratic`: with `SlidingReflection.add_digit`, the centered cloud
  `g_r = cloud r f - μ` satisfies `∫ g_(r+1)² = 2∫ g_r² + 2∫ g_r g_r(· - 4^r/√2)` when
  `μ_(r+1) = 2 μ_r`.  So the normalized variance is a PRODUCT of one factor `1 + ρ_r(a_r)` per
  digit, `ρ_r` the normalized autocorrelation of `g_r` at the new digit's shift.

**POSITIVE (kernel), exact.**  Numerics: `experiments/allphase/variance_kurtosis.py` (the failing
random control fails through variance; sampled excess kurtosis stays <= 0.57, not a tail bound) and
`variance_ledger.py`.  Which shifts make `ρ_r` large (short signed combinations of earlier digit
phases, i.e. short high-exponent digit repetitions) is open for `√2`.
-/

namespace NormalNumbers.SqrtTwoRoutes.VarianceLedger

open MeasureTheory SlidingReflection

/-- **Integrated square of a translate sum.** -/
theorem quadratic (g : ℝ → ℝ) (a : ℝ) (hp : Function.Periodic g 1)
    (h0 : IntervalIntegrable (fun t => g t ^ 2) volume 0 1)
    (h1 : IntervalIntegrable (fun t => g t * g (t - a)) volume 0 1)
    (h2 : IntervalIntegrable (fun t => g (t - a) ^ 2) volume 0 1) :
    (∫ t in (0 : ℝ)..1, (g t + g (t - a)) ^ 2) =
      2 * (∫ t in (0 : ℝ)..1, g t ^ 2) + 2 * (∫ t in (0 : ℝ)..1, g t * g (t - a)) := by
  have per : Function.Periodic (fun t => g t ^ 2) 1 :=
    fun t => congrArg (fun u : ℝ => u ^ 2) (hp t)
  have heq : (∫ t in (0 : ℝ)..1, g (t - a) ^ 2) = ∫ t in (0 : ℝ)..1, g t ^ 2 := by
    rw [intervalIntegral.integral_comp_sub_right (fun t => g t ^ 2)]
    convert per.intervalIntegral_add_eq (0 - a) 0 using 2 <;> ring
  have bin : ∀ t, (g t + g (t - a)) ^ 2 = g t ^ 2 + 2 * (g t * g (t - a)) + g (t - a) ^ 2 := by
    intro t; ring
  simp_rw [bin]
  rw [intervalIntegral.integral_add (h0.add (h1.const_mul 2)) h2,
    intervalIntegral.integral_add h0 (h1.const_mul 2), intervalIntegral.integral_const_mul, heq]
  ring

/-- **Variance doubling for the subset-phase cloud** (any `1`-periodic test function `f`). -/
theorem cloud_quadratic (r : ℕ) (f : ℝ → ℝ) (μ : ℝ) (hf : Function.Periodic f 1)
    (h0 : IntervalIntegrable (fun t => (cloud r f t - μ) ^ 2) volume 0 1)
    (h1 : IntervalIntegrable (fun t => (cloud r f t - μ) * (cloud r f (t - step r) - μ)) volume 0 1)
    (h2 : IntervalIntegrable (fun t => (cloud r f (t - step r) - μ) ^ 2) volume 0 1) :
    (∫ t in (0 : ℝ)..1, (cloud (r + 1) f t - 2 * μ) ^ 2) =
      2 * (∫ t in (0 : ℝ)..1, (cloud r f t - μ) ^ 2) +
        2 * (∫ t in (0 : ℝ)..1, (cloud r f t - μ) * (cloud r f (t - step r) - μ)) := by
  have hp : Function.Periodic (fun t => cloud r f t - μ) 1 :=
    fun t => congrArg (fun u : ℝ => u - μ) (periodic r f hf t)
  have e : ∀ t, cloud (r + 1) f t - 2 * μ = (cloud r f t - μ) + (cloud r f (t - step r) - μ) := by
    intro t; rw [add_digit]; ring
  simp_rw [e]
  exact quadratic (fun t => cloud r f t - μ) (step r) hp h0 h1 h2

end NormalNumbers.SqrtTwoRoutes.VarianceLedger
