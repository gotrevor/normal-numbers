/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.TwelveSharp
import NormalNumbers.CollatzMirror.EnsembleScale

/-!
# Collatz integers in base 12: the `t^{-1/2}` rate is sharp, unconditionally

Lane G, lap 28.  `collatz_ensemble_twelve_rate` (lap 24) bounds the base-12 fixed-time discrepancy
of the mirrors of odd `N < 2^K` by `C log t/√t` for all large `K`.  This module shows that the
order `t^{-1/2}` cannot be improved, for the integers themselves and with no hypothesis:

**`collatz_ensemble_twelve_weyl_lower`**: there are an integer `k ≠ 0` and `c > 0` such that for
every large time `t`, for all large `K`,

    ‖ 2^{-(K-1)} Σ_{N < 2^K odd} e(k · fract(12^t · mirrorNat N)) ‖ ≥ c/√t.

Route: the empirical law of `mirrorNat N` over odd `N < 2^K` converges weakly to the mirror measure
(`MirrorMeasure.empiricalMean_tendsto`), tested here against the real trigonometric function
`(1 + Re(u e(k z)))/2` with `u` the phase that makes the limit `‖measWeyl‖` (`ensembleWeyl_lower`);
the measure-side lower bound `c/√t` is `exists_lower_bound_twelve_weyl_uncond` (lap 25, from
`driftDistributionNonzero`).
-/

namespace NormalNumbers.CollatzMirror

open MeasureTheory Filter Topology Finset
open NormalNumbers.ConjecturePoolCollatzFourier

open private empiricalMean_tendsto empiricalMean mirrorFn sampleFn oddSample oddSample_card
  from NormalNumbers.CollatzMirror.MirrorMeasure

/-- The empirical Weyl coefficient of the Collatz integer ensemble at scale `a`, frequency `k`:
`2^{-(K-1)} Σ_{N < 2^K odd} e(k · fract(a · mirrorNat N))`. -/
noncomputable def ensembleWeyl (a : ℝ) (k : ℤ) (K : ℕ) : ℂ :=
  (∑ N ∈ (Finset.range (2 ^ K)).filter Odd,
      Complex.exp (2 * Real.pi * Complex.I * (k : ℝ) * (Int.fract (a * mirrorNat N) : ℝ)))
    / 2 ^ (K - 1)

/-- `fourier k` at the point `y` of the circle is `e(k fract y)`. -/
theorem fourier_coe_eq_exp_fract (k : ℤ) (y : ℝ) :
    (fourier (T := 1) k (y : AddCircle (1 : ℝ)) : ℂ)
      = Complex.exp (2 * Real.pi * Complex.I * (k : ℝ) * (Int.fract y : ℝ)) := by
  rw [fourier_coe_apply, exp_mul_fract]
  congr 1
  push_cast
  ring

theorem norm_fourier_apply (k : ℤ) (z : AddCircle (1 : ℝ)) : ‖(fourier (T := 1) k z : ℂ)‖ = 1 := by
  rw [fourier_apply]
  exact Circle.norm_coe _

/-- **Transfer of a Weyl lower bound to the integers.**  For every mirror measure, scale `a`,
frequency `k` and `ε > 0`, for all large `K` the empirical Weyl coefficient of the Collatz ensemble
is at least `‖measWeyl‖ − ε`. -/
theorem ensembleWeyl_lower {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : IsMirrorMeasure μ)
    (a : ℝ) (k : ℤ) {ε : ℝ} (hε : 0 < ε) : ∃ K₀ : ℕ, ∀ K, K₀ ≤ K →
      ‖PrimeModel.Quant.measWeyl μ (fun x => Int.fract (a * x)) k‖ - ε
        ≤ ‖ensembleWeyl a k K‖ := by
  set w : ℂ := PrimeModel.Quant.measWeyl μ (fun x => Int.fract (a * x)) k with hw
  set u : ℂ := Complex.exp (-(Complex.arg w : ℂ) * Complex.I) with hu
  have hu1 : ‖u‖ = 1 := by
    rw [hu, show -(Complex.arg w : ℂ) * Complex.I = ((-Complex.arg w : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have huw : u * w = (‖w‖ : ℂ) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w]
    rw [hu, mul_left_comm, ← Complex.exp_add,
      show -(Complex.arg w : ℂ) * Complex.I + (Complex.arg w : ℂ) * Complex.I = 0 by ring,
      Complex.exp_zero, mul_one]
  -- the integrand `e(k fract(a x))`
  set E : ℝ → ℂ := fun x =>
    Complex.exp (2 * Real.pi * Complex.I * (k : ℝ) * (Int.fract (a * x) : ℝ)) with hE
  have hEnorm : ∀ x, ‖E x‖ = 1 := by
    intro x
    simp only [hE]
    rw [show 2 * (Real.pi : ℂ) * Complex.I * ((k : ℝ) : ℂ) * ((Int.fract (a * x) : ℝ) : ℂ)
        = ((2 * Real.pi * k * Int.fract (a * x) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hEint : Integrable E μ := by
    refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun x => (hEnorm x).le)
    exact (Measurable.cexp (Measurable.const_mul (Complex.measurable_ofReal.comp
      ((measurable_const.mul measurable_id).fract)) _)).aestronglyMeasurable
  have hwE : w = ∫ x, E x ∂μ := by
    rw [hw]
    rfl
  -- the real test function
  have hre : ∀ z : AddCircle (1 : ℝ), |(u * fourier (T := 1) k z).re| ≤ 1 := fun z =>
    (Complex.abs_re_le_norm _).trans (by rw [norm_mul, hu1, norm_fourier_apply, one_mul])
  let g : C(AddCircle (1 : ℝ), ℝ) :=
    ⟨fun z => (1 + (u * fourier (T := 1) k z).re) / 2,
      ((continuous_const.add (Complex.continuous_re.comp
        (continuous_const.mul (fourier (T := 1) k).continuous))).div_const 2)⟩
  have hg : ∀ z, g z = (1 + (u * fourier (T := 1) k z).re) / 2 := fun z => rfl
  have hg0 : ∀ z, 0 ≤ g z := fun z => by
    rw [hg]; linarith [(abs_le.mp (hre z)).1]
  have hg1 : ∀ z, g z ≤ 1 := fun z => by
    rw [hg]; linarith [(abs_le.mp (hre z)).2]
  have hpt : ∀ y : ℝ, g ((a * y : ℝ) : AddCircle (1 : ℝ)) = (1 + (u * E y).re) / 2 := by
    intro y
    rw [hg, fourier_coe_eq_exp_fract, hE]
  -- the limit of the empirical mean
  have hint : ∫ x, mirrorFn a g x ∂μ = (1 + ‖w‖) / 2 := by
    have hmf : ∀ x, mirrorFn a g x = (1 + (u * E x).re) / 2 := fun x => hpt x
    have hIre : Integrable (fun x => (u * E x).re) μ := (hEint.const_mul u).re
    have hre_int : ∫ x, (u * E x).re ∂μ = (∫ x, u * E x ∂μ).re :=
      integral_re (hEint.const_mul u)
    simp only [hmf]
    rw [integral_div, integral_add (integrable_const _) hIre, integral_const, hre_int,
      integral_const_mul, ← hwE, huw]
    simp
  have hT := empiricalMean_tendsto hμ a g hg0 hg1
  rw [hint, Metric.tendsto_atTop] at hT
  obtain ⟨K₁, hK₁⟩ := hT (ε / 2) (by linarith)
  refine ⟨max 1 K₁, fun K hK => ?_⟩
  have hK1 : 1 ≤ K := le_trans (le_max_left _ _) hK
  have hclose := hK₁ K (le_trans (le_max_right _ _) hK)
  rw [Real.dist_eq, abs_lt] at hclose
  -- the empirical mean in terms of the empirical Weyl coefficient
  have hden : (0 : ℝ) < 2 ^ (K - 1) := by positivity
  have hW : ensembleWeyl a k K = (∑ N ∈ oddSample K, E (mirrorNat N)) / (2 : ℂ) ^ (K - 1) := rfl
  have hsum : (u * ensembleWeyl a k K).re
      = (∑ N ∈ oddSample K, (u * E (mirrorNat N)).re) / 2 ^ (K - 1) := by
    rw [hW, ← mul_div_assoc,
      show (2 : ℂ) ^ (K - 1) = (((2 : ℝ) ^ (K - 1) : ℝ) : ℂ) by push_cast; rfl,
      Complex.div_ofReal_re, Finset.mul_sum, Complex.re_sum]
  have hemp : empiricalMean a g K = (1 + (u * ensembleWeyl a k K).re) / 2 := by
    have h1 : empiricalMean a g K
        = (∑ N ∈ oddSample K, (1 + (u * E (mirrorNat N)).re) / 2) / 2 ^ (K - 1) := by
      unfold empiricalMean sampleFn
      simp only [hpt]
    rw [h1, hsum, ← sum_div, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one,
      oddSample_card hK1]
    push_cast
    field_simp
  have hreW : (u * ensembleWeyl a k K).re ≤ ‖ensembleWeyl a k K‖ := by
    refine (Complex.re_le_norm _).trans (le_of_eq ?_)
    rw [norm_mul, hu1, one_mul]
  rw [hemp] at hclose
  linarith [hclose.1]

/-- **Collatz integers, base 12, lower bound (unconditional).**  Some Weyl coefficient of the
base-12 fixed-time law of the mirrors of odd `N < 2^K` is `≥ c/√t` for every large `t` and all large
`K`.  With `collatz_ensemble_twelve_rate` the order `t^{-1/2}` is sharp up to the logarithm. -/
@[blueprint (title := "Collatz integers: the base-12 fixed-time Weyl coefficient of the mirrors is at least c/sqrt t (unconditional; the t^(-1/2) rate is sharp)")]
theorem collatz_ensemble_twelve_weyl_lower :
    ∃ k : ℤ, k ≠ 0 ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℕ in atTop, ∃ K₀ : ℕ, ∀ K, K₀ ≤ K →
      c / √(t : ℝ) ≤ ‖ensembleWeyl ((12 : ℝ) ^ t) k K‖ := by
  obtain ⟨ν, hν⟩ := exists_twoMapMeasure
  letI : IsProbabilityMeasure ν := hν.1
  haveI : IsProbabilityMeasure (ν.map hMap) :=
    inferInstance
  have hμ : IsMirrorMeasure (ν.map hMap) := ⟨ν, hν, rfl⟩
  obtain ⟨k, hk, c, hc, hev⟩ := exists_lower_bound_twelve_weyl_uncond hν
  refine ⟨k, hk, c / 2, by positivity, ?_⟩
  filter_upwards [hev, eventually_gt_atTop 0] with t ht ht0
  have hs : 0 < √(t : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast ht0)
  obtain ⟨K₀, hK₀⟩ := ensembleWeyl_lower hμ ((12 : ℝ) ^ t) k (ε := c / 2 / √(t : ℝ))
    (by positivity)
  refine ⟨K₀, fun K hK => ?_⟩
  have h := hK₀ K hK
  have e : c / √(t : ℝ) = c / 2 / √(t : ℝ) + c / 2 / √(t : ℝ) := by ring
  linarith

end NormalNumbers.CollatzMirror
