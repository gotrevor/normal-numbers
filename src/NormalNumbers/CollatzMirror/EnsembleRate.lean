/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.FixedTimeRate
import NormalNumbers.CollatzMirror.FourierTwist

/-!
# The fixed-time Collatz ensemble with every polynomial rate

Lane G, lap 23.

`collatz_ensemble_equidist_uncond` (lap 9): for odd `N < 2^K`, the point `2^t · mirrorNat N mod 1`
is equidistributed as `K → ∞`, then `t → ∞`, with no rate.  Here the `t`-rate is every power:
**for every `A` one constant `C_A` such that for every time `t` and every `[u,v) ⊆ [0,1]`, for all
large `K` the share of odd `N < 2^K` with `fract(2^t · mirrorNat N) ∈ [u,v)` is within
`C_A (t+1)^{-A}` of `v − u`** (`collatz_ensemble_fixedTime_rate`).

Route.  Lower bounds only: the empirical mean of the lower trapezoid of `[a,c)` tends to its
`μ`-integral (`empiricalMean_tendsto`, the frozen machinery), which is at least
`μ{fract(2^t x) ∈ [a+ρ, c−ρ)}`, which `mirror_fixedTime_rate` bounds below by
`c − a − 2ρ − C(t+1)^{-A}`.  The upper bound for `[u,v)` comes from the lower bounds for `[0,u)`
and `[v,1)`: the three shares sum to `1` (`ensembleRatio_three`).
-/

namespace NormalNumbers.CollatzMirror

open MeasureTheory Filter Topology Finset

open private empiricalMean_tendsto empiricalMean mirrorFn ensembleRatio
  trapLo_le_ensembleRatio ensembleRatio_eq_indicator oddSample oddSample_card
  from NormalNumbers.CollatzMirror.MirrorMeasure

/-- The lower trapezoid is `1` on the inner interval `[a+δ, c−δ)`. -/
theorem trapLo_ge_indicator (a c δ x : ℝ) (hδ : 0 < δ) (hx : a + δ ≤ x ∧ x < c - δ) :
    (1 : ℝ) ≤ NormalNumbers.trapLo a c δ ((x : ℝ) : AddCircle (1 : ℝ)) := by
  have hnorm : ‖((x : ℝ) : AddCircle (1 : ℝ)) - (((a + c) / 2 : ℝ) : AddCircle (1 : ℝ))‖
      ≤ (c - a) / 2 - δ := by
    rw [← AddCircle.coe_sub]
    refine (NormalNumbers.norm_coe_le _).trans ?_
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2]
  simp only [NormalNumbers.trapLo, ContinuousMap.coe_mk, le_min_iff]
  refine ⟨le_refl _, ?_⟩
  refine le_max_of_le_right ?_
  rw [le_div_iff₀ hδ]
  linarith

/-- The `μ`-integral of the lower trapezoid dominates the mass of the inner interval. -/
theorem measure_le_integral_trapLo {μ : Measure ℝ} [IsProbabilityMeasure μ] (t : ℕ)
    (a c ρ : ℝ) (hρ : 0 < ρ) :
    (μ {x | Int.fract (2 ^ t * x) ∈ Set.Ico (a + ρ) (c - ρ)}).toReal ≤
      ∫ x, mirrorFn (2 ^ t) (NormalNumbers.trapLo a c ρ) x ∂μ := by
  set S : Set ℝ := {x | Int.fract (2 ^ t * x) ∈ Set.Ico (a + ρ) (c - ρ)} with hS
  have hmeas : MeasurableSet S :=
    ((measurable_const.mul measurable_id).fract) measurableSet_Ico
  rw [← Measure.real_def, ← integral_indicator_one hmeas]
  refine integral_mono ?_ ?_ ?_
  · exact (integrable_const (1 : ℝ)).indicator hmeas
  · refine Integrable.of_bound (C := 1) ?_ (Filter.Eventually.of_forall fun x => ?_)
    · apply Continuous.aestronglyMeasurable
      unfold mirrorFn
      fun_prop
    · unfold mirrorFn
      rw [Real.norm_eq_abs, abs_le]
      have h0 := NormalNumbers.trapLo_nonneg a c ρ (((2 ^ t * x : ℝ) : AddCircle (1 : ℝ)))
      exact ⟨by linarith, NormalNumbers.trapLo_le_one _ _ _ _⟩
  · intro x
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
      unfold mirrorFn
      rw [← AddCircle.coe_fract (2 ^ t * x)]
      exact trapLo_ge_indicator a c ρ _ hρ ⟨hx.1, hx.2⟩
    · rw [Set.indicator_of_notMem hx]
      exact NormalNumbers.trapLo_nonneg a c ρ _

/-- The three shares of `[0,u)`, `[u,v)`, `[v,1)` sum to `1`. -/
theorem ensembleRatio_three (t K : ℕ) (hK : 1 ≤ K) (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v)
    (hv : v ≤ 1) :
    ensembleRatio t K 0 u + ensembleRatio t K u v + ensembleRatio t K v 1 = 1 := by
  rw [ensembleRatio_eq_indicator, ensembleRatio_eq_indicator, ensembleRatio_eq_indicator,
    ← add_div, ← add_div, ← sum_add_distrib, ← sum_add_distrib]
  have hpt : ∀ N ∈ oddSample K,
      ((if Int.fract (2 ^ t * mirrorNat N) ∈ Set.Ico 0 u then (1 : ℝ) else 0) +
        (if Int.fract (2 ^ t * mirrorNat N) ∈ Set.Ico u v then (1 : ℝ) else 0)) +
        (if Int.fract (2 ^ t * mirrorNat N) ∈ Set.Ico v 1 then (1 : ℝ) else 0) = 1 := by
    intro N _
    have h0 := Int.fract_nonneg (2 ^ t * (mirrorNat N : ℝ))
    have h1 := Int.fract_lt_one (2 ^ t * (mirrorNat N : ℝ))
    set z := Int.fract (2 ^ t * (mirrorNat N : ℝ))
    simp only [Set.mem_Ico]
    by_cases ha : z < u
    · rw [if_pos ⟨h0, ha⟩, if_neg (by intro h; linarith [h.1]),
        if_neg (by intro h; linarith [h.1])]; ring
    · push_neg at ha
      by_cases hb : z < v
      · rw [if_neg (by intro h; linarith [h.2]), if_pos ⟨ha, hb⟩,
          if_neg (by intro h; linarith [h.1])]; ring
      · push_neg at hb
        rw [if_neg (by intro h; linarith [h.2]), if_neg (by intro h; linarith [h.2]),
          if_pos ⟨hb, h1⟩]; ring
  rw [sum_congr rfl hpt, sum_const, oddSample_card hK, nsmul_eq_mul, mul_one]
  push_cast
  exact div_self (pow_ne_zero _ two_ne_zero)

/-- **Every-rate lower bound for one interval, for all large `K`.** -/
theorem exists_ensembleRatio_ge (A : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℕ, ∀ a c : ℝ, 0 ≤ a → a ≤ c →
    c ≤ 1 → ∃ K₀ : ℕ, ∀ K, K₀ ≤ K →
      (c - a) - (3 + C) / ((t : ℝ) + 1) ^ A ≤ ensembleRatio t K a c := by
  obtain ⟨C, hC0, hrate⟩ := mirror_fixedTime_rate A
  refine ⟨C, hC0, fun t a c ha hac hc => ?_⟩
  obtain ⟨ν, hν⟩ := exists_twoMapMeasure
  letI : IsProbabilityMeasure ν := hν.1
  let μ : Measure ℝ := ν.map hMap
  letI : IsProbabilityMeasure μ := by
    dsimp [μ]
    exact inferInstance
  have hμ : IsMirrorMeasure μ := ⟨ν, hν, rfl⟩
  set δ : ℝ := 1 / ((t : ℝ) + 1) ^ A with hδ
  have hδ0 : 0 < δ := by positivity
  -- the measure side
  have hmass : (c - a) - 2 * δ - C / ((t : ℝ) + 1) ^ A ≤
      (μ {x | Int.fract (2 ^ t * x) ∈ Set.Ico (a + δ) (c - δ)}).toReal := by
    by_cases hin : a + δ ≤ c - δ
    · have h := hrate hμ t (a + δ) (c - δ) (by linarith) hin (by linarith)
      rw [abs_le] at h
      linarith [h.1]
    · push_neg at hin
      have : (c - a) - 2 * δ - C / ((t : ℝ) + 1) ^ A ≤ 0 := by
        have : 0 ≤ C / ((t : ℝ) + 1) ^ A := by positivity
        linarith
      exact this.trans ENNReal.toReal_nonneg
  have hint := measure_le_integral_trapLo (μ := μ) t a c δ hδ0
  have hemp := empiricalMean_tendsto hμ (2 ^ t) (NormalNumbers.trapLo a c δ)
    (NormalNumbers.trapLo_nonneg a c δ) (NormalNumbers.trapLo_le_one a c δ)
  rw [Metric.tendsto_atTop] at hemp
  obtain ⟨K₀, hK₀⟩ := hemp δ hδ0
  refine ⟨K₀, fun K hK => ?_⟩
  have h1 := hK₀ K hK
  rw [Real.dist_eq, abs_lt] at h1
  have h2 := trapLo_le_ensembleRatio t K a c δ ha hac hc hδ0
  have h3 : (3 + C) / ((t : ℝ) + 1) ^ A = 3 * δ + C / ((t : ℝ) + 1) ^ A := by
    rw [hδ, add_div]; ring
  rw [h3]
  linarith [h1.1]

/-- **The fixed-time Collatz ensemble, every rate.**  For every `A` one constant `C_A` such that
for every time `t` and every `[u,v) ⊆ [0,1]`, for all large `K` the share of odd `N < 2^K` with
`fract(2^t · mirrorNat N) ∈ [u,v)` is within `C_A (t+1)^{-A}` of `v − u`.  Quantitative form of
`collatz_ensemble_equidist_uncond`; no cited input. -/
@[blueprint (title := "Collatz mirror: the fixed-time Collatz ensemble equidistributes with discrepancy faster than every power of the time")]
theorem collatz_ensemble_fixedTime_rate (A : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ t : ℕ, ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 → ∃ K₀ : ℕ, ∀ K, K₀ ≤ K →
      |(((Finset.range (2 ^ K)).filter fun N : ℕ =>
            Odd N ∧ Int.fract (2 ^ t * mirrorNat N) ∈ Set.Ico u v).card : ℝ) / 2 ^ (K - 1)
          - (v - u)| ≤ C / ((t : ℝ) + 1) ^ A := by
  obtain ⟨C, hC0, hlow⟩ := exists_ensembleRatio_ge A
  refine ⟨2 * (3 + C), by positivity, fun t u v hu huv hv => ?_⟩
  obtain ⟨K₁, h1⟩ := hlow t 0 u le_rfl hu (huv.trans hv)
  obtain ⟨K₂, h2⟩ := hlow t u v hu huv hv
  obtain ⟨K₃, h3⟩ := hlow t v 1 (hu.trans huv) hv le_rfl
  refine ⟨max 1 (max K₁ (max K₂ K₃)), fun K hK => ?_⟩
  simp only [max_le_iff] at hK
  obtain ⟨hK1, hK1', hK2', hK3'⟩ := hK
  have hKs : K₁ ≤ K ∧ K₂ ≤ K ∧ K₃ ≤ K := ⟨hK1', hK2', hK3'⟩
  have e1 := h1 K hKs.1
  have e2 := h2 K hKs.2.1
  have e3 := h3 K hKs.2.2
  have hsum := ensembleRatio_three t K hK1 u v hu huv hv
  change |ensembleRatio t K u v - (v - u)| ≤ _
  have hsplit : 2 * (3 + C) / ((t : ℝ) + 1) ^ A = 2 * ((3 + C) / ((t : ℝ) + 1) ^ A) := by ring
  rw [hsplit, abs_le]
  constructor <;> linarith

end NormalNumbers.CollatzMirror
