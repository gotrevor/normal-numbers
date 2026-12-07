/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.SmoothBaseRate
import NormalNumbers.CollatzMirror.EnsembleRate

/-!
# The fixed-time Collatz ensemble at any scale

Lane G, lap 24.  `collatz_ensemble_fixedTime_rate` (lap 23) transferred the base-2 measure-side rate
to Collatz integers.  The transfer only uses that the bound holds for *every* mirror measure and
every interval, at one fixed scale `c`: **`scaleRatio_rate`**: if
`|μ{fract(c x) ∈ [a,b)} − (b − a)| ≤ ε` for every mirror measure and every `[a,b) ⊆ [0,1]`, then for
every `δ > 0` and `[u,v)`, for all large `K` the share of odd `N < 2^K` with
`fract(c · mirrorNat N) ∈ [u,v)` is within `2(3δ + ε)` of `v − u`.

Corollaries for Collatz integers:
* **`collatz_ensemble_smooth_rate`**: in every base `2^p 3^q` with `p ≠ 2q`, every rate `(t+1)^{-A}`;
* **`collatz_ensemble_twelve_rate`**: in base 12, rate `(1 + log(t+1))/√(t+1)`.
-/

namespace NormalNumbers.CollatzMirror

open MeasureTheory Filter Topology Finset

open private empiricalMean_tendsto empiricalMean mirrorFn sampleFn oddSample oddSample_card
  from NormalNumbers.CollatzMirror.MirrorMeasure

/-- The share of odd `N < 2^K` with `fract(c · mirrorNat N) ∈ [u,v)`. -/
noncomputable def scaleRatio (c : ℝ) (K : ℕ) (u v : ℝ) : ℝ :=
  (((Finset.range (2 ^ K)).filter fun N : ℕ =>
      Odd N ∧ Int.fract (c * mirrorNat N) ∈ Set.Ico u v).card : ℝ) / 2 ^ (K - 1)

private theorem scaleRatio_eq_indicator (c : ℝ) (K : ℕ) (u v : ℝ) :
    scaleRatio c K u v =
      (∑ N ∈ oddSample K,
        if Int.fract (c * mirrorNat N) ∈ Set.Ico u v then (1 : ℝ) else 0) / 2 ^ (K - 1) := by
  unfold scaleRatio oddSample
  congr 1
  rw [Finset.card_eq_sum_ones]
  push_cast
  simp only [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro N _
  by_cases ho : Odd N <;>
    by_cases hm : Int.fract (c * mirrorNat N) ∈ Set.Ico u v <;> simp [ho, hm]

private theorem trapLo_le_scaleRatio (c : ℝ) (K : ℕ) (u v ρ : ℝ)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) (hρ : 0 < ρ) :
    empiricalMean c (NormalNumbers.trapLo u v ρ) K ≤ scaleRatio c K u v := by
  rw [scaleRatio_eq_indicator]
  unfold empiricalMean sampleFn
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro N _
  split_ifs with hmem
  · exact NormalNumbers.trapLo_le_one u v ρ _
  · change NormalNumbers.trapLo u v ρ
      (((c * mirrorNat N : ℝ) : AddCircle (1 : ℝ))) ≤ (0 : ℝ)
    rw [← AddCircle.coe_fract (c * mirrorNat N)]
    exact le_of_eq (NormalNumbers.trapLo_eq_zero_outside u v ρ
      (Int.fract (c * mirrorNat N)) hu huv hv (Int.fract_nonneg _)
      (Int.fract_lt_one _) hmem hρ)

private theorem measure_le_integral_trapLo_scale {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (c a b ρ : ℝ) (hρ : 0 < ρ) :
    (μ {x | Int.fract (c * x) ∈ Set.Ico (a + ρ) (b - ρ)}).toReal ≤
      ∫ x, mirrorFn c (NormalNumbers.trapLo a b ρ) x ∂μ := by
  set S : Set ℝ := {x | Int.fract (c * x) ∈ Set.Ico (a + ρ) (b - ρ)} with hS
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
      have h0 := NormalNumbers.trapLo_nonneg a b ρ (((c * x : ℝ) : AddCircle (1 : ℝ)))
      exact ⟨by linarith, NormalNumbers.trapLo_le_one _ _ _ _⟩
  · intro x
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
      unfold mirrorFn
      rw [← AddCircle.coe_fract (c * x)]
      exact trapLo_ge_indicator a b ρ _ hρ ⟨hx.1, hx.2⟩
    · rw [Set.indicator_of_notMem hx]
      exact NormalNumbers.trapLo_nonneg a b ρ _

/-- The three shares of `[0,u)`, `[u,v)`, `[v,1)` sum to `1`. -/
theorem scaleRatio_three (c : ℝ) (K : ℕ) (hK : 1 ≤ K) (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v)
    (hv : v ≤ 1) :
    scaleRatio c K 0 u + scaleRatio c K u v + scaleRatio c K v 1 = 1 := by
  rw [scaleRatio_eq_indicator, scaleRatio_eq_indicator, scaleRatio_eq_indicator,
    ← add_div, ← add_div, ← sum_add_distrib, ← sum_add_distrib]
  have hpt : ∀ N ∈ oddSample K,
      ((if Int.fract (c * mirrorNat N) ∈ Set.Ico 0 u then (1 : ℝ) else 0) +
        (if Int.fract (c * mirrorNat N) ∈ Set.Ico u v then (1 : ℝ) else 0)) +
        (if Int.fract (c * mirrorNat N) ∈ Set.Ico v 1 then (1 : ℝ) else 0) = 1 := by
    intro N _
    have h0 := Int.fract_nonneg (c * (mirrorNat N : ℝ))
    have h1 := Int.fract_lt_one (c * (mirrorNat N : ℝ))
    set z := Int.fract (c * (mirrorNat N : ℝ))
    simp only [Set.mem_Ico]
    by_cases ha : z < u
    · rw [if_pos ⟨h0, ha⟩, if_neg (by intro h; linarith [h.1]),
        if_neg (by intro h; linarith [h.1])]; ring
    · simp only [not_lt] at ha
      by_cases hb : z < v
      · rw [if_neg (by intro h; linarith [h.2]), if_pos ⟨ha, hb⟩,
          if_neg (by intro h; linarith [h.1])]; ring
      · simp only [not_lt] at hb
        rw [if_neg (by intro h; linarith [h.2]), if_neg (by intro h; linarith [h.2]),
          if_pos ⟨hb, h1⟩]; ring
  rw [sum_congr rfl hpt, sum_const, oddSample_card hK, nsmul_eq_mul, mul_one]
  push_cast
  exact div_self (pow_ne_zero _ two_ne_zero)

/-- **Lower bound at one scale, for all large `K`.** -/
theorem exists_scaleRatio_ge (c : ℝ) {ε : ℝ}
    (hε : ∀ {μ : Measure ℝ}, IsMirrorMeasure μ → ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      |(μ {x | Int.fract (c * x) ∈ Set.Ico a b}).toReal - (b - a)| ≤ ε)
    {δ : ℝ} (hδ0 : 0 < δ) (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∃ K₀ : ℕ, ∀ K, K₀ ≤ K → (b - a) - 3 * δ - ε ≤ scaleRatio c K a b := by
  obtain ⟨ν, hν⟩ := exists_twoMapMeasure
  letI : IsProbabilityMeasure ν := hν.1
  let μ : Measure ℝ := ν.map hMap
  letI : IsProbabilityMeasure μ := by
    dsimp [μ]
    exact inferInstance
  have hμ : IsMirrorMeasure μ := ⟨ν, hν, rfl⟩
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hε hμ 0 0 le_rfl le_rfl zero_le_one)
  have hmass : (b - a) - 2 * δ - ε ≤
      (μ {x | Int.fract (c * x) ∈ Set.Ico (a + δ) (b - δ)}).toReal := by
    by_cases hin : a + δ ≤ b - δ
    · have h := hε hμ (a + δ) (b - δ) (by linarith) hin (by linarith)
      rw [abs_le] at h
      linarith [h.1]
    · simp only [not_le] at hin
      have : (b - a) - 2 * δ - ε ≤ 0 := by linarith
      exact this.trans ENNReal.toReal_nonneg
  have hint := measure_le_integral_trapLo_scale (μ := μ) c a b δ hδ0
  have hemp := empiricalMean_tendsto hμ c (NormalNumbers.trapLo a b δ)
    (NormalNumbers.trapLo_nonneg a b δ) (NormalNumbers.trapLo_le_one a b δ)
  rw [Metric.tendsto_atTop] at hemp
  obtain ⟨K₀, hK₀⟩ := hemp δ hδ0
  refine ⟨K₀, fun K hK => ?_⟩
  have h1 := hK₀ K hK
  rw [Real.dist_eq, abs_lt] at h1
  have h2 := trapLo_le_scaleRatio c K a b δ ha hab hb hδ0
  linarith [h1.1]

/-- **The transfer.**  A measure-side discrepancy bound `ε` at scale `c`, uniform over mirror
measures and intervals, gives the Collatz ensemble at scale `c` within `2(3δ + ε)` for all large
`K`, for every `δ > 0`. -/
@[blueprint (title := "Collatz mirror: a uniform measure-side discrepancy bound at a fixed scale transfers to the Collatz integer ensemble")]
theorem scaleRatio_rate (c : ℝ) {ε : ℝ}
    (hε : ∀ {μ : Measure ℝ}, IsMirrorMeasure μ → ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      |(μ {x | Int.fract (c * x) ∈ Set.Ico a b}).toReal - (b - a)| ≤ ε)
    {δ : ℝ} (hδ0 : 0 < δ) (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    ∃ K₀ : ℕ, ∀ K, K₀ ≤ K → |scaleRatio c K u v - (v - u)| ≤ 2 * (3 * δ + ε) := by
  obtain ⟨K₁, h1⟩ := exists_scaleRatio_ge c hε hδ0 0 u le_rfl hu (huv.trans hv)
  obtain ⟨K₂, h2⟩ := exists_scaleRatio_ge c hε hδ0 u v hu huv hv
  obtain ⟨K₃, h3⟩ := exists_scaleRatio_ge c hε hδ0 v 1 (hu.trans huv) hv le_rfl
  refine ⟨max 1 (max K₁ (max K₂ K₃)), fun K hK => ?_⟩
  simp only [max_le_iff] at hK
  obtain ⟨hK1, hK1', hK2', hK3'⟩ := hK
  have e1 := h1 K hK1'
  have e2 := h2 K hK2'
  have e3 := h3 K hK3'
  have hsum := scaleRatio_three c K hK1 u v hu huv hv
  rw [abs_le]
  constructor <;> linarith

/-- **Collatz integers, every `{2,3}`-smooth base except the powers of `12`, every rate.**  For
`p ≠ 2q` and every `A` one constant `C` such that for every time `t` and every `[u,v) ⊆ [0,1]`,
for all large `K` the share of odd `N < 2^K` with `fract((2^p 3^q)^t · mirrorNat N) ∈ [u,v)` is
within `C (t+1)^{-A}` of `v − u`. -/
@[blueprint (title := "Collatz mirror: in every base 2^p 3^q other than a power of 12, the fixed-time Collatz ensemble equidistributes faster than every power of the time")]
theorem collatz_ensemble_smooth_rate (A p q : ℕ) (hpq : p ≠ 2 * q) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ t : ℕ, ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 → ∃ K₀ : ℕ, ∀ K, K₀ ≤ K →
      |(((Finset.range (2 ^ K)).filter fun N : ℕ =>
            Odd N ∧ Int.fract (((2 : ℝ) ^ p * 3 ^ q) ^ t * mirrorNat N) ∈ Set.Ico u v).card : ℝ)
            / 2 ^ (K - 1) - (v - u)| ≤ C / ((t : ℝ) + 1) ^ A := by
  obtain ⟨C, hC0, hrate⟩ := mirror_fixedTime_smooth_rate A p q hpq
  refine ⟨2 * (3 + C), by positivity, fun t u v hu huv hv => ?_⟩
  have htA : (0 : ℝ) < ((t : ℝ) + 1) ^ A := by positivity
  obtain ⟨K₀, hK₀⟩ := scaleRatio_rate (((2 : ℝ) ^ p * 3 ^ q) ^ t)
    (ε := C / ((t : ℝ) + 1) ^ A) (fun hμ a b ha hab hb => hrate hμ t a b ha hab hb)
    (δ := 1 / ((t : ℝ) + 1) ^ A) (by positivity) u v hu huv hv
  refine ⟨K₀, fun K hK => ?_⟩
  refine (hK₀ K hK).trans (le_of_eq ?_)
  ring

/-- **Collatz integers, base 12**: rate `(1 + log(t+1))/√(t+1)`. -/
@[blueprint (title := "Collatz mirror: in base 12 the fixed-time Collatz ensemble has discrepancy O(log t / sqrt t)")]
theorem collatz_ensemble_twelve_rate : ∃ C : ℝ, 0 ≤ C ∧
    ∀ t : ℕ, ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 → ∃ K₀ : ℕ, ∀ K, K₀ ≤ K →
      |(((Finset.range (2 ^ K)).filter fun N : ℕ =>
            Odd N ∧ Int.fract ((12 : ℝ) ^ t * mirrorNat N) ∈ Set.Ico u v).card : ℝ)
            / 2 ^ (K - 1) - (v - u)| ≤ C * (1 + Real.log ((t : ℝ) + 1)) / √((t : ℝ) + 1) := by
  obtain ⟨C, hC0, hrate⟩ := mirror_fixedTime_twelve_rate
  refine ⟨2 * (3 + C), by positivity, fun t u v hu huv hv => ?_⟩
  have hs : (0 : ℝ) < √((t : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  have hlog : 0 ≤ Real.log ((t : ℝ) + 1) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)])
  obtain ⟨K₀, hK₀⟩ := scaleRatio_rate ((12 : ℝ) ^ t)
    (ε := C * (1 + Real.log ((t : ℝ) + 1)) / √((t : ℝ) + 1))
    (fun hμ a b ha hab hb => hrate hμ t a b ha hab hb)
    (δ := 1 / √((t : ℝ) + 1)) (by positivity) u v hu huv hv
  refine ⟨K₀, fun K hK => ?_⟩
  refine (hK₀ K hK).trans ?_
  rw [show 2 * (3 * (1 / √((t : ℝ) + 1)) + C * (1 + Real.log ((t : ℝ) + 1)) / √((t : ℝ) + 1))
      = (6 + 2 * C * (1 + Real.log ((t : ℝ) + 1))) / √((t : ℝ) + 1) by ring]
  refine div_le_div_of_nonneg_right ?_ hs.le
  nlinarith

end NormalNumbers.CollatzMirror
