/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjecturePoolWordCriterion
import NormalNumbers.QSpanCriterion
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Measure.FiniteMeasureExt

/-!
# The Rudolph input, split: a `×3`-only Host input plus a proved Fourier half

`RudolphCylinderRigidity` (`ConjecturePoolTransfer.lean`) is the cited input of the lane's first
headline `siteWordDecay_iff_senary_normal`: a probability measure on the circle that is invariant
under `×2` and `×3` and has exponentially small ternary cylinders is Lebesgue.

This file splits it.

* **Cited (single map):** `Literature.HostTwoNormal`.  A `×3`-invariant probability with
  exponentially small ternary cylinders is supported on numbers normal in base 2.  This is
  Host's theorem (Host 1995, Théorème 1, `p = 3`, `q = 2` coprime) read through the ergodic
  decomposition.  The derivation is in its docstring.  It never mentions `×2`-invariance.
* **Proved here:** `hostTwoAverage_of_hostTwoNormal` (Weyl plus dominated convergence),
  `integral_fourier_two_pow_mul` (`×2`-invariance fixes every Fourier coefficient along
  `m·2ⁿ`), `eq_volume_of_integral_fourier` (Fourier uniqueness on the circle), and the
  headline **`rudolphCylinderRigidity_of_hostTwoNormal`**.

So `×2`-invariance enters Rudolph's corollary only through the identities `μ̂(2m) = μ̂(m)`.  All
the ergodic theory sits in the `×3`-only statement, which is what Host's Fourier-analytic proof
and Hochman's short proof (Israel J. Math. 251 (2022) 527–539, arXiv:2103.08938) prove.

**Control.**  `not_hostTwoNormal_without_decay`: with the cylinder-decay hypothesis dropped, the
statement is false (the Dirac mass at `0` is `×3`-invariant, and `0` is not normal).  So the
decay hypothesis, which replaces Host's positive entropy, carries the content.

**Strength.**  `HostTwoNormal` is a *stronger* input than `RudolphCylinderRigidity`.  It concerns
measures invariant under `×3` alone, and this file proves the implication only in the forward
direction.  The gain is not a weaker hypothesis.  The remaining ergodic theory now sits in one
published theorem about one map, whose printed conclusion (a.e. normality) the Prop transcribes.
-/

open MeasureTheory Filter Topology

namespace NormalNumbers.ConjecturePoolDigits.RudolphFourier

open DecayAeNormal QSpanCriterion

local instance : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩

/-- The cylinder-decay hypothesis of `RudolphCylinderRigidity`, verbatim: every ternary cylinder
of rank `k` has mass `≤ C ρᵏ`. -/
def TernaryCylinderDecay (μ : Measure UnitAddCircle) : Prop :=
  ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ k m : ℕ, m < 3^k →
    μ.real ((fun x : ℝ => (x : UnitAddCircle)) ''
      Set.Ico ((m : ℝ)/3^k) (((m : ℝ)+1)/3^k)) ≤ C*ρ^k

namespace Literature

/-- **Cited: Host, *Nombres normaux, entropie, translations*, Israel J. Math. 91 (1995) 419–428,
Théorème 1** (`p = 3`, `q = 2`, coprime), through the ergodic decomposition.  Also Lindenstrauss
2001, Hochman–Shmerkin 2015 Thm 1.10 (`EntropyProfiles.HochmanShmerkinTimesP` records it for ergodic `μ`),
Hochman 2022 (short proof).

Printed form: if `μ` is `×p`-invariant and ergodic with `h_μ(×p) > 0` and `gcd(p, q) = 1`, then
`μ`-a.e. `x` is normal in base `q`.

Faithfulness check (lap 25, 2026-12-06, secondary source): Badea–Grivaux, Discrete
Analysis 2024:10, p. 3, state Host's result as "whenever `p` and `q` are relatively prime, any
measure `µ ∈ P_p(T)` which is ergodic and has positive entropy with respect to `T_p` is such that
`µ`-almost every `x ∈ [0, 1]` is normal to the base `q`", citing Host, Israel J. Math. 91 (1995)
419–428: the printed form above, with the same reference.  Host's own paper is still unread.

Derivation of this Prop (faithful-or-weaker modulo the standard ergodic decomposition).  Let `μ`
be `×3`-invariant with `μ(cylinder of rank k) ≤ Cρᵏ`, and let `μ = ∫ μ_ω` be its ergodic
decomposition.  Let `Z` be the set of components of zero entropy.  If `Z` had weight `w > 0`,
the normalized restriction `μ_Z` would be `×3`-invariant with `μ_Z(cyl_k) ≤ (C/w)ρᵏ`.  Then
`H_{μ_Z}(P_k) ≥ k log(1/ρ) − log(C/w)` and `h(μ_Z) ≥ log(1/ρ) > 0`.  But entropy is affine
over the decomposition, so `h(μ_Z) = 0`, a contradiction.  So a.e. component is ergodic with
positive entropy, Host applies to each, and the conclusion integrates back to `μ`.

The lift is quantified (`∀ t, ↑t = x → …`), so no choice of representative enters.  Normality is
invariant under integer translation.

Believed true (a corollary of a published theorem; the step to check is the
entropy-of-restriction argument above, which is standard). -/
def HostTwoNormal : Prop :=
  ∀ μ : Measure UnitAddCircle, IsProbabilityMeasure μ →
    MeasurePreserving (fun x : UnitAddCircle => 3 • x) μ μ →
    TernaryCylinderDecay μ →
    ∀ᵐ x ∂μ, ∀ t : ℝ, (t : UnitAddCircle) = x → IsNormal 2 t

end Literature

/-- The averaged-Fourier consequence of `HostTwoNormal`: along the lacunary frequencies `m·2ⁿ`,
the Fourier coefficients of a `×3`-invariant measure with cylinder decay vanish on Cesàro
average. -/
def HostTwoAverage : Prop :=
  ∀ μ : Measure UnitAddCircle, IsProbabilityMeasure μ →
    MeasurePreserving (fun x : UnitAddCircle => 3 • x) μ μ →
    TernaryCylinderDecay μ →
    ∀ m : ℤ, m ≠ 0 →
      Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, ∫ x, fourier (m * 2^n) x ∂μ) / (N : ℂ))
        atTop (𝓝 0)

/-! ## Weyl: normality gives vanishing Weyl means -/

theorem fourier_coe_eq_ee (n : ℤ) (t : ℝ) :
    fourier n (t : UnitAddCircle) = ee (n * t) := by
  rw [fourier_coe_apply]
  unfold ee
  congr 1
  push_cast
  ring

/-- Normal in base 2 ⇒ the Weyl means of `h 2ᵏ t` vanish (Wall plus Weyl). -/
theorem tendsto_weyl_of_isNormal {t : ℝ} (ht : IsNormal 2 t) (h : ℤ) (hh : h ≠ 0) :
    Tendsto (fun N : ℕ => (∑ k ∈ Finset.range N, ee (h * (2:ℝ)^k * t)) / (N : ℂ))
      atTop (𝓝 0) := by
  have he := (isNormal_iff_equidistributed_orbit 2 le_rfl t).1 ht
  have hw := weyl_of_equidistributed (orbit 2 t)
    (fun k => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩) he h hh
  refine hw.congr fun N => ?_
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold orbit
  rw [ee_int_mul_fract]
  congr 1
  push_cast
  ring

/-- The Cesàro mean on the circle, as a function. -/
noncomputable def weylMeanCircle (m : ℤ) (N : ℕ) (x : UnitAddCircle) : ℂ :=
  (∑ n ∈ Finset.range N, fourier (m * 2^n) x) / (N : ℂ)

theorem norm_weylMeanCircle_le (m : ℤ) (N : ℕ) (x : UnitAddCircle) :
    ‖weylMeanCircle m N x‖ ≤ 1 := by
  unfold weylMeanCircle
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  rw [norm_div, Complex.norm_natCast, div_le_one hNR]
  calc ‖∑ n ∈ Finset.range N, fourier (m * 2^n) x‖
      ≤ ∑ n ∈ Finset.range N, ‖fourier (m * 2^n) x‖ := norm_sum_le _ _
    _ = ∑ _n ∈ Finset.range N, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        exact Circle.norm_coe _
    _ = N := by simp

theorem continuous_weylMeanCircle (m : ℤ) (N : ℕ) : Continuous (weylMeanCircle m N) := by
  unfold weylMeanCircle
  exact (continuous_finsetSum _ fun n _ => (fourier (m * 2^n)).continuous).div_const _

theorem integrable_fourier (μ : Measure UnitAddCircle) [IsFiniteMeasure μ] (n : ℤ) :
    Integrable (fun x => fourier n x) μ :=
  (ContinuousMap.equivBoundedOfCompact _ _ (fourier n)).integrable _

theorem integral_weylMeanCircle (μ : Measure UnitAddCircle) [IsFiniteMeasure μ] (m : ℤ) (N : ℕ) :
    ∫ x, weylMeanCircle m N x ∂μ =
      (∑ n ∈ Finset.range N, ∫ x, fourier (m * 2^n) x ∂μ) / (N : ℂ) := by
  unfold weylMeanCircle
  rw [integral_div, integral_finsetSum _ fun n _ => integrable_fourier μ _]

/-- **Host's a.e. normality gives the averaged Fourier statement** (dominated convergence). -/
theorem hostTwoAverage_of_hostTwoNormal (hH : Literature.HostTwoNormal) : HostTwoAverage := by
  intro μ hμ h3 hdec m hm
  have hae := hH μ hμ h3 hdec
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun N => weylMeanCircle m N x) atTop (𝓝 0) := by
    filter_upwards [hae] with x hx
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    refine (tendsto_weyl_of_isNormal (hx t rfl) m hm).congr fun N => ?_
    unfold weylMeanCircle
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [fourier_coe_eq_ee]
    congr 1
    push_cast
    ring
  have hDCT := tendsto_integral_of_dominated_convergence (μ := μ) (fun _ => (1 : ℝ))
    (fun N => (continuous_weylMeanCircle m N).aestronglyMeasurable)
    (integrable_const _) (fun N => ae_of_all _ fun x => norm_weylMeanCircle_le m N x) hlim
  simp only [integral_zero] at hDCT
  exact hDCT.congr fun N => integral_weylMeanCircle μ m N

/-! ## The `×2` half: invariance fixes the Fourier coefficients along `m·2ⁿ` -/

theorem fourier_two_mul_apply (k : ℤ) (x : UnitAddCircle) :
    fourier (2 * k) x = fourier k ((2 : ℕ) • x) := by
  rw [fourier_apply, fourier_apply, mul_comm, mul_zsmul, two_zsmul, two_nsmul]

theorem integral_fourier_two_mul {μ : Measure UnitAddCircle}
    (h2 : MeasurePreserving (fun x : UnitAddCircle => 2 • x) μ μ) (k : ℤ) :
    ∫ x, fourier (2 * k) x ∂μ = ∫ x, fourier k x ∂μ := by
  simp_rw [fourier_two_mul_apply]
  have := integral_map (μ := μ) h2.measurable.aemeasurable
    ((fourier k).continuous.aestronglyMeasurable)
  rw [h2.map_eq] at this
  exact this.symm

theorem integral_fourier_two_pow_mul {μ : Measure UnitAddCircle}
    (h2 : MeasurePreserving (fun x : UnitAddCircle => 2 • x) μ μ) (m : ℤ) (n : ℕ) :
    ∫ x, fourier (m * 2^n) x ∂μ = ∫ x, fourier m x ∂μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show m * 2^(n+1) = 2 * (m * 2^n) by ring, integral_fourier_two_mul h2, ih]

/-- Under `HostTwoAverage`, a measure invariant under both maps has vanishing nonzero Fourier
coefficients. -/
theorem integral_fourier_eq_zero (hH : HostTwoAverage) {μ : Measure UnitAddCircle}
    [hμ : IsProbabilityMeasure μ]
    (h2 : MeasurePreserving (fun x : UnitAddCircle => 2 • x) μ μ)
    (h3 : MeasurePreserving (fun x : UnitAddCircle => 3 • x) μ μ)
    (hdec : TernaryCylinderDecay μ) {m : ℤ} (hm : m ≠ 0) :
    ∫ x, fourier m x ∂μ = 0 := by
  have hT := hH μ hμ h3 hdec m hm
  simp_rw [integral_fourier_two_pow_mul h2 m] at hT
  have hc : Tendsto (fun N : ℕ => (∑ _n ∈ Finset.range N, ∫ x, fourier m x ∂μ) / (N : ℂ))
      atTop (𝓝 (∫ x, fourier m x ∂μ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  exact tendsto_nhds_unique hc hT

/-! ## Fourier uniqueness on the circle -/

theorem integral_fourier_volume (n : ℤ) :
    ∫ x, fourier n x ∂(volume : Measure UnitAddCircle) = if n = 0 then 1 else 0 := by
  have h := congrFun (fourierCoeff_fourier (T := 1) n) 0
  simp only [fourierCoeff, neg_zero, fourier_zero, one_smul, Pi.single_apply] at h
  rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul, h]
  by_cases hn : n = 0
  · simp [hn]
  · simp [hn, Ne.symm hn]

/-- Two finite measures on the circle with the same Fourier coefficients are equal. -/
theorem eq_of_integral_fourier_eq (μ ν : Measure UnitAddCircle) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (h : ∀ n : ℤ, ∫ x, fourier n x ∂μ = ∫ x, fourier n x ∂ν) : μ = ν := by
  let A : StarSubalgebra ℂ (BoundedContinuousFunction UnitAddCircle ℂ) :=
    fourierSubalgebra.comap (BoundedContinuousFunction.toContinuousMapStarₐ ℂ)
  have hA : A.map (BoundedContinuousFunction.toContinuousMapStarₐ ℂ) = fourierSubalgebra := by
    ext f
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact hg
    · intro hf
      exact ⟨ContinuousMap.equivBoundedOfCompact _ _ f, hf, by ext; rfl⟩
  apply ext_of_forall_mem_subalgebra_integral_eq_of_pseudoEMetric_complete_countable (𝕜 := ℂ)
  · rw [hA]
    exact fourierSubalgebra_separatesPoints
  · intro g hg
    have hspan : g.toContinuousMap ∈ Submodule.span ℂ (Set.range (@fourier 1)) := by
      change (BoundedContinuousFunction.toContinuousMapStarₐ ℂ) g ∈ fourierSubalgebra at hg
      have hg' : g.toContinuousMap ∈ fourierSubalgebra.toSubalgebra.toSubmodule := hg
      rwa [fourierSubalgebra_coe] at hg'
    have hint : ∀ (f : C(UnitAddCircle, ℂ)) (ρ : Measure UnitAddCircle) [IsFiniteMeasure ρ],
        Integrable f ρ := fun f ρ _ =>
      (BoundedContinuousFunction.integrable ρ (ContinuousMap.equivBoundedOfCompact _ _ f)).congr
        (ae_of_all _ fun _ => rfl)
    refine Submodule.span_induction (p := fun f _ => (∫ x, f x ∂μ) = ∫ x, f x ∂ν) ?_ ?_ ?_ ?_
      hspan
    · rintro f ⟨n, rfl⟩
      exact h n
    · simp
    · intro f g _ _ hf hg
      simp only [ContinuousMap.add_apply]
      rw [integral_add (hint f μ) (hint g μ), integral_add (hint f ν) (hint g ν), hf, hg]
    · intro c f _ hf
      simpa only [ContinuousMap.coe_smul, Pi.smul_apply, integral_smul] using
        congrArg (fun v => c • v) hf

/-- A probability measure on the circle whose nonzero Fourier coefficients vanish is Lebesgue. -/
theorem eq_volume_of_integral_fourier {μ : Measure UnitAddCircle} [IsProbabilityMeasure μ]
    (h : ∀ m : ℤ, m ≠ 0 → ∫ x, fourier m x ∂μ = 0) : μ = volume := by
  apply eq_of_integral_fourier_eq
  intro n
  rw [integral_fourier_volume]
  split_ifs with hn
  · subst hn
    simp
  · exact h n hn

/-! ## The headline -/

/-- `HostTwoAverage` implies the Rudolph input. -/
theorem rudolphCylinderRigidity_of_hostTwoAverage (hH : HostTwoAverage) :
    RudolphCylinderRigidity := by
  intro μ hμ h2 h3 hdec
  exact eq_volume_of_integral_fourier fun m hm => integral_fourier_eq_zero hH h2 h3 hdec hm

/-- **Headline: Rudolph's corollary from Host's single-map theorem.**  The cited input of the lane's
first headline (`siteWordDecay_iff_senary_normal`) follows from `Literature.HostTwoNormal`, which
concerns `×3`-invariant measures only. -/
theorem rudolphCylinderRigidity_of_hostTwoNormal (hH : Literature.HostTwoNormal) :
    RudolphCylinderRigidity :=
  rudolphCylinderRigidity_of_hostTwoAverage (hostTwoAverage_of_hostTwoNormal hH)

/-- The lane's first headline with Host in place of Rudolph. -/
theorem siteWordDecay_iff_senary_normal_of_host (hH : Literature.HostTwoNormal) :
    SiteWordDecay ↔ IsNormal 6 (concatenation 2 6) :=
  siteWordDecay_iff_senary_normal (rudolphCylinderRigidity_of_hostTwoNormal hH)

/-! ## Control: the decay hypothesis carries the content -/

/-- `HostTwoNormal` with the cylinder-decay hypothesis dropped. -/
def HostTwoNormalNoDecay : Prop :=
  ∀ μ : Measure UnitAddCircle, IsProbabilityMeasure μ →
    MeasurePreserving (fun x : UnitAddCircle => 3 • x) μ μ →
    ∀ᵐ x ∂μ, ∀ t : ℝ, (t : UnitAddCircle) = x → IsNormal 2 t

theorem not_isNormal_two_zero : ¬ IsNormal 2 0 := by
  intro h
  have hT := tendsto_weyl_of_isNormal h 1 one_ne_zero
  simp only [mul_zero] at hT
  have hc : Tendsto (fun N : ℕ => (∑ _k ∈ Finset.range N, ee 0) / (N : ℂ)) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    unfold ee
    simp [hN0]
  exact one_ne_zero (tendsto_nhds_unique hc hT)

/-- **Control.**  Without cylinder decay the statement is false: `δ₀` is `×3`-invariant. -/
theorem not_hostTwoNormalNoDecay : ¬ HostTwoNormalNoDecay := by
  intro h
  have hpres : MeasurePreserving (fun x : UnitAddCircle => 3 • x)
      (Measure.dirac 0) (Measure.dirac 0) := by
    have hm : Measurable (fun x : UnitAddCircle => 3 • x) := (continuous_id.nsmul 3).measurable
    refine ⟨hm, ?_⟩
    rw [Measure.map_dirac' hm]
    simp
  have hae := h (Measure.dirac 0) inferInstance hpres
  rw [ae_dirac_eq, Filter.eventually_pure] at hae
  exact not_isNormal_two_zero (hae 0 (by simp))

end NormalNumbers.ConjecturePoolDigits.RudolphFourier
