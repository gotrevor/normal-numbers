/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjecturePoolRegionRigidity

namespace NormalNumbers.ConjecturePoolDigits.RegionRigidity

open Filter MeasureTheory Topology StripTransfer

/-- If the full law dominates a proportion p of Haar, the complementary arc
accounts for at least p times its Haar mass. -/
theorem real_le_of_haar_share {μ : ProbabilityMeasure UnitAddCircle} {p : ℝ}
    (hp : 0 ≤ p) (h : ENNReal.ofReal p • (volume : Measure UnitAddCircle) ≤ μ.toMeasure)
    {K : Set UnitAddCircle} (hK : MeasurableSet K) :
    μ.toMeasure.real K ≤ 1 - p*(1 - volume.real K) := by
  let _ : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
  have hc := ENNReal.toReal_mono (measure_ne_top μ.toMeasure Kᶜ) (h Kᶜ)
  change ((ENNReal.ofReal p • volume) Kᶜ).toReal ≤ μ.toMeasure.real Kᶜ at hc
  rw [Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hp] at hc
  change p * volume.real Kᶜ ≤ μ.toMeasure.real Kᶜ at hc
  rw [probReal_compl_eq_one_sub hK, probReal_compl_eq_one_sub hK] at hc
  linarith

private theorem eventually_arc_lt (hRud : RudolphCylinderRigidity) {R : Region}
    (hR : RowColConvex R) {p : ℝ} (hp0 : 0 < p) (hp : p ≤ liminf (regionShare R) atTop)
    (hw : WordDecay R) {K : Set UnitAddCircle} (hK : IsClosed K)
    {w ε : ℝ} (hvol : volume.real K ≤ w) (hε : 0 < ε) :
    ∀ᶠ N in atTop, (siteProb N).toMeasure.real K < 1-p*(1-w)+ε := by
  by_contra hne
  obtain ⟨ψ,hψ,hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hne)
  obtain ⟨μ,θ,hθ,hlim⟩ := CompactSpace.tendsto_subseq (fun n => siteProb (ψ n))
  have hφ : Tendsto (ψ ∘ θ) atTop atTop := (hψ.comp hθ).tendsto_atTop
  have hdom := smul_volume_le_of_tendsto hRud hR hp0 hp hw hφ hlim
  have hm := real_le_of_haar_share hp0.le hdom hK.measurableSet
  have hbound : μ.toMeasure.real K < 1-p*(1-w)+ε := by nlinarith [mul_nonneg hp0.le (sub_nonneg.mpr hvol)]
  have hpos : 0 < 1-p*(1-w)+ε := (measureReal_nonneg (μ := μ.toMeasure)).trans_lt hbound
  have ht : μ.toMeasure K < ENNReal.ofReal (1-p*(1-w)+ε) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ.toMeasure K)]
    exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr hbound
  have hev := eventually_lt_of_limsup_lt
    ((ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim hK).trans_lt ht) ⟨⊤, by simp⟩
  obtain ⟨i,hi⟩ := hev.exists
  apply hbad (θ i)
  have htReal := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hi
  simpa only [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, Function.comp_apply,
    measureReal_def, ENNReal.toReal_ofReal hpos.le] using htReal

/-- At a fixed word length, all normalized site counts are eventually below the
sharp share bound plus any positive tolerance, uniformly over the words. -/
theorem eventually_all_word_frequencies_lt (hRud : RudolphCylinderRigidity) {R : Region}
    (hR : RowColConvex R) {p : ℝ} (hp0 : 0 < p) (hp : p ≤ liminf (regionShare R) atTop)
    (hw : WordDecay R) (r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ (m : ℕ), m < 3^r →
      ((sites 2 3 N (Set.Ico ((m : ℚ)/3^r) (((m : ℚ)+1)/3^r))).card : ℝ) / siteTotal N <
        1-p*(1-1/(3:ℝ)^r)+ε := by
  suffices ∀ᶠ N in atTop, ∀ m ∈ Finset.range (3^r),
      ((sites 2 3 N (Set.Ico ((m : ℚ)/3^r) (((m : ℚ)+1)/3^r))).card : ℝ) / siteTotal N <
        1-p*(1-1/(3:ℝ)^r)+ε by simpa using this
  rw [eventually_all_finset]
  intro m hm
  let l := (m : ℝ)/3^r
  let u := ((m : ℝ)+1)/3^r
  let K := (fun x : ℝ => (x : UnitAddCircle)) '' Set.Icc l u
  have hK : IsClosed K := (isCompact_Icc.image (AddCircle.continuous_mk' 1)).isClosed
  have hvol : volume.real K ≤ 1/(3:ℝ)^r := by
    have h := volume_coe_Icc_le l u
    have he : u-l = 1/(3:ℝ)^r := by dsimp [l,u]; ring
    rw [he] at h
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h
  filter_upwards [eventually_arc_lt hRud hR hp0 hp hw hK hvol hε, eventually_ge_atTop 2] with N hN h2
  rw [← siteMeasure_circleCell (siteTotal_pos h2) (Finset.mem_range.mp hm)]
  let _ : IsProbabilityMeasure (siteMeasure N) := isProbabilityMeasure_siteMeasure (siteTotal_pos h2)
  rw [siteProb_coe (siteTotal_pos h2)] at hN
  exact (measureReal_mono (Set.image_mono Set.Ico_subset_Icc_self) (measure_ne_top _ _)).trans_lt hN

end NormalNumbers.ConjecturePoolDigits.RegionRigidity
