/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Architect
import NormalNumbers.ConjecturePoolFiberEntropy
import NormalNumbers.ConjecturePoolFiberLevy
import NormalNumbers.ConjecturePoolWordCriterion

/-!
# Fiber collisions: the limit layer, and the unconditional word criterion

`ConjecturePoolFiberEntropy` proves the finite theorem `collision_le_one_sub`: the head-given-tail
collision stays below `1 - θ₀` at one head rank `K₀`, for every invariant probability decaying at
rate `ρ`.  This file turns that into `collision → 0` (`collision_eventually_le`), hence
`HostFiber.FiberCollisionDecay`, `RudolphCylinderRigidity`, and the lane's first headline with no
hypothesis (`siteWordDecay_iff_normal_proved`).

**The limit argument (plan for `collision_eventually_le`; English proof).**
Write `T = ×3`, `φ_n(x) = μ(cell_{n+1} x) / μ(cell_n (T x))` (the conditional probability of the first
digit given the next `n`), and `P_{K,L}(x) = μ(cell_{K+L} x) / μ(cell_L (T^K x))`.
* M1. Conditional expectation on the σ-algebra of the cells of `T x` is the cell average.
* M2. Lévy's upward theorem (`MeasureTheory.Integrable.tendsto_ae_condExp`): `φ_n → φ_∞` a.e.
* M3. Telescoping: `P_{K,L} = Π_{i<K} φ_{K+L-1-i} ∘ Tⁱ`, and `collision μ K L = ∫ P_{K,L} dμ`.
  So `a_K := lim_L collision μ K L = ∫ P_K`, `P_K = Π_{i<K} φ_∞ ∘ Tⁱ`, decreasing in `K`.
* M4. `P_∞ = lim P_K` satisfies `P_∞ = φ_∞ · P_∞ ∘ T`; with `∫ P_∞ ∘ T = ∫ P_∞` this forces
  `φ_∞ = 1` a.e. on `{P_∞ ∘ T > 0}` and `P_∞ = P_∞ ∘ T` a.e. (`mul_comp_eq_of_le_one`, proved below:
  no ergodic theorem is needed).
* M5. `ν = P_∞ · μ` is `×3`-invariant, `ν ≤ μ` (so it decays at the same rate `ρ`), `ν(1) = lim a_K`.
* M6. Under `ν` the head is determined by the tail: `P_∞ ∘ T` is measurable for the tail σ-algebra,
  so by M1, M2 and the pull-out property the `ν`-ratios `φ^ν_n → φ_∞ = 1` `ν`-a.e., and
  `collision ν K₀ L → ν(1)` as `L → ∞` (dominated convergence).
* M7. If `lim a_K > 0`, the renormalized `ν` contradicts `collision_le_one_sub`.  So `a_K → 0`.
-/

open MeasureTheory Finset Real Filter Topology

namespace NormalNumbers.ConjecturePoolDigits.FiberMartingale

open HostFiber FiberEntropy FiberLevy

/-- **The multiplicative trick (step M4).**  If `φ ≤ 1`, `0 ≤ P ≤ 1`, `T` preserves the finite
measure `μ` and `P = φ · (P ∘ T)` a.e., then `P = P ∘ T` a.e.  So wherever `P ∘ T > 0`, `φ = 1`.
This replaces the ergodic-theorem step of the usual argument. -/
theorem comp_eq_of_eq_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {T : Ω → Ω} (hT : MeasurePreserving T μ μ) {φ P : Ω → ℝ}
    (hP : Measurable P) (hP0 : ∀ x, 0 ≤ P x) (hP1 : ∀ x, P x ≤ 1)
    (hφ1 : ∀ x, φ x ≤ 1)
    (hmul : ∀ᵐ x ∂μ, P x = φ x * P (T x)) :
    ∀ᵐ x ∂μ, P (T x) = P x := by
  have hbound : ∀ g : Ω → ℝ, Measurable g → (∀ x, 0 ≤ g x) → (∀ x, g x ≤ 1) →
      Integrable g μ := fun g hg h0 h1 =>
    (integrable_const (1 : ℝ)).mono' hg.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (h0 x)]; exact h1 x)
  have hPi : Integrable P μ := hbound P hP hP0 hP1
  have hPTi : Integrable (fun x => P (T x)) μ :=
    hbound _ (hP.comp hT.measurable) (fun x => hP0 _) (fun x => hP1 _)
  have hint : ∫ x, P (T x) ∂μ = ∫ x, P x ∂μ := by
    have := integral_map (μ := μ) hT.measurable.aemeasurable hP.aestronglyMeasurable
    rw [hT.map_eq] at this
    exact this.symm
  have hnn : 0 ≤ᵐ[μ] fun x => P (T x) - P x := by
    filter_upwards [hmul] with x hx
    have : P (T x) - P x = (1 - φ x) * P (T x) := by rw [hx]; ring
    rw [Pi.zero_apply, this]
    exact mul_nonneg (by linarith [hφ1 x]) (hP0 _)
  have hzero : ∫ x, (P (T x) - P x) ∂μ = 0 := by
    rw [integral_sub hPTi hPi, hint, sub_self]
  have := (integral_eq_zero_iff_of_nonneg_ae hnn (hPTi.sub hPi)).1 hzero
  filter_upwards [this] with x hx
  simp only [Pi.zero_apply] at hx
  linarith

/-! ## The limit layer on the circle (M1–M7 are in `ConjecturePoolFiberLevy`) -/


theorem collision_eq_coll (μ : Measure UnitAddCircle) (K L : ℕ) :
    collision μ K L = circleCoding.coll μ K L := by
  simp [collision, DigitCoding.coll, DigitCoding.cm, cellMass, pow_add]

theorem coll_smul {Ω : Type*} [MeasurableSpace Ω] {T : Ω → Ω} (D : DigitCoding T)
    (ν : Measure Ω) (c : ENNReal) (K L : ℕ) :
    D.coll (c • ν) K L = c.toReal * D.coll ν K L := by
  unfold DigitCoding.coll DigitCoding.cm
  simp only [measureReal_ennreal_smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hc : c.toReal = 0
  · simp [hc]
  · rw [mul_pow, sq c.toReal, mul_assoc, mul_div_mul_left _ _ hc, mul_div_assoc]

/-- **The limit layer.**  For a `×3`-invariant probability with exponentially small ternary cells,
the head-given-tail collision tends to `0` as the head rank grows, uniformly in the tail rank.
Plan M1–M7 in the module docstring; proved from `DigitCoding.coll_eventually_le_of` with the
finite layer's `collision_le_collision_succ` (monotonicity) and `collision_le_one_sub` (applied to the
normalized invariant restriction `μ[|E]`). -/
theorem collision_eventually_le {μ : Measure UnitAddCircle} [IsProbabilityMeasure μ]
    (h3 : MeasurePreserving (fun x : UnitAddCircle => 3 • x) μ μ)
    (hdec : RudolphFourier.TernaryCylinderDecay μ) :
    ∀ ε > 0, ∃ K : ℕ, ∀ L : ℕ, collision μ K L ≤ ε := by
  obtain ⟨ρ, hρ, hρ1, ⟨C, hC, hdecC⟩⟩ := exists_decayAt_of_ternaryCylinderDecay hdec
  obtain ⟨K₀, θ₀, hθ₀, hfin⟩ := collision_le_one_sub hρ hρ1
  have hmain := circleCoding.coll_eventually_le_of h3
    (fun K L => by
      rw [← collision_eq_coll, ← collision_eq_coll]; exact collision_le_collision_succ h3 K L)
    (by
      intro E hE hμE hνT hlim
      set ν := ProbabilityTheory.cond μ E with hνdef
      haveI : IsProbabilityMeasure ν :=
        ProbabilityTheory.cond_isProbabilityMeasure_of_finite hμE.ne' (measure_ne_top _ _)
      have hνinv : MeasurePreserving (fun x : UnitAddCircle => 3 • x) ν ν := by
        refine ⟨h3.measurable, ?_⟩
        rw [hνdef, ProbabilityTheory.cond, Measure.map_smul _ h3.measurable.aemeasurable, hνT.map_eq]
      have hreal : ∀ S : Set UnitAddCircle, ν.real S = (μ.real E)⁻¹ * (μ.restrict E).real S := by
        intro S
        rw [hνdef, ProbabilityTheory.cond, measureReal_ennreal_smul_apply, ENNReal.toReal_inv]
        rfl
      have hμEr : 0 < μ.real E := ENNReal.toReal_pos hμE.ne' (measure_ne_top _ _)
      have hνdec : DecayAt ν ρ := by
        refine ⟨C / μ.real E, div_pos hC hμEr, fun k m hm => ?_⟩
        unfold cellMass
        rw [hreal, div_mul_eq_mul_div, mul_comm, ← div_eq_mul_inv]
        refine div_le_div_of_nonneg_right ?_ hμEr.le
        calc (μ.restrict E).real (cell (3 ^ k) ⁻¹' {m}) ≤ μ.real (cell (3 ^ k) ⁻¹' {m}) :=
              ENNReal.toReal_mono (measure_ne_top μ _) (Measure.restrict_apply_le _ _)
          _ ≤ C * ρ ^ k := hdecC k m hm
      have hb := hfin ν inferInstance hνinv hνdec
      have hconv : Tendsto (fun L => collision ν K₀ L) atTop (𝓝 1) := by
        have := (hlim K₀).const_mul (μ.real E)⁻¹
        rw [inv_mul_cancel₀ hμEr.ne'] at this
        refine this.congr fun L => ?_
        rw [collision_eq_coll, hνdef, ProbabilityTheory.cond, coll_smul, ENNReal.toReal_inv]
        rfl
      have := le_of_tendsto' hconv hb
      linarith)
  intro ε hε
  obtain ⟨K, hK⟩ := hmain ε hε
  exact ⟨K, fun L => (collision_eq_coll μ K L).symm ▸ hK L⟩


/-- `HostFiber.FiberCollisionDecay` holds. -/
@[blueprint (title := "Fiber collisions of a ×3-invariant measure with exponential ternary cylinder decay vanish")]
theorem fiberCollisionDecay_proved : FiberCollisionDecay := by
  intro μ hμ h3 hdec ε hε
  obtain ⟨K, hK⟩ := collision_eventually_le h3 hdec (ε ^ 2) (by positivity)
  refine ⟨K, fun L => ?_⟩
  calc fiberQ μ (K + 1) L ≤ Real.sqrt (collision μ (K + 1) L) :=
        fiberQ_le_sqrt_collision h3 (K + 1) L
    _ ≤ Real.sqrt (collision μ K (L + 1)) :=
        Real.sqrt_le_sqrt (collision_succ_le h3 K L)
    _ ≤ Real.sqrt (ε ^ 2) := Real.sqrt_le_sqrt (hK (L + 1))
    _ = ε := Real.sqrt_sq hε.le

/-- **Rudolph's corollary**, from fiber collisions: a probability on the circle invariant under
`×2` and `×3` with exponentially small ternary cylinders is Lebesgue measure. -/
@[blueprint (title := "Rudolph rigidity: a ×2,×3-invariant probability with exponential ternary cylinder decay is Lebesgue")]
theorem rudolphCylinderRigidity_proved : RudolphCylinderRigidity :=
  rudolphCylinderRigidity_of_fiberCollisionDecay fiberCollisionDecay_proved

/-- **The lane's first headline with no hypothesis**: exponential decay of the most frequent ternary
word on the sites `2^n/3^j` is equivalent to normality of the concatenated ternary powers of two. -/
@[blueprint (title := "Word decay on the sites is equivalent to normality of concatenated ternary powers of two")]
theorem siteWordDecay_iff_normal_proved : SiteWordDecay ↔ IsNormal 3 (concatenation 2 3) :=
  rudolphWordCriterion rudolphCylinderRigidity_proved

/-- The senary twin, with no hypothesis. -/
theorem siteWordDecay_iff_senary_normal_proved :
    SiteWordDecay ↔ IsNormal 6 (concatenation 2 6) :=
  siteWordDecay_iff_senary_normal rudolphCylinderRigidity_proved

/-- Region form, with no hypothesis: word decay on any region covering the triangle at a bounded
depth gives normality of `C₃` in bases 3 and 6. -/
theorem normal_of_regionWordDecay_proved {R : StripTransfer.Region} {D : ℕ} (hD : 1 ≤ D)
    (h : StripTransfer.CoversAt R D) (hw : StripTransfer.WordDecay R) :
    IsNormal 3 (concatenation 2 3) ∧ IsNormal 6 (concatenation 2 6) :=
  normal_of_regionWordDecay rudolphCylinderRigidity_proved hD h hw

end NormalNumbers.ConjecturePoolDigits.FiberMartingale
