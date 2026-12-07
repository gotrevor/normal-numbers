/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjecturePoolWord

/-!
# The ternary rigidity bridge

`TernaryRigidityBridge`: from the named input `RudolphCylinderRigidity` and the word bound
`SiteWordDecay`, deduce the interval bound `SiteIntervalUpper 2 3`.

Route:

1. Site probabilities `siteProb N` on the circle: the normalized sum of point masses at the
   ternary sites of `2^n`, `n ≤ N`.
2. Boundary estimates.  `×3` moves a site one column left (`(n,j) ↦ (n,j-1)`) and `×2` one row
   down (`(n,j) ↦ (n+1,j)`).  Each loses or gains `O(N)` sites out of `Θ(N²)`.
3. Every weak limit along `N → ∞` is invariant under `×2` and `×3`.
4. `SiteWordDecay` passes to every limit: each half-open cell lies in an open arc covered by
   itself and its left neighbour (`circleCell_cover`), so the open-set portmanteau bound gives
   the cell bound with constant `2C`.  No atom step is needed.
5. `RudolphCylinderRigidity` makes every such limit Haar.  By compactness every subsequence has
   a further subsequence converging to Haar, so closed intervals get eventual mass at most twice
   their length.  The quadratic upper bound on the site count gives `SiteIntervalUpper 2 3`.

No dependence on the digit dictionary.
-/

namespace NormalNumbers.ConjecturePoolDigits

open Filter MeasureTheory Topology BoundedContinuousFunction

/-! ## Site probabilities -/

/-- The circle point of a ternary site of a power of two. -/
noncomputable def sitePt (p : ℕ × ℕ) : UnitAddCircle :=
  (((point 2 3 p.1 p.2 : ℚ) : ℝ) : UnitAddCircle)

/-- Number of ternary sites through row `N`. -/
noncomputable def siteTotal (N : ℕ) : ℕ := (sites 2 3 N Set.univ).card

/-- The (unnormalized-by-convention) site measure: point masses divided by the total. -/
noncomputable def siteMeasure (N : ℕ) : Measure UnitAddCircle :=
  ((siteTotal N : ENNReal))⁻¹ • ∑ p ∈ sites 2 3 N Set.univ, Measure.dirac (sitePt p)

/-- The site `(2,1)` (`3 ≤ 4`) is present from row two on. -/
theorem siteTotal_pos {N : ℕ} (hN : 2 ≤ N) : 0 < siteTotal N := by
  apply Finset.card_pos.mpr
  exact ⟨(2,1), (mem_sites (by norm_num)).mpr ⟨by norm_num, hN, le_rfl, by norm_num, trivial⟩⟩

theorem isProbabilityMeasure_siteMeasure {N : ℕ} (hN : 0 < siteTotal N) :
    IsProbabilityMeasure (siteMeasure N) := by
  constructor
  simp only [siteMeasure, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), Finset.sum_const, smul_eq_mul, nsmul_eq_mul,
    mul_one]
  rw [siteTotal] at *
  exact ENNReal.inv_mul_cancel (by exact_mod_cast hN.ne') (ENNReal.natCast_ne_top _)

/-- Site probabilities; a junk point mass when there are no sites (rows `N ≤ 1`). -/
noncomputable def siteProb (N : ℕ) : ProbabilityMeasure UnitAddCircle :=
  if h : 0 < siteTotal N then ⟨siteMeasure N, isProbabilityMeasure_siteMeasure h⟩
  else ⟨Measure.dirac 0, inferInstance⟩

theorem siteProb_coe {N : ℕ} (hN : 0 < siteTotal N) :
    (siteProb N : Measure UnitAddCircle) = siteMeasure N := by
  simp [siteProb, hN]

/-- Quadratic upper bound: `sites` lives in the box `[1,N] × [1,2N]`. -/
theorem siteTotal_le (N : ℕ) : siteTotal N ≤ 2 * N^2 := by
  have : siteTotal N ≤ (Finset.Icc 1 N ×ˢ Finset.Icc 1 (2*N)).card := by
    unfold siteTotal sites
    convert Finset.card_filter_le _ _
  refine this.trans (le_of_eq ?_)
  simp [Finset.card_product]; ring

/-- Integral against a site measure is the average over sites. -/
theorem integral_siteMeasure {N : ℕ} (_hN : 0 < siteTotal N) (f : UnitAddCircle →ᵇ ℝ) :
    ∫ x, f x ∂(siteMeasure N) =
      (∑ p ∈ sites 2 3 N Set.univ, f (sitePt p)) / siteTotal N := by
  rw [siteMeasure, integral_smul_measure, integral_finsetSum_measure]
  · simp [integral_dirac, ENNReal.toReal_inv, div_eq_inv_mul, siteTotal]
  · intro p _; exact (f.integrable _)

open scoped Classical in
/-- Mass of a set: the normalized number of sites whose point lies in it. -/
theorem siteMeasure_apply (N : ℕ) (S : Set UnitAddCircle) :
    siteMeasure N S = (siteTotal N : ENNReal)⁻¹ *
      ((sites 2 3 N Set.univ).filter (fun p => sitePt p ∈ S)).card := by
  classical
  simp only [siteMeasure, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
    Measure.dirac_apply, Set.indicator_apply, Pi.one_apply, smul_eq_mul]
  rw [Finset.sum_boole]

open scoped Classical in
theorem siteMeasure_real_apply (N : ℕ) (S : Set UnitAddCircle) :
    (siteMeasure N).real S =
      (((sites 2 3 N Set.univ).filter (fun p => sitePt p ∈ S)).card : ℝ) / siteTotal N := by
  rw [measureReal_def, siteMeasure_apply, ENNReal.toReal_mul, ENNReal.toReal_inv]
  simp [div_eq_inv_mul]

/-! ## Boundary estimates -/

/-- A site point is the circle image of `2^n/3^j`; the fractional part is invisible. -/
theorem sitePt_eq (n j : ℕ) :
    sitePt (n, j) = ((((2:ℝ)^n / 3^j : ℝ)) : UnitAddCircle) := by
  simp only [sitePt, point, Rat.cast_fract, AddCircle.coe_fract]
  push_cast; rfl

theorem three_smul_sitePt (n j : ℕ) : 3 • sitePt (n, j+1) = sitePt (n, j) := by
  rw [sitePt_eq, sitePt_eq, ← AddCircle.coe_nsmul]
  congr 1
  rw [nsmul_eq_mul, pow_succ]; push_cast
  field_simp

theorem two_smul_sitePt (n j : ℕ) : 2 • sitePt (n, j) = sitePt (n+1, j) := by
  rw [sitePt_eq, sitePt_eq, ← AddCircle.coe_nsmul]
  congr 1
  rw [nsmul_eq_mul, pow_succ]; push_cast
  ring

theorem sitePt_zero (n : ℕ) : sitePt (n, 0) = 0 := by
  rw [sitePt_eq, pow_zero, div_one]
  rw [show ((2:ℝ)^n) = (2^n : ℕ) • (1:ℝ) by simp, AddCircle.coe_nsmul, AddCircle.coe_period,
    smul_zero]

/-- Two finite sums of a bounded function differ by at most the symmetric difference. -/
theorem abs_sum_sub_sum_le {α : Type*} [DecidableEq α] (A B : Finset α) (h : α → ℝ) {M : ℝ}
    (hM : ∀ x, |h x| ≤ M) :
    |∑ x ∈ A, h x - ∑ x ∈ B, h x| ≤ ((A \ B).card + (B \ A).card) * M := by
  have hA := Finset.sum_sdiff (Finset.inter_subset_left (s₁ := A) (s₂ := B)) (f := h)
  have hB := Finset.sum_sdiff (Finset.inter_subset_right (s₁ := A) (s₂ := B)) (f := h)
  rw [Finset.sdiff_inter_self_left] at hA
  rw [Finset.sdiff_inter_self_right] at hB
  rw [← hA, ← hB, add_sub_add_right_eq_sub]
  refine (abs_sub _ _).trans ?_
  rw [add_mul]
  gcongr
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simpa using Finset.sum_le_card_nsmul _ _ M (fun x _ => hM x)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simpa using Finset.sum_le_card_nsmul _ _ M (fun x _ => hM x)


/-- Vertical boundary.  `3 • sitePt (n,j) = sitePt (n,j-1)`, and `sitePt (n,0) = 0`.  The
shift loses the top site of each row and gains `(n,0)`, so at most `2N` terms differ. -/
theorem abs_sum_three_smul_sub_le (N : ℕ) (f : UnitAddCircle →ᵇ ℝ) :
    |∑ p ∈ sites 2 3 N Set.univ, f (3 • sitePt p) -
        ∑ p ∈ sites 2 3 N Set.univ, f (sitePt p)| ≤ 4 * ‖f‖ * ((N : ℝ) + 1) := by
  classical
  set S := sites 2 3 N Set.univ
  have hb : (2:ℕ) ≤ 3 := by norm_num
  let σ : ℕ × ℕ → ℕ × ℕ := fun p => (p.1, p.2 - 1)
  have hσ : Set.InjOn σ S := by
    rintro ⟨n, j⟩ hp ⟨n', j'⟩ hp' he
    have h1 := ((mem_sites hb).mp hp).2.2.1
    have h2 := ((mem_sites hb).mp hp').2.2.1
    simp only [σ, Prod.mk.injEq] at he
    ext <;> simp <;> omega
  have hsum : ∑ p ∈ S, f (3 • sitePt p) = ∑ q ∈ S.image σ, f (sitePt q) := by
    rw [Finset.sum_image hσ]
    refine Finset.sum_congr rfl ?_
    rintro ⟨n, j⟩ hp
    have h1 := ((mem_sites hb).mp hp).2.2.1
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    simp [σ, three_smul_sitePt]
  rw [hsum]
  have hAB : (S.image σ \ S).card ≤ N := by
    calc _ ≤ (Finset.Icc 1 N).card := by
          refine Finset.card_le_card_of_injOn (fun q => q.1) ?_ ?_
          · intro q hq
            obtain ⟨⟨n, j⟩, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hq).1
            obtain ⟨h1, h2, -⟩ := (mem_sites hb).mp hp
            simp [σ]; omega
          · intro q hq q' hq' he
            have key : ∀ q ∈ (S.image σ \ S : Finset _), q.2 = 0 := by
              intro q hq
              obtain ⟨hA, hnB⟩ := Finset.mem_sdiff.mp hq
              obtain ⟨⟨n, j⟩, hp, rfl⟩ := Finset.mem_image.mp hA
              obtain ⟨h1, h2, h3, h4, -⟩ := (mem_sites hb).mp hp
              by_contra hne
              apply hnB
              refine (mem_sites hb).mpr ⟨h1, h2, by simp [σ] at hne ⊢; omega, ?_, trivial⟩
              exact (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le j 1)).trans h4
            have e1 := key q hq
            have e2 := key q' hq'
            exact Prod.ext he (e1.trans e2.symm)
      _ = N := by simp
  have hBA : (S \ S.image σ).card ≤ N := by
    calc _ ≤ (Finset.Icc 1 N).card := by
          refine Finset.card_le_card_of_injOn (fun q => q.1) ?_ ?_
          · intro q hq
            obtain ⟨n, j⟩ := q
            obtain ⟨h1, h2, -⟩ := (mem_sites hb).mp (Finset.mem_sdiff.mp hq).1
            simp; omega
          · have key : ∀ n j, (n, j) ∈ (S \ S.image σ : Finset _) → 3^j ≤ 2^n ∧ 2^n < 3^(j+1) := by
              intro n j hq
              obtain ⟨hp, hnA⟩ := Finset.mem_sdiff.mp hq
              obtain ⟨h1, h2, h3, h4, -⟩ := (mem_sites hb).mp hp
              refine ⟨h4, ?_⟩
              by_contra hle
              push Not at hle
              apply hnA
              exact Finset.mem_image.mpr ⟨(n, j+1), (mem_sites hb).mpr ⟨h1, h2, by omega, hle, trivial⟩,
                by simp [σ]⟩
            rintro ⟨n, j⟩ hq ⟨n', j'⟩ hq' he
            simp only at he
            subst he
            obtain ⟨a1, a2⟩ := key _ _ hq
            obtain ⟨b1, b2⟩ := key _ _ hq'
            have c1 : j' < j + 1 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp (lt_of_le_of_lt b1 a2)
            have c2 : j < j' + 1 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp (lt_of_le_of_lt a1 b2)
            ext <;> simp <;> omega
      _ = N := by simp
  refine (abs_sum_sub_sum_le _ _ (fun q => f (sitePt q)) (fun x => f.norm_coe_le_norm _)).trans ?_
  have hf : 0 ≤ ‖f‖ := norm_nonneg f
  have : ((S.image σ \ S).card : ℝ) + (S \ S.image σ).card ≤ 2 * N := by
    have := Nat.add_le_add hAB hBA
    exact_mod_cast (by omega : (S.image σ \ S).card + (S \ S.image σ).card ≤ 2 * N)
  nlinarith

/-- Horizontal boundary.  `2 • sitePt (n,j) = sitePt (n+1,j)`.  The shift gains row `N+1`
(at most `N+1` sites) and loses at most one site per row (those with `2^(n-1) < 3^j`). -/
theorem abs_sum_two_smul_sub_le (N : ℕ) (f : UnitAddCircle →ᵇ ℝ) :
    |∑ p ∈ sites 2 3 N Set.univ, f (2 • sitePt p) -
        ∑ p ∈ sites 2 3 N Set.univ, f (sitePt p)| ≤ 4 * ‖f‖ * ((N : ℝ) + 1) := by
  classical
  set S := sites 2 3 N Set.univ
  have hb : (2:ℕ) ≤ 3 := by norm_num
  let τ : ℕ × ℕ → ℕ × ℕ := fun p => (p.1 + 1, p.2)
  have hτ : Set.InjOn τ S := by
    rintro ⟨n, j⟩ _ ⟨n', j'⟩ _ he
    simp only [τ, Prod.mk.injEq] at he
    ext <;> simp <;> omega
  have hsum : ∑ p ∈ S, f (2 • sitePt p) = ∑ q ∈ S.image τ, f (sitePt q) := by
    rw [Finset.sum_image hτ]
    refine Finset.sum_congr rfl ?_
    rintro ⟨n, j⟩ _
    simp [τ, two_smul_sitePt]
  rw [hsum]
  have hAB : (S.image τ \ S).card ≤ N := by
    calc _ ≤ (Finset.Icc 1 N).card := by
          have key : ∀ q ∈ (S.image τ \ S : Finset _), q.1 = N + 1 ∧ 1 ≤ q.2 ∧ q.2 ≤ N := by
            intro q hq
            obtain ⟨hA, hnB⟩ := Finset.mem_sdiff.mp hq
            obtain ⟨⟨n, j⟩, hp, rfl⟩ := Finset.mem_image.mp hA
            obtain ⟨h1, h2, h3, h4, -⟩ := (mem_sites hb).mp hp
            have hn : n = N := by
              by_contra hne
              apply hnB
              refine (mem_sites hb).mpr ⟨by omega, by omega, h3, ?_, trivial⟩
              exact h4.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
            subst hn
            refine ⟨rfl, h3, ?_⟩
            by_contra hj
            push Not at hj
            have : 2^n < 3^j := (Nat.pow_le_pow_left (by norm_num : 2 ≤ 3) n).trans_lt
              (Nat.pow_lt_pow_right (by norm_num) hj)
            omega
          refine Finset.card_le_card_of_injOn (fun q => q.2) ?_ ?_
          · intro q hq
            obtain ⟨-, a, b⟩ := key q hq
            simp; omega
          · intro q hq q' hq' he
            exact Prod.ext ((key q hq).1.trans (key q' hq').1.symm) he
      _ = N := by simp
  have hBA : (S \ S.image τ).card ≤ N := by
    calc _ ≤ (Finset.Icc 1 N).card := by
          refine Finset.card_le_card_of_injOn (fun q => q.1) ?_ ?_
          · intro q hq
            obtain ⟨n, j⟩ := q
            obtain ⟨h1, h2, -⟩ := (mem_sites hb).mp (Finset.mem_sdiff.mp hq).1
            simp; omega
          · have key : ∀ n j, (n, j) ∈ (S \ S.image τ : Finset _) →
                ∃ m, n = m + 1 ∧ 2^m < 3^j ∧ 3^j ≤ 2 * 2^m := by
              intro n j hq
              obtain ⟨hp, hnA⟩ := Finset.mem_sdiff.mp hq
              obtain ⟨h1, h2, h3, h4, -⟩ := (mem_sites hb).mp hp
              obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
              refine ⟨m, rfl, ?_, by rw [pow_succ] at h4; omega⟩
              by_contra hle
              push Not at hle
              have hm : 1 ≤ m := by
                rcases Nat.eq_zero_or_pos m with rfl | h
                · have : 3 ≤ 3^j := Nat.le_self_pow (by omega) 3
                  simp at hle; omega
                · exact h
              apply hnA
              exact Finset.mem_image.mpr ⟨(m, j), (mem_sites hb).mpr ⟨hm, by omega, h3, hle, trivial⟩,
                by simp [τ]⟩
            rintro ⟨n, j⟩ hq ⟨n', j'⟩ hq' he
            simp only at he
            subst he
            obtain ⟨m, rfl, a1, a2⟩ := key _ _ hq
            obtain ⟨m', hm', b1, b2⟩ := key _ _ hq'
            obtain rfl : m' = m := by omega
            have hjj : j = j' := by
              by_contra hne
              rcases lt_or_gt_of_ne hne with h | h
              · have : 3^(j+1) ≤ 3^j' := Nat.pow_le_pow_right (by norm_num) h
                rw [pow_succ] at this; omega
              · have : 3^(j'+1) ≤ 3^j := Nat.pow_le_pow_right (by norm_num) h
                rw [pow_succ] at this; omega
            rw [hjj]
      _ = N := by simp
  refine (abs_sum_sub_sum_le _ _ (fun q => f (sitePt q)) (fun x => f.norm_coe_le_norm _)).trans ?_
  have hf : 0 ≤ ‖f‖ := norm_nonneg f
  have : ((S.image τ \ S).card : ℝ) + (S \ S.image τ).card ≤ 2 * N := by
    exact_mod_cast (by omega : (S.image τ \ S).card + (S \ S.image τ).card ≤ 2 * N)
  nlinarith

/-! ## Invariance of limits -/

/-- A weak limit of site probabilities along `N → ∞` is invariant under multiplication by any
`c` whose shift has an `O(N)` boundary.  Uses `ternary_sq_le_mass` for `Θ(N²)` total mass and
`ext_of_forall_integral_eq_of_IsFiniteMeasure`. -/
theorem measurePreserving_of_tendsto {c : ℕ}
    (hc : ∀ (N : ℕ) (f : UnitAddCircle →ᵇ ℝ),
      |∑ p ∈ sites 2 3 N Set.univ, f (c • sitePt p) -
        ∑ p ∈ sites 2 3 N Set.univ, f (sitePt p)| ≤ 4 * ‖f‖ * ((N : ℝ) + 1))
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {μ : ProbabilityMeasure UnitAddCircle}
    (h : Tendsto (fun i => siteProb (φ i)) atTop (𝓝 μ)) :
    MeasurePreserving (fun x : UnitAddCircle => c • x) (μ : Measure UnitAddCircle) μ := by
  have hcont : Continuous (fun x : UnitAddCircle => c • x) := continuous_nsmul c
  refine ⟨hcont.measurable, ?_⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map hcont.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  set g : UnitAddCircle →ᵇ ℝ := f.compContinuous ⟨_, hcont⟩ with hg
  have hT := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h
  have hgl := hT g
  have hfl := hT f
  have hdiff : Tendsto (fun i => ∫ x, g x ∂(siteProb (φ i) : Measure UnitAddCircle) -
      ∫ x, f x ∂(siteProb (φ i) : Measure UnitAddCircle)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun i => 512 * ‖f‖ / (φ i : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat (512 * ‖f‖)).comp hφ
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [hφ.eventually_ge_atTop 4] with i hi
    set N := φ i
    have hsq := ternary_sq_le_mass hi
    have hTpos : 0 < siteTotal N := by
      unfold siteTotal; by_contra h0; push Not at h0
      have : N^2 ≤ 0 := by simpa [Nat.le_zero.mp h0] using hsq
      have : 0 < N^2 := by positivity
      omega
    rw [siteProb_coe hTpos, integral_siteMeasure hTpos, integral_siteMeasure hTpos, ← sub_div,
      Real.norm_eq_abs, abs_div, Nat.abs_cast]
    have hb := hc N f
    simp only [hg, compContinuous_apply, ContinuousMap.coe_mk] at hb ⊢
    have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast hi
    have hsqR : (N : ℝ)^2 ≤ 64 * siteTotal N := by exact_mod_cast hsq
    have hTR : (0 : ℝ) < siteTotal N := by exact_mod_cast hTpos
    rw [div_le_div_iff₀ hTR (by linarith)]
    have hf0 : 0 ≤ ‖f‖ := norm_nonneg f
    calc _ ≤ 4 * ‖f‖ * ((N : ℝ) + 1) * N := by gcongr
      _ ≤ 8 * ‖f‖ * N^2 := by nlinarith [mul_nonneg (mul_nonneg hf0 (by linarith : (0:ℝ) ≤ N - 1)) (by linarith : (0:ℝ) ≤ N)]
      _ ≤ 8 * ‖f‖ * (64 * siteTotal N) := by gcongr
      _ = _ := by ring
  have := tendsto_nhds_unique (hgl.sub hfl) hdiff
  have h2 := sub_eq_zero.mp this
  simpa [hg] using h2

/-! ## Cell bounds pass to limits -/

/-- The half-open ternary cell on the circle, written as in `RudolphCylinderRigidity`. -/
noncomputable def circleCell (k m : ℕ) : Set UnitAddCircle :=
  (fun x : ℝ => (x : UnitAddCircle)) '' Set.Ico ((m : ℝ)/3^k) (((m : ℝ)+1)/3^k)

/-- A depth-`k` cell lies in `[0,1]`. -/
theorem cell_bounds {k m : ℕ} (hm : m < 3^k) :
    0 ≤ (m : ℝ)/3^k ∧ ((m : ℝ)+1)/3^k ≤ 1 := by
  have h3 : (0 : ℝ) < 3^k := by positivity
  refine ⟨by positivity, (div_le_one h3).mpr ?_⟩
  exact_mod_cast hm

/-- On rational points of `[0,1)`, membership in a circle cell is membership in the rational cell. -/
theorem mem_circleCell_iff {k m : ℕ} (hm : m < 3^k) {q : ℚ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (((q : ℝ)) : UnitAddCircle) ∈ circleCell k m ↔ q ∈ Set.Ico ((m : ℚ)/3^k) (((m : ℚ)+1)/3^k) := by
  obtain ⟨hb0, hb1⟩ := cell_bounds hm
  constructor
  · rintro ⟨y, hy, hyq⟩
    have hy' : y ∈ Set.Ico (0 : ℝ) (0 + 1) := ⟨hb0.trans hy.1, by linarith [hy.2]⟩
    have hq' : (q : ℝ) ∈ Set.Ico (0 : ℝ) (0 + 1) :=
      ⟨by exact_mod_cast hq0, by simpa using (show (q : ℝ) < 1 by exact_mod_cast hq1)⟩
    have := (AddCircle.coe_eq_coe_iff_of_mem_Ico hy' hq').mp hyq
    subst this
    obtain ⟨h1, h2⟩ := hy
    constructor
    · exact_mod_cast (show (((m : ℚ)/3^k : ℚ) : ℝ) ≤ q by push_cast; exact h1)
    · exact_mod_cast (show (q : ℝ) < (((m+1 : ℚ)/3^k : ℚ) : ℝ) by push_cast; exact h2)
  · rintro ⟨h1, h2⟩
    refine ⟨q, ⟨?_, ?_⟩, rfl⟩
    · have h := (Rat.cast_le (K := ℝ)).mpr h1; push_cast at h ⊢; exact h
    · have h := (Rat.cast_lt (K := ℝ)).mpr h2; push_cast at h ⊢; exact h

/-- The site measure of a circle cell is the normalized rational site count of the cell. -/
theorem siteMeasure_circleCell {N k m : ℕ} (_hN : 0 < siteTotal N) (hm : m < 3^k) :
    (siteMeasure N).real (circleCell k m) =
      ((sites 2 3 N (Set.Ico ((m : ℚ)/3^k) (((m : ℚ)+1)/3^k))).card : ℝ) / siteTotal N := by
  classical
  rw [siteMeasure_real_apply]
  congr 3
  ext ⟨n, j⟩
  rw [Finset.mem_filter, mem_sites (by norm_num), mem_sites (by norm_num)]
  have h0 : 0 ≤ point 2 3 n j := Int.fract_nonneg _
  have h1 : point 2 3 n j < 1 := Int.fract_lt_one _
  rw [sitePt, mem_circleCell_iff hm h0 h1]
  simp only [Set.mem_univ, and_true]
  tauto

/-- The open arc of width two cells around the left end of cell `m` is covered by cell `m`
and its left neighbour (wrapping around at `m = 0`).  This replaces the ball/atom route:
the open-set portmanteau bound on this arc bounds the half-open cell with constant `2C`. -/
theorem circleCell_cover {k m : ℕ} (hm : m < 3^k) : ∃ m' < 3^k,
    (fun x : ℝ => (x : UnitAddCircle)) '' Set.Ioo (((m : ℝ)-1)/3^k) (((m : ℝ)+1)/3^k) ⊆
      circleCell k m ∪ circleCell k m' := by
  have h3 : (0 : ℝ) < 3^k := by positivity
  have hk1 : 1 ≤ 3^k := Nat.one_le_pow _ _ (by norm_num)
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · refine ⟨3^k - 1, by omega, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    by_cases hxm : ((0 : ℕ) : ℝ)/3^k ≤ x
    · exact Or.inl ⟨x, ⟨hxm, hx.2⟩, rfl⟩
    · right
      refine ⟨x + 1, ⟨?_, ?_⟩, AddCircle.coe_add_period 1 x⟩
      · have : ((3^k - 1 : ℕ) : ℝ) = 3^k - 1 := by push_cast [Nat.cast_sub hk1]; ring
        rw [this, sub_div, div_self h3.ne']
        have := hx.1
        simp only [Nat.cast_zero, zero_sub, neg_div] at this
        linarith
      · have : ((3^k - 1 : ℕ) : ℝ) + 1 = 3^k := by push_cast [Nat.cast_sub hk1]; ring
        rw [this, div_self h3.ne']
        push Not at hxm
        simp only [Nat.cast_zero, zero_div] at hxm
        linarith
  · refine ⟨m - 1, by omega, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    by_cases hxm : (m : ℝ)/3^k ≤ x
    · exact Or.inl ⟨x, ⟨hxm, hx.2⟩, rfl⟩
    · right
      push Not at hxm
      have : ((m - 1 : ℕ) : ℝ) = m - 1 := by push_cast [Nat.cast_sub hm0]; ring
      refine ⟨x, ⟨?_, ?_⟩, rfl⟩
      · rw [this]; exact hx.1.le
      · rw [this]; simpa using hxm

theorem siteMeasure_cell_le {N k m : ℕ} (hT : 0 < siteTotal N) (hm : m < 3^k) {C ρ : ℝ}
    (hc : ((sites 2 3 N (Set.Ico ((m : ℚ)/3^k) (((m : ℚ)+1)/3^k))).card : ℝ) ≤
        C*ρ^k*(sites 2 3 N Set.univ).card) :
    siteMeasure N (circleCell k m) ≤ ENNReal.ofReal (C*ρ^k) := by
  have hTR : (0 : ℝ) < siteTotal N := by exact_mod_cast hT
  have := isProbabilityMeasure_siteMeasure hT
  have hreal : (siteMeasure N).real (circleCell k m) ≤ C*ρ^k := by
    rw [siteMeasure_circleCell hT hm, div_le_iff₀ hTR]
    exact hc
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal hreal

/-- Half-open cells: each cell sits inside an open arc covered by two cells, and the
open-set portmanteau bound applies to the arc. -/
theorem cell_le_of_tendsto (hw : SiteWordDecay)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {μ : ProbabilityMeasure UnitAddCircle}
    (h : Tendsto (fun i => siteProb (φ i)) atTop (𝓝 μ)) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ k m : ℕ, m < 3^k →
      (μ : Measure UnitAddCircle).real (circleCell k m) ≤ C*ρ^k := by
  obtain ⟨C, ρ, hC, hρ, hρ1, hcount⟩ := hw
  refine ⟨2*C, ρ, by positivity, hρ, hρ1, fun k m hm => ?_⟩
  obtain ⟨m', hm', hcov⟩ := circleCell_cover hm
  set G := (fun x : ℝ => (x : UnitAddCircle)) '' Set.Ioo (((m : ℝ)-1)/3^k) (((m : ℝ)+1)/3^k)
  have hG : IsOpen G := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  have hsub : circleCell k m ⊆ G := by
    apply Set.image_mono
    intro x hx
    refine ⟨lt_of_lt_of_le ?_ hx.1, hx.2⟩
    exact div_lt_div_of_pos_right (by linarith) (by positivity)
  have hev : ∀ᶠ i in atTop, (siteProb (φ i) : Measure UnitAddCircle) G ≤
      ENNReal.ofReal (2*C*ρ^k) := by
    filter_upwards [hφ.eventually (hcount k m hm), hφ.eventually (hcount k m' hm'),
      hφ.eventually_ge_atTop 2] with i h1 h2 h3
    have hT := siteTotal_pos h3
    rw [siteProb_coe hT]
    calc siteMeasure (φ i) G ≤ siteMeasure (φ i) (circleCell k m ∪ circleCell k m') :=
          measure_mono hcov
      _ ≤ siteMeasure (φ i) (circleCell k m) + siteMeasure (φ i) (circleCell k m') :=
          measure_union_le _ _
      _ ≤ ENNReal.ofReal (C*ρ^k) + ENNReal.ofReal (C*ρ^k) :=
          add_le_add (siteMeasure_cell_le hT hm h1) (siteMeasure_cell_le hT hm' h2)
      _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
  have hμG : (μ : Measure UnitAddCircle) G ≤ ENNReal.ofReal (2*C*ρ^k) :=
    (ProbabilityMeasure.le_liminf_measure_open_of_tendsto h hG).trans
      (liminf_le_of_frequently_le' hev.frequently)
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono hsub).trans hμG)

/-! ## Haar limits and the interval bound -/

theorem dist_coe_le (x y : ℝ) : dist (x : UnitAddCircle) (y : UnitAddCircle) ≤ |x - y| := by
  rw [dist_eq_norm, ← AddCircle.coe_sub, UnitAddCircle.norm_eq]
  simpa using round_le (x - y) 0

/-- An arc of length `u - l` has Haar mass at most `u - l`. -/
theorem volume_coe_Icc_le (l u : ℝ) :
    volume ((fun x : ℝ => (x : UnitAddCircle)) '' Set.Icc l u) ≤ ENNReal.ofReal (u - l) := by
  have hsub : (fun x : ℝ => (x : UnitAddCircle)) '' Set.Icc l u ⊆
      Metric.closedBall (((l+u)/2 : ℝ) : UnitAddCircle) ((u-l)/2) := by
    rintro _ ⟨x, ⟨hx1, hx2⟩, rfl⟩
    refine (dist_coe_le _ _).trans ?_
    rw [abs_le]; constructor <;> linarith
  refine (measure_mono hsub).trans ?_
  rw [AddCircle.volume_closedBall]
  apply ENNReal.ofReal_le_ofReal
  exact (min_le_right _ _).trans (by linarith)

/-- Every limit along `N → ∞` is Haar. -/
theorem eq_volume_of_tendsto (hR : RudolphCylinderRigidity) (hw : SiteWordDecay)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {μ : ProbabilityMeasure UnitAddCircle}
    (h : Tendsto (fun i => siteProb (φ i)) atTop (𝓝 μ)) :
    (μ : Measure UnitAddCircle) = volume := by
  exact hR μ inferInstance (measurePreserving_of_tendsto abs_sum_two_smul_sub_le hφ h)
    (measurePreserving_of_tendsto abs_sum_three_smul_sub_le hφ h) (cell_le_of_tendsto hw hφ h)

/-- A closed interval eventually gets at most twice its length along a Haar-convergent
sequence (closed-set portmanteau; Haar gives `coe '' Icc l u` mass at most `u - l`). -/
theorem eventually_siteProb_Icc_lt {φ : ℕ → ℕ} {μ : ProbabilityMeasure UnitAddCircle}
    (hμ : (μ : Measure UnitAddCircle) = volume)
    (h : Tendsto (fun i => siteProb (φ i)) atTop (𝓝 μ)) {l u : ℝ} (hlu : l < u) :
    ∀ᶠ i in atTop, (siteProb (φ i) : Measure UnitAddCircle)
      ((fun x : ℝ => (x : UnitAddCircle)) '' Set.Icc l u) < ENNReal.ofReal (2*(u-l)) := by
  have hK : IsClosed ((fun x : ℝ => (x : UnitAddCircle)) '' Set.Icc l u) :=
    (isCompact_Icc.image (AddCircle.continuous_mk' 1)).isClosed
  refine eventually_lt_of_limsup_lt ?_ ⟨⊤, by simp⟩
  refine lt_of_le_of_lt (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h hK) ?_
  rw [hμ]
  refine lt_of_le_of_lt (volume_coe_Icc_le l u) ?_
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)


/-- Rational half-open site counts are bounded by the circle mass of the closed interval. -/
theorem card_sites_Ico_le {N : ℕ} (hN : 0 < siteTotal N) {l u : ℚ} (_hl : 0 ≤ l) (_hu : u ≤ 1) :
    ((sites 2 3 N (Set.Ico l u)).card : ℝ) ≤
      (siteMeasure N).real ((fun x : ℝ => (x : UnitAddCircle)) '' Set.Icc (l : ℝ) u) *
        siteTotal N := by
  classical
  rw [siteMeasure_real_apply N, div_mul_cancel₀ _ (by exact_mod_cast hN.ne')]
  have hsub : sites 2 3 N (Set.Ico l u) ⊆ (sites 2 3 N Set.univ).filter (fun p => sitePt p ∈
      (fun x : ℝ => (x : UnitAddCircle)) '' Set.Icc (l : ℝ) u) := by
    rintro ⟨n, j⟩ hp
    obtain ⟨h1, h2, h3, h4, h5⟩ := (mem_sites (by norm_num)).mp hp
    refine Finset.mem_filter.mpr ⟨(mem_sites (by norm_num)).mpr ⟨h1, h2, h3, h4, trivial⟩, ?_⟩
    exact ⟨((point 2 3 n j : ℚ) : ℝ), ⟨by exact_mod_cast h5.1, by exact_mod_cast h5.2.le⟩, rfl⟩
  exact_mod_cast Finset.card_le_card hsub

/-- **The ternary rigidity bridge.**  Rudolph's cylinder rigidity and exponential decay of the
most frequent site word give the interval upper bound for the ternary sites of powers of two,
with constant `4`.  Proof by contradiction along a subsequence, compactness of circle
probabilities, and `eq_volume_of_tendsto`. -/
@[blueprint (title := "Rudolph rigidity and word decay give the ternary interval bound")]
theorem ternaryRigidityBridge : TernaryRigidityBridge := by
  intro hR hw
  refine ⟨4, fun l u hl hlu hu => ?_⟩
  by_contra hne
  obtain ⟨ψ, hψ, hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hne)
  obtain ⟨μ, θ, hθ, hlim⟩ := CompactSpace.tendsto_subseq (fun n => siteProb (ψ n))
  have hφ : Tendsto (ψ ∘ θ) atTop atTop := (hψ.comp hθ).tendsto_atTop
  have hμ := eq_volume_of_tendsto hR hw hφ hlim
  have hluR : (l : ℝ) < u := by exact_mod_cast hlu
  obtain ⟨i, hi, h2⟩ := ((eventually_siteProb_Icc_lt hμ hlim hluR).and
    (hφ.eventually_ge_atTop 2)).exists
  set N := ψ (θ i)
  have hT := siteTotal_pos h2
  apply hbad (θ i)
  have hc := card_sites_Ico_le hT hl hu
  rw [← siteProb_coe hT] at hc
  have hreal : (siteProb N : Measure UnitAddCircle).real
      ((fun x : ℝ => (x : UnitAddCircle)) '' Set.Icc (l : ℝ) u) ≤ 2 * (u - l) := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (by linarith) hi.le
  have hTle : (siteTotal N : ℝ) ≤ 2 * N^2 := by exact_mod_cast siteTotal_le N
  have hmain : ((sites 2 3 N (Set.Ico l u)).card : ℝ) ≤ 4 * ((u : ℝ) - l) * N^2 := by
    calc _ ≤ _ := hc
      _ ≤ 2 * ((u : ℝ) - l) * (2 * N^2) := by
        apply mul_le_mul hreal hTle (by positivity) (by linarith)
      _ = _ := by ring
  have : ((sites 2 3 N (Set.Ico l u)).card : ℝ) ≤ ((4 * (u - l) * (N : ℚ)^2 : ℚ) : ℝ) := by
    push_cast; exact hmain
  exact_mod_cast this

end NormalNumbers.ConjecturePoolDigits
