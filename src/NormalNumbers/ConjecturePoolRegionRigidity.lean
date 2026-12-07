/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjecturePoolRigidity
import NormalNumbers.ConjecturePoolStripTransfer

/-!
# Region rigidity (Theorem C of `docs/conjecture-pool/strips.md`)

Let `R` be a region whose actual site subset is convex in every row and every column, carrying a
share of at least `p > 0` of the ternary sites in the `liminf`, with exponential word decay
measured inside the region (`StripTransfer.WordDecay`).  Given `RudolphCylinderRigidity`:

1. `tendsto_regionProb_volume` (Theorem C.1): the region's site probabilities converge to Haar.
2. `smul_volume_le_of_tendsto` (Theorem C.2): every weak limit `μ` of the full site
   probabilities along `N → ∞` satisfies `p • Haar ≤ μ`.

The value is for regions that are not cofinal, such as a middle band.  For the cofinal bottom
and top strips, `StripTransfer.siteWordDecay_of_region` already gives word decay on the whole
triangle.

Route: the proof of `ternaryRigidityBridge`, repeated for the region measures.
- Convexity makes each `×3` row sum and each `×2` column sum telescope to two terms.
- The share gives `Θ(N²)` region mass, so every weak limit is jointly invariant.
- Word decay passes to the limit's cells through `circleCell_cover`, and Rudolph makes the
  limit Haar.  Compactness and uniqueness of the limit give C.1.
- For C.2, take `f ≥ 0` continuous.  Then `∫ f dν_N ≥ s_N ∫ f dσ_N`, which passes to the
  limit and gives `∫ f dμ ≥ p ∫ f dHaar`.  This holds for `p = 1` too, with no division by the
  complement's mass.  `measure_le_of_integral_le` converts it to the measure inequality.

Entropy statements (C.3) and the word-mass corollary (C.4) are not stated here.
-/

namespace NormalNumbers.ConjecturePoolDigits

namespace RegionRigidity

open Filter MeasureTheory Topology BoundedContinuousFunction StripTransfer

/-! ## Regions -/

/-- Row and column convexity of the region's actual site subset: within `regionSites R N`,
every row `{j}` and every column `{n}` is an integer interval. -/
def RowColConvex (R : Region) : Prop :=
  (∀ N n j₁ j₂ j, (n, j₁) ∈ regionSites R N Set.univ → (n, j₂) ∈ regionSites R N Set.univ →
      j₁ ≤ j → j ≤ j₂ → (n, j) ∈ regionSites R N Set.univ) ∧
  (∀ N j n₁ n₂ n, (n₁, j) ∈ regionSites R N Set.univ → (n₂, j) ∈ regionSites R N Set.univ →
      n₁ ≤ n → n ≤ n₂ → (n, j) ∈ regionSites R N Set.univ)

/-- Number of region sites through row `N`. -/
noncomputable def regionTotal (R : Region) (N : ℕ) : ℕ := (regionSites R N Set.univ).card

/-- The region's share of the ternary sites (zero when there are no sites). -/
noncomputable def regionShare (R : Region) (N : ℕ) : ℝ := (regionTotal R N : ℝ) / siteTotal N

theorem regionSites_subset (R : Region) (N : ℕ) (E : Set ℚ) :
    regionSites R N E ⊆ sites 2 3 N E := by
  classical
  unfold regionSites; exact Finset.filter_subset _ _

theorem mem_regionSites {R : Region} {N : ℕ} {E : Set ℚ} {q : ℕ × ℕ} :
    q ∈ regionSites R N E ↔ q ∈ sites 2 3 N E ∧ R N q := by
  classical
  unfold regionSites; exact Finset.mem_filter

theorem regionTotal_le (R : Region) (N : ℕ) : regionTotal R N ≤ siteTotal N :=
  Finset.card_le_card (regionSites_subset R N Set.univ)

theorem regionShare_nonneg (R : Region) (N : ℕ) : 0 ≤ regionShare R N := by
  unfold regionShare; positivity

theorem regionShare_le_one (R : Region) (N : ℕ) : regionShare R N ≤ 1 := by
  unfold regionShare
  rcases Nat.eq_zero_or_pos (siteTotal N) with h | h
  · simp [h]
  · rw [div_le_one (by exact_mod_cast h)]; exact_mod_cast regionTotal_le R N

/-- The `liminf` share bound, in eventual form. -/
theorem eventually_lt_regionShare {R : Region} {p q : ℝ}
    (hp : p ≤ liminf (regionShare R) atTop) (hq : q < p) :
    ∀ᶠ N : ℕ in atTop, q < regionShare R N := by
  have hb : IsBoundedUnder (· ≥ ·) atTop (regionShare R) :=
    isBoundedUnder_of ⟨0, fun N => regionShare_nonneg R N⟩
  exact eventually_lt_of_lt_liminf (hq.trans_le hp) hb

/-- A positive share gives quadratic region mass, via `ternary_sq_le_mass`. -/
theorem exists_eventually_sq_le_regionTotal {R : Region} {p : ℝ} (hp0 : 0 < p)
    (hp : p ≤ liminf (regionShare R) atTop) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, c * (N : ℝ)^2 ≤ regionTotal R N := by
  refine ⟨p/128, by positivity, ?_⟩
  filter_upwards [eventually_lt_regionShare hp (half_lt_self hp0), eventually_ge_atTop 4]
    with N hN h4
  have hsq : ((N : ℝ))^2 ≤ 64 * siteTotal N := by exact_mod_cast ternary_sq_le_mass h4
  have hT : (0 : ℝ) < siteTotal N := by exact_mod_cast siteTotal_pos (by omega)
  rw [regionShare, lt_div_iff₀ hT] at hN
  nlinarith

/-- Quadratic region mass makes the region eventually nonempty. -/
theorem eventually_regionTotal_pos {R : Region} {p : ℝ} (hp0 : 0 < p)
    (hp : p ≤ liminf (regionShare R) atTop) : ∀ᶠ N : ℕ in atTop, 0 < regionTotal R N := by
  obtain ⟨κ, hκ, hev⟩ := exists_eventually_sq_le_regionTotal hp0 hp
  filter_upwards [hev, eventually_ge_atTop 1] with N h h1
  have h1' : (0:ℝ) < N := by exact_mod_cast h1
  exact_mod_cast (mul_pos hκ (pow_pos h1' 2)).trans_le h

/-! ## Region probabilities -/

noncomputable def regionMeasure (R : Region) (N : ℕ) : Measure UnitAddCircle :=
  ((regionTotal R N : ENNReal))⁻¹ • ∑ p ∈ regionSites R N Set.univ, Measure.dirac (sitePt p)

theorem isProbabilityMeasure_regionMeasure {R : Region} {N : ℕ} (hN : 0 < regionTotal R N) :
    IsProbabilityMeasure (regionMeasure R N) := by
  constructor
  simp only [regionMeasure, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), Finset.sum_const, smul_eq_mul, nsmul_eq_mul,
    mul_one]
  rw [regionTotal] at *
  exact ENNReal.inv_mul_cancel (by exact_mod_cast hN.ne') (ENNReal.natCast_ne_top _)

/-- Region probabilities; a junk point mass when the region is empty. -/
noncomputable def regionProb (R : Region) (N : ℕ) : ProbabilityMeasure UnitAddCircle :=
  if h : 0 < regionTotal R N then ⟨regionMeasure R N, isProbabilityMeasure_regionMeasure h⟩
  else ⟨Measure.dirac 0, inferInstance⟩

theorem regionProb_coe {R : Region} {N : ℕ} (hN : 0 < regionTotal R N) :
    (regionProb R N : Measure UnitAddCircle) = regionMeasure R N := by
  simp [regionProb, hN]

theorem integral_regionMeasure {R : Region} {N : ℕ} (_hN : 0 < regionTotal R N)
    (f : UnitAddCircle →ᵇ ℝ) :
    ∫ x, f x ∂(regionMeasure R N) =
      (∑ p ∈ regionSites R N Set.univ, f (sitePt p)) / regionTotal R N := by
  rw [regionMeasure, integral_smul_measure, integral_finsetSum_measure]
  · simp [integral_dirac, ENNReal.toReal_inv, div_eq_inv_mul, regionTotal]
  · intro p _; exact (f.integrable _)

open scoped Classical in
theorem regionMeasure_apply (R : Region) (N : ℕ) (S : Set UnitAddCircle) :
    regionMeasure R N S = (regionTotal R N : ENNReal)⁻¹ *
      ((regionSites R N Set.univ).filter (fun p => sitePt p ∈ S)).card := by
  classical
  simp only [regionMeasure, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
    Measure.dirac_apply, Set.indicator_apply, Pi.one_apply, smul_eq_mul]
  rw [Finset.sum_boole]

open scoped Classical in
theorem regionMeasure_real_apply (R : Region) (N : ℕ) (S : Set UnitAddCircle) :
    (regionMeasure R N).real S =
      (((regionSites R N Set.univ).filter (fun p => sitePt p ∈ S)).card : ℝ) /
        regionTotal R N := by
  rw [measureReal_def, regionMeasure_apply, ENNReal.toReal_mul, ENNReal.toReal_inv]
  simp [div_eq_inv_mul]

/-- The region measure of a circle cell is the normalized rational region count of the cell. -/
theorem regionMeasure_circleCell {R : Region} {N k m : ℕ} (hm : m < 3^k) :
    (regionMeasure R N).real (circleCell k m) =
      ((regionSites R N (Set.Ico ((m : ℚ)/3^k) (((m : ℚ)+1)/3^k))).card : ℝ) /
        regionTotal R N := by
  classical
  rw [regionMeasure_real_apply]
  congr 3
  ext ⟨n, j⟩
  rw [Finset.mem_filter, mem_regionSites, mem_regionSites, mem_sites (by norm_num),
    mem_sites (by norm_num)]
  have h0 : 0 ≤ point 2 3 n j := Int.fract_nonneg _
  have h1 : point 2 3 n j < 1 := Int.fract_lt_one _
  rw [sitePt, mem_circleCell_iff hm h0 h1]
  simp only [Set.mem_univ, and_true]
  tauto

theorem regionMeasure_cell_le {R : Region} {N k m : ℕ} (hT : 0 < regionTotal R N)
    (hm : m < 3^k) {C ρ : ℝ}
    (hc : ((regionSites R N (Set.Ico ((m : ℚ)/3^k) (((m : ℚ)+1)/3^k))).card : ℝ) ≤
        C*ρ^k*(regionSites R N Set.univ).card) :
    regionMeasure R N (circleCell k m) ≤ ENNReal.ofReal (C*ρ^k) := by
  have hTR : (0 : ℝ) < regionTotal R N := by exact_mod_cast hT
  have := isProbabilityMeasure_regionMeasure hT
  have hreal : (regionMeasure R N).real (circleCell k m) ≤ C*ρ^k := by
    rw [regionMeasure_circleCell hm, div_le_iff₀ hTR]
    exact hc
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal hreal

/-! ## Boundary estimates for convex regions -/

/-- `×3` shifts each row interval down by one (`three_smul_sitePt`, `sitePt_zero`).  Each
nonempty row telescopes to two terms, and there are at most `N` rows. -/
theorem abs_sum_three_smul_sub_le_region {R : Region} (hR : RowColConvex R) (N : ℕ)
    (f : UnitAddCircle →ᵇ ℝ) :
    |∑ p ∈ regionSites R N Set.univ, f (3 • sitePt p) -
        ∑ p ∈ regionSites R N Set.univ, f (sitePt p)| ≤ 4 * ‖f‖ * ((N : ℝ) + 1) := by
  classical
  set S := regionSites R N Set.univ
  have hmem : ∀ {n j : ℕ}, (n, j) ∈ S → 1 ≤ n ∧ n ≤ N ∧ 1 ≤ j ∧ j ≤ n := by
    intro n j hp
    obtain ⟨h1, h2, h3, h4, -⟩ := (mem_sites (by norm_num)).mp (mem_regionSites.mp hp).1
    exact ⟨h1, h2, h3, (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp
      (h4.trans (Nat.pow_le_pow_left (by decide) n))⟩
  let σ : ℕ × ℕ → ℕ × ℕ := fun p => (p.1, p.2 - 1)
  have hσ : Set.InjOn σ S := by
    rintro ⟨n, j⟩ hp ⟨n', j'⟩ hp' he
    have h1 := (hmem hp).2.2.1
    have h2 := (hmem hp').2.2.1
    simp only [σ, Prod.mk.injEq] at he
    ext <;> simp <;> omega
  have hsum : ∑ p ∈ S, f (3 • sitePt p) = ∑ q ∈ S.image σ, f (sitePt q) := by
    rw [Finset.sum_image hσ]
    refine Finset.sum_congr rfl ?_
    rintro ⟨n, j⟩ hp
    have h1 := (hmem hp).2.2.1
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    simp [σ, three_smul_sitePt]
  rw [hsum]
  have hAB : (S.image σ \ S).card ≤ N := by
    calc _ ≤ (Finset.Icc 1 N).card := by
          refine Finset.card_le_card_of_injOn (fun q => q.1) ?_ ?_
          · intro q hq
            obtain ⟨⟨n, j⟩, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hq).1
            have := hmem hp
            simp [σ]; omega
          · intro q hq q' hq' he
            have hn1 := (Finset.mem_sdiff.mp hq).2
            have hn2 := (Finset.mem_sdiff.mp hq').2
            obtain ⟨⟨n, j⟩, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hq).1
            obtain ⟨⟨n', j'⟩, hp', rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hq').1
            simp only [σ] at he hn1 hn2 ⊢
            subst he
            have a := (hmem hp).2.2.1
            have b := (hmem hp').2.2.1
            rcases lt_trichotomy j j' with h | h | h
            · exact absurd (hR.1 N n j j' (j'-1) hp hp' (by omega) (by omega)) hn2
            · rw [h]
            · exact absurd (hR.1 N n j' j (j-1) hp' hp (by omega) (by omega)) hn1
      _ = N := by simp
  have hBA : (S \ S.image σ).card ≤ N := by
    calc _ ≤ (Finset.Icc 1 N).card := by
          refine Finset.card_le_card_of_injOn (fun q => q.1) ?_ ?_
          · rintro ⟨n, j⟩ hq
            have := hmem (Finset.mem_sdiff.mp hq).1
            simp; omega
          · have key : ∀ n j j', (n, j) ∈ (S \ S.image σ) → (n, j') ∈ S → j ≤ j' → j = j' := by
              intro n j j' hq hp' hle
              obtain ⟨hp, hnA⟩ := Finset.mem_sdiff.mp hq
              by_contra hne
              exact hnA (Finset.mem_image.mpr ⟨(n, j+1),
                hR.1 N n j j' (j+1) hp hp' (by omega) (by omega), by simp [σ]⟩)
            rintro ⟨n, j⟩ hq ⟨n', j'⟩ hq' he
            simp only at he
            subst he
            rcases le_total j j' with h | h
            · rw [key _ _ _ hq (Finset.mem_sdiff.mp hq').1 h]
            · rw [key _ _ _ hq' (Finset.mem_sdiff.mp hq).1 h]
      _ = N := by simp
  refine (abs_sum_sub_sum_le _ _ (fun q => f (sitePt q)) (fun x => f.norm_coe_le_norm _)).trans ?_
  have hf : 0 ≤ ‖f‖ := norm_nonneg f
  have : ((S.image σ \ S).card : ℝ) + (S \ S.image σ).card ≤ 2 * N := by
    exact_mod_cast (by omega : (S.image σ \ S).card + (S \ S.image σ).card ≤ 2 * N)
  nlinarith

/-- `×2` shifts each column interval by one (`two_smul_sitePt`).  Each nonempty column
telescopes to two terms, and there are at most `N` columns (`j ≤ n ≤ N`). -/
theorem abs_sum_two_smul_sub_le_region {R : Region} (hR : RowColConvex R) (N : ℕ)
    (f : UnitAddCircle →ᵇ ℝ) :
    |∑ p ∈ regionSites R N Set.univ, f (2 • sitePt p) -
        ∑ p ∈ regionSites R N Set.univ, f (sitePt p)| ≤ 4 * ‖f‖ * ((N : ℝ) + 1) := by
  classical
  set S := regionSites R N Set.univ
  have hmem : ∀ {n j : ℕ}, (n, j) ∈ S → 1 ≤ n ∧ n ≤ N ∧ 1 ≤ j ∧ j ≤ n := by
    intro n j hp
    obtain ⟨h1, h2, h3, h4, -⟩ := (mem_sites (by norm_num)).mp (mem_regionSites.mp hp).1
    exact ⟨h1, h2, h3, (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp
      (h4.trans (Nat.pow_le_pow_left (by decide) n))⟩
  let σ : ℕ × ℕ → ℕ × ℕ := fun p => (p.1 + 1, p.2)
  have hσ : Set.InjOn σ S := by
    rintro ⟨n, j⟩ _ ⟨n', j'⟩ _ he
    simp only [σ, Prod.mk.injEq] at he
    ext <;> simp <;> omega
  have hsum : ∑ p ∈ S, f (2 • sitePt p) = ∑ q ∈ S.image σ, f (sitePt q) := by
    rw [Finset.sum_image hσ]
    refine Finset.sum_congr rfl ?_
    rintro ⟨n, j⟩ _
    simp [σ, two_smul_sitePt]
  rw [hsum]
  have hAB : (S.image σ \ S).card ≤ N := by
    calc _ ≤ (Finset.Icc 1 N).card := by
          refine Finset.card_le_card_of_injOn (fun q => q.2) ?_ ?_
          · intro q hq
            obtain ⟨⟨n, j⟩, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hq).1
            have := hmem hp
            simp [σ]; omega
          · intro q hq q' hq' he
            have hn1 := (Finset.mem_sdiff.mp hq).2
            have hn2 := (Finset.mem_sdiff.mp hq').2
            obtain ⟨⟨n, j⟩, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hq).1
            obtain ⟨⟨n', j'⟩, hp', rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hq').1
            simp only [σ] at he hn1 hn2 ⊢
            subst he
            rcases lt_trichotomy n n' with h | h | h
            · exact absurd (hR.2 N j n n' (n+1) hp hp' (by omega) (by omega)) hn1
            · rw [h]
            · exact absurd (hR.2 N j n' n (n'+1) hp' hp (by omega) (by omega)) hn2
      _ = N := by simp
  have hBA : (S \ S.image σ).card ≤ N := by
    calc _ ≤ (Finset.Icc 1 N).card := by
          refine Finset.card_le_card_of_injOn (fun q => q.2) ?_ ?_
          · rintro ⟨n, j⟩ hq
            have := hmem (Finset.mem_sdiff.mp hq).1
            simp; omega
          · have key : ∀ n n' j, (n', j) ∈ (S \ S.image σ) → (n, j) ∈ S → n ≤ n' → n = n' := by
              intro n n' j hq hp hle
              obtain ⟨hp', hnA⟩ := Finset.mem_sdiff.mp hq
              by_contra hne
              have := (hmem hp).1
              exact hnA (Finset.mem_image.mpr ⟨(n'-1, j),
                hR.2 N j n n' (n'-1) hp hp' (by omega) (by omega),
                Prod.ext (show n' - 1 + 1 = n' by omega) rfl⟩)
            rintro ⟨n, j⟩ hq ⟨n', j'⟩ hq' he
            simp only at he
            subst he
            rcases le_total n n' with h | h
            · rw [key _ _ _ hq' (Finset.mem_sdiff.mp hq).1 h]
            · rw [key _ _ _ hq (Finset.mem_sdiff.mp hq').1 h]
      _ = N := by simp
  refine (abs_sum_sub_sum_le _ _ (fun q => f (sitePt q)) (fun x => f.norm_coe_le_norm _)).trans ?_
  have hf : 0 ≤ ‖f‖ := norm_nonneg f
  have : ((S.image σ \ S).card : ℝ) + (S \ S.image σ).card ≤ 2 * N := by
    exact_mod_cast (by omega : (S.image σ \ S).card + (S \ S.image σ).card ≤ 2 * N)
  nlinarith

/-! ## Limits of region probabilities -/

/-- Region analogue of `measurePreserving_of_tendsto`: quadratic region mass makes an `O(N)`
boundary vanish in the limit. -/
theorem region_measurePreserving_of_tendsto {R : Region} {c : ℕ} {p : ℝ}
    (hc : ∀ (N : ℕ) (f : UnitAddCircle →ᵇ ℝ),
      |∑ q ∈ regionSites R N Set.univ, f (c • sitePt q) -
        ∑ q ∈ regionSites R N Set.univ, f (sitePt q)| ≤ 4 * ‖f‖ * ((N : ℝ) + 1))
    (hp0 : 0 < p) (hp : p ≤ liminf (regionShare R) atTop)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {μ : ProbabilityMeasure UnitAddCircle}
    (h : Tendsto (fun i => regionProb R (φ i)) atTop (𝓝 μ)) :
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
  obtain ⟨κ, hκ, hev⟩ := exists_eventually_sq_le_regionTotal hp0 hp
  have hdiff : Tendsto (fun i => ∫ x, g x ∂(regionProb R (φ i) : Measure UnitAddCircle) -
      ∫ x, f x ∂(regionProb R (φ i) : Measure UnitAddCircle)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun i => (8 * ‖f‖ / κ) / (φ i : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat _).comp hφ
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [hφ.eventually hev, hφ.eventually_ge_atTop 1] with i hi h1
    set N := φ i
    have hN1 : (1:ℝ) ≤ N := by exact_mod_cast h1
    have hTR : (0:ℝ) < regionTotal R N :=
      lt_of_lt_of_le (mul_pos hκ (pow_pos (by linarith) 2)) hi
    have hTpos : 0 < regionTotal R N := by exact_mod_cast hTR
    rw [regionProb_coe hTpos, integral_regionMeasure hTpos, integral_regionMeasure hTpos, ← sub_div,
      Real.norm_eq_abs, abs_div, Nat.abs_cast]
    have hb := hc N f
    simp only [hg, compContinuous_apply, ContinuousMap.coe_mk] at hb ⊢
    rw [div_le_div_iff₀ hTR (by linarith)]
    have hf0 : 0 ≤ ‖f‖ := norm_nonneg f
    calc _ ≤ 4 * ‖f‖ * ((N : ℝ) + 1) * N := by gcongr
      _ ≤ 8 * ‖f‖ * N^2 := by
        nlinarith [mul_nonneg (mul_nonneg hf0 (by linarith : (0:ℝ) ≤ N - 1)) (by linarith : (0:ℝ) ≤ N)]
      _ = 8 * ‖f‖ / κ * (κ * N^2) := by field_simp
      _ ≤ 8 * ‖f‖ / κ * regionTotal R N := by gcongr
  have := tendsto_nhds_unique (hgl.sub hfl) hdiff
  have h2 := sub_eq_zero.mp this
  simpa [hg] using h2

/-- Region word decay bounds each half-open cell of every limit (`circleCell_cover` and the
open-set portmanteau bound, as in `cell_le_of_tendsto`). -/
theorem region_cell_le_of_tendsto {R : Region} (hw : WordDecay R) {p : ℝ} (hp0 : 0 < p)
    (hp : p ≤ liminf (regionShare R) atTop)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {μ : ProbabilityMeasure UnitAddCircle}
    (h : Tendsto (fun i => regionProb R (φ i)) atTop (𝓝 μ)) :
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
  have hev : ∀ᶠ i in atTop, (regionProb R (φ i) : Measure UnitAddCircle) G ≤
      ENNReal.ofReal (2*C*ρ^k) := by
    filter_upwards [hφ.eventually (hcount k m hm), hφ.eventually (hcount k m' hm'),
      hφ.eventually (eventually_regionTotal_pos hp0 hp)] with i h1 h2 hT
    rw [regionProb_coe hT]
    calc regionMeasure R (φ i) G
        ≤ regionMeasure R (φ i) (circleCell k m ∪ circleCell k m') := measure_mono hcov
      _ ≤ regionMeasure R (φ i) (circleCell k m) + regionMeasure R (φ i) (circleCell k m') :=
          measure_union_le _ _
      _ ≤ ENNReal.ofReal (C*ρ^k) + ENNReal.ofReal (C*ρ^k) :=
          add_le_add (regionMeasure_cell_le hT hm h1) (regionMeasure_cell_le hT hm' h2)
      _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
  have hμG : (μ : Measure UnitAddCircle) G ≤ ENNReal.ofReal (2*C*ρ^k) :=
    (ProbabilityMeasure.le_liminf_measure_open_of_tendsto h hG).trans
      (liminf_le_of_frequently_le' hev.frequently)
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono hsub).trans hμG)

/-- Every limit of region probabilities along `N → ∞` is Haar. -/
theorem region_eq_volume_of_tendsto (hRud : RudolphCylinderRigidity) {R : Region}
    (hR : RowColConvex R) {p : ℝ} (hp0 : 0 < p) (hp : p ≤ liminf (regionShare R) atTop)
    (hw : WordDecay R)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {μ : ProbabilityMeasure UnitAddCircle}
    (h : Tendsto (fun i => regionProb R (φ i)) atTop (𝓝 μ)) :
    (μ : Measure UnitAddCircle) = volume := by
  exact hRud μ inferInstance
    (region_measurePreserving_of_tendsto (abs_sum_two_smul_sub_le_region hR) hp0 hp hφ h)
    (region_measurePreserving_of_tendsto (abs_sum_three_smul_sub_le_region hR) hp0 hp hφ h)
    (region_cell_le_of_tendsto hw hp0 hp hφ h)

/-- **Theorem C.1.**  A row- and column-convex region with positive `liminf` share and
exponential word decay has region site probabilities converging to Haar.  This uses
compactness of circle probabilities, `region_eq_volume_of_tendsto` on every subsequence, and
`tendsto_of_subseq_tendsto`. -/
@[blueprint (title := "A convex region of positive share with word decay equidistributes")]
theorem tendsto_regionProb_volume (hRud : RudolphCylinderRigidity) {R : Region}
    (hR : RowColConvex R) {p : ℝ} (hp0 : 0 < p) (hp : p ≤ liminf (regionShare R) atTop)
    (hw : WordDecay R) :
    ∃ ν : ProbabilityMeasure UnitAddCircle, (ν : Measure UnitAddCircle) = volume ∧
      Tendsto (regionProb R) atTop (𝓝 ν) := by
  obtain ⟨μ, θ, hθ, hlim⟩ := CompactSpace.tendsto_subseq (regionProb R)
  have hμ := region_eq_volume_of_tendsto hRud hR hp0 hp hw (φ := θ) hθ.tendsto_atTop hlim
  refine ⟨μ, hμ, ?_⟩
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨μ', θ', hθ', hlim'⟩ := CompactSpace.tendsto_subseq (fun n => regionProb R (ns n))
  have hμ' := region_eq_volume_of_tendsto hRud hR hp0 hp hw (φ := ns ∘ θ')
    (hns.comp hθ'.tendsto_atTop) hlim'
  have : μ' = μ := Subtype.ext (hμ'.trans hμ.symm)
  exact ⟨θ', this ▸ hlim'⟩

/-! ## The full site measures dominate `p • Haar` -/

/-- Region sites are site points too, so for `f ≥ 0` the full average is at least the share
times the region average.  If the region is empty, `regionMeasure` is zero and the share is
zero. -/
theorem share_mul_integral_regionMeasure_le {R : Region} {N : ℕ} (hN : 0 < siteTotal N)
    (f : UnitAddCircle →ᵇ ℝ) (hf : 0 ≤ f) :
    regionShare R N * ∫ x, f x ∂(regionMeasure R N) ≤ ∫ x, f x ∂(siteMeasure N) := by
  have hTR : (0:ℝ) < siteTotal N := by exact_mod_cast hN
  have hS : ∑ p ∈ regionSites R N Set.univ, f (sitePt p) ≤
      ∑ p ∈ sites 2 3 N Set.univ, f (sitePt p) :=
    Finset.sum_le_sum_of_subset_of_nonneg (regionSites_subset R N _) (fun x _ _ => hf _)
  rw [integral_siteMeasure hN]
  rcases Nat.eq_zero_or_pos (regionTotal R N) with h0 | h0
  · simp only [regionShare, h0, Nat.cast_zero, zero_div, zero_mul]
    exact div_nonneg (Finset.sum_nonneg fun x _ => hf _) hTR.le
  · have hR0 : (0:ℝ) < regionTotal R N := by exact_mod_cast h0
    rw [integral_regionMeasure h0]
    calc regionShare R N * ((∑ p ∈ regionSites R N Set.univ, f (sitePt p)) / regionTotal R N)
        = (∑ p ∈ regionSites R N Set.univ, f (sitePt p)) / siteTotal N := by
          rw [regionShare]; field_simp
      _ ≤ _ := div_le_div_of_nonneg_right hS hTR.le

/-- Finite Borel measures on the circle are ordered by their integrals of nonnegative bounded
continuous functions.  Use closed sets via `HasOuterApproxClosed`, then inner regularity by
closed sets. -/
theorem measure_le_of_integral_le {μ ν : Measure UnitAddCircle}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ f : UnitAddCircle →ᵇ ℝ, 0 ≤ f → ∫ x, f x ∂ν ≤ ∫ x, f x ∂μ) : ν ≤ μ := by
  have hclosed : ∀ F : Set UnitAddCircle, IsClosed F → ν F ≤ μ F := by
    intro F hF
    have oμ := HasOuterApproxClosed.tendsto_lintegral_apprSeq hF μ
    have oν := HasOuterApproxClosed.tendsto_lintegral_apprSeq hF ν
    refine le_of_tendsto_of_tendsto' oν oμ (fun n => ?_)
    set g := hF.apprSeq n
    rw [← ENNReal.ofReal_toReal (lintegral_lt_top_of_nnreal ν g).ne,
      ← ENNReal.ofReal_toReal (lintegral_lt_top_of_nnreal μ g).ne,
      toReal_lintegral_coe_eq_integral g ν, toReal_lintegral_coe_eq_integral g μ]
    apply ENNReal.ofReal_le_ofReal
    exact h ⟨⟨fun x => (g x).toReal, NNReal.continuous_coe.comp g.continuous⟩, g.map_bounded'⟩
      (fun x => (g x).2)
  rw [Measure.le_iff]
  intro s hs
  rw [hs.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top ν s)]
  exact iSup₂_le fun K hK => iSup_le fun hKc => (hclosed K hKc).trans (measure_mono hK)

/-- **Theorem C.2.**  Under the hypotheses of C.1, every weak limit `μ` of the full ternary
site probabilities along `N → ∞` dominates `p • Haar`. -/
@[blueprint (title := "Full site limits dominate the region's share of Haar")]
theorem smul_volume_le_of_tendsto (hRud : RudolphCylinderRigidity) {R : Region}
    (hR : RowColConvex R) {p : ℝ} (hp0 : 0 < p) (hp : p ≤ liminf (regionShare R) atTop)
    (hw : WordDecay R)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {μ : ProbabilityMeasure UnitAddCircle}
    (h : Tendsto (fun i => siteProb (φ i)) atTop (𝓝 μ)) :
    ENNReal.ofReal p • (volume : Measure UnitAddCircle) ≤ (μ : Measure UnitAddCircle) := by
  obtain ⟨ν, hν, hνt⟩ := tendsto_regionProb_volume hRud hR hp0 hp hw
  have : IsFiniteMeasure (ENNReal.ofReal p • (volume : Measure UnitAddCircle)) :=
    ⟨by simp [Measure.smul_apply]⟩
  apply measure_le_of_integral_le
  intro f hf
  rw [integral_smul_measure, ENNReal.toReal_ofReal hp0.le, smul_eq_mul]
  have hA : Tendsto (fun i => ∫ x, f x ∂(regionProb R (φ i) : Measure UnitAddCircle)) atTop
      (𝓝 (∫ x, f x ∂volume)) := by
    have := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hνt.comp hφ) f
    rwa [hν] at this
  have hB := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h f
  have key : ∀ q < p, q * ∫ x, f x ∂volume ≤ ∫ x, f x ∂(μ : Measure UnitAddCircle) := by
    intro q hq
    refine le_of_tendsto_of_tendsto (hA.const_mul q) hB ?_
    filter_upwards [hφ.eventually (eventually_lt_regionShare hp hq),
      hφ.eventually (eventually_regionTotal_pos hp0 hp), hφ.eventually_ge_atTop 2]
      with i h1 h2 h3
    have hT := siteTotal_pos h3
    rw [regionProb_coe h2, siteProb_coe hT]
    have hint : 0 ≤ ∫ x, f x ∂(regionMeasure R (φ i)) := integral_nonneg (fun x => hf x)
    calc q * ∫ x, f x ∂(regionMeasure R (φ i))
        ≤ regionShare R (φ i) * ∫ x, f x ∂(regionMeasure R (φ i)) := by gcongr
      _ ≤ _ := share_mul_integral_regionMeasure_le hT f hf
  have hc : Tendsto (fun q => q * ∫ x, f x ∂volume) (𝓝[<] p) (𝓝 (p * ∫ x, f x ∂volume)) :=
    ((continuous_id.mul continuous_const).tendsto p).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto hc (eventually_nhdsWithin_of_forall key)

end RegionRigidity

end NormalNumbers.ConjecturePoolDigits
