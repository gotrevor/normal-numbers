/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.MirrorMeasure
import NormalNumbers.EntropyProfiles
import NormalNumbers.ExplicitPQ

/-!
# Almost every Collatz mirror is normal in every base (conditional on one cited theorem)

The mirror measure is the affine image of the self-similar measure of `{x/2, (x+1)/6}`.  That
IFS is regular (on `[0, 1/5]` the images are `[0, 1/10]` and `[1/6, 1/5]`) and its ratios `1/2`,
`1/6` are multiplicatively independent, so no integer base is a rational power of both.
Hochman–Shmerkin's Theorem 1.4 then gives normality in every base almost everywhere.

**Weight.**  A corollary of a cited theorem through the dictionary of `Mirror.lean`.  The
measure is the law of the mirror under i.i.d. geometric valuations, the Syracuse model.  It says
nothing about the valuation sequence of any integer: every integer with a bounded orbit has a
rational mirror.
-/

namespace NormalNumbers.CollatzMirror

open MeasureTheory Filter Topology
open scoped ENNReal
open NormalNumbers.EntropyProfiles (IsC1Diffeo)

/-- **Cited: Hochman–Shmerkin, *Equidistribution from fractal measures*, Invent. Math. 202
(2015) 427–479, Theorem 1.4** (arXiv:1302.5792v3 numbering), specialised to the regular affine
IFS `{x/2, (x+1)/6}` and its `(1/2, 1/2)` self-similar measure (a quasi-product measure).  Their
hypothesis is one map `f` with `λ(f) ≁ β`; here `1/2 ≁ b` or `1/6 ≁ b` for every integer
`b ≥ 2`, since `2 ≁ 6`.  Conclusion: "`μ` is pointwise `β`-normal, and so is `gμ` for all
`g ∈ diff¹(ℝ)`".  Transcription checked 2026-11-25: Theorem 1.4 and the definitions of "regular" and `∼` were
re-read in the arXiv v3 text; that a self-similar measure with positive weights is quasi-product
is the standard Bernoulli case of their definition. -/
def HochmanShmerkinTwoMap : Prop :=
  ∀ ν : Measure ℝ, IsTwoMapMeasure ν → ∀ f : ℝ → ℝ, IsC1Diffeo f → ∀ b : ℕ, 2 ≤ b →
    ∀ᵐ x ∂ν, IsNormal b (f x)

/-- **FROZEN.** -/
theorem hMap_isC1Diffeo : IsC1Diffeo hMap := by
  refine ⟨?_, ?_, ?_⟩
  · unfold hMap
    fun_prop
  · intro x
    unfold hMap
    rw [show (fun x : ℝ => (1 + x) / 3) = fun x => 1 / 3 + (1 / 3) * x by
      funext y
      ring]
    simp
  · refine ⟨?_, ?_⟩
    · intro x y hxy
      unfold hMap at hxy
      linarith
    · intro y
      refine ⟨3 * y - 1, ?_⟩
      unfold hMap
      ring

/-- **FROZEN.**  Almost every point of the mirror measure is normal in base `b`. -/
theorem ae_isNormal_mirrorMeasure (hHS : HochmanShmerkinTwoMap) {μ : Measure ℝ}
    (hμ : IsMirrorMeasure μ) (b : ℕ) (hb : 2 ≤ b) : ∀ᵐ x ∂μ, IsNormal b x := by
  obtain ⟨ν, hν, rfl⟩ := hμ
  let hInv : ℝ → ℝ := fun y => 3 * y - 1
  have hhMeas : Measurable hMap := by
    unfold hMap
    fun_prop
  have hInvMeas : Measurable hInv := by
    dsimp [hInv]
    fun_prop
  have hmapInv : (ν.map hMap).map hInv = ν := by
    rw [Measure.map_map hInvMeas hhMeas]
    convert Measure.map_id
    funext x
    dsimp [hInv, Function.comp_def]
    unfold hMap
    ring
  have hn : ∀ᵐ x ∂ν, IsNormal b (hMap x) := hHS ν hν hMap hMap_isC1Diffeo b hb
  have hn' : ∀ᵐ x ∂(ν.map hMap).map hInv, IsNormal b (hMap x) := by
    rw [hmapInv]
    exact hn
  filter_upwards [ae_of_ae_map hInvMeas.aemeasurable hn'] with x hx
  convert hx using 1
  dsimp [hInv]
  unfold hMap
  ring

/-- **FROZEN.**  Almost every point of the mirror measure is normal in every base. -/
theorem ae_absolutelyNormal_mirrorMeasure (hHS : HochmanShmerkinTwoMap) {μ : Measure ℝ}
    (hμ : IsMirrorMeasure μ) : ∀ᵐ x ∂μ, ∀ b : ℕ, 2 ≤ b → IsNormal b x := by
  rw [ae_all_iff]
  intro b
  by_cases hb : 2 ≤ b
  · filter_upwards [ae_isNormal_mirrorMeasure hHS hμ b hb] with x hx
    exact fun _ => hx
  · exact Filter.Eventually.of_forall fun _ hb' => (hb hb').elim

/-! ### Coding almost every point of the mirror measure -/

theorem isProbabilityMeasure_of_isMirrorMeasure {μ : Measure ℝ} (hμ : IsMirrorMeasure μ) :
    IsProbabilityMeasure μ := by
  obtain ⟨ν, hν, rfl⟩ := hμ
  letI : IsProbabilityMeasure ν := hν.1
  infer_instance

theorem mirrorCell_compact (w : List ℕ) : IsCompact (cell w) := by
  induction w with
  | nil => exact isCompact_Icc
  | cons a w ih =>
      exact ih.image (by unfold gMap; fun_prop)

theorem mirrorCell_diameter (w : List ℕ) (hw : ∀ a ∈ w, 1 ≤ a)
    {x y : ℝ} (hx : x ∈ cell w) (hy : y ∈ cell w) :
    |x - y| ≤ 1 / 3 ^ (w.length + 1) := by
  induction w generalizing x y with
  | nil =>
      simp only [cell, Set.mem_Icc, List.length_nil, zero_add, pow_one] at hx hy ⊢
      rcases hx with ⟨hx1, hx2⟩
      rcases hy with ⟨hy1, hy2⟩
      rw [abs_le]
      constructor <;> norm_num at * <;> linarith
  | cons a w ih =>
      have ha : 1 ≤ a := hw a (by simp)
      have hwt : ∀ b ∈ w, 1 ≤ b := by
        intro b hb
        exact hw b (by simp [hb])
      rcases hx with ⟨x', hx', rfl⟩
      rcases hy with ⟨y', hy', rfl⟩
      have hxy := ih hwt hx' hy'
      simp only [gMap, List.length_cons]
      rw [show (1 / 3 + x' / (3 * 2 ^ a) - (1 / 3 + y' / (3 * 2 ^ a))) =
        (x' - y') / (3 * 2 ^ a) by ring, abs_div,
        abs_of_pos (by positivity : 0 < (3 : ℝ) * 2 ^ a)]
      rw [show w.length + 1 + 1 = w.length + 2 by omega]
      calc
        |x' - y'| / (3 * 2 ^ a) ≤ (1 / 3 ^ (w.length + 1)) / (3 * 2 ^ a) :=
          div_le_div_of_nonneg_right hxy (by positivity)
        _ ≤ 1 / 3 ^ (w.length + 2) := by
          have hp1 : (1 : ℝ) ≤ 2 ^ a := one_le_pow₀ (by norm_num)
          calc
            ((1 : ℝ) / 3 ^ (w.length + 1)) / (3 * 2 ^ a) ≤
                ((1 : ℝ) / 3 ^ (w.length + 1)) / 3 := by
              exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by nlinarith)
            _ = 1 / 3 ^ (w.length + 2) := by
              rw [show w.length + 2 = (w.length + 1) + 1 by omega, pow_succ]
              ring

theorem mirrorCell_subset_base (w : List ℕ) (hw : ∀ a ∈ w, 1 ≤ a) :
    cell w ⊆ Set.Icc (1 / 3) (2 / 5) := by
  induction w with
  | nil => exact fun _ h => h
  | cons a w ih =>
      have ha : 1 ≤ a := hw a (by simp)
      have hwt : ∀ b ∈ w, 1 ≤ b := by
        intro b hb
        exact hw b (by simp [hb])
      rintro _ ⟨x, hx, rfl⟩
      have hx' := ih hwt hx
      simp only [Set.mem_Icc] at hx' ⊢
      unfold gMap
      have hp : (2 : ℝ) ≤ 2 ^ a := by
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) ha
      constructor
      · exact le_add_of_nonneg_right
          (div_nonneg (le_trans (by norm_num) hx'.1) (by positivity))
      · norm_num at hx' ⊢
        have hpa : 0 < (2 : ℝ) ^ a := by positivity
        calc
          1 / 3 + x / (3 * 2 ^ a) ≤ 1 / 3 + (2 / 5) / (3 * 2 ^ a) := by
            gcongr
            exact hx'.2
          _ ≤ 2 / 5 := by
            field_simp
            nlinarith

theorem mirrorGMap_image_disjoint {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≠ b)
    {s t : Set ℝ} (hs : s ⊆ Set.Icc (1 / 3) (2 / 5))
    (ht : t ⊆ Set.Icc (1 / 3) (2 / 5)) :
    Disjoint (gMap a '' s) (gMap b '' t) := by
  rw [Set.disjoint_left]
  intro z hz1 hz2
  rcases hz1 with ⟨x, hx, rfl⟩
  rcases hz2 with ⟨y, hy, heq⟩
  have hx' := hs hx
  have hy' := ht hy
  simp only [Set.mem_Icc] at hx' hy'
  unfold gMap at heq
  have horder (c d : ℕ) (hcd : c < d) (p q : ℝ)
      (hp : p ∈ Set.Icc (1 / 3) (2 / 5)) (hq : q ∈ Set.Icc (1 / 3) (2 / 5)) :
      1 / 3 + q / (3 * 2 ^ d) < 1 / 3 + p / (3 * 2 ^ c) := by
    have hpow : (2 : ℝ) ^ (c + 1) ≤ 2 ^ d :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hcpos : 0 < (2 : ℝ) ^ c := by positivity
    have hdpos : 0 < (2 : ℝ) ^ d := by positivity
    have hsep : 1 / 3 + (2 / 5 : ℝ) / (3 * 2 ^ d) <
        1 / 3 + (1 / 3 : ℝ) / (3 * 2 ^ c) := by
      rw [add_lt_add_iff_left]
      rw [pow_succ] at hpow
      field_simp
      nlinarith
    have hleft : 1 / 3 + q / (3 * 2 ^ d) ≤
        1 / 3 + (2 / 5) / (3 * 2 ^ d) := by
      gcongr
      exact hq.2
    have hright : 1 / 3 + (1 / 3) / (3 * 2 ^ c) ≤
        1 / 3 + p / (3 * 2 ^ c) := by
      gcongr
      exact hp.1
    linarith
  rcases lt_or_gt_of_ne hab with hablt | hbalt
  · linarith [horder a b hablt x y hx' hy']
  · linarith [horder b a hbalt y x hy' hx']

theorem mirrorCell_disjoint {w z : List ℕ} (hlen : w.length = z.length)
    (hw : ∀ a ∈ w, 1 ≤ a) (hz : ∀ a ∈ z, 1 ≤ a) (hne : w ≠ z) :
    Disjoint (cell w) (cell z) := by
  induction w generalizing z with
  | nil =>
      cases z with
      | nil => exact (hne rfl).elim
      | cons b z => simp at hlen
  | cons a w ih =>
      cases z with
      | nil => simp at hlen
      | cons b z =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          have ha : 1 ≤ a := hw a (by simp)
          have hb : 1 ≤ b := hz b (by simp)
          have hwt : ∀ c ∈ w, 1 ≤ c := by
            intro c hc
            exact hw c (by simp [hc])
          have hzt : ∀ c ∈ z, 1 ≤ c := by
            intro c hc
            exact hz c (by simp [hc])
          by_cases hab : a = b
          · subst b
            have hwz : w ≠ z := by intro h; apply hne; simp [h]
            have hdisj := ih hlen hwt hzt hwz
            simp only [cell]
            rw [Set.disjoint_left] at hdisj ⊢
            rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
            have hxy : y = x := by
              unfold gMap at heq
              field_simp at heq
              linarith
            exact hdisj hx (hxy ▸ hy)
          · simp only [cell]
            exact mirrorGMap_image_disjoint ha hb hab (mirrorCell_subset_base w hwt)
              (mirrorCell_subset_base z hzt)

def positiveWord {n : ℕ} (w : Fin n → ℕ) : List ℕ :=
  List.ofFn fun i => w i + 1

theorem positiveWord_length {n : ℕ} (w : Fin n → ℕ) : (positiveWord w).length = n := by
  simp [positiveWord]

theorem positiveWord_pos {n : ℕ} (w : Fin n → ℕ) :
    ∀ a ∈ positiveWord w, 1 ≤ a := by
  intro a ha
  simp only [positiveWord, List.mem_ofFn] at ha
  obtain ⟨i, rfl⟩ := ha
  omega

theorem positiveWord_injective {n : ℕ} : Function.Injective (@positiveWord n) := by
  intro w z h
  have hf : (fun i : Fin n => w i + 1) = fun i => z i + 1 := List.ofFn_injective h
  funext i
  exact Nat.add_right_cancel (congrFun hf i)

noncomputable def boundedMirrorCellUnion (n M : ℕ) : Set ℝ :=
  ⋃ w ∈ (Finset.univ : Finset (Fin n → Fin M)),
    cell (positiveWord fun i => (w i : ℕ))

theorem boundedMirrorCells_pairwise (n M : ℕ) :
    (Set.univ : Set (Fin n → Fin M)).PairwiseDisjoint
      (fun w => cell (positiveWord fun i => (w i : ℕ))) := by
  intro w _ z _ hwz
  exact mirrorCell_disjoint
    (by simp [positiveWord]) (positiveWord_pos _) (positiveWord_pos _)
    (fun h => hwz (funext fun i => Fin.ext (congrFun (positiveWord_injective h) i)))

theorem boundedMirrorWeight_sum (n M : ℕ) :
    ∑ w : Fin n → Fin M, (1 / 2 : ℝ) ^ (positiveWord fun i => (w i : ℕ)).sum =
      (1 - (1 / 2 : ℝ) ^ M) ^ n := by
  have hsingle : ∑ a : Fin M, (1 / 2 : ℝ) ^ ((a : ℕ) + 1) =
      1 - (1 / 2 : ℝ) ^ M := by
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (1 / 2 : ℝ) ^ (i + 1)) M]
    calc
      ∑ i ∈ Finset.range M, (1 / 2 : ℝ) ^ (i + 1) =
          (1 / 2 : ℝ) * ∑ i ∈ Finset.range M, (1 / 2 : ℝ) ^ i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        rw [pow_succ']
      _ = (∑ i ∈ Finset.range M, (1 / 2 : ℝ) ^ i) * (1 - (1 / 2 : ℝ)) := by ring
      _ = 1 - (1 / 2 : ℝ) ^ M := geom_sum_mul_neg _ _
  calc
    ∑ w : Fin n → Fin M, (1 / 2 : ℝ) ^ (positiveWord fun i => (w i : ℕ)).sum =
        ∑ w : Fin n → Fin M, ∏ i : Fin n, (1 / 2 : ℝ) ^ ((w i : ℕ) + 1) := by
      apply Finset.sum_congr rfl
      intro w hw
      rw [positiveWord, List.sum_ofFn]
      exact (Finset.prod_pow_eq_pow_sum Finset.univ
        (fun i : Fin n => (w i : ℕ) + 1) (1 / 2 : ℝ)).symm
    _ = ∏ _i : Fin n, ∑ a : Fin M, (1 / 2 : ℝ) ^ ((a : ℕ) + 1) :=
      (Fintype.prod_sum
        (fun (_i : Fin n) (a : Fin M) => (1 / 2 : ℝ) ^ ((a : ℕ) + 1))).symm
    _ = ∏ _i : Fin n, (1 - (1 / 2 : ℝ) ^ M) := by simp only [hsingle]
    _ = (1 - (1 / 2 : ℝ) ^ M) ^ n := by simp

theorem boundedMirrorCellUnion_measurable (n M : ℕ) :
    MeasurableSet (boundedMirrorCellUnion n M) := by
  unfold boundedMirrorCellUnion
  apply Finset.measurableSet_biUnion
  intro w hw
  exact (mirrorCell_compact _).measurableSet

theorem boundedMirrorCellUnion_mass {μ : Measure ℝ} (hμ : IsMirrorMeasure μ) (n M : ℕ) :
    μ.real (boundedMirrorCellUnion n M) = (1 - (1 / 2 : ℝ) ^ M) ^ n := by
  unfold boundedMirrorCellUnion
  have hdis : (↑(Finset.univ : Finset (Fin n → Fin M)) : Set (Fin n → Fin M)).PairwiseDisjoint
      (fun w => cell (positiveWord fun i => (w i : ℕ))) := by
    simpa only [Finset.coe_univ] using boundedMirrorCells_pairwise n M
  have hmeas : ∀ w ∈ (Finset.univ : Finset (Fin n → Fin M)),
      MeasurableSet (cell (positiveWord fun i => (w i : ℕ))) := by
    intro w hw
    exact (mirrorCell_compact _).measurableSet
  rw [measureReal_biUnion_finset hdis hmeas (fun w _ => by
    rw [mirror_cell_mass hμ _ (positiveWord_pos _)]
    finiteness)]
  simp_rw [measureReal_def, mirror_cell_mass hμ _ (positiveWord_pos _), ENNReal.toReal_pow]
  norm_num [one_div]
  exact boundedMirrorWeight_sum n M

noncomputable def mirrorLevel (n : ℕ) : Set ℝ :=
  ⋃ w : Fin n → ℕ, cell (positiveWord w)

theorem mirrorLevel_measurable (n : ℕ) : MeasurableSet (mirrorLevel n) := by
  unfold mirrorLevel
  exact MeasurableSet.iUnion fun w => (mirrorCell_compact _).measurableSet

theorem boundedMirrorCellUnion_subset_level (n M : ℕ) :
    boundedMirrorCellUnion n M ⊆ mirrorLevel n := by
  intro x hx
  simp only [boundedMirrorCellUnion, mirrorLevel, Set.mem_iUnion] at hx ⊢
  obtain ⟨w, -, hx⟩ := hx
  exact ⟨fun i => (w i : ℕ), hx⟩

theorem mirrorLevel_mass {μ : Measure ℝ} (hμ : IsMirrorMeasure μ) (n : ℕ) :
    μ.real (mirrorLevel n) = 1 := by
  letI : IsProbabilityMeasure μ := isProbabilityMeasure_of_isMirrorMeasure hμ
  have hupper : μ.real (mirrorLevel n) ≤ 1 := by
    simpa only [probReal_univ] using
      (measureReal_mono (Set.subset_univ (mirrorLevel n)) :
        μ.real (mirrorLevel n) ≤ μ.real Set.univ)
  have hle (M : ℕ) : (1 - (1 / 2 : ℝ) ^ M) ^ n ≤ μ.real (mirrorLevel n) := by
    rw [← boundedMirrorCellUnion_mass hμ n M]
    exact measureReal_mono (boundedMirrorCellUnion_subset_level n M)
  have hhalf : Tendsto (fun M : ℕ => (1 / 2 : ℝ) ^ M) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlim : Tendsto (fun M : ℕ => (1 - (1 / 2 : ℝ) ^ M) ^ n) atTop (nhds 1) := by
    have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds 1) := tendsto_const_nhds
    simpa using (hone.sub hhalf).pow n
  exact le_antisymm hupper (le_of_tendsto' hlim hle)

theorem mirrorLevel_compl_null {μ : Measure ℝ} (hμ : IsMirrorMeasure μ) (n : ℕ) :
    μ (mirrorLevel n)ᶜ = 0 := by
  letI : IsProbabilityMeasure μ := isProbabilityMeasure_of_isMirrorMeasure hμ
  rw [← measureReal_eq_zero_iff]
  rw [measureReal_compl (mirrorLevel_measurable n), mirrorLevel_mass hμ n, probReal_univ]
  norm_num

def restrictPositiveWord {m n : ℕ} (hmn : m ≤ n) (w : Fin n → ℕ) : Fin m → ℕ :=
  fun i => w ⟨i, lt_of_lt_of_le i.isLt hmn⟩

theorem positiveWord_restrict {m n : ℕ} (hmn : m ≤ n) (w : Fin n → ℕ) :
    positiveWord (restrictPositiveWord hmn w) = (positiveWord w).take m := by
  apply List.ext_getElem
  · simp [positiveWord, hmn]
  · intro i hi1 hi2
    simp [positiveWord, restrictPositiveWord]

theorem mirrorCell_subset_take (w : List ℕ) (hw : ∀ a ∈ w, 1 ≤ a) (m : ℕ) :
    cell w ⊆ cell (w.take m) := by
  induction m generalizing w with
  | zero =>
      simp only [List.take_zero, cell]
      exact mirrorCell_subset_base w hw
  | succ m ih =>
      cases w with
      | nil => simp
      | cons a w =>
          have hwt : ∀ b ∈ w, 1 ≤ b := by
            intro b hb
            exact hw b (by simp [hb])
          simp only [List.take_succ_cons, cell]
          rintro _ ⟨x, hx, rfl⟩
          exact ⟨x, ih w hwt hx, rfl⟩

/-- **DRAFT.**  The mirror measure lives on mirrors of valuation sequences: the points of its
support that are not mirrors are the countably many endpoints coded by an infinite final
valuation, and the measure has no atoms. -/
theorem ae_mirrorMeasure_eq_mirror {μ : Measure ℝ} (hμ : IsMirrorMeasure μ) :
    ∀ᵐ x ∂μ, ∃ a : ℕ → ℕ, (∀ i, 1 ≤ a i) ∧ x = mirror a := by
  have hlevels : ∀ᵐ x ∂μ, ∀ n : ℕ, x ∈ mirrorLevel n := by
    rw [ae_all_iff]
    intro n
    rw [ae_iff]
    change μ (mirrorLevel n)ᶜ = 0
    exact mirrorLevel_compl_null hμ n
  filter_upwards [hlevels] with x hx
  have hex (n : ℕ) : ∃ w : Fin n → ℕ, x ∈ cell (positiveWord w) := by
    simpa only [mirrorLevel, Set.mem_iUnion] using hx n
  let w : (n : ℕ) → Fin n → ℕ := fun n => Classical.choose (hex n)
  have hw (n : ℕ) : x ∈ cell (positiveWord (w n)) := Classical.choose_spec (hex n)
  have hcoh {m n : ℕ} (hmn : m ≤ n) : restrictPositiveWord hmn (w n) = w m := by
    apply positiveWord_injective
    by_contra hne
    have hxleft : x ∈ cell (positiveWord (restrictPositiveWord hmn (w n))) := by
      rw [positiveWord_restrict]
      exact mirrorCell_subset_take (positiveWord (w n)) (positiveWord_pos _) m (hw n)
    have hdis := mirrorCell_disjoint
      (by simp [positiveWord]) (positiveWord_pos _) (positiveWord_pos _) hne
    exact Set.disjoint_left.mp hdis hxleft (hw m)
  let a : ℕ → ℕ := fun i => w (i + 1) ⟨i, by omega⟩ + 1
  have ha (i : ℕ) : 1 ≤ a i := by
    dsimp [a]
    omega
  have hword (n : ℕ) : positiveWord (w n) = List.ofFn fun i : Fin n => a i := by
    unfold positiveWord
    congr 1
    funext i
    have hc := congrFun (hcoh (show i.val + 1 ≤ n by omega)) ⟨i, by omega⟩
    simpa only [restrictPositiveWord, a] using congrArg (fun z => z + 1) hc
  have hxcell (n : ℕ) : x ∈ cell (List.ofFn fun i : Fin n => a i) := by
    rw [← hword n]
    exact hw n
  have hbound (n : ℕ) : |x - mirror a| ≤ 1 / 3 ^ (n + 1) := by
    have hp : ∀ c ∈ List.ofFn (fun i : Fin n => a i), 1 ≤ c := by
      intro c hc
      simp only [List.mem_ofFn] at hc
      obtain ⟨i, rfl⟩ := hc
      exact ha i
    simpa using mirrorCell_diameter (List.ofFn fun i : Fin n => a i) hp (hxcell n)
      (mirror_mem_cell_prefix a ha n)
  have hthird : Tendsto (fun n : ℕ => (1 / 3 : ℝ) ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlim : Tendsto (fun n : ℕ => (1 : ℝ) / 3 ^ (n + 1)) atTop (nhds 0) := by
    convert hthird.comp (Filter.tendsto_add_atTop_nat 1) using 1 <;>
      simp [Function.comp_def, one_div]
  have hnonpos : |x - mirror a| ≤ 0 := ge_of_tendsto' hlim hbound
  refine ⟨a, ha, ?_⟩
  have hz : |x - mirror a| = 0 := le_antisymm hnonpos (abs_nonneg _)
  exact sub_eq_zero.mp (abs_eq_zero.mp hz)

/-- **DRAFT (headline).**  Some valuation sequence has a mirror that is normal in every base. -/
theorem exists_absolutelyNormal_mirror (hHS : HochmanShmerkinTwoMap) :
    ∃ a : ℕ → ℕ, (∀ i, 1 ≤ a i) ∧ ∀ b : ℕ, 2 ≤ b → IsNormal b (mirror a) := by
  obtain ⟨ν, hν⟩ := exists_twoMapMeasure
  let μ : Measure ℝ := ν.map hMap
  have hμ : IsMirrorMeasure μ := ⟨ν, hν, rfl⟩
  letI : IsProbabilityMeasure μ := isProbabilityMeasure_of_isMirrorMeasure hμ
  have hn := ae_absolutelyNormal_mirrorMeasure hHS hμ
  have hm := ae_mirrorMeasure_eq_mirror hμ
  obtain ⟨x, hxN, a, ha, hxa⟩ := (hn.and hm).exists
  refine ⟨a, ha, ?_⟩
  intro b hb
  rw [← hxa]
  exact hxN b hb

theorem irrational_of_isNormal_two {x : ℝ} (hx : IsNormal 2 x) : Irrational x := by
  rintro ⟨q, rfl⟩
  have hzero := isNormal_rat_mul_add 2 le_rfl (q : ℝ) 1 (-q) one_ne_zero hx
  push_cast at hzero
  rw [one_mul, add_neg_cancel] at hzero
  exact ExplicitPQ.not_isNormal_two_zero hzero

/-- **Stretch.**  The absolutely normal mirror can be chosen with a valuation sequence that is
not eventually periodic. -/
theorem exists_absolutelyNormal_mirror_not_eventuallyPeriodic (hHS : HochmanShmerkinTwoMap) :
    ∃ a : ℕ → ℕ, (∀ i, 1 ≤ a i) ∧
      (∀ b : ℕ, 2 ≤ b → IsNormal b (mirror a)) ∧
      ¬ ∃ m p : ℕ, 0 < p ∧ ∀ i, m ≤ i → a (i + p) = a i := by
  obtain ⟨a, ha, hn⟩ := exists_absolutelyNormal_mirror hHS
  refine ⟨a, ha, hn, ?_⟩
  intro hperiodic
  have hrat := (mirror_rational_iff a ha).2 hperiodic
  have hirr := irrational_of_isNormal_two (hn 2 le_rfl)
  obtain ⟨q, hq⟩ := hrat
  exact hirr ⟨q, hq.symm⟩

end NormalNumbers.CollatzMirror
