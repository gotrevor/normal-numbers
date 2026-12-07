/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjecturePoolWordCriterion
import NormalNumbers.ConjecturePoolBaseTransfer

/-!
# Word decay for the ternary powers of two under Furstenberg's conjecture

Lane B of the conjecture pool.  The open node is
`SiteWordDecay`.  Under the Rudolph input it is equivalent to normality of `C₃`
(`siteWordDecay_iff_senary_normal`).  This file records what the *stronger* literature
conjecture A2 (Furstenberg's ×2 ×3 measure conjecture) does to the node: it reduces it
exactly to the absence of concentration at rational points, `NoRationalConcentration`,
a family of arithmetic statements, one per denominator `d`, about the digit windows of `2^n`
near the rationals `a/d`.

* `FurstenbergAtomlessRigidity`: the corollary of A2 used here, a named hypothesis.
* `rudolphCylinderRigidity_of_furstenberg`: it implies the Rudolph input already in use.
* `noRationalConcentration_of_siteIntervalUpper`: unconditional, the interval bound gives
  no rational concentration.
* `siteIntervalUpper_of_noRationalConcentration`: under A2, the converse.
* Headlines `siteWordDecay_iff_noRationalConcentration`, `normal_iff_noRationalConcentration`.

So, given A2, the whole open content of the crux is the atom statement at rationals.  For
`d = 1` that is `ZoneWeight(1)` of `docs/conjecture-pool/strips.md` E8.4 (no atom at `0`).
-/

namespace NormalNumbers.ConjecturePoolDigits

open Filter MeasureTheory Topology

/-- **Named hypothesis: the atomless corollary of Furstenberg's ×2 ×3 measure conjecture.**

A2 (Lindenstrauss, arXiv:math/0402165, Conjecture 1.3, attributed there to Furstenberg 1967):
a Borel probability measure on `ℝ/ℤ`, ergodic for the joint action of `×2` and `×3`, is
Lebesgue or is atomic on finitely many rational points.

Derivation of this form (standard, not formalized): decompose a jointly invariant `μ` into
jointly ergodic components `μ_ω`.  By A2 each is Lebesgue or charges only rationals, and
`μ(ℚ/ℤ) = ∫ μ_ω(ℚ/ℤ) dω` is the weight of the atomic components.  If `μ` has no rational
atoms then `μ(ℚ/ℤ) = 0` by countability, so almost every component is Lebesgue and so is `μ`.

Faithfulness: this is weaker than A2 plus the ergodic decomposition.  It implies the Rudolph
input `RudolphCylinderRigidity` (`rudolphCylinderRigidity_of_furstenberg`), as it should:
A2 is open, Rudolph's theorem is proved. -/
def FurstenbergAtomlessRigidity : Prop :=
  ∀ μ : Measure UnitAddCircle, IsProbabilityMeasure μ →
    MeasurePreserving (fun x : UnitAddCircle => 2 • x) μ μ →
    MeasurePreserving (fun x : UnitAddCircle => 3 • x) μ μ →
    (∀ q : ℚ, μ {((q : ℝ) : UnitAddCircle)} = 0) →
    μ = volume

/-! ## The A2 corollary implies the Rudolph corollary -/

/-- A measure with exponentially small ternary cylinders has no atoms. -/
theorem measure_singleton_eq_zero_of_cells {μ : Measure UnitAddCircle}
    {C ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hcell : ∀ k m : ℕ, m < 3^k → μ.real (circleCell k m) ≤ C*ρ^k)
    [IsFiniteMeasure μ] (x : UnitAddCircle) : μ {x} = 0 := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  set t := Int.fract y
  have ht : ((t : ℝ) : UnitAddCircle) = (y : UnitAddCircle) := AddCircle.coe_fract y
  have ht0 : 0 ≤ t := Int.fract_nonneg y
  have ht1 : t < 1 := Int.fract_lt_one y
  have hle : ∀ k : ℕ, μ.real {((y : ℝ) : UnitAddCircle)} ≤ C*ρ^k := by
    intro k
    have h3 : (0 : ℝ) < 3^k := by positivity
    set m := ⌊(3 : ℝ)^k * t⌋₊
    have hm : m < 3^k := by
      have : (3 : ℝ)^k * t < ((3^k : ℕ) : ℝ) := by
        push_cast; nlinarith
      exact (Nat.floor_lt (by positivity)).2 this
    have hmem : ((y : ℝ) : UnitAddCircle) ∈ circleCell k m := by
      refine ⟨t, ⟨?_, ?_⟩, ht⟩
      · rw [div_le_iff₀ h3]
        have := Nat.floor_le (show 0 ≤ (3 : ℝ)^k * t by positivity)
        linarith
      · rw [lt_div_iff₀ h3]
        have := Nat.lt_floor_add_one ((3 : ℝ)^k * t)
        linarith
    exact (measureReal_mono (Set.singleton_subset_iff.2 hmem)).trans (hcell k m hm)
  have hlim : Tendsto (fun k : ℕ => C*ρ^k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).const_mul C
  have h0 : μ.real {((y : ℝ) : UnitAddCircle)} ≤ 0 := ge_of_tendsto' hlim hle
  have : μ.real {((y : ℝ) : UnitAddCircle)} = 0 := le_antisymm h0 measureReal_nonneg
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 this

theorem rudolphCylinderRigidity_of_furstenberg (hF : FurstenbergAtomlessRigidity) :
    RudolphCylinderRigidity := by
  intro μ hμ h2 h3 ⟨C, ρ, _, hρ0, hρ1, hcell⟩
  exact hF μ hμ h2 h3 fun q => measure_singleton_eq_zero_of_cells hρ0 hρ1 hcell _

/-! ## Unconditional direction -/

/-- The interval bound rules out concentration near the rationals of every denominator. -/
theorem noRationalConcentration_of_siteIntervalUpper (h : SiteIntervalUpper 2 3) :
    NoRationalConcentration := by
  classical
  obtain ⟨C, hC⟩ := h
  intro d hd ε hε
  have hdQ : (1 : ℚ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℚ) < d := by linarith
  set η : ℚ := min (1/4) (ε * d / (192 * ((C : ℚ) + 1) * ((d : ℚ) + 1))) with hηdef
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη4 : η ≤ 1/4 := min_le_left _ _
  have hηε : η ≤ ε * d / (192 * ((C : ℚ) + 1) * ((d : ℚ) + 1)) := min_le_right _ _
  refine ⟨η, hη, ?_⟩
  set l : ℕ → ℚ := fun a => max 0 (((a : ℚ) - η)/d)
  set u : ℕ → ℚ := fun a => min 1 (((a : ℚ) + 2*η)/d)
  have hlu : ∀ a ∈ Finset.range (d+1), 0 ≤ l a ∧ l a < u a ∧ u a ≤ 1 := by
    intro a ha
    have ha' : (a : ℚ) ≤ d := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
    refine ⟨le_max_left _ _, max_lt (lt_min one_pos (by positivity)) (lt_min ?_ ?_),
      min_le_left _ _⟩
    · rw [div_lt_one hd0]; linarith
    · exact div_lt_div_of_pos_right (by linarith) hd0
  have hev : ∀ᶠ N : ℕ in atTop, ∀ a ∈ Finset.range (d+1),
      ((sites 2 3 N (Set.Ico (l a) (u a))).card : ℚ) ≤ C * (u a - l a) * (N : ℚ)^2 :=
    (Finset.eventually_all _).2 fun a ha =>
      hC _ _ (hlu a ha).1 (hlu a ha).2.1 (hlu a ha).2.2
  filter_upwards [hev, eventually_ge_atTop 4] with N hN h4
  have hsub : sites 2 3 N {x | min (Int.fract ((d : ℚ)*x)) (1 - Int.fract ((d : ℚ)*x)) ≤ η} ⊆
      (Finset.range (d+1)).biUnion (fun a => sites 2 3 N (Set.Ico (l a) (u a))) := by
    rintro ⟨n, j⟩ hp
    obtain ⟨h1, h2, h3, h4, h5⟩ := (mem_sites (by norm_num)).mp hp
    set x := point 2 3 n j
    have hx0 : 0 ≤ x := Int.fract_nonneg _
    have hx1 : x < 1 := Int.fract_lt_one _
    have hdx : 0 ≤ (d : ℚ) * x := by positivity
    set F := ⌊(d : ℚ) * x⌋₊
    have hFint : ((F : ℤ) : ℚ) = (⌊(d : ℚ) * x⌋ : ℚ) := by
      rw [Int.natCast_floor_eq_floor hdx]
    have hfr : Int.fract ((d : ℚ) * x) = (d : ℚ) * x - F := by
      rw [Int.fract, ← hFint]; push_cast; ring
    have hFd : F < d := (Nat.floor_lt hdx).2 (by nlinarith)
    have hFle : (F : ℚ) ≤ (d : ℚ) * x := Nat.floor_le hdx
    have hFlt : (d : ℚ) * x < F + 1 := Nat.lt_floor_add_one _
    simp only [Set.mem_setOf_eq, hfr] at h5
    rw [Finset.mem_biUnion]
    rcases min_le_iff.1 h5 with hlow | hhigh
    · refine ⟨F, Finset.mem_range.2 (by omega), (mem_sites (by norm_num)).mpr
        ⟨h1, h2, h3, h4, max_le_iff.2 ⟨hx0, ?_⟩, lt_min hx1 ?_⟩⟩
      · rw [div_le_iff₀ hd0]; linarith
      · rw [lt_div_iff₀ hd0]; linarith
    · refine ⟨F+1, Finset.mem_range.2 (by omega), (mem_sites (by norm_num)).mpr
        ⟨h1, h2, h3, h4, max_le_iff.2 ⟨hx0, ?_⟩, lt_min hx1 ?_⟩⟩
      · rw [div_le_iff₀ hd0]; push_cast; linarith
      · rw [lt_div_iff₀ hd0]; push_cast; linarith
  have hlen : ∀ a ∈ Finset.range (d+1), u a - l a ≤ 3*η/d := by
    intro a _
    have h1 : u a ≤ ((a : ℚ) + 2*η)/d := min_le_right _ _
    have h2 : ((a : ℚ) - η)/d ≤ l a := le_max_right _ _
    have : 3*η/d = ((a : ℚ) + 2*η)/d - ((a : ℚ) - η)/d := by field_simp; ring
    linarith
  have hmass : (N : ℚ)^2 ≤ 64 * ((sites 2 3 N Set.univ).card : ℚ) := by
    exact_mod_cast ternary_sq_le_mass h4
  calc ((sites 2 3 N _).card : ℚ)
      ≤ (((Finset.range (d+1)).biUnion (fun a => sites 2 3 N (Set.Ico (l a) (u a)))).card : ℚ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ a ∈ Finset.range (d+1), ((sites 2 3 N (Set.Ico (l a) (u a))).card : ℚ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ a ∈ Finset.range (d+1), (C : ℚ) * (3*η/d) * (N : ℚ)^2 := by
        apply Finset.sum_le_sum
        intro a ha
        refine (hN a ha).trans ?_
        gcongr
        exact hlen a ha
    _ = ((d : ℚ) + 1) * (C : ℚ) * (3*η/d) * (N : ℚ)^2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    _ ≤ ε * (N : ℚ)^2 / 64 := by
        have hC0 : (0 : ℚ) ≤ C := by positivity
        have key : ((d : ℚ) + 1) * (C : ℚ) * (3*η/d) ≤ ε / 64 := by
          have hη' : η * (192 * ((C : ℚ) + 1) * ((d : ℚ) + 1)) ≤ ε * d := by
            rwa [le_div_iff₀ (by positivity)] at hηε
          rw [mul_div_assoc', div_le_div_iff₀ hd0 (by norm_num)]
          nlinarith [hη.le, mul_nonneg hC0 hη.le]
        have := mul_le_mul_of_nonneg_right key (sq_nonneg (N : ℚ))
        linarith
    _ ≤ ε * (sites 2 3 N Set.univ).card := by nlinarith

/-! ## Conditional direction -/

/-- If every limit of site probabilities along `N → ∞` is Haar, the interval bound holds.
The second half of `ternaryRigidityBridge`, with the rigidity step abstracted. -/
theorem siteIntervalUpper_of_limits_haar
    (H : ∀ (φ : ℕ → ℕ) (μ : ProbabilityMeasure UnitAddCircle), Tendsto φ atTop atTop →
      Tendsto (fun i => siteProb (φ i)) atTop (𝓝 μ) → (μ : Measure UnitAddCircle) = volume) :
    SiteIntervalUpper 2 3 := by
  refine ⟨4, fun l u hl hlu hu => ?_⟩
  by_contra hne
  obtain ⟨ψ, hψ, hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hne)
  obtain ⟨μ, θ, hθ, hlim⟩ := CompactSpace.tendsto_subseq (fun n => siteProb (ψ n))
  have hφ : Tendsto (ψ ∘ θ) atTop atTop := (hψ.comp hθ).tendsto_atTop
  have hμ := H _ μ hφ hlim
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

/-- Distance to the nearest integer, read through `round`, bounds the two-sided fractional
distance used in `NoRationalConcentration`. -/
theorem min_fract_le_of_abs_sub_round_lt {y η : ℝ} (h : |y - round y| < η) :
    min (Int.fract y) (1 - Int.fract y) ≤ η := by
  rw [abs_lt] at h
  rcases le_or_gt ((round y : ℤ) : ℝ) y with hr | hr
  · have hf : round y ≤ ⌊y⌋ := Int.le_floor.2 hr
    have hf' : ((round y : ℤ) : ℝ) ≤ (⌊y⌋ : ℝ) := by exact_mod_cast hf
    refine (min_le_left _ _).trans ?_
    rw [Int.fract]; linarith
  · have hf : ⌊y⌋ < round y := Int.floor_lt.2 hr
    have hf' : ((⌊y⌋ : ℤ) : ℝ) + 1 ≤ ((round y : ℤ) : ℝ) := by exact_mod_cast hf
    refine (min_le_right _ _).trans ?_
    rw [Int.fract]; linarith

/-- `NoRationalConcentration` at one denominator `d`. -/
def NoConcentrationAt (d : ℕ) : Prop :=
  ∀ ε : ℚ, 0 < ε → ∃ η : ℚ, 0 < η ∧
    ∀ᶠ N in Filter.atTop,
      ((sites 2 3 N {x | min (Int.fract (d*x)) (1 - Int.fract (d*x)) ≤ η}).card : ℚ) ≤
        ε * (sites 2 3 N Set.univ).card

theorem noRationalConcentration_iff :
    NoRationalConcentration ↔ ∀ d : ℕ, 1 ≤ d → NoConcentrationAt d := Iff.rfl

/-- No concentration at denominator `d` passes to every limit as the absence of atoms at the
points `a/d`. -/
theorem atom_eq_zero_of_tendsto {d : ℕ} (hd : 1 ≤ d) (hc : NoConcentrationAt d)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {μ : ProbabilityMeasure UnitAddCircle}
    (h : Tendsto (fun i => siteProb (φ i)) atTop (𝓝 μ)) (a : ℤ) :
    (μ : Measure UnitAddCircle) {(((a : ℝ) / d : ℝ) : UnitAddCircle)} = 0 := by
  classical
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hbound : ∀ ε : ℚ, 0 < ε →
      (μ : Measure UnitAddCircle).real {(((a : ℝ) / d : ℝ) : UnitAddCircle)} ≤ ε := by
    intro ε hε
    obtain ⟨η, hη, hev⟩ := hc ε hε
    set G : Set UnitAddCircle := {y | ‖d • y‖ < (η : ℝ)}
    have hG : IsOpen G := isOpen_lt (continuous_norm.comp (continuous_nsmul d)) continuous_const
    have hq : (((a : ℝ) / d : ℝ) : UnitAddCircle) ∈ G := by
      show ‖d • (((a : ℝ) / d : ℝ) : UnitAddCircle)‖ < (η : ℝ)
      rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
      have : (d : ℝ) * ((a : ℝ) / d) = ((a : ℤ) : ℝ) := by field_simp
      rw [this, UnitAddCircle.norm_eq, round_intCast, sub_self, abs_zero]
      exact_mod_cast hη
    have hevG : ∀ᶠ i in atTop, (siteProb (φ i) : Measure UnitAddCircle) G ≤
        ENNReal.ofReal (ε : ℝ) := by
      filter_upwards [hφ.eventually hev, hφ.eventually_ge_atTop 2] with i h1 h2
      have hT := siteTotal_pos h2
      have hTR : (0 : ℝ) < siteTotal (φ i) := by exact_mod_cast hT
      have := isProbabilityMeasure_siteMeasure hT
      rw [siteProb_coe hT, ← ofReal_measureReal (measure_ne_top _ _)]
      apply ENNReal.ofReal_le_ofReal
      rw [siteMeasure_real_apply, div_le_iff₀ hTR]
      have hsub : (sites 2 3 (φ i) Set.univ).filter (fun p => sitePt p ∈ G) ⊆
          sites 2 3 (φ i) {x | min (Int.fract ((d : ℚ)*x)) (1 - Int.fract ((d : ℚ)*x)) ≤ η} := by
        rintro ⟨n, j⟩ hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
        obtain ⟨h1, h2, h3, h4, -⟩ := (mem_sites (by norm_num)).mp hp1
        refine (mem_sites (by norm_num)).mpr ⟨h1, h2, h3, h4, ?_⟩
        have hG' : ‖d • sitePt (n, j)‖ < (η : ℝ) := hp2
        simp only [sitePt] at hG'
        rw [← AddCircle.coe_nsmul, nsmul_eq_mul, UnitAddCircle.norm_eq] at hG'
        have key := min_fract_le_of_abs_sub_round_lt hG'
        show min (Int.fract ((d : ℚ) * point 2 3 n j)) (1 - Int.fract ((d : ℚ) * point 2 3 n j)) ≤ η
        have hc' : (((min (Int.fract ((d : ℚ) * point 2 3 n j))
            (1 - Int.fract ((d : ℚ) * point 2 3 n j)) : ℚ)) : ℝ) ≤ (η : ℝ) := by
          push_cast [Rat.cast_fract]; exact key
        exact_mod_cast hc'
      have hcard := (Finset.card_le_card hsub)
      have hcardR : ((((sites 2 3 (φ i) Set.univ).filter (fun p => sitePt p ∈ G)).card : ℚ)) ≤
          ε * siteTotal (φ i) := (by exact_mod_cast hcard : _ ≤ _).trans h1
      exact_mod_cast hcardR
    have hμG : (μ : Measure UnitAddCircle) G ≤ ENNReal.ofReal (ε : ℝ) :=
      (ProbabilityMeasure.le_liminf_measure_open_of_tendsto h hG).trans
        (liminf_le_of_frequently_le' hevG.frequently)
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity)
      ((measure_mono (Set.singleton_subset_iff.2 hq)).trans hμG)
  have h0 : (μ : Measure UnitAddCircle).real {(((a : ℝ) / d : ℝ) : UnitAddCircle)} ≤ 0 :=
    ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat fun n => by
      have := hbound ((1 : ℚ)/((n : ℚ)+1)) (by positivity)
      push_cast at this; exact this
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 (le_antisymm h0 measureReal_nonneg)

/-- An invariant measure gives a point no more mass than its image. -/
theorem measure_singleton_le_smul {μ : Measure UnitAddCircle} {c : ℕ}
    (h : MeasurePreserving (fun x : UnitAddCircle => c • x) μ μ) (x : UnitAddCircle) :
    μ {x} ≤ μ {c • x} := by
  calc μ {x} ≤ μ ((fun y : UnitAddCircle => c • y) ⁻¹' {c • x}) :=
        measure_mono fun y hy => by rw [Set.mem_singleton_iff.1 hy]; rfl
    _ = μ {c • x} := h.measure_preimage (measurableSet_singleton _).nullMeasurableSet

theorem measure_singleton_le_pow_smul {μ : Measure UnitAddCircle} {c : ℕ}
    (h : MeasurePreserving (fun x : UnitAddCircle => c • x) μ μ) (x : UnitAddCircle) (k : ℕ) :
    μ {x} ≤ μ {(c^k) • x} := by
  induction k with
  | zero => simp
  | succ k ih =>
    refine ih.trans ?_
    rw [pow_succ', mul_smul]
    exact measure_singleton_le_smul h _

/-- Only denominators prime to `6` matter: an atom at `a/(2^α 3^β d')` is dominated, under
`×2` and `×3` invariance, by an atom at `a/d'`. -/
theorem atom_eq_zero_of_tendsto_coprime
    (hc : ∀ d : ℕ, 1 ≤ d → Nat.Coprime d 6 → NoConcentrationAt d)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {μ : ProbabilityMeasure UnitAddCircle}
    (h : Tendsto (fun i => siteProb (φ i)) atTop (𝓝 μ)) (q : ℚ) :
    (μ : Measure UnitAddCircle) {((q : ℝ) : UnitAddCircle)} = 0 := by
  have h2 := measurePreserving_of_tendsto abs_sum_two_smul_sub_le hφ h
  have h3 := measurePreserving_of_tendsto abs_sum_three_smul_sub_le hφ h
  obtain ⟨α, e, he2, hde⟩ := Nat.exists_eq_pow_mul_and_not_dvd q.den_nz 2 (by norm_num)
  have he0 : e ≠ 0 := by rintro rfl; rw [mul_zero] at hde; exact q.den_nz hde
  obtain ⟨β, d', hd3, hed⟩ := Nat.exists_eq_pow_mul_and_not_dvd he0 3 (by norm_num)
  have hd2 : ¬ 2 ∣ d' := fun h' => he2 (hed ▸ Dvd.dvd.mul_left h' _)
  have hd'0 : d' ≠ 0 := by rintro rfl; rw [mul_zero] at hed; exact he0 hed
  have hcop : Nat.Coprime d' 6 := by
    have c2 : Nat.Coprime d' 2 := ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hd2).symm
    have c3 : Nat.Coprime d' 3 := ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 hd3).symm
    simpa using Nat.Coprime.mul_right c2 c3
  have hmove : (2^α * 3^β) • ((q : ℝ) : UnitAddCircle) =
      (((q.num : ℝ) / (d' : ℕ) : ℝ) : UnitAddCircle) := by
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
    congr 1
    rw [Rat.cast_def, hde, hed]
    have : (d' : ℝ) ≠ 0 := by exact_mod_cast hd'0
    push_cast
    field_simp
  have hle : (μ : Measure UnitAddCircle) {((q : ℝ) : UnitAddCircle)} ≤
      (μ : Measure UnitAddCircle) {(2^α * 3^β) • ((q : ℝ) : UnitAddCircle)} := by
    rw [mul_smul]
    exact (measure_singleton_le_pow_smul h3 _ β).trans (measure_singleton_le_pow_smul h2 _ α)
  rw [hmove] at hle
  have hz := atom_eq_zero_of_tendsto (Nat.one_le_iff_ne_zero.2 hd'0)
    (hc d' (Nat.one_le_iff_ne_zero.2 hd'0) hcop) hφ h q.num
  exact nonpos_iff_eq_zero.1 (hle.trans hz.le)

theorem siteIntervalUpper_of_coprime (hF : FurstenbergAtomlessRigidity)
    (hc : ∀ d : ℕ, 1 ≤ d → Nat.Coprime d 6 → NoConcentrationAt d) : SiteIntervalUpper 2 3 :=
  siteIntervalUpper_of_limits_haar fun _ μ hφ h =>
    hF μ inferInstance (measurePreserving_of_tendsto abs_sum_two_smul_sub_le hφ h)
      (measurePreserving_of_tendsto abs_sum_three_smul_sub_le hφ h)
      (atom_eq_zero_of_tendsto_coprime hc hφ h)

theorem siteIntervalUpper_of_noRationalConcentration (hF : FurstenbergAtomlessRigidity)
    (hc : NoRationalConcentration) : SiteIntervalUpper 2 3 :=
  siteIntervalUpper_of_coprime hF fun d hd _ => hc d hd

/-! ## The open content as digits of the integers `d·2^n` -/

/-- Sites `(n, j)` at which the `r` ternary digits of the integer `d·2^n` just below position
`j` are all `0` (first disjunct) or all `2` (second). -/
noncomputable def twistRunSites (d N r : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (sites 2 3 N Set.univ).filter fun p =>
    3^r * ((d * 2^p.1) % 3^p.2) < 3^p.2 ∨ 3^r * (3^p.2 - (d * 2^p.1) % 3^p.2) ≤ 3^p.2

/-- **Open node (the arithmetic content of the crux under A2).**  Long runs of equal digits
`0` or `2` in the base-3 expansions of `d·2^n`, `n ≤ N`, carry a vanishing share of the
triangle.  For `d = 1` this is `ZoneWeight(1)` of `docs/conjecture-pool/strips.md` E8.4.
Believed true (it follows from normality of `C₃`, `twistZeroRuns_of_normal`).  The pure-reset
part (`d·2^n ≡ ±2^a`) is controlled for `d = 1` by lifting the exponent (strips.md E7.3 R1);
no mechanism is known for the high-offset zones. -/
def TwistZeroRuns (d : ℕ) : Prop :=
  ∀ ε : ℚ, 0 < ε → ∃ r : ℕ, ∀ᶠ N in atTop,
    ((twistRunSites d N r).card : ℚ) ≤ ε * (sites 2 3 N Set.univ).card

/-- The circle point of a site, multiplied by `d`, reads the residue of `d·2^n`. -/
theorem fract_mul_point (d n j : ℕ) :
    Int.fract ((d : ℚ) * point 2 3 n j) = (((d * 2^n) % 3^j : ℕ) : ℚ) / ((3^j : ℕ) : ℚ) := by
  have hp : point 2 3 n j = ((2^n % 3^j : ℕ) : ℚ) / ((3^j : ℕ) : ℚ) := by
    have := Int.fract_div_natCast_eq_div_natCast_mod (k := ℚ) (m := 2^n) (n := 3^j)
    unfold point
    push_cast at this ⊢
    exact this
  rw [hp, mul_div_assoc', ← Nat.cast_mul, Int.fract_div_natCast_eq_div_natCast_mod,
    Nat.mul_mod_mod]

/-- The two-sided fractional distance is small exactly at the run sites. -/
theorem twistZeroRuns_iff_noConcentrationAt (d : ℕ) :
    TwistZeroRuns d ↔ NoConcentrationAt d := by
  classical
  -- For a site, `y = R/3^j` with `R = (d·2^n) % 3^j < 3^j`.
  have key : ∀ (n j r : ℕ), (3^r * ((d * 2^n) % 3^j) < 3^j ∨
        3^r * (3^j - (d * 2^n) % 3^j) ≤ 3^j) ↔
      (Int.fract ((d : ℚ) * point 2 3 n j) < 1/3^r ∨
        1 - Int.fract ((d : ℚ) * point 2 3 n j) ≤ 1/3^r) := by
    intro n j r
    rw [fract_mul_point]
    set R := (d * 2^n) % 3^j
    have hR : R < 3^j := Nat.mod_lt _ (by positivity)
    have h3j : (0 : ℚ) < ((3^j : ℕ) : ℚ) := by positivity
    have h3r : (0 : ℚ) < 3^r := by positivity
    have e1 : 3^r * R < 3^j ↔ ((R : ℕ) : ℚ) / ((3^j : ℕ) : ℚ) < 1/3^r := by
      rw [div_lt_div_iff₀ h3j h3r, one_mul]
      constructor
      · intro hh; have : ((3^r * R : ℕ) : ℚ) < ((3^j : ℕ) : ℚ) := by exact_mod_cast hh
        push_cast at this ⊢; linarith
      · intro hh; have : ((3^r * R : ℕ) : ℚ) < ((3^j : ℕ) : ℚ) := by push_cast at hh ⊢; linarith
        exact_mod_cast this
    have e2 : 3^r * (3^j - R) ≤ 3^j ↔ 1 - ((R : ℕ) : ℚ) / ((3^j : ℕ) : ℚ) ≤ 1/3^r := by
      have hsub : ((3^j - R : ℕ) : ℚ) = ((3^j : ℕ) : ℚ) - R := by
        rw [Nat.cast_sub hR.le]
      rw [one_sub_div h3j.ne', div_le_div_iff₀ h3j h3r, one_mul, ← hsub]
      constructor
      · intro hh; have : ((3^r * (3^j - R) : ℕ) : ℚ) ≤ ((3^j : ℕ) : ℚ) := by exact_mod_cast hh
        push_cast at this ⊢; linarith
      · intro hh; have : ((3^r * (3^j - R) : ℕ) : ℚ) ≤ ((3^j : ℕ) : ℚ) := by
          push_cast at hh ⊢; linarith
        exact_mod_cast this
    exact or_congr e1 e2
  constructor
  · intro h ε hε
    obtain ⟨r, hr⟩ := h ε hε
    refine ⟨(1 : ℚ)/(2*(3 : ℚ)^r), by positivity, ?_⟩
    filter_upwards [hr] with N hN
    refine le_trans ?_ hN
    exact_mod_cast Finset.card_le_card (by
      rintro ⟨n, j⟩ hp
      obtain ⟨h1, h2, h3, h4, h5⟩ := (mem_sites (by norm_num)).mp hp
      refine Finset.mem_filter.2 ⟨(mem_sites (by norm_num)).mpr ⟨h1, h2, h3, h4, trivial⟩,
        (key n j r).2 ?_⟩
      have h5' : min (Int.fract ((d : ℚ) * point 2 3 n j))
          (1 - Int.fract ((d : ℚ) * point 2 3 n j)) ≤ (1 : ℚ)/(2*(3 : ℚ)^r) := by
        have h5'' := h5
        simp only [Set.mem_setOf_eq] at h5''
        exact_mod_cast h5''
      have h3r : (0 : ℚ) < 3^r := by positivity
      have hlt : (1 : ℚ)/(2*(3 : ℚ)^r) < 1/3^r := one_div_lt_one_div_of_lt h3r (by linarith)
      rcases min_le_iff.1 h5' with h | h
      · exact Or.inl (h.trans_lt hlt)
      · exact Or.inr (h.trans hlt.le))
  · intro h ε hε
    obtain ⟨η, hη, hev⟩ := h ε hε
    obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one hη (by norm_num : (1 : ℚ)/3 < 1)
    refine ⟨r, ?_⟩
    filter_upwards [hev] with N hN
    refine le_trans ?_ hN
    exact_mod_cast Finset.card_le_card (by
      rintro ⟨n, j⟩ hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
      obtain ⟨h1, h2, h3, h4, -⟩ := (mem_sites (by norm_num)).mp hp1
      refine (mem_sites (by norm_num)).mpr ⟨h1, h2, h3, h4, ?_⟩
      have hr' : (1 : ℚ)/3^r ≤ η := by rw [one_div, ← inv_pow]; simpa using hr.le
      show min (Int.fract ((d : ℚ) * point 2 3 n j)) (1 - Int.fract ((d : ℚ) * point 2 3 n j)) ≤ η
      rcases (key n j r).1 hp2 with h | h
      · exact (min_le_left _ _).trans (h.le.trans hr')
      · exact (min_le_right _ _).trans (h.trans hr'))

/-! ## Headlines -/

/-- **Under Furstenberg's conjecture, word decay for `C₃` is exactly the absence of rational
concentration.**  No Rudolph input is assumed separately: A2 supplies it. -/
@[blueprint (title := "Under A2, ternary word decay for powers of two is no rational concentration")]
theorem siteWordDecay_iff_noRationalConcentration (hF : FurstenbergAtomlessRigidity) :
    SiteWordDecay ↔ NoRationalConcentration :=
  ⟨fun hw => noRationalConcentration_of_siteIntervalUpper
      (ternaryRigidityBridge (rudolphCylinderRigidity_of_furstenberg hF) hw),
    fun hc => siteWordDecay_of_siteIntervalUpper (siteIntervalUpper_of_noRationalConcentration hF hc)⟩

/-- Under A2, normality of the concatenated ternary powers of two is equivalent to
`NoRationalConcentration`. -/
@[blueprint (title := "Under A2, normality of C₃ is no rational concentration")]
theorem normal_iff_noRationalConcentration (hF : FurstenbergAtomlessRigidity) :
    IsNormal 3 (concatenation 2 3) ↔ NoRationalConcentration :=
  (siteNormalityDictionary 2 3 (by decide) (by decide)).trans
    ⟨noRationalConcentration_of_siteIntervalUpper, siteIntervalUpper_of_noRationalConcentration hF⟩

/-- Unconditionally, normality of `C₃` gives no rational concentration. -/
theorem noRationalConcentration_of_normal (h : IsNormal 3 (concatenation 2 3)) :
    NoRationalConcentration :=
  noRationalConcentration_of_siteIntervalUpper
    ((siteNormalityDictionary 2 3 (by decide) (by decide)).mp h)

theorem twistZeroRuns_of_normal (h : IsNormal 3 (concatenation 2 3)) (d : ℕ) (hd : 1 ≤ d) :
    TwistZeroRuns d :=
  (twistZeroRuns_iff_noConcentrationAt d).2 (noRationalConcentration_of_normal h d hd)

/-- **Under A2, the crux is a statement about long digit runs of the integers `d·2^n`, for `d`
prime to `6`.**  Word decay for `C₃` holds iff, for every such `d`, runs of `≥ r` equal digits
`0` or `2` in the ternary expansions of `d·2^n` carry a share of the triangle that tends to
`0` with `r`. -/
@[blueprint (title := "Under A2, ternary word decay for powers of two is a digit-run statement for d·2^n")]
theorem siteWordDecay_iff_twistZeroRuns (hF : FurstenbergAtomlessRigidity) :
    SiteWordDecay ↔ ∀ d : ℕ, 1 ≤ d → Nat.Coprime d 6 → TwistZeroRuns d := by
  constructor
  · intro hw d hd _
    exact (twistZeroRuns_iff_noConcentrationAt d).2
      ((siteWordDecay_iff_noRationalConcentration hF).1 hw d hd)
  · intro h
    exact siteWordDecay_of_siteIntervalUpper (siteIntervalUpper_of_coprime hF
      fun d hd hc => (twistZeroRuns_iff_noConcentrationAt d).1 (h d hd hc))

end NormalNumbers.ConjecturePoolDigits
