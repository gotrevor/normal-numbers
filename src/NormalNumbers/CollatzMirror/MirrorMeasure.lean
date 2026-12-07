/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.Mirror
import NormalNumbers.CollatzMirror.MeasureWeyl
import NormalNumbers.CollatzMirror.TwoMapExistence

/-!
# The mirror measure and the Collatz ensemble

The valuations of a uniformly random odd integer are geometric (`card_odd_vals_prefix`, Terras),
so the mirrors of the odd integers below `2^K` approximate one measure on the mirror Cantor set.
That measure is `ν.map hMap`, `hMap x = (1 + x) / 3`, where `ν` is the self-similar measure of
the **two-map** system `{x / 2, (x + 1) / 6}` with weights `1/2, 1/2`: a geometric number of
halvings followed by `x ↦ (x + 1) / 3` is the mirror branch `x ↦ 1/3 + x / (3 · 2^a)`.

The contraction ratios `1/2` and `1/6` are multiplicatively independent, so the literature on
Fourier decay of self-similar measures applies (`LiSahlstenTwoMap`, a cited hypothesis).  From it:

* `fixedTime_equidist`: at a fixed time `t → ∞` the base-2 orbit of a mirror-random point is
  equidistributed;
* `collatz_ensemble_equidist` (headline): the same for the mirrors of the odd integers below
  `2^K`, as `K → ∞` and then `t → ∞`.

**Weight.**  A Collatz ensemble statement proved through normal-number Fourier analysis,
conditional on one cited theorem.  It is an average over starting points; it says nothing about
a single orbit.  Numerics with controls: `experiments/collatz_mirror/two_map_check.py`,
`ensemble_check.py`.
-/

namespace NormalNumbers.CollatzMirror

open MeasureTheory Filter Topology
open scoped ENNReal

/-- Halving. -/
noncomputable def dMap (x : ℝ) : ℝ := x / 2

/-- `x ↦ (x + 1) / 6`, i.e. `x ↦ (x + 1) / 3` then halving. -/
noncomputable def eMap (x : ℝ) : ℝ := (x + 1) / 6

/-- `x ↦ (1 + x) / 3`. -/
noncomputable def hMap (x : ℝ) : ℝ := (1 + x) / 3

/-- The mirror branch of valuation `a`. -/
noncomputable def gMap (a : ℕ) (x : ℝ) : ℝ := 1 / 3 + x / (3 * 2 ^ a)

/-- A self-similar probability measure of `{x / 2, (x + 1) / 6}` with weights `1/2, 1/2`. -/
def IsTwoMapMeasure (ν : Measure ℝ) : Prop :=
  IsProbabilityMeasure ν ∧
    ν = (2⁻¹ : ℝ≥0∞) • ν.map dMap + (2⁻¹ : ℝ≥0∞) • ν.map eMap

/-- The mirror measure: the image of a two-map measure under `hMap`. -/
def IsMirrorMeasure (μ : Measure ℝ) : Prop :=
  ∃ ν : Measure ℝ, IsTwoMapMeasure ν ∧ μ = ν.map hMap

/-- The cell of a valuation word. -/
noncomputable def cell : List ℕ → Set ℝ
  | [] => Set.Icc (1 / 3) (2 / 5)
  | a :: w => gMap a '' cell w

/-- **Cited: Li–Sahlsten, *Trigonometric series and self-similar sets*, J. Eur. Math. Soc. 24
(2022), Theorem 1.2** (arXiv:1902.00426v3 numbering): for a self-similar set `F ⊂ [0, 1]`, not a
singleton, with contractions `rⱼ x + bⱼ`, `0 < rⱼ < 1`, "if `log rⱼ / log rₗ` is irrational for
some `j ≠ ℓ`, then `μ̂(ξ) → 0` as `|ξ| → ∞` for every self-similar measure `μ` on `F`"; no
separation is assumed.  Here the ratios are `1/2` and `1/6` and the attractor is in `[0, 1/5]`.
Their Theorem 1.3 gives a logarithmic rate, which this `Prop` does not claim.  Transcription checked 2026-11-25: the statement was re-read in the arXiv v3 text. -/
def LiSahlstenTwoMap : Prop :=
  ∀ ν : Measure ℝ, IsTwoMapMeasure ν →
    Tendsto (fun ξ : ℝ => ‖∫ x, Complex.exp (2 * Real.pi * Complex.I * ξ * x) ∂ν‖)
      (cocompact ℝ) (𝓝 0)

/-! ### Structure of the mirror measure -/

/-- **FROZEN.**  The mirror branch factors through the two maps. -/
theorem gMap_eq (a : ℕ) (x : ℝ) : gMap (a + 1) x = hMap (dMap^[a] (dMap x)) := by
  induction a generalizing x with
  | zero => simp [gMap, hMap, dMap]; ring
  | succ a ih =>
      rw [Function.iterate_succ_apply]
      rw [← ih (dMap x)]
      simp [gMap, dMap, pow_succ]
      ring

/-- **FROZEN (Hutchinson).**  A two-map measure exists.  Suggested construction: the law
of `ω ↦ ∑' n, (if ω n then 1/6 else 0) * ∏ j ∈ range n, (if ω j then 1/6 else 1/2)` under the
fair-coin product measure (`Measure.infinitePi`).  The theorems below take the
measure as a hypothesis. -/
theorem exists_twoMapMeasure : ∃ ν : Measure ℝ, IsTwoMapMeasure ν := by
  obtain ⟨ν, hνprob, hν⟩ := TwoMapExistence.exists_stationary
  refine ⟨ν, hνprob, ?_⟩
  change ν = (2⁻¹ : ℝ≥0∞) • (ν.map fun x : ℝ => x / 2) +
    (2⁻¹ : ℝ≥0∞) • (ν.map fun x : ℝ => (x + 1) / 6)
  exact hν

/-- **FROZEN.**  A two-map measure lives on `[0, 1/5]`. -/
theorem twoMap_support {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) :
    ν (Set.Icc 0 (1 / 5))ᶜ = 0 := by
  letI : IsProbabilityMeasure ν := hν.1
  have hd : Measurable dMap := by unfold dMap; fun_prop
  have he : Measurable eMap := by unfold eMap; fun_prop
  have hstat (s : Set ℝ) (hs : MeasurableSet s) :
      ν s = (2⁻¹ : ℝ≥0∞) * ν (dMap ⁻¹' s) + (2⁻¹ : ℝ≥0∞) * ν (eMap ⁻¹' s) := by
    calc
      ν s = ((2⁻¹ : ℝ≥0∞) • ν.map dMap + (2⁻¹ : ℝ≥0∞) • ν.map eMap) s :=
        congrArg (fun m : Measure ℝ => m s) hν.2
      _ = _ := by
        rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
          Measure.map_apply hd hs, Measure.map_apply he hs]
        simp only [smul_eq_mul]
  have hstatReal (s : Set ℝ) (hs : MeasurableSet s) :
      (ν s).toReal = (1 / 2 : ℝ) * (ν (dMap ⁻¹' s)).toReal +
        (1 / 2 : ℝ) * (ν (eMap ⁻¹' s)).toReal := by
    have h := congrArg ENNReal.toReal (hstat s hs)
    have hdtop : (2⁻¹ : ℝ≥0∞) * ν (dMap ⁻¹' s) ≠ ∞ :=
      ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _)
    have hetop : (2⁻¹ : ℝ≥0∞) * ν (eMap ⁻¹' s) ≠ ∞ :=
      ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _)
    rw [ENNReal.toReal_add hdtop hetop, ENNReal.toReal_mul, ENNReal.toReal_mul] at h
    norm_num at h ⊢
    exact h
  have hnegStep (r : ℝ) (hr : 0 < r) : ν (Set.Iio (-r)) = ν (Set.Iio (-(2 * r))) := by
    have hdset : dMap ⁻¹' Set.Iio (-r) = Set.Iio (-(2 * r)) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Iio, dMap]
      constructor <;> intro hx <;> linarith
    have heset : eMap ⁻¹' Set.Iio (-r) = Set.Iio (-(6 * r + 1)) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Iio, eMap]
      constructor <;> intro hx <;> linarith
    have hs := hstatReal (Set.Iio (-r)) measurableSet_Iio
    rw [hdset, heset] at hs
    have hzy : (ν (Set.Iio (-(6 * r + 1)))).toReal ≤
        (ν (Set.Iio (-(2 * r)))).toReal := by
      apply ENNReal.toReal_mono (measure_ne_top _ _)
      apply measure_mono
      intro x hx
      simp only [Set.mem_Iio] at hx ⊢
      linarith
    have hyx : (ν (Set.Iio (-(2 * r)))).toReal ≤ (ν (Set.Iio (-r))).toReal := by
      apply ENNReal.toReal_mono (measure_ne_top _ _)
      apply measure_mono
      intro x hx
      simp only [Set.mem_Iio] at hx ⊢
      linarith
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    nlinarith
  have hnegBase : ν (Set.Iio 0) = ν (Set.Iio (-1)) := by
    have hdset : dMap ⁻¹' Set.Iio (0 : ℝ) = Set.Iio 0 := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Iio, dMap]
      constructor <;> intro hx <;> linarith
    have heset : eMap ⁻¹' Set.Iio (0 : ℝ) = Set.Iio (-1) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Iio, eMap]
      constructor <;> intro hx <;> linarith
    have hs := hstatReal (Set.Iio (0 : ℝ)) measurableSet_Iio
    rw [hdset, heset] at hs
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    nlinarith
  have hposStep (r : ℝ) (hr : 1 / 4 ≤ r) : ν (Set.Ioi r) = ν (Set.Ioi (2 * r)) := by
    have hdset : dMap ⁻¹' Set.Ioi r = Set.Ioi (2 * r) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Ioi, dMap]
      constructor <;> intro hx <;> linarith
    have heset : eMap ⁻¹' Set.Ioi r = Set.Ioi (6 * r - 1) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Ioi, eMap]
      constructor <;> intro hx <;> linarith
    have hs := hstatReal (Set.Ioi r) measurableSet_Ioi
    rw [hdset, heset] at hs
    have hzy : (ν (Set.Ioi (6 * r - 1))).toReal ≤ (ν (Set.Ioi (2 * r))).toReal := by
      apply ENNReal.toReal_mono (measure_ne_top _ _)
      apply measure_mono
      intro x hx
      simp only [Set.mem_Ioi] at hx ⊢
      linarith
    have hyx : (ν (Set.Ioi (2 * r))).toReal ≤ (ν (Set.Ioi r)).toReal := by
      apply ENNReal.toReal_mono (measure_ne_top _ _)
      apply measure_mono
      intro x hx
      simp only [Set.mem_Ioi] at hx ⊢
      linarith
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    nlinarith
  have hposBase : ν (Set.Ioi (1 / 5)) = ν (Set.Ioi (2 / 5)) := by
    have hdset : dMap ⁻¹' Set.Ioi (1 / 5 : ℝ) = Set.Ioi (2 / 5) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Ioi, dMap]
      constructor <;> intro hx <;> norm_num at hx ⊢ <;> linarith
    have heset : eMap ⁻¹' Set.Ioi (1 / 5 : ℝ) = Set.Ioi (1 / 5) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Ioi, eMap]
      constructor <;> intro hx <;> norm_num at hx ⊢ <;> linarith
    have hs := hstatReal (Set.Ioi (1 / 5 : ℝ)) measurableSet_Ioi
    rw [hdset, heset] at hs
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    nlinarith
  let sn : ℕ → Set ℝ := fun n => Set.Iio (-((2 : ℝ) ^ n))
  have hsnEq : ∀ n, ν (sn n) = ν (sn 0) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
        have hstep := hnegStep ((2 : ℝ) ^ n) (by positivity)
        have hi : ν (Set.Iio (-((2 : ℝ) ^ n))) = ν (sn 0) := by simpa [sn] using ih
        change ν (Set.Iio (-((2 : ℝ) ^ (n + 1)))) = ν (sn 0)
        rw [pow_succ, mul_comm]
        exact hstep.symm.trans hi
  have hsnAnti : Antitone sn := by
    intro i j hij x hx
    simp only [sn, Set.mem_Iio] at hx ⊢
    have hp : (2 : ℝ) ^ i ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hij
    linarith
  have hsnInter : ⋂ n, sn n = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, sn, Set.mem_Iio]
    intro hx
    obtain ⟨n, hn⟩ := exists_nat_gt |x|
    have hnNat : n < 2 ^ n := Nat.lt_two_pow_self
    have hn2 : (n : ℝ) < 2 ^ n := by exact_mod_cast hnNat
    have := hx n
    linarith [neg_abs_le x]
  have hsnTend := tendsto_measure_iInter_atTop (μ := ν)
    (fun n => (measurableSet_Iio : MeasurableSet (sn n)).nullMeasurableSet) hsnAnti
    ⟨0, measure_ne_top _ _⟩
  rw [hsnInter, measure_empty] at hsnTend
  have hnegOne : ν (Set.Iio (-1)) = 0 := by
    have hc : Tendsto (fun _ : ℕ => ν (sn 0)) atTop (𝓝 0) :=
      hsnTend.congr' (Filter.Eventually.of_forall fun n => hsnEq n)
    simpa [sn] using hc
  have hneg : ν (Set.Iio 0) = 0 := hnegBase.trans hnegOne
  let sp : ℕ → Set ℝ := fun n => Set.Ioi ((2 / 5 : ℝ) * 2 ^ n)
  have hspEq : ∀ n, ν (sp n) = ν (sp 0) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
        have hr : (1 / 4 : ℝ) ≤ (2 / 5) * 2 ^ n := by
          have hp : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
          nlinarith
        have hstep := hposStep ((2 / 5 : ℝ) * 2 ^ n) hr
        have hi : ν (Set.Ioi ((2 / 5 : ℝ) * 2 ^ n)) = ν (sp 0) := by simpa [sp] using ih
        change ν (Set.Ioi ((2 / 5 : ℝ) * 2 ^ (n + 1))) = ν (sp 0)
        rw [pow_succ]
        simpa [mul_comm, mul_left_comm, mul_assoc] using hstep.symm.trans hi
  have hspAnti : Antitone sp := by
    intro i j hij x hx
    simp only [sp, Set.mem_Ioi] at hx ⊢
    have hp : (2 : ℝ) ^ i ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hij
    nlinarith
  have hspInter : ⋂ n, sp n = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, sp, Set.mem_Ioi]
    intro hx
    obtain ⟨n, hn⟩ := exists_nat_gt (5 / 2 * |x|)
    have hnNat : n < 2 ^ n := Nat.lt_two_pow_self
    have hn2 : (n : ℝ) < 2 ^ n := by exact_mod_cast hnNat
    have := hx n
    have hxa : x ≤ |x| := le_abs_self x
    nlinarith
  have hspTend := tendsto_measure_iInter_atTop (μ := ν)
    (fun n => (measurableSet_Ioi : MeasurableSet (sp n)).nullMeasurableSet) hspAnti
    ⟨0, measure_ne_top _ _⟩
  rw [hspInter, measure_empty] at hspTend
  have hposTwoFifths : ν (Set.Ioi (2 / 5)) = 0 := by
    have hc : Tendsto (fun _ : ℕ => ν (sp 0)) atTop (𝓝 0) :=
      hspTend.congr' (Filter.Eventually.of_forall fun n => hspEq n)
    simpa [sp] using hc
  have hpos : ν (Set.Ioi (1 / 5)) = 0 := hposBase.trans hposTwoFifths
  rw [show (Set.Icc (0 : ℝ) (1 / 5))ᶜ = Set.Iio 0 ∪ Set.Ioi (1 / 5) by
    ext x; simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi,
      not_and_or, not_le]]
  exact measure_union_null hneg hpos

private lemma dMap_injective : Function.Injective dMap := by
  intro x y h
  unfold dMap at h
  linarith

private lemma eMap_injective : Function.Injective eMap := by
  intro x y h
  unfold eMap at h
  linarith

private lemma hMap_injective : Function.Injective hMap := by
  intro x y h
  unfold hMap at h
  linarith

private lemma dMap_image_mass {ν : Measure ℝ} (hν : IsTwoMapMeasure ν)
    {s : Set ℝ} (hs : IsCompact s) (hsub : s ⊆ Set.Icc 0 (1 / 5)) :
    ν (dMap '' s) = (2⁻¹ : ℝ≥0∞) * ν s := by
  letI : IsProbabilityMeasure ν := hν.1
  have hd : Measurable dMap := by unfold dMap; fun_prop
  have he : Measurable eMap := by unfold eMap; fun_prop
  have hds : MeasurableSet (dMap '' s) := (hs.image (by unfold dMap; fun_prop)).measurableSet
  have hcross : ν (eMap ⁻¹' (dMap '' s)) = 0 := by
    apply measure_mono_null _ (twoMap_support hν)
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le]
    by_contra hxc
    push Not at hxc
    rcases hx with ⟨y, hy, heq⟩
    have hyc := hsub hy
    unfold dMap eMap at heq
    norm_num at hyc hxc ⊢
    nlinarith
  calc
    ν (dMap '' s) = ((2⁻¹ : ℝ≥0∞) • ν.map dMap +
        (2⁻¹ : ℝ≥0∞) • ν.map eMap) (dMap '' s) :=
      congrArg (fun m : Measure ℝ => m (dMap '' s)) hν.2
    _ = (2⁻¹ : ℝ≥0∞) * ν (dMap ⁻¹' (dMap '' s)) +
        (2⁻¹ : ℝ≥0∞) * ν (eMap ⁻¹' (dMap '' s)) := by
      rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
        Measure.map_apply hd hds, Measure.map_apply he hds]
      simp only [smul_eq_mul]
    _ = (2⁻¹ : ℝ≥0∞) * ν s := by
      rw [Set.preimage_image_eq s dMap_injective, hcross]
      simp

private lemma eMap_image_mass {ν : Measure ℝ} (hν : IsTwoMapMeasure ν)
    {s : Set ℝ} (hs : IsCompact s) (hsub : s ⊆ Set.Icc 0 (1 / 5)) :
    ν (eMap '' s) = (2⁻¹ : ℝ≥0∞) * ν s := by
  letI : IsProbabilityMeasure ν := hν.1
  have hd : Measurable dMap := by unfold dMap; fun_prop
  have he : Measurable eMap := by unfold eMap; fun_prop
  have hes : MeasurableSet (eMap '' s) := (hs.image (by unfold eMap; fun_prop)).measurableSet
  have hcross : ν (dMap ⁻¹' (eMap '' s)) = 0 := by
    apply measure_mono_null _ (twoMap_support hν)
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le]
    by_contra hxc
    push Not at hxc
    rcases hx with ⟨y, hy, heq⟩
    have hyc := hsub hy
    unfold dMap eMap at heq
    norm_num at hyc hxc ⊢
    nlinarith
  calc
    ν (eMap '' s) = ((2⁻¹ : ℝ≥0∞) • ν.map dMap +
        (2⁻¹ : ℝ≥0∞) • ν.map eMap) (eMap '' s) :=
      congrArg (fun m : Measure ℝ => m (eMap '' s)) hν.2
    _ = (2⁻¹ : ℝ≥0∞) * ν (dMap ⁻¹' (eMap '' s)) +
        (2⁻¹ : ℝ≥0∞) * ν (eMap ⁻¹' (eMap '' s)) := by
      rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
        Measure.map_apply hd hes, Measure.map_apply he hes]
      simp only [smul_eq_mul]
    _ = (2⁻¹ : ℝ≥0∞) * ν s := by
      rw [hcross, Set.preimage_image_eq s eMap_injective]
      simp

private lemma dMap_image_subset {s : Set ℝ} (hsub : s ⊆ Set.Icc 0 (1 / 5)) :
    dMap '' s ⊆ Set.Icc 0 (1 / 5) := by
  rintro _ ⟨x, hx, rfl⟩
  have := hsub hx
  simp only [Set.mem_Icc] at this ⊢
  unfold dMap
  norm_num at this ⊢
  constructor <;> linarith

private lemma eMap_image_subset {s : Set ℝ} (hsub : s ⊆ Set.Icc 0 (1 / 5)) :
    eMap '' s ⊆ Set.Icc 0 (1 / 5) := by
  rintro _ ⟨x, hx, rfl⟩
  have := hsub hx
  simp only [Set.mem_Icc] at this ⊢
  unfold eMap
  norm_num at this ⊢
  constructor <;> linarith

private lemma iterate_image_succ (f : ℝ → ℝ) (n : ℕ) (s : Set ℝ) :
    (f^[n + 1]) '' s = f '' ((f^[n]) '' s) := by
  ext x
  simp only [Set.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨f^[n] y, ⟨y, hy, rfl⟩, ?_⟩
    simpa only [Nat.succ_eq_add_one] using (Function.iterate_succ_apply' f n y).symm
  · rintro ⟨z, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨y, hy, ?_⟩
    simpa only [Nat.succ_eq_add_one] using Function.iterate_succ_apply' f n y

private lemma dMap_iterate_image_subset (n : ℕ) {s : Set ℝ}
    (hsub : s ⊆ Set.Icc 0 (1 / 5)) :
    (dMap^[n]) '' s ⊆ Set.Icc 0 (1 / 5) := by
  induction n with
  | zero => simpa using hsub
  | succ n ih =>
      have himage : (dMap^[n.succ]) '' s = dMap '' ((dMap^[n]) '' s) := by
        simpa only [Nat.succ_eq_add_one] using (iterate_image_succ dMap n s)
      rw [himage]
      exact dMap_image_subset ih

private lemma dMap_iterate_image_mass {ν : Measure ℝ} (hν : IsTwoMapMeasure ν)
    (n : ℕ) {s : Set ℝ} (hs : IsCompact s) (hsub : s ⊆ Set.Icc 0 (1 / 5)) :
    ν ((dMap^[n]) '' s) = (2⁻¹ : ℝ≥0∞) ^ n * ν s := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hc : Continuous (dMap^[n]) := by
        apply Continuous.iterate
        unfold dMap
        fun_prop
      have hcomp : IsCompact ((dMap^[n]) '' s) := hs.image hc
      have hsubn : (dMap^[n]) '' s ⊆ Set.Icc 0 (1 / 5) :=
        dMap_iterate_image_subset n hsub
      rw [iterate_image_succ]
      rw [dMap_image_mass hν hcomp hsubn, ih]
      rw [pow_succ]
      ac_rfl

/-- **FROZEN.**  The mirror measure gives the cell of a valuation word its Collatz weight. -/
theorem mirror_cell_mass {μ : Measure ℝ} (hμ : IsMirrorMeasure μ) (w : List ℕ)
    (hw : ∀ a ∈ w, 1 ≤ a) : μ (cell w) = (2⁻¹ : ℝ≥0∞) ^ w.sum := by
  obtain ⟨ν, hν, rfl⟩ := hμ
  letI : IsProbabilityMeasure ν := hν.1
  have hhcont : Continuous hMap := by unfold hMap; fun_prop
  have hhmeas : Measurable hMap := hhcont.measurable
  have hbasecomp : IsCompact (Set.Icc (0 : ℝ) (1 / 5)) := isCompact_Icc
  have hbase : ν (Set.Icc (0 : ℝ) (1 / 5)) = 1 := by
    have hsupp := twoMap_support hν
    have hadd := measure_add_measure_compl (μ := ν) (measurableSet_Icc :
      MeasurableSet (Set.Icc (0 : ℝ) (1 / 5)))
    rw [hsupp, add_zero, measure_univ] at hadd
    exact hadd
  have hcoord : ∃ s : Set ℝ, IsCompact s ∧ s ⊆ Set.Icc 0 (1 / 5) ∧
      cell w = hMap '' s ∧ ν s = (2⁻¹ : ℝ≥0∞) ^ w.sum := by
    induction w with
    | nil =>
        refine ⟨Set.Icc 0 (1 / 5), hbasecomp, fun _ h => h, ?_, ?_⟩
        · ext x
          simp only [cell, Set.mem_Icc, Set.mem_image]
          constructor
          · intro hx
            refine ⟨3 * x - 1, ?_, ?_⟩
            · constructor <;> nlinarith
            · unfold hMap
              ring
          · rintro ⟨y, hy, rfl⟩
            unfold hMap
            norm_num at hy ⊢
            constructor <;> nlinarith
        · simpa using hbase
    | cons a w ih =>
        have ha : 1 ≤ a := hw a (by simp)
        obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ha
        have hwt : ∀ c ∈ w, 1 ≤ c := by
          intro c hc
          exact hw c (by simp [hc])
        obtain ⟨s, hscomp, hssub, hcell, hmass⟩ := ih hwt
        let s' := (dMap^[b]) '' (eMap '' s)
        have hecomp : IsCompact (eMap '' s) := hscomp.image (by unfold eMap; fun_prop)
        have hesub : eMap '' s ⊆ Set.Icc 0 (1 / 5) := eMap_image_subset hssub
        have hs'comp : IsCompact s' := hecomp.image (by
          apply Continuous.iterate
          unfold dMap
          fun_prop)
        have hs'sub : s' ⊆ Set.Icc 0 (1 / 5) := by
          dsimp [s']
          exact dMap_iterate_image_subset b hesub
        refine ⟨s', hs'comp, hs'sub, ?_, ?_⟩
        · rw [cell, hcell]
          ext x
          simp only [Set.mem_image, s']
          constructor
          · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
            refine ⟨dMap^[b] (eMap z), ⟨eMap z, ⟨z, hz, rfl⟩, rfl⟩, ?_⟩
            have hg := gMap_eq b (hMap z)
            rw [show dMap (hMap z) = eMap z by unfold dMap eMap hMap; ring] at hg
            simpa [Nat.add_comm] using hg.symm
          · rintro ⟨q, ⟨r, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
            refine ⟨hMap z, ⟨z, hz, rfl⟩, ?_⟩
            have hg := gMap_eq b (hMap z)
            rw [show dMap (hMap z) = eMap z by unfold dMap eMap hMap; ring] at hg
            simpa [Nat.add_comm] using hg
        · dsimp [s']
          rw [dMap_iterate_image_mass hν b hecomp hesub, eMap_image_mass hν hscomp hssub,
            hmass]
          rw [show 1 + b = b + 1 by omega, pow_add, pow_succ]
          ac_rfl
  obtain ⟨s, hscomp, -, hcell, hmass⟩ := hcoord
  rw [hcell, Measure.map_apply hhmeas (hscomp.image hhcont).measurableSet,
    Set.preimage_image_eq s hMap_injective, hmass]

/-- **FROZEN.**  The mirror of a sequence lies in the cell of each of its prefixes. -/
theorem mirror_mem_cell_prefix (a : ℕ → ℕ) (ha : ∀ i, 1 ≤ a i) (k : ℕ) :
    mirror a ∈ cell (List.ofFn fun i : Fin k => a i) := by
  induction k generalizing a with
  | zero =>
      simp only [List.ofFn_zero, cell, Set.mem_Icc]
      exact ⟨mirror_ge_one_third a, mirror_le_two_fifths a ha⟩
  | succ k ih =>
      rw [List.ofFn_succ]
      simp only [cell, Set.mem_image]
      refine ⟨mirror (fun i => a (i + 1)), ?_, ?_⟩
      · simpa using ih (a := fun i => a (i + 1)) (fun i => ha (i + 1))
      · unfold gMap
        have hs := mirror_shift a
        rw [hs]
        field_simp
        simp only [Fin.val_zero]
        ring

/-! ### The Collatz side: valuation words are geometric -/

private lemma valLen_eq_sum_add_one (w : List ℕ) : valLen w = w.sum + 1 := by
  induction w with
  | nil => simp [valLen]
  | cons a w ih => simp [valLen, ih, add_assoc]

private lemma psum_eq_list_sum_of_vals {N : ℕ} {w : List ℕ}
    (hvals : ∀ i (hi : i < w.length), vals N i = w[i]) :
    psum (vals N) w.length = w.sum := by
  calc
    psum (vals N) w.length = ∑ i : Fin w.length, vals N i := by
      rw [psum, Fin.sum_univ_eq_sum_range]
    _ = ∑ i : Fin w.length, w[i] := by
      apply Finset.sum_congr rfl
      intro i _
      exact hvals i i.isLt
    _ = w.sum := by rw [← List.sum_ofFn]; simp

private lemma syrConst_congr_prefix {a b : ℕ → ℕ} {n : ℕ}
    (h : ∀ i, i < n → a i = b i) : syrConst a n = syrConst b n := by
  induction n with
  | zero => simp [syrConst]
  | succ n ih =>
      simp only [syrConst]
      rw [ih (fun i hi => h i (by omega))]
      congr 1
      congr 1
      unfold psum
      apply Finset.sum_congr rfl
      intro i hi
      exact h i (by simp only [Finset.mem_range] at hi; omega)

private lemma vals_prefix_modEq {N M k : ℕ} (hN : Odd N) (hM : Odd M)
    (hvals : ∀ i, i < k → vals N i = vals M i) :
    N ≡ M [MOD 2 ^ (psum (vals N) k + 1)] := by
  have hsum : psum (vals N) k = psum (vals M) k := by
    unfold psum
    apply Finset.sum_congr rfl
    intro i hi
    exact hvals i (by simpa using hi)
  have hconst : syrConst (vals N) k = syrConst (vals M) k :=
    syrConst_congr_prefix hvals
  have hidN := syr_iterate_identity N k
  have hidM := syr_iterate_identity M k
  rw [← hsum, ← hconst] at hidM
  let A := psum (vals N) k
  have hoddN : Odd (syr^[k] N) := odd_iterate_syr N k hN
  have hoddM : Odd (syr^[k] M) := odd_iterate_syr M k hM
  have hmulN : 2 ^ A * syr^[k] N ≡ 2 ^ A [MOD 2 ^ (A + 1)] := by
    have ho : syr^[k] N ≡ 1 [MOD 2] := by
      show syr^[k] N % 2 = 1 % 2
      simpa using Nat.odd_iff.mp hoddN
    simpa [pow_succ, mul_assoc] using ho.mul_left' (2 ^ A)
  have hmulM : 2 ^ A * syr^[k] M ≡ 2 ^ A [MOD 2 ^ (A + 1)] := by
    have ho : syr^[k] M ≡ 1 [MOD 2] := by
      show syr^[k] M % 2 = 1 % 2
      simpa using Nat.odd_iff.mp hoddM
    simpa [pow_succ, mul_assoc] using ho.mul_left' (2 ^ A)
  have hsums : 3 ^ k * N + syrConst (vals N) k ≡
      3 ^ k * M + syrConst (vals N) k [MOD 2 ^ (A + 1)] := by
    rw [← hidN, ← hidM]
    exact hmulN.trans hmulM.symm
  have hmod : 3 ^ k * N ≡ 3 ^ k * M [MOD 2 ^ (A + 1)] :=
    Nat.ModEq.add_right_cancel' _ hsums
  have hcop : Nat.gcd (2 ^ (A + 1)) (3 ^ k) = 1 :=
    Nat.Coprime.pow _ _ (by decide : Nat.Coprime 2 3)
  exact Nat.ModEq.cancel_left_of_coprime hcop hmod

private lemma scWord_mod_two_pow (N j : ℕ) :
    scWord (N % 2 ^ (j + 1)) j = scWord N j := by
  have h := scWord_add_mul_two_pow_succ (N % 2 ^ (j + 1)) (N / 2 ^ (j + 1)) j
  calc
    scWord (N % 2 ^ (j + 1)) j =
        scWord (N % 2 ^ (j + 1) + (N / 2 ^ (j + 1)) * 2 ^ (j + 1)) j := h.symm
    _ = scWord N j := by
      rw [mul_comm (N / 2 ^ (j + 1)), Nat.mod_add_div]

/-- **FROZEN (Terras).**  Exactly `2^(K - 1 - sum w)` odd `N < 2^K` start with the valuation
word `w`. -/
theorem card_odd_vals_prefix (w : List ℕ) (hw : ∀ a ∈ w, 1 ≤ a) (K : ℕ)
    (hK : w.sum + 1 ≤ K) :
    ((Finset.range (2 ^ K)).filter fun N : ℕ =>
        Odd N ∧ ∀ i (hi : i < w.length), vals N i = w[i]).card = 2 ^ (K - 1 - w.sum) := by
  let L := valLen w
  let R := prefixInt (valWord w) L
  have hL : L = w.sum + 1 := by simp [L, valLen_eq_sum_add_one]
  have hLpos : 0 < L := by simp [hL]
  have hRlt : R < 2 ^ L := prefixInt_lt (valWord w) L
  have hRreal : ∀ j, j < L → scWord R j = valWord w j := by
    intro j hj
    exact prefixInt_realizes (valWord w) hj
  have hRodd : Odd R := by
    have hzero := hRreal 0 hLpos
    rw [valWord_zero w hw] at hzero
    unfold scWord at hzero
    simp at hzero
    change decide (R % 2 = 1) = true at hzero
    exact Nat.odd_iff.mpr (of_decide_eq_true hzero)
  have hRvals : ∀ i (hi : i < w.length), vals R i = w[i] := by
    apply vals_of_valWord w hw R hRodd
    intro j hj
    exact hRreal j hj
  have hiff (N : ℕ) :
      (Odd N ∧ ∀ i (hi : i < w.length), vals N i = w[i]) ↔
        N ≡ R [MOD 2 ^ L] := by
    constructor
    · rintro ⟨hNodd, hNvals⟩
      have hmod := vals_prefix_modEq hNodd hRodd
        (fun i hi => (hNvals i hi).trans (hRvals i hi).symm)
      have hsum := psum_eq_list_sum_of_vals hNvals
      simpa [hL, hsum] using hmod
    · intro hmod
      have hNreal : ∀ j, j < L → scWord N j = valWord w j := by
        intro j hj
        have hsmall := hmod.of_dvd (pow_dvd_pow 2 (show j + 1 ≤ L by omega))
        change N % 2 ^ (j + 1) = R % 2 ^ (j + 1) at hsmall
        calc
          scWord N j = scWord (N % 2 ^ (j + 1)) j := (scWord_mod_two_pow N j).symm
          _ = scWord (R % 2 ^ (j + 1)) j := by rw [hsmall]
          _ = scWord R j := scWord_mod_two_pow R j
          _ = valWord w j := hRreal j hj
      have hNodd : Odd N := by
        have hzero := hNreal 0 hLpos
        rw [valWord_zero w hw] at hzero
        unfold scWord at hzero
        simp at hzero
        change decide (N % 2 = 1) = true at hzero
        exact Nat.odd_iff.mpr (of_decide_eq_true hzero)
      exact ⟨hNodd, vals_of_valWord w hw N hNodd hNreal⟩
  have hfilter :
      (Finset.range (2 ^ K)).filter (fun N : ℕ =>
          Odd N ∧ ∀ i (hi : i < w.length), vals N i = w[i]) =
        (Finset.range (2 ^ K)).filter (fun N : ℕ => N ≡ R [MOD 2 ^ L]) := by
    ext N
    simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
    exact fun _ => hiff N
  rw [hfilter]
  have hcount := Nat.count_modEq_card (b := 2 ^ K) (r := 2 ^ L) (by positivity) R
  rw [Nat.count_eq_card_filter_range] at hcount
  have hLK : L ≤ K := by omega
  have hpow : 2 ^ K = 2 ^ L * 2 ^ (K - L) := by
    rw [← pow_add, Nat.add_sub_of_le hLK]
  have hdiv : 2 ^ K / 2 ^ L = 2 ^ (K - L) := by
    rw [hpow, mul_comm, Nat.mul_div_left _ (by positivity)]
  have hmodzero : 2 ^ K % 2 ^ L = 0 := Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 hLK)
  rw [hdiv, hmodzero] at hcount
  simp only [Nat.not_lt_zero, if_false, add_zero] at hcount
  have hexp : K - L = K - 1 - w.sum := by omega
  simpa [hexp] using hcount

/-! ### Finite-prefix approximation -/

private lemma cell_compact (w : List ℕ) : IsCompact (cell w) := by
  induction w with
  | nil => exact isCompact_Icc
  | cons a w ih =>
      exact ih.image (by unfold gMap; fun_prop)

private lemma cell_diameter (w : List ℕ) (hw : ∀ a ∈ w, 1 ≤ a)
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
        (x' - y') / (3 * 2 ^ a) by ring, abs_div, abs_of_pos (by positivity : 0 < (3:ℝ) * 2^a)]
      have hp : (2 : ℝ) ≤ 2 ^ a := by
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) ha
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

private lemma gMap_image_disjoint {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≠ b)
    {s t : Set ℝ} (hs : s ⊆ Set.Icc (1/3) (2/5)) (ht : t ⊆ Set.Icc (1/3) (2/5)) :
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
    have hcpos : 0 < (2 : ℝ)^c := by positivity
    have hdpos : 0 < (2 : ℝ)^d := by positivity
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

private lemma cell_subset_base (w : List ℕ) (hw : ∀ a ∈ w, 1 ≤ a) :
    cell w ⊆ Set.Icc (1/3) (2/5) := by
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
        have hpa : 0 < (2 : ℝ)^a := by positivity
        calc
          1 / 3 + x / (3 * 2 ^ a) ≤ 1 / 3 + (2/5) / (3 * 2 ^ a) := by
            gcongr
            exact hx'.2
          _ ≤ 2 / 5 := by
            field_simp
            nlinarith

private lemma cell_disjoint {w z : List ℕ} (hlen : w.length = z.length)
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
            intro c hc; exact hw c (by simp [hc])
          have hzt : ∀ c ∈ z, 1 ≤ c := by
            intro c hc; exact hz c (by simp [hc])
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
            exact gMap_image_disjoint ha hb hab (cell_subset_base w hwt)
              (cell_subset_base z hzt)

private def boundedWord {n M : ℕ} (w : Fin n → Fin M) : List ℕ :=
  List.ofFn fun i => (w i : ℕ) + 1

private lemma boundedWord_length {n M : ℕ} (w : Fin n → Fin M) :
    (boundedWord w).length = n := by simp [boundedWord]

private lemma boundedWord_pos {n M : ℕ} (w : Fin n → Fin M) :
    ∀ a ∈ boundedWord w, 1 ≤ a := by
  intro a ha
  simp only [boundedWord, List.mem_ofFn] at ha
  obtain ⟨i, rfl⟩ := ha
  omega

private lemma boundedWord_injective {n M : ℕ} : Function.Injective (@boundedWord n M) := by
  intro w z h
  have hf : (fun i : Fin n => (w i : ℕ) + 1) = fun i => (z i : ℕ) + 1 :=
    List.ofFn_injective h
  funext i
  exact Fin.ext (Nat.add_right_cancel (congrFun hf i))

private lemma bounded_cells_pairwise (n M : ℕ) :
    (Set.univ : Set (Fin n → Fin M)).PairwiseDisjoint
      (fun w => cell (boundedWord w)) := by
  intro w _ z _ hwz
  exact cell_disjoint
    (by simp [boundedWord]) (boundedWord_pos w) (boundedWord_pos z)
    (fun h => hwz (boundedWord_injective h))

private lemma bounded_weight_sum (n M : ℕ) :
    ∑ w : Fin n → Fin M, (1 / 2 : ℝ) ^ (boundedWord w).sum =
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
      _ = (∑ i ∈ Finset.range M, (1 / 2 : ℝ) ^ i) * (1 - (1 / 2 : ℝ)) := by
        ring
      _ = 1 - (1 / 2 : ℝ) ^ M := geom_sum_mul_neg _ _
  calc
    ∑ w : Fin n → Fin M, (1 / 2 : ℝ) ^ (boundedWord w).sum =
        ∑ w : Fin n → Fin M, ∏ i : Fin n, (1 / 2 : ℝ) ^ ((w i : ℕ) + 1) := by
      apply Finset.sum_congr rfl
      intro w hw
      rw [boundedWord, List.sum_ofFn]
      exact (Finset.prod_pow_eq_pow_sum Finset.univ
        (fun i : Fin n => (w i : ℕ) + 1) (1 / 2 : ℝ)).symm
    _ = ∏ _i : Fin n, ∑ a : Fin M, (1 / 2 : ℝ) ^ ((a : ℕ) + 1) :=
      (Fintype.prod_sum
        (fun (_i : Fin n) (a : Fin M) => (1 / 2 : ℝ) ^ ((a : ℕ) + 1))).symm
    _ = ∏ _i : Fin n, (1 - (1 / 2 : ℝ) ^ M) := by simp only [hsingle]
    _ = (1 - (1 / 2 : ℝ) ^ M) ^ n := by simp

private def boundedSeq {n M : ℕ} (w : Fin n → Fin M) (i : ℕ) : ℕ :=
  if hi : i < n then (w ⟨i, hi⟩ : ℕ) + 1 else 1

private noncomputable def boundedRep {n M : ℕ} (w : Fin n → Fin M) : ℝ :=
  mirror (boundedSeq w)

private lemma boundedSeq_pos {n M : ℕ} (w : Fin n → Fin M) (i : ℕ) :
    1 ≤ boundedSeq w i := by
  simp only [boundedSeq]
  split_ifs <;> omega

private lemma boundedSeq_prefix {n M : ℕ} (w : Fin n → Fin M) (i : ℕ) (hi : i < n) :
    boundedSeq w i = (w ⟨i, hi⟩ : ℕ) + 1 := by
  simp [boundedSeq, hi]

private lemma boundedRep_mem_cell {n M : ℕ} (w : Fin n → Fin M) :
    boundedRep w ∈ cell (boundedWord w) := by
  have h := mirror_mem_cell_prefix (boundedSeq w) (boundedSeq_pos w) n
  unfold boundedRep
  convert h using 1
  congr 2
  unfold boundedWord
  rw [List.ofFn_inj]
  funext i
  simp [boundedSeq, boundedWord]

private lemma boundedWord_sum_le {n M : ℕ} (w : Fin n → Fin M) :
    (boundedWord w).sum ≤ n * M := by
  rw [boundedWord, List.sum_ofFn]
  calc
    ∑ i : Fin n, ((w i : ℕ) + 1) ≤ ∑ _i : Fin n, M := by
      apply Finset.sum_le_sum
      intro i hi
      omega
    _ = n * M := by simp

private def prefixClass {n M : ℕ} (K : ℕ) (w : Fin n → Fin M) : Finset ℕ :=
  (Finset.range (2 ^ K)).filter fun N : ℕ =>
    Odd N ∧ ∀ i (hi : i < n), vals N i = (w ⟨i, hi⟩ : ℕ) + 1

private lemma prefixClass_card {n M K : ℕ} (w : Fin n → Fin M)
    (hK : n * M + 1 ≤ K) :
    (prefixClass K w).card = 2 ^ (K - 1 - (boundedWord w).sum) := by
  have h := card_odd_vals_prefix (boundedWord w) (boundedWord_pos w) K (by
    have := boundedWord_sum_le w
    omega)
  simpa [prefixClass, boundedWord] using h

private lemma prefixClass_ratio {n M K : ℕ} (w : Fin n → Fin M)
    (hK : n * M + 1 ≤ K) :
    ((prefixClass K w).card : ℝ) / 2 ^ (K - 1) =
      (1 / 2 : ℝ) ^ (boundedWord w).sum := by
  rw [prefixClass_card w hK]
  push_cast
  have hsum : (boundedWord w).sum ≤ K - 1 := by
    have := boundedWord_sum_le w
    omega
  have hden : (2 : ℝ) ^ (K - 1) =
      2 ^ (K - 1 - (boundedWord w).sum) * 2 ^ (boundedWord w).sum := by
    rw [← pow_add]
    congr 1
    omega
  rw [hden, one_div_pow]
  field_simp

private lemma prefixClass_pairwise (n M K : ℕ) :
    (Set.univ : Set (Fin n → Fin M)).PairwiseDisjoint (prefixClass K) := by
  intro w _ z _ hwz
  change Disjoint (prefixClass K w) (prefixClass K z)
  rw [Finset.disjoint_left]
  intro N hNw hNz
  simp only [prefixClass, Finset.mem_filter, Finset.mem_range] at hNw hNz
  apply hwz
  apply boundedWord_injective
  apply List.ext_getElem (by simp [boundedWord])
  intro i hiw hiz
  simp only [boundedWord, List.getElem_ofFn]
  have hi : i < n := by simpa [boundedWord] using hiw
  have heq := (hNw.2.2 i hi).symm.trans (hNz.2.2 i hi)
  omega

private lemma mirrorNat_close_boundedRep {n M K N : ℕ} {w : Fin n → Fin M}
    (hN : N ∈ prefixClass K w) :
    |mirrorNat N - boundedRep w| ≤ 1 / 3 ^ (n + 1) := by
  unfold mirrorNat boundedRep
  apply mirror_close n
  intro i hi
  have hp := (Finset.mem_filter.mp hN).2.2 i hi
  exact hp.trans (boundedSeq_prefix w i hi).symm

private def oddSample (K : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ K)).filter Odd

private def prefixUnion (n M K : ℕ) : Finset ℕ :=
  Finset.univ.biUnion (@prefixClass n M K)

private lemma oddSample_card {K : ℕ} (hK : 1 ≤ K) :
    (oddSample K).card = 2 ^ (K - 1) := by
  have h := card_odd_vals_prefix ([] : List ℕ) (by simp) K (by simp [hK])
  simpa [oddSample] using h

private lemma prefixUnion_subset_oddSample (n M K : ℕ) :
    prefixUnion n M K ⊆ oddSample K := by
  intro N hN
  simp only [prefixUnion, Finset.mem_biUnion, Finset.mem_univ, true_and] at hN
  obtain ⟨w, hw⟩ := hN
  simp only [prefixClass, Finset.mem_filter, oddSample] at hw ⊢
  exact ⟨hw.1, hw.2.1⟩

private lemma prefixUnion_card {n M K : ℕ} :
    (prefixUnion n M K).card =
      ∑ w : Fin n → Fin M, (prefixClass K w).card := by
  unfold prefixUnion
  apply Finset.card_biUnion
  simpa only [Finset.coe_univ] using prefixClass_pairwise n M K

private lemma prefixUnion_ratio {n M K : ℕ} (hK : n * M + 1 ≤ K) :
    ((prefixUnion n M K).card : ℝ) / 2 ^ (K - 1) =
      (1 - (1 / 2 : ℝ) ^ M) ^ n := by
  rw [prefixUnion_card]
  push_cast
  rw [Finset.sum_div]
  calc
    ∑ w : Fin n → Fin M, ((prefixClass K w).card : ℝ) / 2 ^ (K - 1) =
        ∑ w : Fin n → Fin M, (1 / 2 : ℝ) ^ (boundedWord w).sum := by
      apply Finset.sum_congr rfl
      intro w hw
      exact prefixClass_ratio w hK
    _ = (1 - (1 / 2 : ℝ) ^ M) ^ n := bounded_weight_sum n M

private lemma prefixBad_ratio {n M K : ℕ} (hK : n * M + 1 ≤ K) :
    (((oddSample K) \ (prefixUnion n M K)).card : ℝ) / 2 ^ (K - 1) =
      1 - (1 - (1 / 2 : ℝ) ^ M) ^ n := by
  rw [Finset.card_sdiff_of_subset (prefixUnion_subset_oddSample n M K)]
  have hK1 : 1 ≤ K := by omega
  have hcard : (prefixUnion n M K).card ≤ 2 ^ (K - 1) := by
    rw [← oddSample_card hK1]
    exact Finset.card_le_card (prefixUnion_subset_oddSample n M K)
  rw [oddSample_card hK1]
  rw [Nat.cast_sub hcard]
  push_cast
  have hden : (0 : ℝ) < 2 ^ (K - 1) := by positivity
  rw [sub_div, div_self hden.ne', prefixUnion_ratio hK]

private noncomputable def sampleFn (c : ℝ) (g : C(AddCircle (1 : ℝ), ℝ)) (N : ℕ) : ℝ :=
  g (((c * mirrorNat N : ℝ) : AddCircle (1 : ℝ)))

private noncomputable def mirrorFn (c : ℝ) (g : C(AddCircle (1 : ℝ), ℝ)) (x : ℝ) : ℝ :=
  g (((c * x : ℝ) : AddCircle (1 : ℝ)))

private noncomputable def repFn {n M : ℕ} (c : ℝ) (g : C(AddCircle (1 : ℝ), ℝ))
    (w : Fin n → Fin M) : ℝ :=
  g (((c * boundedRep w : ℝ) : AddCircle (1 : ℝ)))

private noncomputable def empiricalMean (c : ℝ) (g : C(AddCircle (1 : ℝ), ℝ)) (K : ℕ) : ℝ :=
  (∑ N ∈ oddSample K, sampleFn c g N) / 2 ^ (K - 1)

private noncomputable def prefixMean (n M : ℕ) (c : ℝ)
    (g : C(AddCircle (1 : ℝ), ℝ)) : ℝ :=
  ∑ w : Fin n → Fin M,
    (1 / 2 : ℝ) ^ (boundedWord w).sum * repFn c g w

private lemma cell_mass_real {μ : Measure ℝ} (hμ : IsMirrorMeasure μ) (w : List ℕ)
    (hw : ∀ a ∈ w, 1 ≤ a) :
    μ.real (cell w) = (1 / 2 : ℝ) ^ w.sum := by
  rw [measureReal_def, mirror_cell_mass hμ w hw, ENNReal.toReal_pow]
  norm_num [one_div]

private noncomputable def boundedCellUnion (n M : ℕ) : Set ℝ :=
  ⋃ w ∈ (Finset.univ : Finset (Fin n → Fin M)), cell (boundedWord w)

private lemma boundedCellUnion_measurable (n M : ℕ) :
    MeasurableSet (boundedCellUnion n M) := by
  unfold boundedCellUnion
  apply Finset.measurableSet_biUnion
  intro w hw
  exact (cell_compact (boundedWord w)).measurableSet

private lemma boundedCellUnion_mass {μ : Measure ℝ} (hμ : IsMirrorMeasure μ) (n M : ℕ) :
    μ.real (boundedCellUnion n M) = (1 - (1 / 2 : ℝ) ^ M) ^ n := by
  unfold boundedCellUnion
  have hdis : (↑(Finset.univ : Finset (Fin n → Fin M)) :
      Set (Fin n → Fin M)).PairwiseDisjoint (fun w => cell (boundedWord w)) := by
    simpa only [Finset.coe_univ] using bounded_cells_pairwise n M
  have hmeas : ∀ w ∈ (Finset.univ : Finset (Fin n → Fin M)),
      MeasurableSet (cell (boundedWord w)) := by
    intro w hw
    exact (cell_compact (boundedWord w)).measurableSet
  rw [measureReal_biUnion_finset hdis hmeas (fun w _ => by
    rw [mirror_cell_mass hμ (boundedWord w) (boundedWord_pos w)]
    finiteness)]
  simp_rw [cell_mass_real hμ (boundedWord _) (boundedWord_pos _)]
  exact bounded_weight_sum n M

private lemma empiricalMean_prefix_bound {n M K : ℕ} {c η : ℝ}
    {g : C(AddCircle (1 : ℝ), ℝ)} (hK : n * M + 1 ≤ K) (hη : 0 ≤ η)
    (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1)
    (hclose : ∀ (w : Fin n → Fin M) (N : ℕ), N ∈ prefixClass K w →
      |sampleFn c g N - repFn c g w| ≤ η) :
    |empiricalMean c g K - prefixMean n M c g| ≤
      η + (1 - (1 - (1 / 2 : ℝ) ^ M) ^ n) := by
  let G := prefixUnion n M K
  let O := oddSample K
  let B := O \ G
  let d : ℝ := 2 ^ (K - 1)
  let F : ℕ → ℝ := sampleFn c g
  let R : (Fin n → Fin M) → ℝ := repFn c g
  have hGO : G ⊆ O := prefixUnion_subset_oddSample n M K
  have hpair : (↑(Finset.univ : Finset (Fin n → Fin M)) :
      Set (Fin n → Fin M)).PairwiseDisjoint
      (@prefixClass n M K) := by
    simpa only [Finset.coe_univ] using prefixClass_pairwise n M K
  have hsumG : ∑ N ∈ G, F N =
      ∑ w : Fin n → Fin M, ∑ N ∈ prefixClass K w, F N := by
    dsimp [G]
    exact Finset.sum_biUnion hpair
  have hsumO : ∑ N ∈ O, F N = (∑ N ∈ G, F N) + ∑ N ∈ B, F N := by
    rw [← Finset.sum_union Finset.disjoint_sdiff]
    rw [Finset.union_sdiff_of_subset hGO]
  have hprefix : prefixMean n M c g =
      (∑ w : Fin n → Fin M, ((prefixClass K w).card : ℝ) * R w) / d := by
    unfold prefixMean
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro w hw
    rw [← prefixClass_ratio w hK]
    dsimp [R, d]
    ring
  have hgoodEq :
      (∑ N ∈ G, F N) -
          ∑ w : Fin n → Fin M, ((prefixClass K w).card : ℝ) * R w =
        ∑ w : Fin n → Fin M, ∑ N ∈ prefixClass K w, (F N - R w) := by
    rw [hsumG, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro w hw
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hgoodBound :
      |(∑ N ∈ G, F N) -
          ∑ w : Fin n → Fin M, ((prefixClass K w).card : ℝ) * R w| ≤
        (G.card : ℝ) * η := by
    rw [hgoodEq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      ∑ w : Fin n → Fin M, |∑ N ∈ prefixClass K w, (F N - R w)| ≤
          ∑ w : Fin n → Fin M, ∑ N ∈ prefixClass K w, |F N - R w| := by
        apply Finset.sum_le_sum
        intro w hw
        exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ w : Fin n → Fin M, ∑ _N ∈ prefixClass K w, η := by
        apply Finset.sum_le_sum
        intro w hw
        apply Finset.sum_le_sum
        intro N hN
        exact hclose w N hN
      _ = (G.card : ℝ) * η := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        rw [← Finset.sum_mul, ← Nat.cast_sum, ← prefixUnion_card]
  have hGcard : (G.card : ℝ) ≤ d := by
    have hc := Finset.card_le_card hGO
    have hK1 : 1 ≤ K := by omega
    rw [oddSample_card hK1] at hc
    dsimp [d]
    exact_mod_cast hc
  have hdpos : 0 < d := by dsimp [d]; positivity
  have hgoodDiv :
      |((∑ N ∈ G, F N) -
          ∑ w : Fin n → Fin M, ((prefixClass K w).card : ℝ) * R w) / d| ≤ η := by
    rw [abs_div, abs_of_pos hdpos]
    calc
      |(∑ N ∈ G, F N) -
          ∑ w : Fin n → Fin M, ((prefixClass K w).card : ℝ) * R w| / d ≤
          ((G.card : ℝ) * η) / d := div_le_div_of_nonneg_right hgoodBound hdpos.le
      _ ≤ (d * η) / d := by
        gcongr
      _ = η := by field_simp
  have hbadNonneg : 0 ≤ ∑ N ∈ B, F N := by
    apply Finset.sum_nonneg
    intro N hN
    exact hg0 _
  have hbadBound : |∑ N ∈ B, F N| ≤ (B.card : ℝ) := by
    rw [abs_of_nonneg hbadNonneg]
    calc
      ∑ N ∈ B, F N ≤ ∑ _N ∈ B, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro N hN
        exact hg1 _
      _ = (B.card : ℝ) := by simp
  have hbadDiv : |(∑ N ∈ B, F N) / d| ≤
      1 - (1 - (1 / 2 : ℝ) ^ M) ^ n := by
    rw [abs_div, abs_of_pos hdpos]
    calc
      |∑ N ∈ B, F N| / d ≤ (B.card : ℝ) / d :=
        div_le_div_of_nonneg_right hbadBound hdpos.le
      _ = 1 - (1 - (1 / 2 : ℝ) ^ M) ^ n := by
        simpa [B, O, G, d] using prefixBad_ratio hK
  have hmain : empiricalMean c g K - prefixMean n M c g =
      (((∑ N ∈ G, F N) -
          ∑ w : Fin n → Fin M, ((prefixClass K w).card : ℝ) * R w) / d) +
        (∑ N ∈ B, F N) / d := by
    rw [empiricalMean, hprefix]
    dsimp [F, O, d] at hsumO ⊢
    rw [hsumO]
    ring
  rw [hmain]
  exact (abs_add_le _ _).trans (add_le_add hgoodDiv hbadDiv)

private lemma integral_prefixMean_bound {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : IsMirrorMeasure μ) {n M : ℕ} {c η : ℝ}
    {g : C(AddCircle (1 : ℝ), ℝ)} (hη : 0 ≤ η)
    (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1)
    (hclose : ∀ (w : Fin n → Fin M) (x : ℝ), x ∈ cell (boundedWord w) →
      |mirrorFn c g x - repFn c g w| ≤ η) :
    |(∫ x, mirrorFn c g x ∂μ) - prefixMean n M c g| ≤
      η + (1 - (1 - (1 / 2 : ℝ) ^ M) ^ n) := by
  let U := boundedCellUnion n M
  let f : ℝ → ℝ := mirrorFn c g
  let R : (Fin n → Fin M) → ℝ := repFn c g
  have hfcont : Continuous f := by
    dsimp [f, mirrorFn]
    exact g.continuous.comp
      ((AddCircle.continuous_mk' 1).comp (continuous_const.mul continuous_id))
  have hf0 (x : ℝ) : 0 ≤ f x := by
    dsimp [f, mirrorFn]
    exact hg0 _
  have hf1 (x : ℝ) : f x ≤ 1 := by
    dsimp [f, mirrorFn]
    exact hg1 _
  have hfint : Integrable f μ := by
    apply (integrable_const (1 : ℝ)).mono' hfcont.aestronglyMeasurable
    exact ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf0 x)]
      exact hf1 x
  have hUmeas : MeasurableSet U := boundedCellUnion_measurable n M
  have hpair : (↑(Finset.univ : Finset (Fin n → Fin M)) :
      Set (Fin n → Fin M)).PairwiseDisjoint
      (fun w => cell (boundedWord w)) := by
    simpa only [Finset.coe_univ] using bounded_cells_pairwise n M
  have hsumU : ∫ x in U, f x ∂μ =
      ∑ w : Fin n → Fin M, ∫ x in cell (boundedWord w), f x ∂μ := by
    dsimp [U, boundedCellUnion]
    rw [integral_biUnion_finset]
    · intro w hw
      exact (cell_compact (boundedWord w)).measurableSet
    · exact hpair
    · intro w hw
      exact hfint.integrableOn
  have hprefix : prefixMean n M c g =
      ∑ w : Fin n → Fin M, μ.real (cell (boundedWord w)) * R w := by
    unfold prefixMean
    apply Finset.sum_congr rfl
    intro w hw
    rw [cell_mass_real hμ (boundedWord w) (boundedWord_pos w)]
  have hcellEq (w : Fin n → Fin M) :
      (∫ x in cell (boundedWord w), f x ∂μ) -
          μ.real (cell (boundedWord w)) * R w =
        ∫ x in cell (boundedWord w), (f x - R w) ∂μ := by
    rw [integral_sub hfint.integrableOn (integrable_const (R w)).integrableOn,
      setIntegral_const, smul_eq_mul]
  have hcellBound (w : Fin n → Fin M) :
      |(∫ x in cell (boundedWord w), f x ∂μ) -
          μ.real (cell (boundedWord w)) * R w| ≤
        η * μ.real (cell (boundedWord w)) := by
    rw [hcellEq]
    change ‖∫ x in cell (boundedWord w), (f x - R w) ∂μ‖ ≤ _
    apply norm_setIntegral_le_of_norm_le_const (measure_lt_top μ _)
    intro x hx
    rw [Real.norm_eq_abs]
    exact hclose w x hx
  have hgoodEq :
      (∫ x in U, f x ∂μ) - prefixMean n M c g =
        ∑ w : Fin n → Fin M,
          ((∫ x in cell (boundedWord w), f x ∂μ) -
            μ.real (cell (boundedWord w)) * R w) := by
    rw [hsumU, hprefix, Finset.sum_sub_distrib]
  have hgoodBound : |(∫ x in U, f x ∂μ) - prefixMean n M c g| ≤ η := by
    rw [hgoodEq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      ∑ w : Fin n → Fin M,
          |(∫ x in cell (boundedWord w), f x ∂μ) -
            μ.real (cell (boundedWord w)) * R w| ≤
          ∑ w : Fin n → Fin M, η * μ.real (cell (boundedWord w)) := by
        apply Finset.sum_le_sum
        intro w hw
        exact hcellBound w
      _ = η * μ.real U := by
        rw [← Finset.mul_sum]
        congr 1
        symm
        dsimp [U, boundedCellUnion]
        exact measureReal_biUnion_finset hpair
          (fun w _ => (cell_compact (boundedWord w)).measurableSet)
      _ ≤ η := by
        have hmass : μ.real U ≤ 1 := by
          rw [← probReal_univ (μ := μ)]
          exact measureReal_mono (Set.subset_univ U) (measure_ne_top μ _)
        nlinarith
  have hbadBound : |(∫ x, f x ∂μ) - ∫ x in U, f x ∂μ| ≤
      1 - (1 - (1 / 2 : ℝ) ^ M) ^ n := by
    have hnorm : ∀ᵐ x ∂μ, ‖f x‖ ≤ (1 : ℝ) := ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf0 x)]
      exact hf1 x
    have h := norm_integral_sub_setIntegral_le hnorm hUmeas hfint
    rw [Real.norm_eq_abs, probReal_compl_eq_one_sub hUmeas,
      boundedCellUnion_mass hμ n M, mul_one] at h
    exact h
  calc
    |(∫ x, mirrorFn c g x ∂μ) - prefixMean n M c g| =
        |((∫ x, f x ∂μ) - ∫ x in U, f x ∂μ) +
          ((∫ x in U, f x ∂μ) - prefixMean n M c g)| := by
      dsimp [f]
      congr 1
      ring
    _ ≤ |(∫ x, f x ∂μ) - ∫ x in U, f x ∂μ| +
        |(∫ x in U, f x ∂μ) - prefixMean n M c g| := abs_add_le _ _
    _ ≤ (1 - (1 - (1 / 2 : ℝ) ^ M) ^ n) + η := add_le_add hbadBound hgoodBound
    _ = η + (1 - (1 - (1 / 2 : ℝ) ^ M) ^ n) := by ring

private theorem empiricalMean_tendsto {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : IsMirrorMeasure μ) (c : ℝ) (g : C(AddCircle (1 : ℝ), ℝ))
    (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1) :
    Tendsto (empiricalMean c g) atTop
      (𝓝 (∫ x, mirrorFn c g x ∂μ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let η : ℝ := ε / 8
  have hη : 0 < η := by dsimp [η]; linarith
  let f : ℝ → ℝ := mirrorFn c g
  have hfcont : Continuous f := by
    dsimp [f, mirrorFn]
    exact g.continuous.comp
      ((AddCircle.continuous_mk' 1).comp (continuous_const.mul continuous_id))
  have huc0 : UniformContinuousOn f (Set.Icc (1 / 3 : ℝ) (2 / 5)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hfcont.continuousOn
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff_le.1 huc0 η hη
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  have hn3 : (n : ℝ) < 3 ^ n := by
    exact_mod_cast Nat.lt_pow_self (by norm_num : 1 < 3)
  have hsmall : (1 : ℝ) / 3 ^ (n + 1) ≤ δ := by
    rw [div_lt_iff₀ hδ] at hn
    rw [div_le_iff₀ (by positivity)]
    rw [pow_succ]
    nlinarith
  obtain ⟨M, hM⟩ := exists_nat_gt ((n : ℝ) / η)
  have hM2 : (M : ℝ) < 2 ^ M := by exact_mod_cast Nat.lt_two_pow_self
  have hgeomSmall : (n : ℝ) * (1 / 2 : ℝ) ^ M < η := by
    rw [div_lt_iff₀ hη] at hM
    rw [one_div_pow, mul_one_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have hr0 : 0 ≤ (1 / 2 : ℝ) ^ M := by positivity
  have hr1 : (1 / 2 : ℝ) ^ M ≤ 1 := by
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have hbern := one_add_mul_le_pow
    (a := -((1 / 2 : ℝ) ^ M)) (by linarith) n
  have htail : 1 - (1 - (1 / 2 : ℝ) ^ M) ^ n < η := by
    have hle : 1 - (1 - (1 / 2 : ℝ) ^ M) ^ n ≤
        (n : ℝ) * (1 / 2 : ℝ) ^ M := by
      rw [show 1 + -((1 / 2 : ℝ) ^ M) = 1 - (1 / 2 : ℝ) ^ M by ring] at hbern
      nlinarith
    exact hle.trans_lt hgeomSmall
  refine ⟨n * M + 1, fun K hK => ?_⟩
  have hsampleClose : ∀ (w : Fin n → Fin M) (N : ℕ), N ∈ prefixClass K w →
      |sampleFn c g N - repFn c g w| ≤ η := by
    intro w N hN
    have hNodd : Odd N := (Finset.mem_filter.mp hN).2.1
    have hbaseN : mirrorNat N ∈ Set.Icc (1 / 3) (2 / 5) := by
      constructor
      · exact mirror_ge_one_third (vals N)
      · exact mirror_le_two_fifths (vals N) (vals_pos N hNodd)
    have hbaseR : boundedRep w ∈ Set.Icc (1 / 3) (2 / 5) := by
      constructor
      · exact mirror_ge_one_third (boundedSeq w)
      · exact mirror_le_two_fifths (boundedSeq w) (boundedSeq_pos w)
    have hdist : dist (mirrorNat N) (boundedRep w) ≤ δ := by
      rw [Real.dist_eq]
      exact (mirrorNat_close_boundedRep hN).trans hsmall
    have hout := huc (mirrorNat N) hbaseN (boundedRep w) hbaseR hdist
    simpa [f, mirrorFn, sampleFn, repFn, Real.dist_eq] using hout
  have hcellClose : ∀ (w : Fin n → Fin M) (x : ℝ),
      x ∈ cell (boundedWord w) →
      |mirrorFn c g x - repFn c g w| ≤ η := by
    intro w x hx
    have hbaseX : x ∈ Set.Icc (1 / 3) (2 / 5) :=
      cell_subset_base (boundedWord w) (boundedWord_pos w) hx
    have hrepCell := boundedRep_mem_cell w
    have hbaseR : boundedRep w ∈ Set.Icc (1 / 3) (2 / 5) :=
      cell_subset_base (boundedWord w) (boundedWord_pos w) hrepCell
    have hdist : dist x (boundedRep w) ≤ δ := by
      rw [Real.dist_eq]
      exact (cell_diameter (boundedWord w) (boundedWord_pos w) hx hrepCell).trans
        (by simpa [boundedWord] using hsmall)
    have hout := huc x hbaseX (boundedRep w) hbaseR hdist
    simpa [f, mirrorFn, repFn, Real.dist_eq] using hout
  have hemp := empiricalMean_prefix_bound hK hη.le hg0 hg1 hsampleClose
  have hint := integral_prefixMean_bound hμ hη.le hg0 hg1 hcellClose
  change dist (empiricalMean c g K) (∫ x, mirrorFn c g x ∂μ) < ε
  rw [Real.dist_eq]
  calc
    |empiricalMean c g K - ∫ x, mirrorFn c g x ∂μ| =
        |(empiricalMean c g K - prefixMean n M c g) +
          (prefixMean n M c g - ∫ x, mirrorFn c g x ∂μ)| := by
      congr 1
      ring
    _ ≤ |empiricalMean c g K - prefixMean n M c g| +
        |prefixMean n M c g - ∫ x, mirrorFn c g x ∂μ| := abs_add_le _ _
    _ ≤ (η + (1 - (1 - (1 / 2 : ℝ) ^ M) ^ n)) +
        (η + (1 - (1 - (1 / 2 : ℝ) ^ M) ^ n)) := by
      gcongr
      simpa [abs_sub_comm] using hint
    _ < ε := by
      dsimp [η] at htail ⊢
      linarith

private lemma mirror_continuous_test_tendsto (hLS : LiSahlstenTwoMap)
    {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) (g : C(AddCircle (1 : ℝ), ℝ)) :
    Tendsto (fun t : ℕ => ∫ x,
        g (((2 ^ t * hMap x : ℝ) : AddCircle (1 : ℝ))) ∂ν) atTop
      (𝓝 (∫ x in (0 : ℝ)..1, g ((x : ℝ) : AddCircle (1 : ℝ)))) := by
  letI : IsProbabilityMeasure ν := hν.1
  let z : ℕ → ℝ → ℝ := fun t x => 2 ^ t * hMap x
  have hz : ∀ t, Measurable (z t) := by
    intro t
    dsimp [z]
    unfold hMap
    fun_prop
  have hW : ∀ k : ℤ, k ≠ 0 →
      Tendsto (MeasureWeyl.cMean ν z (fourier (T := (1 : ℝ)) k)) atTop (𝓝 0) := by
    intro k hk
    let ξ : ℕ → ℝ := fun t => (k : ℝ) * (2 : ℝ) ^ t / 3
    have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk
    have hc : 0 < |(k : ℝ)| / 3 := div_pos (abs_pos.mpr hkR) (by norm_num)
    have hdist : Tendsto (fun t => dist (ξ t) 0) atTop atTop := by
      have hp := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
      have hm := Tendsto.atTop_mul_const hc hp
      have heq : (fun t => dist (ξ t) 0) =
          fun t => (2 : ℝ) ^ t * (|(k : ℝ)| / 3) := by
        funext t
        simp [ξ, Real.dist_eq, abs_mul, abs_div]
        ring
      rw [heq]
      exact hm
    have hξ : Tendsto ξ atTop (cocompact ℝ) :=
      tendsto_cocompact_of_tendsto_dist_comp_atTop 0 hdist
    have hdecay := (hLS ν hν).comp hξ
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine hdecay.congr' (Eventually.of_forall fun t => ?_)
    unfold MeasureWeyl.cMean
    change ‖∫ x : ℝ, Complex.exp (2 * Real.pi * Complex.I * ξ t * x) ∂ν‖ =
      ‖∫ x : ℝ, (fourier k) ((z t x : ℝ) : AddCircle (1 : ℝ)) ∂ν‖
    have hfactor :
        (fun x => (fourier k) ((z t x : ℝ) : AddCircle (1 : ℝ))) =
          fun x : ℝ => Complex.exp (2 * Real.pi * Complex.I * ξ t) *
            Complex.exp (2 * Real.pi * Complex.I * ξ t * x) := by
      funext x
      rw [fourier_coe_apply]
      norm_num
      rw [← Complex.exp_add]
      congr 1
      dsimp [z, ξ]
      unfold hMap
      push_cast
      ring
    rw [hfactor, MeasureTheory.integral_const_mul, norm_mul]
    have hphase : ‖Complex.exp (2 * Real.pi * Complex.I * ξ t)‖ = 1 := by
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (ξ t : ℂ) =
        ((2 * Real.pi * ξ t : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [hphase, one_mul]
  simpa [z] using MeasureWeyl.cgood_real z hz hW g

private lemma mapped_mirror_continuous_test_tendsto (hLS : LiSahlstenTwoMap)
    {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) (g : C(AddCircle (1 : ℝ), ℝ)) :
    Tendsto (fun t : ℕ => ∫ x, mirrorFn (2 ^ t) g x ∂(ν.map hMap)) atTop
      (𝓝 (∫ x in (0 : ℝ)..1, g ((x : ℝ) : AddCircle (1 : ℝ)))) := by
  letI : IsProbabilityMeasure ν := hν.1
  have ht := mirror_continuous_test_tendsto hLS hν g
  convert ht using 1
  funext t
  rw [integral_map (by unfold hMap; fun_prop : AEMeasurable hMap ν)
    (by
      apply Continuous.aestronglyMeasurable
      unfold mirrorFn
      fun_prop)]
  rfl

private noncomputable def ensembleRatio (t K : ℕ) (u v : ℝ) : ℝ :=
  (((Finset.range (2 ^ K)).filter fun N : ℕ =>
      Odd N ∧ Int.fract (2 ^ t * mirrorNat N) ∈ Set.Ico u v).card : ℝ) / 2 ^ (K - 1)

private lemma ensembleRatio_eq_indicator (t K : ℕ) (u v : ℝ) :
    ensembleRatio t K u v =
      (∑ N ∈ oddSample K,
        if Int.fract (2 ^ t * mirrorNat N) ∈ Set.Ico u v then (1 : ℝ) else 0) /
        2 ^ (K - 1) := by
  unfold ensembleRatio oddSample
  congr 1
  rw [Finset.card_eq_sum_ones]
  push_cast
  simp only [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro N hN
  by_cases ho : Odd N <;>
    by_cases hm : Int.fract (2 ^ t * mirrorNat N) ∈ Set.Ico u v <;> simp [ho, hm]

private lemma ensembleRatio_le_trapUp (t K : ℕ) (u v ρ : ℝ) (hρ : 0 < ρ) :
    ensembleRatio t K u v ≤
      empiricalMean (2 ^ t) (NormalNumbers.trapUp u v ρ) K := by
  rw [ensembleRatio_eq_indicator]
  unfold empiricalMean sampleFn
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro N hN
  split_ifs with hmem
  · change (1 : ℝ) ≤ NormalNumbers.trapUp u v ρ
      (((2 ^ t * mirrorNat N : ℝ) : AddCircle (1 : ℝ)))
    rw [← AddCircle.coe_fract (2 ^ t * mirrorNat N)]
    exact NormalNumbers.trapUp_ge_indicator u v ρ (Int.fract (2 ^ t * mirrorNat N)) hρ hmem
  · exact NormalNumbers.trapUp_nonneg u v ρ hρ _

private lemma trapLo_le_ensembleRatio (t K : ℕ) (u v ρ : ℝ)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) (hρ : 0 < ρ) :
    empiricalMean (2 ^ t) (NormalNumbers.trapLo u v ρ) K ≤
      ensembleRatio t K u v := by
  rw [ensembleRatio_eq_indicator]
  unfold empiricalMean sampleFn
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro N hN
  split_ifs with hmem
  · exact NormalNumbers.trapLo_le_one u v ρ _
  · change NormalNumbers.trapLo u v ρ
      (((2 ^ t * mirrorNat N : ℝ) : AddCircle (1 : ℝ))) ≤ (0 : ℝ)
    rw [← AddCircle.coe_fract (2 ^ t * mirrorNat N)]
    exact le_of_eq (NormalNumbers.trapLo_eq_zero_outside u v ρ
      (Int.fract (2 ^ t * mirrorNat N)) hu huv hv (Int.fract_nonneg _)
      (Int.fract_lt_one _) hmem hρ)

/-! ### Equidistribution -/

/-- **FROZEN.**  Fixed-time ensemble equidistribution of the base-2 orbit of the mirror. -/
theorem fixedTime_equidist (hLS : LiSahlstenTwoMap) {μ : Measure ℝ} (hμ : IsMirrorMeasure μ)
    (u v : ℝ) (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    Tendsto (fun t : ℕ => (μ {x | Int.fract (2 ^ t * x) ∈ Set.Ico u v}).toReal)
      atTop (𝓝 (v - u)) := by
  obtain ⟨ν, hν, rfl⟩ := hμ
  letI : IsProbabilityMeasure ν := hν.1
  let z : ℕ → ℝ → ℝ := fun t x => 2 ^ t * hMap x
  have hz : ∀ t, Measurable (z t) := by
    intro t
    dsimp [z]
    unfold hMap
    fun_prop
  have hW : ∀ k : ℤ, k ≠ 0 →
      Tendsto (MeasureWeyl.cMean ν z (fourier (T := (1 : ℝ)) k)) atTop (𝓝 0) := by
    intro k hk
    let ξ : ℕ → ℝ := fun t => (k : ℝ) * (2 : ℝ) ^ t / 3
    have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk
    have hc : 0 < |(k : ℝ)| / 3 := div_pos (abs_pos.mpr hkR) (by norm_num)
    have hdist : Tendsto (fun t => dist (ξ t) 0) atTop atTop := by
      have hp := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
      have hm := Tendsto.atTop_mul_const hc hp
      have heq : (fun t => dist (ξ t) 0) =
          fun t => (2 : ℝ) ^ t * (|(k : ℝ)| / 3) := by
        funext t
        simp [ξ, Real.dist_eq, abs_mul, abs_div]
        ring
      rw [heq]
      exact hm
    have hξ : Tendsto ξ atTop (cocompact ℝ) :=
      tendsto_cocompact_of_tendsto_dist_comp_atTop 0 hdist
    have hdecay := (hLS ν hν).comp hξ
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine hdecay.congr' (Eventually.of_forall fun t => ?_)
    unfold MeasureWeyl.cMean
    change ‖∫ x : ℝ, Complex.exp (2 * Real.pi * Complex.I * ξ t * x) ∂ν‖ =
      ‖∫ x : ℝ, (fourier k) ((z t x : ℝ) : AddCircle (1 : ℝ)) ∂ν‖
    have hfactor :
        (fun x => (fourier k) ((z t x : ℝ) : AddCircle (1 : ℝ))) =
          fun x : ℝ => Complex.exp (2 * Real.pi * Complex.I * ξ t) *
            Complex.exp (2 * Real.pi * Complex.I * ξ t * x) := by
      funext x
      rw [fourier_coe_apply]
      norm_num
      rw [← Complex.exp_add]
      congr 1
      dsimp [z, ξ]
      unfold hMap
      push_cast
      ring
    rw [hfactor, MeasureTheory.integral_const_mul, norm_mul]
    have hphase : ‖Complex.exp (2 * Real.pi * Complex.I * ξ t)‖ = 1 := by
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (ξ t : ℂ) =
        ((2 * Real.pi * ξ t : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [hphase, one_mul]
  have ht := MeasureWeyl.tendsto_measure_Ico z hz hW u v hu huv hv
  convert ht using 1
  funext t
  have hs : MeasurableSet {x : ℝ | Int.fract (2 ^ t * x) ∈ Set.Ico u v} := by
    exact measurableSet_Ico.preimage ((measurable_const.mul measurable_id).fract)
  rw [Measure.map_apply (by unfold hMap; fun_prop) hs]
  rfl

open Classical in
/-- For odd `N < 2^K`, the point `2^t · mirrorNat N mod 1` is equidistributed as `K → ∞`, then
`t → ∞`. -/
theorem collatz_ensemble_equidist (hLS : LiSahlstenTwoMap)
    (u v : ℝ) (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ t₀ : ℕ, ∀ t, t₀ ≤ t → ∃ K₀ : ℕ, ∀ K, K₀ ≤ K →
      |(((Finset.range (2 ^ K)).filter fun N : ℕ =>
            Odd N ∧ Int.fract (2 ^ t * mirrorNat N) ∈ Set.Ico u v).card : ℝ) / 2 ^ (K - 1)
          - (v - u)| < ε := by
  obtain ⟨ν, hν⟩ := exists_twoMapMeasure
  letI : IsProbabilityMeasure ν := hν.1
  let μ : Measure ℝ := ν.map hMap
  letI : IsProbabilityMeasure μ := by
    dsimp [μ]
    infer_instance
  have hμ : IsMirrorMeasure μ := ⟨ν, hν, rfl⟩
  let ρ : ℝ := ε / 32
  have hρ : 0 < ρ := by dsimp [ρ]; linarith
  let up := NormalNumbers.trapUp u v ρ
  let lo := NormalNumbers.trapLo u v ρ
  have hupT := mapped_mirror_continuous_test_tendsto hLS hν up
  have hloT := mapped_mirror_continuous_test_tendsto hLS hν lo
  rw [Metric.tendsto_atTop] at hupT hloT
  obtain ⟨tu, htu⟩ := hupT (ε / 8) (by linarith)
  obtain ⟨tl, htl⟩ := hloT (ε / 8) (by linarith)
  refine ⟨max tu tl, fun t ht => ?_⟩
  have htu' := htu t (le_trans (le_max_left _ _) ht)
  have htl' := htl t (le_trans (le_max_right _ _) ht)
  rw [Real.dist_eq, abs_lt] at htu' htl'
  have hIup := NormalNumbers.integral_trapUp_le u v ρ hu huv.le hv hρ
  have hIlo := NormalNumbers.le_integral_trapLo u v ρ hu huv.le hv hρ
  have hμup : (∫ x, mirrorFn (2 ^ t) up x ∂μ) < (v - u) + 2 * ρ + ε / 8 := by
    linarith [htu'.2, hIup]
  have hμlo : (v - u) - 2 * ρ - ε / 8 <
      ∫ x, mirrorFn (2 ^ t) lo x ∂μ := by
    linarith [htl'.1, hIlo]
  have hempUp := empiricalMean_tendsto hμ (2 ^ t) up
    (NormalNumbers.trapUp_nonneg u v ρ hρ) (NormalNumbers.trapUp_le_one u v ρ)
  have hempLo := empiricalMean_tendsto hμ (2 ^ t) lo
    (NormalNumbers.trapLo_nonneg u v ρ) (NormalNumbers.trapLo_le_one u v ρ)
  rw [Metric.tendsto_atTop] at hempUp hempLo
  obtain ⟨Ku, hKu⟩ := hempUp (ε / 8) (by linarith)
  obtain ⟨Kl, hKl⟩ := hempLo (ε / 8) (by linarith)
  refine ⟨max Ku Kl, fun K hK => ?_⟩
  have hKu' := hKu K (le_trans (le_max_left _ _) hK)
  have hKl' := hKl K (le_trans (le_max_right _ _) hK)
  rw [Real.dist_eq, abs_lt] at hKu' hKl'
  have hsqueezeU := ensembleRatio_le_trapUp t K u v ρ hρ
  have hsqueezeL := trapLo_le_ensembleRatio t K u v ρ hu huv.le hv hρ
  have hupp : ensembleRatio t K u v < (v - u) + 2 * ρ + ε / 4 := by
    linarith [hsqueezeU, hKu'.2, hμup]
  have hlow : (v - u) - 2 * ρ - ε / 4 < ensembleRatio t K u v := by
    linarith [hsqueezeL, hKl'.1, hμlo]
  change |ensembleRatio t K u v - (v - u)| < ε
  rw [abs_lt]
  dsimp [ρ] at hupp hlow
  constructor <;> linarith

end NormalNumbers.CollatzMirror
