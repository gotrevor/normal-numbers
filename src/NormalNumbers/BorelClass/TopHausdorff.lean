/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.TopGrow
import Mathlib.Analysis.Real.OfDigits
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The Hausdorff dimension of `{x : x and x² both 11-free}` lies in `[1/15, log₂ (8/5)]`

Lane E, lap 11; see `TopGrow.lean` (the robust-choice tree)
and `TopDimension.lean` (the covering count).

Laps 9 and 10 bounded the *box* counts of `TopDimension.JointSet` from both sides.  This module
turns both into statements about the Hausdorff dimension:

* `dimH_jointSet_ge : 1/15 ≤ dimH JointSet`, hence `dimH_jointSet_pos`.
* `dimH_jointSet_le : dimH JointSet ≤ log₂ (8/5)` (`≈ 0.678`, below `log₂ φ ≈ 0.694`,
  `logb_eight_fifths_lt_logb_golden`).

**Lower bound, how.**  No mass distribution is needed.  The tree of `TopGrow` gives a point
`pt β` of the joint set for every `β : ℕ → Bool`.  Two paths that first differ at step `i` have
different floors at a depth `D ≤ 55 + 15 i` (`path_split`), and two `11`-free reals in different
dyadic cells of side `2^(-D)` are more than `2^(-D-2)` apart (`free_separated`: an `11`-free real
is not in the top quarter of its cell).  So `pt β ↦ ∑ βᵢ 2^(-i-1)` is Hölder of exponent `1/15`
on the range of `pt` (`decode_holder`), and it is onto `[0, 1]`, whose dimension is `1`.

**Upper bound, how.**  The cells of `TopQueue.topJ_below_golden` are a cover by `O((8/5)^n)`
intervals of length `2^(-n)`, so the `log₂ (8/5)`-dimensional Hausdorff measure is finite.

Trust: the lower bound rests on the one compiled finite computation `TopGrow.cert`, the upper
bound on the nine of `TopCert`.
-/

namespace NormalNumbers.BorelClass.TopHausdorff

open NormalNumbers.BorelClass.SquareWindow
open NormalNumbers.BorelClass.TopSquare
open NormalNumbers.BorelClass.TopDimension
open NormalNumbers.BorelClass.TopGrow
open scoped ENNReal NNReal
open MeasureTheory

/-! ## Separation -/

/-- **Two `11`-free reals in different dyadic cells are separated.**  If `x` is `11`-free and the
cell of `y` at depth `D` is to the right of the cell of `x`, then `y - x > 2^(-D-2)`: the top
quarter of a cell starts with `11`. -/
theorem free_separated {x y : ℝ} (hy0 : 0 ≤ y) (hx : FreeReal x) (D : ℕ)
    (h : ⌊(2 : ℝ) ^ D * x⌋₊ < ⌊(2 : ℝ) ^ D * y⌋₊) : 1 < (2 : ℝ) ^ (D + 2) * (y - x) := by
  have hsh := floor_shift x (show D ≤ D + 2 by omega)
  rw [show D + 2 - D = 2 by omega] at hsh
  have hfree := hx D
  have hZ : ⌊(2 : ℝ) ^ (D + 2) * x⌋₊ + 1 ≤ 4 * ⌊(2 : ℝ) ^ D * x⌋₊ + 3 := by omega
  have hxlt : (2 : ℝ) ^ (D + 2) * x < (⌊(2 : ℝ) ^ (D + 2) * x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hZ' : ((⌊(2 : ℝ) ^ (D + 2) * x⌋₊ : ℝ) + 1) ≤ 4 * (⌊(2 : ℝ) ^ D * x⌋₊ : ℝ) + 3 := by
    exact_mod_cast hZ
  have hyge : (⌊(2 : ℝ) ^ D * y⌋₊ : ℝ) ≤ 2 ^ D * y := Nat.floor_le (by positivity)
  have hXY : (⌊(2 : ℝ) ^ D * x⌋₊ : ℝ) + 1 ≤ (⌊(2 : ℝ) ^ D * y⌋₊ : ℝ) := by exact_mod_cast h
  have e : (2 : ℝ) ^ (D + 2) = 4 * 2 ^ D := by rw [pow_add]; ring
  have hx4 : 4 * (2 : ℝ) ^ D * x < (⌊(2 : ℝ) ^ (D + 2) * x⌋₊ : ℝ) + 1 :=
    calc 4 * (2 : ℝ) ^ D * x = (2 : ℝ) ^ (D + 2) * x := by rw [e]
      _ < _ := hxlt
  rw [e]
  generalize (⌊(2 : ℝ) ^ (D + 2) * x⌋₊ : ℝ) = Z at hx4 hZ'
  generalize (⌊(2 : ℝ) ^ D * x⌋₊ : ℝ) = X at hZ' hXY
  generalize (⌊(2 : ℝ) ^ D * y⌋₊ : ℝ) = Y at hyge hXY
  nlinarith

/-- Two sequences that differ have a first difference. -/
theorem exists_first_diff {β β' : ℕ → Bool} (h : β ≠ β') :
    ∃ i, (∀ k < i, β k = β' k) ∧ β i ≠ β' i := by
  classical
  have hex : ∃ i, β i ≠ β' i := Function.ne_iff.mp h
  exact ⟨Nat.find hex, fun k hk => not_not.mp (Nat.find_min hex hk), Nat.find_spec hex⟩

/-- Two paths that first differ at step `i` have the same depth and different `x`-cells at step
`i + 1`. -/
theorem path_split {β β' : ℕ → Bool} {i : ℕ} (hmin : ∀ k < i, β k = β' k) (hne : β i ≠ β' i) :
    (path β (i + 1)).n = (path β' (i + 1)).n ∧ (path β (i + 1)).X ≠ (path β' (i + 1)).X := by
  have hpath : path β' i = path β i := (path_congr hmin).symm
  have hk := kid_spec (path β i)
  refine ⟨by rw [path_succ, path_succ, hpath, hk.2.2.1, hk.2.2.1], ?_⟩
  rw [path_succ, path_succ, hpath]
  cases h1 : β i <;> cases h2 : β' i
  · exact absurd (h1.trans h2.symm) hne
  · exact hk.2.2.2.2.2.symm
  · exact hk.2.2.2.2.2
  · exact absurd (h1.trans h2.symm) hne

/-- **The points of two paths that first differ at step `i` are more than `2^(-57-15i)` apart.** -/
theorem pt_separated {β β' : ℕ → Bool} {i : ℕ} (hmin : ∀ k < i, β k = β' k) (hne : β i ≠ β' i) :
    1 < (2 : ℝ) ^ (57 + 15 * i) * |pt β - pt β'| := by
  obtain ⟨hn, hX⟩ := path_split hmin hne
  have hD : (path β (i + 1)).n ≤ 55 + 15 * i := le_trans (path_n_le β (i + 1)) (by omega)
  have e1 := pt_floor β (i + 1)
  have e2 := pt_floor β' (i + 1)
  rw [← hn] at e2
  generalize (path β (i + 1)).n = D at hD e1 e2
  obtain ⟨h0, -, hf, -⟩ := pt_mem β
  obtain ⟨h0', -, hf', -⟩ := pt_mem β'
  have hpow : (2 : ℝ) ^ (D + 2) ≤ 2 ^ (57 + 15 * i) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have habs : 0 ≤ |pt β - pt β'| := abs_nonneg _
  rcases lt_or_gt_of_ne hX with hlt | hlt
  · have hs := free_separated h0' hf D (by rw [e1, e2]; exact hlt)
    have : pt β' - pt β ≤ |pt β - pt β'| := by rw [abs_sub_comm]; exact le_abs_self _
    have h2 : (0 : ℝ) < 2 ^ (D + 2) := by positivity
    nlinarith
  · have hs := free_separated h0 hf' D (by rw [e1, e2]; exact hlt)
    have : pt β - pt β' ≤ |pt β - pt β'| := le_abs_self _
    have h2 : (0 : ℝ) < 2 ^ (D + 2) := by positivity
    nlinarith

/-- Distinct paths end at distinct points. -/
theorem pt_injective : Function.Injective pt := by
  intro β β' h
  by_contra hne
  obtain ⟨i, hmin, hi⟩ := exists_first_diff hne
  have := pt_separated hmin hi
  rw [h, sub_self, abs_zero, mul_zero] at this
  exact absurd this (by norm_num)

/-! ## The code of a path and the Hölder inverse -/

/-- The binary digits of a path. -/
def bits (β : ℕ → Bool) : ℕ → Fin 2 := fun i => if β i then 1 else 0

/-- The code of a path: `∑ βᵢ 2^(-i-1)`. -/
noncomputable def code (β : ℕ → Bool) : ℝ := Real.ofDigits (bits β)

/-- Every point of `[0, 1]` is a code. -/
theorem code_surjOn : Set.SurjOn code Set.univ (Set.Icc 0 1) := by
  intro y hy
  obtain ⟨d, -, rfl⟩ := Real.ofDigits_SurjOn (b := 2) (by norm_num) hy
  refine ⟨fun i => decide (d i = 1), Set.mem_univ _, ?_⟩
  unfold code
  congr 1
  funext i
  unfold bits
  have h2 : ∀ a : Fin 2, (if decide (a = 1) = true then (1 : Fin 2) else 0) = a := by decide
  exact h2 (d i)

/-- Paths that agree up to step `i` have codes within `2^(-i)`. -/
theorem code_close {β β' : ℕ → Bool} {i : ℕ} (hmin : ∀ k < i, β k = β' k) :
    |code β - code β'| ≤ ((2 : ℝ) ^ i)⁻¹ := by
  have h := Real.abs_ofDigits_sub_ofDigits_le (b := 2) (x := bits β) (y := bits β') (n := i)
    (fun k hk => by unfold bits; rw [hmin k hk])
  simpa [code] using h

open Classical in
/-- The inverse of `pt` followed by `code` (and `0` off the range of `pt`). -/
noncomputable def decode (x : ℝ) : ℝ := if h : x ∈ Set.range pt then code h.choose else 0

theorem decode_pt (β : ℕ → Bool) : decode (pt β) = code β := by
  have hmem : pt β ∈ Set.range pt := ⟨β, rfl⟩
  unfold decode
  split_ifs
  exact congrArg code (pt_injective hmem.choose_spec)

/-- The real inequality behind the Hölder bound. -/
theorem holder_real {a : ℝ} {i : ℕ} (ha : 1 < (2 : ℝ) ^ (57 + 15 * i) * a) :
    ((2 : ℝ) ^ i)⁻¹ ≤ 16 * a ^ (((1 / 15 : ℝ≥0) : ℝ)) := by
  have h2 : (0 : ℝ) < 2 ^ (57 + 15 * i) := by positivity
  have ha0 : 0 < a := by
    by_contra hcon
    push Not at hcon
    nlinarith
  set u : ℝ := ((2 : ℝ) ^ i)⁻¹ / 16 with hu
  have hu0 : 0 ≤ u := by positivity
  have hu15 : u ^ 15 ≤ a := by
    have e : u ^ 15 * (2 : ℝ) ^ (60 + 15 * i) = 1 := by
      rw [hu, div_pow, inv_pow, pow_add, pow_mul' (2 : ℝ) 15 i]
      have h3 : ((2 : ℝ) ^ i) ^ 15 ≠ 0 := by positivity
      calc (((2 : ℝ) ^ i) ^ 15)⁻¹ / 16 ^ 15 * (2 ^ 60 * ((2 : ℝ) ^ i) ^ 15)
          = (((2 : ℝ) ^ i) ^ 15)⁻¹ * ((2 : ℝ) ^ i) ^ 15 * (2 ^ 60 / 16 ^ 15) := by ring
        _ = 1 := by rw [inv_mul_cancel₀ h3]; norm_num
    have h60 : (2 : ℝ) ^ (60 + 15 * i) = 8 * 2 ^ (57 + 15 * i) := by
      rw [show 60 + 15 * i = 3 + (57 + 15 * i) by omega, pow_add]; norm_num
    have hu15' : 0 ≤ u ^ 15 := by positivity
    rw [h60] at e
    nlinarith
  have hexp : (((1 / 15 : ℝ≥0) : ℝ)) = ((15 : ℕ) : ℝ)⁻¹ := by push_cast; norm_num
  have hroot : u = (u ^ 15) ^ (((15 : ℕ) : ℝ)⁻¹) :=
    (Real.pow_rpow_inv_natCast hu0 (by norm_num)).symm
  have hle : u ≤ a ^ (((15 : ℕ) : ℝ)⁻¹) := by
    rw [hroot]
    exact Real.rpow_le_rpow (by positivity) hu15 (by positivity)
  rw [hexp]
  have : ((2 : ℝ) ^ i)⁻¹ = 16 * u := by rw [hu]; ring
  rw [this]
  linarith

/-- **The inverse of the tree parametrisation is Hölder of exponent `1/15`.** -/
theorem decode_holder : HolderOnWith 16 (1 / 15) decode (Set.range pt) := by
  rintro _ ⟨β, rfl⟩ _ ⟨β', rfl⟩
  rw [decode_pt, decode_pt]
  by_cases hbb : β = β'
  · subst hbb; simp
  obtain ⟨i, hmin, hi⟩ := exists_first_diff hbb
  have h1 := code_close hmin
  have h2 := holder_real (pt_separated hmin hi)
  rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity),
    show ((16 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal 16 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (h1.trans h2)

/-! ## The Hausdorff dimension -/

theorem Icc_subset_decode_image : Set.Icc (0 : ℝ) 1 ⊆ decode '' Set.range pt := by
  intro y hy
  obtain ⟨β, -, rfl⟩ := code_surjOn hy
  exact ⟨pt β, ⟨β, rfl⟩, decode_pt β⟩

theorem range_pt_subset : Set.range pt ⊆ JointSet := by
  rintro _ ⟨β, rfl⟩
  exact pt_mem β

/-- **The joint set `{x : x and x² both 11-free}` has Hausdorff dimension at least `1/15`.**
Kernel-checked modulo the one compiled finite computation `TopGrow.cert`. -/
@[blueprint (title := "x and x^2 both 11-free: Hausdorff dimension at least 1/15 (Hoelder inverse of the robust-choice tree)")]
theorem dimH_jointSet_ge : ((1 / 15 : ℝ≥0) : ℝ≥0∞) ≤ dimH JointSet := by
  have hr : (0 : ℝ≥0) < 1 / 15 := by norm_num
  have h1 : dimH (Set.Icc (0 : ℝ) 1) = 1 := by
    rw [Real.dimH_of_nonempty_interior (by rw [interior_Icc]; exact ⟨1 / 2, by norm_num⟩)]
    simp
  have h2 : (1 : ℝ≥0∞) ≤ dimH (Set.range pt) / ((1 / 15 : ℝ≥0) : ℝ≥0∞) := by
    rw [← h1]
    exact (dimH_mono Icc_subset_decode_image).trans (decode_holder.dimH_image_le hr)
  have h3 : ((1 / 15 : ℝ≥0) : ℝ≥0∞) ≤ dimH (Set.range pt) := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by simp)) (Or.inl ENNReal.coe_ne_top),
      one_mul] at h2
    exact h2
  exact h3.trans (dimH_mono range_pt_subset)

/-- **The joint set has positive Hausdorff dimension.** -/
theorem dimH_jointSet_pos : 0 < dimH JointSet :=
  lt_of_lt_of_le (by norm_num) dimH_jointSet_ge

/-- **The joint set has Hausdorff dimension at most `log₂ (8/5) ≈ 0.678`.**  Kernel-checked modulo
the nine `TopCert` certificates. -/
@[blueprint (title := "x and x^2 both 11-free: Hausdorff dimension at most log2(8/5)")]
theorem dimH_jointSet_le : dimH JointSet ≤ ((Real.logb 2 (8 / 5)).toNNReal : ℝ≥0∞) := by
  obtain ⟨C, hC⟩ := TopQueue.topJ_below_golden
  have hd0 : 0 < Real.logb 2 (8 / 5) := Real.logb_pos (by norm_num) (by norm_num)
  set d : ℝ≥0 := (Real.logb 2 (8 / 5)).toNNReal with hd
  have hdr : (d : ℝ) = Real.logb 2 (8 / 5) := Real.coe_toNNReal _ hd0.le
  have h2d : (2 : ℝ) ^ (d : ℝ) = 8 / 5 := by
    rw [hdr]; exact Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)
  apply dimH_le_of_hausdorffMeasure_ne_top
  refine ne_top_of_le_ne_top (b := (C : ℝ≥0∞)) (ENNReal.natCast_ne_top C) ?_
  let t : ∀ n : ℕ, (TopJ n) → Set ℝ := fun n X =>
    Set.Icc ((X : ℕ) * (1 / 2 : ℝ) ^ n) (((X : ℕ) + 1) * (1 / 2 : ℝ) ^ n)
  have hdiam : ∀ n (X : TopJ n), Metric.ediam (t n X) = ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
    intro n X
    rw [Real.ediam_Icc]
    congr 1
    ring
  have hr : Filter.Tendsto (fun n : ℕ => ENNReal.ofReal ((1 / 2 : ℝ) ^ n)) Filter.atTop (nhds 0) := by
    have := ENNReal.tendsto_ofReal
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
    simpa using this
  have hcover : ∀ n : ℕ, JointSet ⊆ ⋃ X : TopJ n, t n X := by
    intro n x hx
    have hmem : ⌊(2 : ℝ) ^ n * x⌋₊ ∈ TopJ n := cells_subset n ⟨x, hx, rfl⟩
    refine Set.mem_iUnion.mpr ⟨⟨_, hmem⟩, ?_⟩
    obtain ⟨hx0, -, -, -⟩ := hx
    have hfl : (⌊(2 : ℝ) ^ n * x⌋₊ : ℝ) ≤ 2 ^ n * x := Nat.floor_le (by positivity)
    have hfl' : (2 : ℝ) ^ n * x < (⌊(2 : ℝ) ^ n * x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hp : (1 / 2 : ℝ) ^ n * 2 ^ n = 1 := by rw [← mul_pow]; norm_num
    have hp0 : (0 : ℝ) < (1 / 2) ^ n := by positivity
    constructor
    · show (⌊(2 : ℝ) ^ n * x⌋₊ : ℝ) * (1 / 2 : ℝ) ^ n ≤ x
      nlinarith
    · show x ≤ ((⌊(2 : ℝ) ^ n * x⌋₊ : ℝ) + 1) * (1 / 2 : ℝ) ^ n
      nlinarith
  have key := Measure.hausdorffMeasure_le_liminf_sum (d : ℝ) JointSet (l := Filter.atTop)
    (fun n : ℕ => ENNReal.ofReal ((1 / 2 : ℝ) ^ n)) hr t
    (Filter.Eventually.of_forall fun n X => (hdiam n X).le)
    (Filter.Eventually.of_forall hcover)
  refine key.trans ?_
  have hbound : ∀ n : ℕ, ∑ X : TopJ n, Metric.ediam (t n X) ^ (d : ℝ) ≤ (C : ℝ≥0∞) := by
    intro n
    have hterm : ∀ X : TopJ n, Metric.ediam (t n X) ^ (d : ℝ) = ENNReal.ofReal ((5 / 8 : ℝ) ^ n) := by
      intro X
      rw [hdiam, ENNReal.ofReal_rpow_of_pos (by positivity)]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
        Real.rpow_natCast, one_div, Real.inv_rpow (by norm_num), h2d]
      norm_num
    rw [Finset.sum_congr rfl (fun X _ => hterm X), Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, nsmul_eq_mul]
    have hreal : ((TopJ n).card : ℝ) * (5 / 8 : ℝ) ^ n ≤ (C : ℝ) := by
      have h := hC n
      have h' : (5 : ℝ) ^ n * ((TopJ n).card : ℝ) ≤ (C : ℝ) * 8 ^ n := by exact_mod_cast h
      have h8 : (0 : ℝ) < 8 ^ n := by positivity
      rw [div_pow, mul_div_assoc', div_le_iff₀ h8]
      linarith
    calc ((TopJ n).card : ℝ≥0∞) * ENNReal.ofReal ((5 / 8 : ℝ) ^ n)
        = ENNReal.ofReal (((TopJ n).card : ℝ) * (5 / 8 : ℝ) ^ n) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (C : ℝ) := ENNReal.ofReal_le_ofReal hreal
      _ = (C : ℝ≥0∞) := ENNReal.ofReal_natCast C
  calc Filter.liminf (fun n : ℕ => ∑ X : TopJ n, Metric.ediam (t n X) ^ (d : ℝ)) Filter.atTop
      ≤ Filter.liminf (fun _ : ℕ => (C : ℝ≥0∞)) Filter.atTop :=
        Filter.liminf_le_liminf (Filter.Eventually.of_forall hbound)
    _ = (C : ℝ≥0∞) := Filter.liminf_const _

/-- `log₂ (8/5) < log₂ φ`: the upper bound is below the dimension of the golden-mean Cantor set. -/
theorem logb_eight_fifths_lt_logb_golden :
    Real.logb 2 (8 / 5) < Real.logb 2 Real.goldenRatio := by
  apply Real.logb_lt_logb (by norm_num) (by norm_num)
  have h5 : (2.2 : ℝ) < Real.sqrt 5 := by
    rw [show (2.2 : ℝ) = Real.sqrt (2.2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  unfold Real.goldenRatio
  linarith

end NormalNumbers.BorelClass.TopHausdorff
