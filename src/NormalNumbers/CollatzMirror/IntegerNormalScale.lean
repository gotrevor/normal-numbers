/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.FourierAbsNormal
import NormalNumbers.CollatzMirror.MirrorNormal
import Batteries.Tactic.OpenPrivate

/-!
# Collatz mirrors of almost all integers look normal at every fixed scale

Lane G, review lap 15.

The mirror of a single odd integer is rational exactly when its orbit is bounded
(`Mirror.mirrorNat_rational_iff`), so under the Collatz conjecture no integer mirror is normal.
The finite-scale statement survives: `ae_absolutelyNormal_mirror_uncond` says almost every point of
the mirror measure is normal in every base, and the first `n` valuations of a uniform odd
`N < 2^K` have the mirror law up to an error that vanishes as `K → ∞` (Terras,
`MirrorMeasure.card_odd_vals_prefix`).  The first `L` base-`b` digits of a point of `[1/3, 2/5]`
are constant on `b`-adic intervals of length `b^{-L}`, and almost every point is irrational (normal
in base 2), so it lies inside its open cell; lower trapezoids on the good cells (`balTrap`) are
continuous minorants of the balance indicator (`balInd`), and the
share of integers whose mirror is `ε`-balanced on a block at scale `L` tends to the mirror measure
of that `b`-adic union, which tends to `1` as `L → ∞`.
-/

namespace NormalNumbers.CollatzMirror

open MeasureTheory Filter Topology Finset

open private empiricalMean_tendsto empiricalMean mirrorFn sampleFn oddSample
  from NormalNumbers.CollatzMirror.MirrorMeasure

/-! ### Cells, the balance indicator, and its continuous minorants -/

open Classical in
/-- The block-balance predicate at scale `L`. -/
def BalancedAt (b : ℕ) (w : List ℕ) (ε : ℝ) (L : ℕ) (y : ℝ) : Prop :=
  |(countOccurrences w ((List.range L).map (digitOf b y)) : ℝ) / L - ((b : ℝ) ^ w.length)⁻¹| < ε

theorem floor_eq_div_of_mem (b k j : ℕ) (hb : 0 < b) (t : ℝ) (h1 : (j : ℝ) ≤ t * (b : ℝ) ^ k)
    (h2 : t * (b : ℝ) ^ k < j + 1) : ⌊t⌋ = ((j / b ^ k : ℕ) : ℤ) := by
  have hP : (0 : ℝ) < (b : ℝ) ^ k := by positivity
  have hPn : 0 < b ^ k := by positivity
  rw [Int.floor_eq_iff]
  constructor
  · have hm : (j / b ^ k) * b ^ k ≤ j := Nat.div_mul_le_self j (b ^ k)
    have hm' : ((j / b ^ k : ℕ) : ℝ) * (b : ℝ) ^ k ≤ j := by exact_mod_cast hm
    push_cast
    exact le_of_mul_le_mul_right (hm'.trans h1) hP
  · have hm : j < b ^ k * (j / b ^ k + 1) := Nat.lt_mul_div_succ j hPn
    have hm1 : j + 1 ≤ b ^ k * (j / b ^ k + 1) := hm
    have hm' : (j : ℝ) + 1 ≤ (b : ℝ) ^ k * (((j / b ^ k : ℕ) : ℝ) + 1) := by exact_mod_cast hm1
    push_cast
    have : t * (b : ℝ) ^ k < (((j / b ^ k : ℕ) : ℝ) + 1) * (b : ℝ) ^ k := by linarith
    exact lt_of_mul_lt_mul_right this hP.le

theorem digitOf_eq_of_cell (b L : ℕ) (hb : 0 < b) (j : ℕ) (x : ℝ)
    (h1 : (j : ℝ) ≤ x * (b : ℝ) ^ L) (h2 : x * (b : ℝ) ^ L < j + 1) (i : ℕ) (hi : i < L) :
    digitOf b x i = (j / b ^ (L - (i + 1))) % b := by
  unfold digitOf
  have hpow : x * (b : ℝ) ^ (i + 1) * (b : ℝ) ^ (L - (i + 1)) = x * (b : ℝ) ^ L := by
    rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega)]
  rw [floor_eq_div_of_mem b (L - (i + 1)) j hb _ (by rw [hpow]; exact h1) (by rw [hpow]; exact h2)]
  rw [Int.toNat_natCast]

/-- The index of the base-`b` cell of `x` at scale `L`. -/
noncomputable def cellIdx (b L : ℕ) (x : ℝ) : ℕ := (⌊x * (b : ℝ) ^ L⌋).toNat

theorem cellIdx_bounds (b L : ℕ) (hb : 0 < b) (x : ℝ) (hx0 : 0 ≤ x) :
    (cellIdx b L x : ℝ) ≤ x * (b : ℝ) ^ L ∧ x * (b : ℝ) ^ L < cellIdx b L x + 1 := by
  have h0 : 0 ≤ ⌊x * (b : ℝ) ^ L⌋ := Int.floor_nonneg.mpr (by positivity)
  have hc : ((cellIdx b L x : ℕ) : ℝ) = (⌊x * (b : ℝ) ^ L⌋ : ℝ) := by
    unfold cellIdx
    rw [show ((⌊x * (b : ℝ) ^ L⌋.toNat : ℕ) : ℝ) = ((⌊x * (b : ℝ) ^ L⌋.toNat : ℤ) : ℝ) by
      push_cast; rfl, Int.toNat_of_nonneg h0]
  rw [hc]
  exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩

theorem cellIdx_lt (b L : ℕ) (hb : 0 < b) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    cellIdx b L x < b ^ L := by
  have h := (cellIdx_bounds b L hb x hx0).1
  have hP : (0 : ℝ) < (b : ℝ) ^ L := by positivity
  have : (cellIdx b L x : ℝ) < (b : ℝ) ^ L := by nlinarith
  exact_mod_cast this

theorem cellIdx_eq_of_mem (b L : ℕ) (hb : 0 < b) (j : ℕ) (x : ℝ)
    (h1 : (j : ℝ) ≤ x * (b : ℝ) ^ L) (h2 : x * (b : ℝ) ^ L < j + 1) : cellIdx b L x = j := by
  unfold cellIdx
  rw [show ⌊x * (b : ℝ) ^ L⌋ = (j : ℤ) by rw [Int.floor_eq_iff]; push_cast; exact ⟨h1, h2⟩]
  simp

theorem balancedAt_iff_cell (b : ℕ) (hb : 0 < b) (w : List ℕ) (ε : ℝ) (L : ℕ) (x : ℝ)
    (hx0 : 0 ≤ x) :
    BalancedAt b w ε L x ↔ BalancedAt b w ε L ((cellIdx b L x : ℝ) / (b : ℝ) ^ L) := by
  obtain ⟨h1, h2⟩ := cellIdx_bounds b L hb x hx0
  have hP : (0 : ℝ) < (b : ℝ) ^ L := by positivity
  have hy : (cellIdx b L x : ℝ) / (b : ℝ) ^ L * (b : ℝ) ^ L = cellIdx b L x := by
    field_simp
  have hlist : (List.range L).map (digitOf b x) =
      (List.range L).map (digitOf b ((cellIdx b L x : ℝ) / (b : ℝ) ^ L)) := by
    refine List.map_congr_left (fun i hi => ?_)
    have hi' := List.mem_range.mp hi
    rw [digitOf_eq_of_cell b L hb _ x h1 h2 i hi',
      digitOf_eq_of_cell b L hb _ _ (by rw [hy]) (by rw [hy]; linarith) i hi']
  unfold BalancedAt
  rw [hlist]

open Classical in
/-- The good cells at scale `L`. -/
noncomputable def goodCells (b : ℕ) (w : List ℕ) (ε : ℝ) (L : ℕ) : Finset ℕ :=
  (Finset.range (b ^ L)).filter fun j => BalancedAt b w ε L ((j : ℝ) / (b : ℝ) ^ L)

open Classical in
/-- The indicator of the balanced points, read through the cell index. -/
noncomputable def balInd (b : ℕ) (w : List ℕ) (ε : ℝ) (L : ℕ) (x : ℝ) : ℝ :=
  if cellIdx b L x ∈ goodCells b w ε L then 1 else 0

open Classical in
theorem balInd_eq (b : ℕ) (hb : 0 < b) (w : List ℕ) (ε : ℝ) (L : ℕ) (x : ℝ) (hx0 : 0 ≤ x)
    (hx1 : x < 1) : balInd b w ε L x = if BalancedAt b w ε L x then 1 else 0 := by
  unfold balInd goodCells
  rw [balancedAt_iff_cell b hb w ε L x hx0]
  simp only [mem_filter, mem_range, cellIdx_lt b L hb x hx0 hx1, true_and]

theorem measurable_balInd (b : ℕ) (w : List ℕ) (ε : ℝ) (L : ℕ) :
    Measurable (balInd b w ε L) := by
  classical
  have hc : Measurable (cellIdx b L) := by
    unfold cellIdx
    exact (measurable_of_countable Int.toNat).comp
      (Int.measurable_floor.comp (measurable_id.mul_const _))
  unfold balInd
  exact Measurable.ite (hc (MeasurableSet.of_discrete)) measurable_const measurable_const

/-- The continuous minorant: lower trapezoids on the good cells. -/
noncomputable def balTrap (b : ℕ) (w : List ℕ) (ε : ℝ) (L m : ℕ) : C(AddCircle (1 : ℝ), ℝ) :=
  ∑ j ∈ goodCells b w ε L,
    NormalNumbers.trapLo ((j : ℝ) / (b : ℝ) ^ L) (((j : ℝ) + 1) / (b : ℝ) ^ L) (1 / ((m : ℝ) + 1))

theorem mem_cell_iff (b L : ℕ) (hb : 0 < b) (j : ℕ) (x : ℝ) :
    ((j : ℝ) / (b : ℝ) ^ L ≤ x ∧ x < ((j : ℝ) + 1) / (b : ℝ) ^ L) ↔
      ((j : ℝ) ≤ x * (b : ℝ) ^ L ∧ x * (b : ℝ) ^ L < j + 1) := by
  have hP : (0 : ℝ) < (b : ℝ) ^ L := by positivity
  rw [div_le_iff₀ hP, lt_div_iff₀ hP]

theorem balTrap_eq (b : ℕ) (hb : 0 < b) (w : List ℕ) (ε : ℝ) (L m : ℕ) (x : ℝ) (hx0 : 0 ≤ x)
    (hx1 : x < 1) : balTrap b w ε L m (x : AddCircle (1 : ℝ)) =
      if cellIdx b L x ∈ goodCells b w ε L then
        NormalNumbers.trapLo ((cellIdx b L x : ℝ) / (b : ℝ) ^ L)
          (((cellIdx b L x : ℝ) + 1) / (b : ℝ) ^ L) (1 / ((m : ℝ) + 1)) (x : AddCircle (1 : ℝ))
      else 0 := by
  classical
  have hP : (0 : ℝ) < (b : ℝ) ^ L := by positivity
  unfold balTrap
  rw [ContinuousMap.sum_apply]
  have hzero : ∀ j ∈ goodCells b w ε L, j ≠ cellIdx b L x →
      NormalNumbers.trapLo ((j : ℝ) / (b : ℝ) ^ L) (((j : ℝ) + 1) / (b : ℝ) ^ L)
        (1 / ((m : ℝ) + 1)) (x : AddCircle (1 : ℝ)) = 0 := by
    intro j hj hne
    have hjlt : j < b ^ L := by
      unfold goodCells at hj; exact mem_range.mp (mem_filter.mp hj).1
    have hjlt' : (j : ℝ) + 1 ≤ (b : ℝ) ^ L := by exact_mod_cast hjlt
    refine NormalNumbers.trapLo_eq_zero_outside _ _ _ x (by positivity)
      (by apply div_le_div_of_nonneg_right _ hP.le; linarith)
      (by rw [div_le_one hP]; exact hjlt') hx0 hx1 ?_ (by positivity)
    intro hmem
    rw [mem_cell_iff b L hb] at hmem
    exact hne (cellIdx_eq_of_mem b L hb j x hmem.1 hmem.2).symm
  split_ifs with hin
  · exact Finset.sum_eq_single_of_mem _ hin (fun j hj hne => hzero j hj hne)
  · exact Finset.sum_eq_zero (fun j hj => hzero j hj (fun h => hin (h ▸ hj)))

theorem balTrap_le (b : ℕ) (hb : 0 < b) (w : List ℕ) (ε : ℝ) (L m : ℕ) (x : ℝ) (hx0 : 0 ≤ x)
    (hx1 : x < 1) : balTrap b w ε L m (x : AddCircle (1 : ℝ)) ≤ balInd b w ε L x := by
  rw [balTrap_eq b hb w ε L m x hx0 hx1]
  unfold balInd
  split_ifs
  · exact NormalNumbers.trapLo_le_one _ _ _ _
  · exact le_rfl

theorem balTrap_nonneg (b : ℕ) (w : List ℕ) (ε : ℝ) (L m : ℕ) (y : AddCircle (1 : ℝ)) :
    0 ≤ balTrap b w ε L m y := by
  unfold balTrap
  rw [ContinuousMap.sum_apply]
  exact Finset.sum_nonneg (fun j _ => NormalNumbers.trapLo_nonneg _ _ _ _)

theorem balTrap_le_one (b : ℕ) (hb : 0 < b) (w : List ℕ) (ε : ℝ) (L m : ℕ)
    (y : AddCircle (1 : ℝ)) : balTrap b w ε L m y ≤ 1 := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective y
  have h := balTrap_le b hb w ε L m (Int.fract t) (Int.fract_nonneg t) (Int.fract_lt_one t)
  rw [AddCircle.coe_fract] at h
  refine h.trans ?_
  unfold balInd
  split_ifs <;> norm_num

theorem tendsto_balTrap (b : ℕ) (hb : 0 < b) (w : List ℕ) (ε : ℝ) (L : ℕ) (x : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x < 1) (hirr : Irrational x) :
    Tendsto (fun m : ℕ => balTrap b w ε L m (x : AddCircle (1 : ℝ))) atTop
      (𝓝 (balInd b w ε L x)) := by
  have hP : (0 : ℝ) < (b : ℝ) ^ L := by positivity
  simp only [balTrap_eq b hb w ε L _ x hx0 hx1]
  unfold balInd
  split_ifs with hin
  · set j := cellIdx b L x with hj
    set a := (j : ℝ) / (b : ℝ) ^ L
    set c := ((j : ℝ) + 1) / (b : ℝ) ^ L
    obtain ⟨h1, h2⟩ := cellIdx_bounds b L hb x hx0
    have ha : a < x := by
      have hle : a ≤ x := ((mem_cell_iff b L hb j x).mpr ⟨h1, h2⟩).1
      refine lt_of_le_of_ne hle (fun heq => hirr ⟨(j : ℚ) / (b : ℚ) ^ L, ?_⟩)
      rw [← heq]; push_cast; rfl
    have hc : x < c := ((mem_cell_iff b L hb j x).mpr ⟨h1, h2⟩).2
    have hw : c - a ≤ 1 := by
      have : c - a = 1 / (b : ℝ) ^ L := by simp only [a, c]; field_simp; ring
      rw [this, div_le_one hP]
      exact one_le_pow₀ (by exact_mod_cast hb)
    have hclose : |x - (a + c) / 2| ≤ 1 / 2 := by
      rw [abs_le]; constructor <;> linarith
    set r := (c - a) / 2 - |x - (a + c) / 2| with hr
    have hrpos : 0 < r := by
      rw [hr]
      have : |x - (a + c) / 2| < (c - a) / 2 := by rw [abs_lt]; constructor <;> linarith
      linarith
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / r)
    filter_upwards [eventually_ge_atTop M] with m hm
    rw [NormalNumbers.trapLo_apply_of_close a c _ x hclose, ← hr]
    have hm' : (1 : ℝ) ≤ r / (1 / ((m : ℝ) + 1)) := by
      rw [div_div_eq_mul_div, div_one]
      have : (M : ℝ) ≤ m := by exact_mod_cast hm
      have h1r : 1 / r * r = 1 := by field_simp
      nlinarith
    rw [max_eq_right (by linarith), min_eq_left hm']
  · exact tendsto_const_nhds


/-- **FROZEN (lap 15).  Integer mirrors are normal at every fixed scale, for almost all
integers.**  For every base `b ≥ 2`, nonempty block `w` of digits `< b`, and `ε, δ > 0`: from some
scale `L₀` on, for all large `K`, at least a `1 - δ` share of the odd `N < 2^K` have the block
frequency of `w` among the first `L` base-`b` digits of `mirrorNat N` within `ε` of `b^{-|w|}`.
Route: no atoms for a two-map measure, a continuous minorant of the `b`-adic interval union,
`empiricalMean_tendsto` (`open private`), dominated convergence on
`ae_absolutelyNormal_mirror_uncond`.  PROVED lap 16 (no atoms needed: a.e. point is irrational,
so it lies inside its open cell; minorant `balTrap`, dominated convergence twice). -/
@[blueprint (title := "Collatz integers: the mirrors of almost all odd N below 2^K are normal at every fixed scale")]
theorem collatz_mirror_normal_scale (b : ℕ) (hb : 2 ≤ b) (w : List ℕ) (hw : w ≠ [])
    (hwb : ∀ d ∈ w, d < b) (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ L₀ : ℕ, ∀ L, L₀ ≤ L → ∃ K₀ : ℕ, ∀ K, K₀ ≤ K →
      1 - δ ≤ (((Finset.range (2 ^ K)).filter fun N : ℕ => Odd N ∧
          |(countOccurrences w ((List.range L).map (digitOf b (Int.fract (mirrorNat N)))) : ℝ) /
              L - ((b : ℝ) ^ w.length)⁻¹| < ε).card : ℝ) / 2 ^ (K - 1) := by
  have hb0 : 0 < b := by omega
  obtain ⟨ν, hν⟩ := exists_twoMapMeasure
  have : IsProbabilityMeasure ν := hν.1
  have hhm : Measurable hMap := by unfold hMap; fun_prop
  let μ : Measure ℝ := ν.map hMap
  have : IsProbabilityMeasure μ := inferInstance
  have hμ : IsMirrorMeasure μ := ⟨ν, hν, rfl⟩
  have hIco : ∀ᵐ x ∂μ, x ∈ Set.Ico (0 : ℝ) 1 := by
    refine (ae_map_iff (p := fun x => x ∈ Set.Ico (0 : ℝ) 1) hhm.aemeasurable
      measurableSet_Ico).mpr ?_
    have hsupp : ∀ᵐ y ∂ν, y ∈ Set.Icc (0 : ℝ) (1 / 5) := by
      have := measure_eq_zero_iff_ae_notMem.mp (twoMap_support hν)
      filter_upwards [this] with y hy
      simpa using hy
    filter_upwards [hsupp] with y hy
    obtain ⟨h0, h1⟩ := hy
    unfold hMap
    constructor <;> linarith
  have hnorm := ae_absolutelyNormal_mirror_uncond hμ
  have hstage1 : Tendsto (fun L => ∫ x, balInd b w ε L x ∂μ) atTop (𝓝 1) := by
    have h := tendsto_integral_of_dominated_convergence (μ := μ)
      (F := fun L x => balInd b w ε L x) (f := fun _ => (1 : ℝ)) (fun _ => 1)
      (fun L => (measurable_balInd b w ε L).aestronglyMeasurable) (integrable_const 1)
      (fun L => Eventually.of_forall (fun x => by unfold balInd; split_ifs <;> simp))
      (by
        filter_upwards [hIco, hnorm] with x hx hxn
        have hN := hxn b hb
        unfold IsNormal IsNormalSequence at hN
        have hT := hN w hw hwb
        rw [Int.fract_eq_self.mpr hx] at hT
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hT.eventually (Metric.ball_mem_nhds _ hε)] with L hL
        rw [balInd_eq b hb0 w ε L x hx.1 hx.2, if_pos]
        unfold BalancedAt
        rw [Real.dist_eq] at hL
        exact hL)
    simpa using h
  have hstage2 : ∀ L, Tendsto (fun m : ℕ => ∫ x, mirrorFn 1 (balTrap b w ε L m) x ∂μ) atTop
      (𝓝 (∫ x, balInd b w ε L x ∂μ)) := by
    intro L
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun m => ?_)
      (integrable_const 1) (fun m => Eventually.of_forall (fun x => ?_)) ?_
    · exact ((balTrap b w ε L m).continuous.comp ((AddCircle.continuous_mk' 1).comp
        (continuous_const.mul continuous_id))).aestronglyMeasurable
    · show ‖balTrap b w ε L m (((1 * x : ℝ)) : AddCircle (1 : ℝ))‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg (balTrap_nonneg _ _ _ _ _ _)]
      exact balTrap_le_one b hb0 w ε L m _
    · filter_upwards [hIco, hnorm] with x hx hxn
      have hirr := irrational_of_isNormal_two (hxn 2 le_rfl)
      show Tendsto (fun m : ℕ => balTrap b w ε L m (((1 * x : ℝ)) : AddCircle (1 : ℝ))) atTop _
      simp only [one_mul]
      exact tendsto_balTrap b hb0 w ε L x hx.1 hx.2 hirr
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp
    (hstage1.eventually (lt_mem_nhds (show 1 - δ / 3 < (1 : ℝ) by linarith)))
  refine ⟨L₀, fun L hL => ?_⟩
  have h1 := hL₀ L hL
  obtain ⟨m, hm⟩ := ((hstage2 L).eventually (lt_mem_nhds
    (show 1 - 2 * δ / 3 < ∫ x, balInd b w ε L x ∂μ by linarith))).exists
  have hemp := empiricalMean_tendsto hμ 1 (balTrap b w ε L m) (balTrap_nonneg b w ε L m)
    (balTrap_le_one b hb0 w ε L m)
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp ((hemp.eventually (lt_mem_nhds
    (show 1 - δ < ∫ x, mirrorFn 1 (balTrap b w ε L m) x ∂μ by linarith))).and
    (eventually_ge_atTop 1))
  refine ⟨K₀, fun K hK => ?_⟩
  obtain ⟨hK1, _⟩ := hK₀ K hK
  refine hK1.le.trans ?_
  unfold empiricalMean
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [show ((Finset.range (2 ^ K)).filter fun N : ℕ => Odd N ∧
          |(countOccurrences w ((List.range L).map (digitOf b (Int.fract (mirrorNat N)))) : ℝ) /
              L - ((b : ℝ) ^ w.length)⁻¹| < ε) =
        (oddSample K).filter (fun N : ℕ =>
          |(countOccurrences w ((List.range L).map (digitOf b (Int.fract (mirrorNat N)))) : ℝ) /
              L - ((b : ℝ) ^ w.length)⁻¹| < ε) by
      unfold oddSample; rw [Finset.filter_filter]]
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_le_sum (fun N hN => ?_)
  have hodd : Odd N := by unfold oddSample at hN; exact (mem_filter.mp hN).2
  have hm0 : 0 ≤ mirrorNat N := by
    unfold mirrorNat; linarith [mirror_ge_one_third (vals N)]
  have hm1 : mirrorNat N < 1 := by
    unfold mirrorNat; linarith [mirror_le_two_fifths (vals N) (vals_pos N hodd)]
  have hfr : Int.fract (mirrorNat N) = mirrorNat N := Int.fract_eq_self.mpr ⟨hm0, hm1⟩
  have hle := balTrap_le b hb0 w ε L m (mirrorNat N) hm0 hm1
  rw [balInd_eq b hb0 w ε L _ hm0 hm1] at hle
  show balTrap b w ε L m (((1 * mirrorNat N : ℝ)) : AddCircle (1 : ℝ)) ≤ _
  rw [one_mul]
  by_cases hP : BalancedAt b w ε L (mirrorNat N)
  · rw [if_pos hP] at hle
    rw [if_pos (by unfold BalancedAt at hP; rw [hfr]; exact hP)]
    exact hle
  · rw [if_neg hP] at hle
    rw [if_neg (by unfold BalancedAt at hP; rw [hfr]; exact hP)]
    exact hle


end NormalNumbers.CollatzMirror
