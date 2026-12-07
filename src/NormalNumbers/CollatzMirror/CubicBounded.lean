/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.CubicSumNum

/-!
# `Cubic7Bounded` (lane G, lap 43)

The assembly of the cubic stratum.  For a `Cubic7` pair the disk count is the root count of the
pair polynomial, bounded by the sharp per-pair majorant `cubicMaj` (`cubic_rootSet_le_sharp`,
each `min` resolved by the regime `3l + 5 ≤ n`).  Its expectation is a finite combination of the
masses of `Cubic7 ∧ InflEv …` and `Cubic7 ∧ CubicCritEv …` (`cind`), each bounded by the step
products of `CubicMass`/`CubicCritMass`; the products against the counts are geometric terms
uniform in `n` (`CubicSumNum`), and the geometric series close.

* `cubic_card_le_maj`: per pair, `card ≤ cubicMaj`.
* `hasSum_cubicRHS`, `diskCollOf_cubic7_le_expect`: `diskCollOf Cubic7 ≤ 3·E[cubicMaj]`.
* `diskCollOf_cubic7_le`: `diskCollOf Cubic7 e n ≤ cubicC` for `3 ∣ e`, every depth.
* **`cubic7Bounded : Cubic7Bounded`**.
-/

namespace NormalNumbers.CollatzMirror.Sibling

open Finset Polynomial
open NormalNumbers.CollatzMirror.Ratio (wt wt_nonneg)

/-! ### Weighted indicators of `Cubic7 ∧ X` -/

open Classical in
/-- The weighted indicator of `Cubic7 ∧ X (pair polynomial)`. -/
noncomputable def cind (e n : ℕ) (X : ℤ[X] → Prop) (p : (Fin n → ℕ) × (Fin n → ℕ)) : ℝ :=
  wt p.1 * wt p.2 * (if Cubic7 e (List.ofFn p.1) (List.ofFn p.2) ∧
    X (pairPolyS e (List.ofFn p.1) (List.ofFn p.2)) then 1 else 0)

theorem cind_nonneg (e n : ℕ) (X : ℤ[X] → Prop) (p : (Fin n → ℕ) × (Fin n → ℕ)) :
    0 ≤ cind e n X p := by
  unfold cind; have := wt_nonneg p.1; have := wt_nonneg p.2; split_ifs <;> positivity

theorem cind_le (e n : ℕ) (X : ℤ[X] → Prop) (p : (Fin n → ℕ) × (Fin n → ℕ)) :
    cind e n X p ≤ wt p.1 * wt p.2 := by
  unfold cind; have := wt_nonneg p.1; have := wt_nonneg p.2; split_ifs <;> nlinarith

theorem summable_cind (e n : ℕ) (X : ℤ[X] → Prop) : Summable (cind e n X) :=
  Summable.of_nonneg_of_le (cind_nonneg e n X) (cind_le e n X) (hasSum_wt_prod n).summable

theorem tsum_cind_le_one (e n : ℕ) (X : ℤ[X] → Prop) : ∑' p, cind e n X p ≤ 1 := by
  rw [← (hasSum_wt_prod n).tsum_eq]
  exact Summable.tsum_le_tsum (cind_le e n X) (summable_cind e n X) (hasSum_wt_prod n).summable

theorem tsum_cind_nonneg (e n : ℕ) (X : ℤ[X] → Prop) : 0 ≤ ∑' p, cind e n X p :=
  tsum_nonneg (cind_nonneg e n X)

open Classical in
theorem cind_of_cubic7 {e n : ℕ} {p : (Fin n → ℕ) × (Fin n → ℕ)}
    (hc : Cubic7 e (List.ofFn p.1) (List.ofFn p.2)) (X : ℤ[X] → Prop) :
    cind e n X p = wt p.1 * wt p.2 *
      (if X (pairPolyS e (List.ofFn p.1) (List.ofFn p.2)) then 1 else 0) := by
  unfold cind
  by_cases hx : X (pairPolyS e (List.ofFn p.1) (List.ofFn p.2))
  · rw [if_pos ⟨hc, hx⟩, if_pos hx]
  · rw [if_neg (fun h => hx h.2), if_neg hx]

theorem tsum_cind_infl_le (e n P a b : ℕ) (he : 3 ∣ e) (ha : 4 ≤ a) :
    ∑' p, cind e n (InflEv P a b) p ≤ ∏ k ∈ Ico 2 n, inflρ 0 P a b k :=
  cubic7_inflEv_mass_le e n P a b he ha

theorem tsum_cind_crit_le (e n l K : ℕ) (c : ℤ) (he : 3 ∣ e) (hc3 : ¬ (3 : ℤ) ∣ c) :
    ∑' p, cind e n (CubicCritEv n l K c) p ≤
      ∏ k ∈ Ico 2 n, critρ l (2 * n + 10) (7 + 2 * l) (min (n + 1) (6 + 3 * l)) K k :=
  cubic7_critEv_mass_le e n l K c he hc3

/-! ### The per-pair majorant -/

/-- The level-inflection coefficient: `3^{9+2l}` when `3l + 5 ≤ n`, else the cap `3^{n−(l+1)}`. -/
noncomputable def cubicBL (n l : ℕ) : ℝ :=
  if 3 * l + 5 ≤ n then 3 ^ (9 + 2 * l) else 3 ^ (n - (l + 1))

/-- The critical coefficient: `2·3^{⌊(K+7+l)/2⌋}` when `3l + 5 ≤ n`, else `0`. -/
noncomputable def cubicDK (n l K : ℕ) : ℝ :=
  if 3 * l + 5 ≤ n then 2 * 3 ^ ((K + (7 + l)) / 2) else 0

theorem cubicBL_nonneg (n l : ℕ) : 0 ≤ cubicBL n l := by
  unfold cubicBL; split_ifs <;> positivity

theorem cubicDK_nonneg (n l K : ℕ) : 0 ≤ cubicDK n l K := by
  unfold cubicDK; split_ifs <;> positivity

open Classical in
/-- The per-pair majorant. -/
noncomputable def cubicMaj (n : ℕ) (G : ℤ[X]) : ℝ :=
  ∑ ω ∈ range (n + 2), (3 : ℝ) ^ min ω (n - (ω - 4) / 2) *
      (if InflEv (2 * n + 10) ω (min (n + 1) (ω + (ω - 4) / 2)) G then 1 else 0) +
    ∑ l ∈ range (n + 1), ∑ c ∈ ({1, 2} : Finset ℤ),
      (cubicBL n l *
          (if InflEv (2 * n + 10) (6 + 2 * l) (min (n + 1) (6 + 3 * l)) G then 1 else 0) +
        ∑ K ∈ range (n + 2), cubicDK n l K * (if CubicCritEv n l K c G then 1 else 0))

/-- **Per pair**: the root count is at most `cubicMaj`. -/
theorem cubic_card_le_maj {G : ℤ[X]} (hG : CubicShape G) (n : ℕ) :
    ((rootSet G n (n + 1)).card : ℝ) ≤ cubicMaj n G := by
  refine (cubic_rootSet_le_sharp hG n).trans (add_le_add le_rfl
    (sum_le_sum fun l _ => sum_le_sum fun c _ => ?_))
  by_cases h : 3 * l + 5 ≤ n
  · simp only [cubicBL, cubicDK, if_pos h]
    exact min_le_left _ _
  · simp only [cubicBL, cubicDK, if_neg h, zero_mul, sum_const_zero, add_zero]
    exact min_le_right _ _

/-! ### The expectation -/

/-- The integrated majorant, as a function of the pair. -/
noncomputable def cubicRHS (e n : ℕ) (p : (Fin n → ℕ) × (Fin n → ℕ)) : ℝ :=
  3 * (∑ ω ∈ range (n + 2), (3 : ℝ) ^ min ω (n - (ω - 4) / 2) *
      cind e n (InflEv (2 * n + 10) ω (min (n + 1) (ω + (ω - 4) / 2))) p +
    ∑ l ∈ range (n + 1), ∑ c ∈ ({1, 2} : Finset ℤ),
      (cubicBL n l * cind e n (InflEv (2 * n + 10) (6 + 2 * l) (min (n + 1) (6 + 3 * l))) p +
        ∑ K ∈ range (n + 2), cubicDK n l K * cind e n (CubicCritEv n l K c) p))

/-- Its value: the masses. -/
noncomputable def cubicVal (e n : ℕ) : ℝ :=
  3 * (∑ ω ∈ range (n + 2), (3 : ℝ) ^ min ω (n - (ω - 4) / 2) *
      ∑' p, cind e n (InflEv (2 * n + 10) ω (min (n + 1) (ω + (ω - 4) / 2))) p +
    ∑ l ∈ range (n + 1), ∑ c ∈ ({1, 2} : Finset ℤ),
      (cubicBL n l * ∑' p, cind e n (InflEv (2 * n + 10) (6 + 2 * l) (min (n + 1) (6 + 3 * l))) p +
        ∑ K ∈ range (n + 2), cubicDK n l K * ∑' p, cind e n (CubicCritEv n l K c) p))

theorem hasSum_cubicRHS (e n : ℕ) : HasSum (cubicRHS e n) (cubicVal e n) := by
  have hS : ∀ X, HasSum (cind e n X) (∑' p, cind e n X p) := fun X =>
    (summable_cind e n X).hasSum
  exact ((hasSum_sum fun ω _ => (hS _).mul_left _).add (hasSum_sum fun l _ => hasSum_sum
    fun c _ => ((hS _).mul_left _).add (hasSum_sum fun K _ => (hS _).mul_left _))).mul_left 3

theorem cubicRHS_nonneg (e n : ℕ) (p : (Fin n → ℕ) × (Fin n → ℕ)) : 0 ≤ cubicRHS e n p := by
  unfold cubicRHS
  refine mul_nonneg (by norm_num) (add_nonneg (sum_nonneg fun ω _ =>
    mul_nonneg (by positivity) (cind_nonneg _ _ _ _)) (sum_nonneg fun l _ => sum_nonneg
      fun c _ => add_nonneg (mul_nonneg (cubicBL_nonneg _ _) (cind_nonneg _ _ _ _))
        (sum_nonneg fun K _ => mul_nonneg (cubicDK_nonneg _ _ _) (cind_nonneg _ _ _ _))))

open Classical in
/-- **Pointwise**: the `Cubic7` integrand of `diskCollOf` is at most `cubicRHS`. -/
theorem cubic7_term_le {e : ℕ} (he : 3 ∣ e) (n : ℕ) (p : (Fin n → ℕ) × (Fin n → ℕ)) :
    wt p.1 * wt p.2 * (if Cubic7 e (List.ofFn p.1) (List.ofFn p.2) then
      (3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) / 3 ^ n else 0) ≤
      cubicRHS e n p := by
  by_cases hc : Cubic7 e (List.ofFn p.1) (List.ofFn p.2)
  · rw [if_pos hc]
    have hG := cubicShape_of_cubic7 he hc
    have hcard : (diskCount e n (List.ofFn p.1) (List.ofFn p.2) : ℝ) ≤
        cubicMaj n (pairPolyS e (List.ofFn p.1) (List.ofFn p.2)) := by
      rw [diskCount_eq_card_pairPolyS]
      exact cubic_card_le_maj hG n
    have hw : 0 ≤ wt p.1 * wt p.2 := mul_nonneg (wt_nonneg _) (wt_nonneg _)
    have hval : (3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) / 3 ^ n =
        3 * diskCount e n (List.ofFn p.1) (List.ofFn p.2) := by
      field_simp; ring
    rw [hval]
    calc _ ≤ wt p.1 * wt p.2 * (3 * cubicMaj n (pairPolyS e (List.ofFn p.1) (List.ofFn p.2))) := by
          gcongr
      _ = cubicRHS e n p := by
          unfold cubicRHS cubicMaj
          simp only [cind_of_cubic7 hc, mul_add, mul_sum]
          ring_nf
  · rw [if_neg hc, mul_zero]
    exact cubicRHS_nonneg e n p

open Classical in
/-- **`diskCollOf Cubic7` is at most the expectation of the majorant.** -/
theorem diskCollOf_cubic7_le_val {e : ℕ} (he : 3 ∣ e) (n : ℕ) :
    diskCollOf Cubic7 e n ≤ cubicVal e n := by
  unfold diskCollOf
  rw [← (hasSum_cubicRHS e n).tsum_eq]
  exact Summable.tsum_le_tsum (cubic7_term_le he n) (summable_stratum_term (Cubic7 e) e n)
    (hasSum_cubicRHS e n).summable

/-! ### The numerical bound -/

/-- The inner/level rate `a₁²/(7/4) ≈ 0.634`. -/
noncomputable abbrev rI : ℝ := aJ ^ 2 / (7 / 4)

/-- The critical rate in `l`, `a₁²(36/35)²/(7/4) ≈ 0.671`. -/
noncomputable abbrev sC : ℝ := aJ ^ 2 * (36 / 35) ^ 2 / (7 / 4)

/-- The critical constant. -/
noncomputable abbrev bCrit : ℝ := 2 * (7 / 4) ^ 8 * aJ ^ 2 * (36 / 35) ^ 5

theorem rI_pos : 0 < rI := by norm_num [rI, aJ]
theorem rI_lt_one : rI < 1 := by norm_num [rI, aJ]
theorem sC_pos : 0 < sC := by norm_num [sC, aJ]
theorem sC_lt_one : sC < 1 := by norm_num [sC, aJ]

theorem geom_range_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (N : ℕ) :
    ∑ i ∈ range N, x ^ i ≤ 1 / (1 - x) := by
  have := geom_sum_Ico_le_of_lt_one (m := 0) (n := N) h0 h1
  rwa [← range_eq_Ico, pow_zero] at this

/-- The inner term against its mass. -/
theorem inner_mass_le {e : ℕ} (he : 3 ∣ e) {n ω : ℕ} (hn : 2 ≤ n) (hω : ω < n + 2) :
    (3 : ℝ) ^ min ω (n - (ω - 4) / 2) *
      ∑' p, cind e n (InflEv (2 * n + 10) ω (min (n + 1) (ω + (ω - 4) / 2))) p ≤
      (7 / 4) ^ 12 * aJ ^ 5 * rI ^ ((ω - 4) / 2) := by
  rcases Nat.lt_or_ge ω 4 with h4 | h4
  · have h0 : (ω - 4) / 2 = 0 := by omega
    rw [h0, pow_zero, mul_one]
    calc _ ≤ (3 : ℝ) ^ 3 * 1 :=
          mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega)) (tsum_cind_le_one _ _ _)
            (tsum_cind_nonneg _ _ _) (by positivity)
      _ ≤ _ := by norm_num [aJ]
  · calc _ ≤ (3 : ℝ) ^ min ω (n - (ω - 4) / 2) *
          ∏ k ∈ Ico 2 n, inflρ 0 (2 * n + 10) ω (min (n + 1) (ω + (ω - 4) / 2)) k :=
          mul_le_mul_of_nonneg_left (tsum_cind_infl_le e n _ ω _ he h4) (by positivity)
      _ ≤ _ := inner_term_le n ω hn (by omega)

/-- The inner series. -/
theorem inner_series_le (N : ℕ) :
    ∑ ω ∈ range N, rI ^ ((ω - 4) / 2) ≤ 2 / (1 - rI) / rI ^ 2 := by
  have hr0 := rI_pos
  have hr1 := rI_lt_one
  have hpt : ∀ ω, rI ^ ((ω - 4) / 2) ≤ rI ^ (ω / 2) / rI ^ 2 := fun ω => by
    rw [le_div_iff₀ (by positivity), ← pow_add]
    exact pow_le_pow_of_le_one hr0.le hr1.le (by omega)
  calc _ ≤ ∑ ω ∈ range N, rI ^ (ω / 2) / rI ^ 2 := sum_le_sum fun ω _ => hpt ω
    _ = (∑ ω ∈ range N, rI ^ (ω / 2)) / rI ^ 2 := by rw [sum_div]
    _ ≤ _ := div_le_div_of_nonneg_right (sum_range_pow_half_le hr0.le hr1 N) (by positivity)

/-- The level and critical terms of one class against their masses. -/
theorem level_mass_le {e : ℕ} (he : 3 ∣ e) {n l : ℕ} {c : ℤ} (hc3 : ¬ (3 : ℤ) ∣ c)
    (hn : 2 ≤ n) (hl : l < n + 1) :
    cubicBL n l * ∑' p, cind e n (InflEv (2 * n + 10) (6 + 2 * l) (min (n + 1) (6 + 3 * l))) p +
        ∑ K ∈ range (n + 2), cubicDK n l K * ∑' p, cind e n (CubicCritEv n l K c) p ≤
      (7 / 4) ^ 14 * aJ * rI ^ l + 36 * bCrit * sC ^ l := by
  have hmI := tsum_cind_infl_le e n (2 * n + 10) (6 + 2 * l) (min (n + 1) (6 + 3 * l)) he
    (by omega)
  have hr0 := rI_pos
  have hs0 := sC_pos
  have haJ := one_le_aJ
  by_cases h : 3 * l + 5 ≤ n
  · simp only [cubicBL, cubicDK, if_pos h]
    have h1 : (3 : ℝ) ^ (9 + 2 * l) *
        ∑' p, cind e n (InflEv (2 * n + 10) (6 + 2 * l) (min (n + 1) (6 + 3 * l))) p ≤
        (7 / 4) ^ 14 * aJ * rI ^ l :=
      (mul_le_mul_of_nonneg_left hmI (by positivity)).trans (level_term_le n l h)
    have h2 : ∑ K ∈ range (n + 2), 2 * (3 : ℝ) ^ ((K + (7 + l)) / 2) *
        ∑' p, cind e n (CubicCritEv n l K c) p ≤ 36 * bCrit * sC ^ l := by
      calc _ ≤ ∑ K ∈ range (n + 2), bCrit * sC ^ l * bV ^ K := by
            refine sum_le_sum fun K hK => ?_
            have hK' : K ≤ n + 1 := by have := mem_range.1 hK; omega
            exact (mul_le_mul_of_nonneg_left (tsum_cind_crit_le e n l K c he hc3)
              (by positivity)).trans (crit_term_le n l K h hK')
        _ = bCrit * sC ^ l * ∑ K ∈ range (n + 2), bV ^ K := by rw [mul_sum]
        _ ≤ bCrit * sC ^ l * (1 / (1 - bV)) :=
            mul_le_mul_of_nonneg_left (geom_range_le bV_nonneg (by norm_num [bV]) _)
              (by positivity)
        _ = 36 * bCrit * sC ^ l := by norm_num [bV]; ring
    linarith
  · simp only [cubicBL, cubicDK, if_neg h, zero_mul, sum_const_zero, add_zero]
    have h1 := (mul_le_mul_of_nonneg_left hmI (by positivity)).trans
      (cap_term_le n l hn (by omega) (by omega))
    change _ ≤ (7 / 4) ^ 3 * aJ * rI ^ l at h1
    have h2 : (7 / 4 : ℝ) ^ 3 * aJ * rI ^ l ≤ (7 / 4) ^ 14 * aJ * rI ^ l := by
      gcongr
      · norm_num
      · norm_num
    have h3 : 0 ≤ 36 * bCrit * sC ^ l := by positivity
    exact h1.trans (h2.trans (le_add_of_nonneg_right h3))

/-- The uniform constant. -/
noncomputable def cubicC : ℝ :=
  3 * ((7 / 4) ^ 12 * aJ ^ 5 * (2 / (1 - rI) / rI ^ 2) +
    2 * ((7 / 4) ^ 14 * aJ * (1 / (1 - rI)) + 36 * bCrit * (1 / (1 - sC))))

/-- **The cubic stratum at depth `n ≥ 2` is at most `cubicC`**, for every gap `3 ∣ e`. -/
theorem diskCollOf_cubic7_le_of_two_le {e : ℕ} (he : 3 ∣ e) {n : ℕ} (hn : 2 ≤ n) :
    diskCollOf Cubic7 e n ≤ cubicC := by
  refine (diskCollOf_cubic7_le_val he n).trans ?_
  have hr0 := rI_pos
  have hr1 := rI_lt_one
  have hs0 := sC_pos
  have hs1 := sC_lt_one
  have hin : ∑ ω ∈ range (n + 2), (3 : ℝ) ^ min ω (n - (ω - 4) / 2) *
      ∑' p, cind e n (InflEv (2 * n + 10) ω (min (n + 1) (ω + (ω - 4) / 2))) p ≤
      (7 / 4) ^ 12 * aJ ^ 5 * (2 / (1 - rI) / rI ^ 2) := by
    calc _ ≤ ∑ ω ∈ range (n + 2), (7 / 4) ^ 12 * aJ ^ 5 * rI ^ ((ω - 4) / 2) :=
          sum_le_sum fun ω hω => inner_mass_le he hn (mem_range.1 hω)
      _ = (7 / 4) ^ 12 * aJ ^ 5 * ∑ ω ∈ range (n + 2), rI ^ ((ω - 4) / 2) := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (inner_series_le _) (by positivity)
  have hlev : ∑ l ∈ range (n + 1), ∑ c ∈ ({1, 2} : Finset ℤ),
      (cubicBL n l *
          ∑' p, cind e n (InflEv (2 * n + 10) (6 + 2 * l) (min (n + 1) (6 + 3 * l))) p +
        ∑ K ∈ range (n + 2), cubicDK n l K * ∑' p, cind e n (CubicCritEv n l K c) p) ≤
      2 * ((7 / 4) ^ 14 * aJ * (1 / (1 - rI)) + 36 * bCrit * (1 / (1 - sC))) := by
    calc _ ≤ ∑ l ∈ range (n + 1), ∑ c ∈ ({1, 2} : Finset ℤ),
          ((7 / 4) ^ 14 * aJ * rI ^ l + 36 * bCrit * sC ^ l) := by
          refine sum_le_sum fun l hl => sum_le_sum fun c hc => ?_
          have hc3 : ¬ (3 : ℤ) ∣ c := by
            rcases mem_insert.1 hc with rfl | hc
            · decide
            · rw [mem_singleton.1 hc]; decide
          exact level_mass_le he hc3 hn (mem_range.1 hl)
      _ = 2 * ((7 / 4) ^ 14 * aJ * ∑ l ∈ range (n + 1), rI ^ l +
            36 * bCrit * ∑ l ∈ range (n + 1), sC ^ l) := by
          have hpair : ∀ l, ∑ c ∈ ({1, 2} : Finset ℤ),
              ((7 / 4 : ℝ) ^ 14 * aJ * rI ^ l + 36 * bCrit * sC ^ l) =
              2 * ((7 / 4) ^ 14 * aJ) * rI ^ l + 2 * (36 * bCrit) * sC ^ l := fun l => by
            rw [sum_pair (by norm_num)]; ring
          rw [sum_congr rfl fun l _ => hpair l, sum_add_distrib, ← mul_sum, ← mul_sum]; ring
      _ ≤ _ := by
          gcongr
          · exact geom_range_le hr0.le hr1 _
          · exact geom_range_le hs0.le hs1 _
  unfold cubicVal cubicC
  linarith

open Classical in
/-- Depth `n < 2`: the crude bound `diskCount ≤ 3^n`. -/
theorem diskCollOf_cubic7_le_of_lt_two (e : ℕ) {n : ℕ} (hn : n < 2) :
    diskCollOf Cubic7 e n ≤ 9 := by
  unfold diskCollOf
  have hpt : ∀ p : (Fin n → ℕ) × (Fin n → ℕ), wt p.1 * wt p.2 *
      (if Cubic7 e (List.ofFn p.1) (List.ofFn p.2) then
        (3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) / 3 ^ n else 0) ≤
      9 * (wt p.1 * wt p.2) := fun p => by
    have hw : 0 ≤ wt p.1 * wt p.2 := mul_nonneg (wt_nonneg _) (wt_nonneg _)
    split_ifs
    · have hd : (diskCount e n (List.ofFn p.1) (List.ofFn p.2) : ℝ) ≤ 3 ^ n := by
        exact_mod_cast diskCount_le_pow e n _ _
      have h3 : (3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) / 3 ^ n ≤ 9 := by
        rw [div_le_iff₀ (by positivity), pow_succ]
        have : (3 : ℝ) ^ n ≤ 3 := by
          calc (3 : ℝ) ^ n ≤ 3 ^ 1 := pow_le_pow_right₀ (by norm_num) (by omega)
            _ = 3 := by norm_num
        nlinarith [pow_pos (show (0 : ℝ) < 3 by norm_num) n]
      nlinarith
    · rw [mul_zero]; positivity
  calc _ ≤ ∑' p : (Fin n → ℕ) × (Fin n → ℕ), 9 * (wt p.1 * wt p.2) :=
        Summable.tsum_le_tsum hpt (summable_stratum_term (Cubic7 e) e n)
          ((hasSum_wt_prod n).summable.mul_left 9)
    _ = 9 := by rw [tsum_mul_left, (hasSum_wt_prod n).tsum_eq, mul_one]

/-- **`Cubic7Bounded` holds** (lap 43): the cubic stratum of height 7 carries `O(1)` disk mean,
uniformly in the gap `3 ∣ e` and the depth. -/
@[blueprint (title := "Objective B: the node Cubic7Bounded holds (the cubic stratum of Newton height 7 is bounded uniformly in gap and depth)")]
theorem cubic7Bounded : Cubic7Bounded := by
  refine ⟨max cubicC 9, fun e n he => ?_⟩
  have h9 : (9 : ℝ) ≤ max cubicC 9 := le_max_right _ _
  have he1 : (1 : ℝ) ≤ e + 1 := by have : (0 : ℝ) ≤ e := e.cast_nonneg; linarith
  have hb : diskCollOf Cubic7 e n ≤ max cubicC 9 := by
    rcases Nat.lt_or_ge n 2 with hn | hn
    · exact (diskCollOf_cubic7_le_of_lt_two e hn).trans h9
    · exact (diskCollOf_cubic7_le_of_two_le he hn).trans (le_max_left _ _)
  nlinarith

/-- **Corollary (lap 43): objective B from the tied-level cancel class and the four shifted
sub-recursion strata** (`Cubic7Bounded` discharged). -/
@[blueprint (title := "Objective B: DiskMeanBounded follows from ZoomCancelBounded and the shifted strata RecDeepQuad, RecQuadA7, RecCubic7, RecDeep8 (Cubic7 discharged)")]
theorem diskMeanBounded_of_cancel_recStrata (ht : ZoomCancelBounded)
    (h1 : RecDeepQuadBounded) (h2 : RecQuadA7Bounded) (h3 : RecCubic7Bounded)
    (h4 : RecDeep8Bounded) : DiskMeanBounded :=
  diskMeanBounded_of_cubic7_cancel_recStrata cubic7Bounded ht h1 h2 h3 h4

end NormalNumbers.CollatzMirror.Sibling
