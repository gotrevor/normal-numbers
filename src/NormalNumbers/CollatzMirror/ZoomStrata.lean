/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.ZoomFilter

/-!
# Shifted Newton strata at a zoom level: the low coefficients and the linear stratum (lap 37)

At a zoom level `L` (common prefix of length `L`, `3^{L+1} ∣ e`) the disk polynomial has the
`v = 1` Taylor shape raised by `L` (`zoom_coeff_dvd`).  Here the two low coefficients, which the
generic bound does not reach:

* `zoom_coeff_low_dvd`: `3^{L+1+2k} ∣ c_k` for `k ≤ 2`, i.e. `3^{L+1} ∣ c_0`, `3^{L+3} ∣ c_1`,
  `3^{L+5} ∣ c_2` (the shifted form of `3 ∣ e ⟹ 3^3 ∣ c_1, 3^5 ∣ c_2`).

And the **shifted linear stratum**: a level-`L` pair in neither the shifted quadratic stratum
(`3^{L+5} ∣ c_1`, `v_3 c_2 = L+5`) nor the shifted deep stratum (`3^{L+6} ∣ c_1, c_2`) has at most
`3^{L+4}` disk roots (`diskCount_le_of_shiftLinear`), so with the agreement weight `3^{−L}` the
stratum carries at most `243` per level (`diskCollOf_zLin_le`).  At `L = 0` these strata are the
lap-31 `QuadStratum` and `DeepStratum`.
-/

namespace NormalNumbers.CollatzMirror.Sibling

open Finset Polynomial
open NormalNumbers.CollatzMirror.Ratio (wt wt_nonneg)

/-- For `3 ∣ e` the coefficients `Y_0, Y_1, Y_2` of the collision polynomial in `Y = r − 2` are
divisible by `3`. -/
theorem three_dvd_pairPolyY_coeff {e : ℕ} (he : 3 ∣ e) (t t' : List ℕ) {j : ℕ} (hj : j ≤ 2) :
    (3 : ℤ) ∣ (pairPolyY e t t').coeff j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · have h := three_dvd_pair_disk e 0 t t'
    rw [← eval_pairPolyS] at h
    have hc := coeff_pairPolyS_eq e t t' 0
    rw [pow_zero, one_mul, coeff_zero_eq_eval_zero] at hc
    rw [← hc]; exact h
  · obtain ⟨m, hm⟩ := coeff_pairPolyY (e := e) (k := j) hj0 t t'
    rw [hm]
    refine dvd_add (dvd_neg.2 (dvd_mul_of_dvd_right ?_ _)) (dvd_mul_right _ _)
    obtain ⟨f, rfl⟩ := he
    interval_cases j
    · rw [Nat.choose_one_right]; exact ⟨2 * f, by push_cast; ring⟩
    · rw [choose_two_eq]; exact ⟨f * (2 * (3 * f) - 1), by push_cast; ring⟩

/-- **The low coefficients at a zoom level.**  `3^{L+1+2k} ∣ c_k` for `k ≤ 2`. -/
theorem zoom_coeff_low_dvd {L e : ℕ} (he : 3 ^ (L + 1) ∣ e) (p t t' : List ℕ)
    (hp : p.length = L) {k : ℕ} (hk : k ≤ 2) :
    (3 : ℤ) ^ (L + 1 + 2 * k) ∣ (pairPolyS e (p ++ t) (p ++ t')).coeff k := by
  have he3 : 3 ∣ e := dvd_trans (dvd_pow_self 3 (by omega)) he
  set Y2 : ℤ[X] := X + C 2 with hY2
  set Λ : ℤ[X] := 1 - Y2 ^ (2 * e) with hΛ
  set U : ℤ[X] := wordVal Y2 p - 3 ^ L * Y2 ^ letterSum p with hU
  have hz : pairPolyY e (p ++ t) (p ++ t') =
      Λ * U + C ((3 : ℤ) ^ L) * (Y2 ^ letterSum p * pairPolyY e t t') := by
    unfold pairPolyY
    rw [pair_zoom, hp]
    simp only [hΛ, hU, map_pow]
    rw [show (C (3 : ℤ)) = 3 from rfl]; ring
  have hΛd : ∀ i, i ≤ 2 → (3 : ℤ) ^ (L + 1) ∣ Λ.coeff i := by
    intro i hi
    obtain ⟨f, rfl⟩ := he
    rw [hΛ, coeff_sub, hY2, coeff_X_add_C_pow]
    interval_cases i
    · rw [Polynomial.coeff_one_zero, Nat.choose_zero_right, Nat.sub_zero, Nat.cast_one, mul_one]
      exact dvd_trans (pow_dvd_pow 3 (by omega)) (lam_zero_dvd (dvd_mul_right _ f))
    · rw [coeff_one, if_neg (by norm_num), zero_sub, dvd_neg, Nat.choose_one_right]
      exact dvd_mul_of_dvd_right
        (show (3 : ℤ) ^ (L + 1) ∣ ((2 * (3 ^ (L + 1) * f) : ℕ) : ℤ) from
          ⟨2 * f, by push_cast; ring⟩) _
    · rw [coeff_one, if_neg (by norm_num), zero_sub, dvd_neg, choose_two_eq]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
        (show (3 : ℤ) ^ (L + 1) ∣ ((3 ^ (L + 1) * f : ℕ) : ℤ) from ⟨f, by push_cast; ring⟩) _) _
  have hY : (3 : ℤ) ^ (L + 1) ∣ (pairPolyY e (p ++ t) (p ++ t')).coeff k := by
    rw [hz, coeff_add, coeff_C_mul]
    refine dvd_add ?_ ?_
    · rw [coeff_mul]
      refine Finset.dvd_sum fun x hx => ?_
      have hxk : x.1 + x.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
      exact dvd_mul_of_dvd_left (hΛd x.1 (by omega)) _
    · rw [coeff_mul, pow_succ]
      refine mul_dvd_mul_left _ (Finset.dvd_sum fun x hx => ?_)
      have hxk : x.1 + x.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
      exact dvd_mul_of_dvd_right (three_dvd_pairPolyY_coeff he3 t t' (by omega)) _
  rw [coeff_pairPolyS_eq, show (9 : ℤ) ^ k = 3 ^ (2 * k) by rw [pow_mul]; norm_num,
    show L + 1 + 2 * k = 2 * k + (L + 1) by ring, pow_add]
  exact mul_dvd_mul_left _ hY

/-- Both shape lemmas for a pair of words agreeing on their first `L` letters. -/
theorem zoom_shape_of_take {L e : ℕ} (he : 3 ^ (L + 1) ∣ e) {w w' : List ℕ}
    (hpre : w.take L = w'.take L) (hlen : L ≤ w.length) :
    (∀ k, (3 : ℤ) ^ (L + min (2 * k) (k + 7)) ∣ (pairPolyS e w w').coeff k) ∧
      (∀ k, k ≤ 2 → (3 : ℤ) ^ (L + 1 + 2 * k) ∣ (pairPolyS e w w').coeff k) := by
  have hw : w = w.take L ++ w.drop L := (List.take_append_drop L w).symm
  have hw' : w' = w.take L ++ w'.drop L := by rw [hpre]; exact (List.take_append_drop L w').symm
  have hp : (w.take L).length = L := List.length_take_of_le hlen
  rw [hw, hw']
  exact ⟨fun k => zoom_coeff_dvd he _ _ _ hp k, fun k hk => zoom_coeff_low_dvd he _ _ _ hp hk⟩

/-! ### The shifted linear stratum -/

/-- A dominant linear coefficient of valuation `t` gives at most `3^{t−1}` roots mod `3^{n+1}`. -/
theorem card_roots_le_of_linear {F : ℤ[X]} {t : ℕ} (ht : 1 ≤ t) {u : ℤ} (hu : ¬ (3 : ℤ) ∣ u)
    (h1 : F.coeff 1 = u * 3 ^ t) (hk : ∀ k, 2 ≤ k → (3 : ℤ) ^ (t + 1) ∣ F.coeff k) (n : ℕ) :
    ((range (3 ^ n)).filter (fun s : ℕ => (3 : ℤ) ^ (n + 1) ∣ F.eval (s : ℤ))).card ≤
      3 ^ (t - 1) := by
  obtain ⟨G, hG⟩ := taylorForm_of_coeff h1 hk
  rcases Nat.lt_or_ge (n + 1) t with hn | hn
  · exact (card_filter_le _ _).trans ((card_range _).le.trans
      (Nat.pow_le_pow_right (by norm_num) (by omega)))
  refine (card_roots_le_of_taylor hG hu (L := n + 1) hn n).trans ?_
  split_ifs
  · exact Nat.pow_le_pow_right (by norm_num) (by omega)
  · exact Nat.zero_le _

/-- The shifted quadratic stratum: `3^{L+5} ∣ c_1`, `v_3 c_2 = L + 5`. -/
def ShiftQuad (L e : ℕ) (w w' : List ℕ) : Prop :=
  (3 : ℤ) ^ (L + 5) ∣ (pairPolyS e w w').coeff 1 ∧ (3 : ℤ) ^ (L + 5) ∣ (pairPolyS e w w').coeff 2 ∧
    ¬ (3 : ℤ) ^ (L + 6) ∣ (pairPolyS e w w').coeff 2

/-- The shifted deep stratum: `3^{L+6} ∣ c_1, c_2`. -/
def ShiftDeep (L e : ℕ) (w w' : List ℕ) : Prop :=
  (3 : ℤ) ^ (L + 6) ∣ (pairPolyS e w w').coeff 1 ∧ (3 : ℤ) ^ (L + 6) ∣ (pairPolyS e w w').coeff 2

theorem exists_unit_of_val {x : ℤ} {t : ℕ} (h1 : (3 : ℤ) ^ t ∣ x) (h2 : ¬ (3 : ℤ) ^ (t + 1) ∣ x) :
    ∃ u : ℤ, ¬ (3 : ℤ) ∣ u ∧ x = u * 3 ^ t := by
  obtain ⟨u, rfl⟩ := h1
  exact ⟨u, fun ⟨m, hm⟩ => h2 ⟨m, by rw [hm]; ring⟩, by ring⟩

/-- **The shifted linear stratum.**  At a zoom level `L` (`3^{L+1} ∣ e`), a pair in neither
`ShiftQuad L` nor `ShiftDeep L` has at most `3^{L+4}` disk roots. -/
theorem diskCount_le_of_shiftLinear {L e n : ℕ} (he : 3 ^ (L + 1) ∣ e) {w w' : List ℕ}
    (hpre : w.take L = w'.take L) (hlen : L ≤ w.length)
    (hq : ¬ ShiftQuad L e w w') (hd : ¬ ShiftDeep L e w w') :
    diskCount e n w w' ≤ 3 ^ (L + 4) := by
  obtain ⟨hgen, hlow⟩ := zoom_shape_of_take he hpre hlen
  set F := pairPolyS e w w' with hF
  have h1 : (3 : ℤ) ^ (L + 3) ∣ F.coeff 1 := hlow 1 (by norm_num)
  have h2 : (3 : ℤ) ^ (L + 5) ∣ F.coeff 2 := hlow 2 le_rfl
  have hk3 : ∀ k, 3 ≤ k → (3 : ℤ) ^ (L + 6) ∣ F.coeff k := by
    intro k hk
    have hm : 6 ≤ min (2 * k) (k + 7) := le_min (by omega) (by omega)
    exact dvd_trans (pow_dvd_pow 3 (by omega)) (hgen k)
  rw [diskCount_eq_card_pairPolyS]
  -- the valuation `t ∈ {L+3, L+4, L+5}` of `c_1`, with `3^{t+1} ∣ c_k` for `k ≥ 2`
  have key : ∃ t u, L + 3 ≤ t ∧ t ≤ L + 5 ∧ ¬ (3 : ℤ) ∣ u ∧ F.coeff 1 = u * 3 ^ t ∧
      ∀ k, 2 ≤ k → (3 : ℤ) ^ (t + 1) ∣ F.coeff k := by
    by_cases h4 : (3 : ℤ) ^ (L + 4) ∣ F.coeff 1
    · by_cases h5 : (3 : ℤ) ^ (L + 5) ∣ F.coeff 1
      · have h62 : (3 : ℤ) ^ (L + 6) ∣ F.coeff 2 := by
          by_contra h; exact hq ⟨h5, h2, h⟩
        have h61 : ¬ (3 : ℤ) ^ (L + 5 + 1) ∣ F.coeff 1 := fun h => hd ⟨h, h62⟩
        obtain ⟨u, hu, hu1⟩ := exists_unit_of_val h5 h61
        refine ⟨L + 5, u, by omega, le_rfl, hu, hu1, fun k hk => ?_⟩
        rcases Nat.lt_or_ge k 3 with h | h
        · obtain rfl : k = 2 := by omega
          exact h62
        · exact hk3 k h
      · obtain ⟨u, hu, hu1⟩ := exists_unit_of_val h4 h5
        refine ⟨L + 4, u, by omega, by omega, hu, hu1, fun k hk => ?_⟩
        rcases Nat.lt_or_ge k 3 with h | h
        · obtain rfl : k = 2 := by omega
          exact h2
        · exact dvd_trans (pow_dvd_pow 3 (by omega)) (hk3 k h)
    · obtain ⟨u, hu, hu1⟩ := exists_unit_of_val h1 h4
      refine ⟨L + 3, u, le_rfl, by omega, hu, hu1, fun k hk => ?_⟩
      rcases Nat.lt_or_ge k 3 with h | h
      · obtain rfl : k = 2 := by omega
        exact dvd_trans (pow_dvd_pow 3 (by omega)) h2
      · exact dvd_trans (pow_dvd_pow 3 (by omega)) (hk3 k h)
  obtain ⟨t, u, ht1, ht2, hu, hu1, hk⟩ := key
  exact (card_roots_le_of_linear (by omega) hu hu1 hk n).trans
    (Nat.pow_le_pow_right (by norm_num) (by omega))

/-- Level `L`, outside the shifted quadratic and deep strata. -/
def ZLin (L e : ℕ) (w w' : List ℕ) : Prop :=
  ZoomLevel L e w w' ∧ ¬ ShiftQuad L e w w' ∧ ¬ ShiftDeep L e w w'

open Classical in
/-- **The shifted linear stratum carries at most `243` per zoom level `L < v_3 e`.** -/
@[blueprint (title := "Shifted linear stratum: at a zoom level L with 3^(L+1) | e, pairs outside the shifted quadratic and deep strata carry at most 243")]
theorem diskCollOf_zLin_le {e L : ℕ} (he : 3 ^ (L + 1) ∣ e) (n : ℕ) :
    diskCollOf (ZLin L) e n ≤ 243 := by
  rcases le_or_gt n L with hnL | hLn
  · unfold diskCollOf
    rw [tsum_congr fun p => by
      rw [if_neg (fun h => by
        have := (zoomLevel_decomp (n := n) (by simp) (by simp) h.1).1; omega), mul_zero],
      tsum_zero]
    norm_num
  have hterm : ∀ p : (Fin n → ℕ) × (Fin n → ℕ),
      wt p.1 * wt p.2 * (if ZLin L e (List.ofFn p.1) (List.ofFn p.2) then
        (3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) / 3 ^ n else 0) ≤
      (3 : ℝ) ^ (L + 5) * (wt p.1 * wt p.2 *
        (if PrefixEv AgreeStep 0 L (List.ofFn p.1) (List.ofFn p.2) then (1 : ℝ) else 0)) := by
    intro p
    have hw : 0 ≤ wt p.1 * wt p.2 := mul_nonneg (wt_nonneg _) (wt_nonneg _)
    by_cases hP : ZLin L e (List.ofFn p.1) (List.ofFn p.2)
    · rw [if_pos hP, if_pos (prefixEv_of_take_eq le_rfl hP.1.1), mul_one]
      have hc : (diskCount e n (List.ofFn p.1) (List.ofFn p.2) : ℝ) ≤ 3 ^ (L + 4) := by
        have := diskCount_le_of_shiftLinear (n := n) he hP.1.1 (by simp; omega) hP.2.1 hP.2.2
        exact_mod_cast this
      have h3 : (3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) / 3 ^ n ≤
          3 ^ (L + 5) := by
        rw [div_le_iff₀ (by positivity), pow_succ, show L + 5 = L + 4 + 1 by ring, pow_succ]
        have : (0 : ℝ) < 3 ^ n := by positivity
        nlinarith
      calc wt p.1 * wt p.2 * ((3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) /
            3 ^ n) ≤ wt p.1 * wt p.2 * 3 ^ (L + 5) := mul_le_mul_of_nonneg_left h3 hw
        _ = _ := by ring
    · rw [if_neg hP, mul_zero]
      positivity
  unfold diskCollOf
  have hs2 : Summable (fun p : (Fin n → ℕ) × (Fin n → ℕ) => (3 : ℝ) ^ (L + 5) * (wt p.1 * wt p.2 *
      (if PrefixEv AgreeStep 0 L (List.ofFn p.1) (List.ofFn p.2) then (1 : ℝ) else 0))) :=
    (summable_wt_ite 1 (by norm_num) _).mul_left _
  calc _ ≤ ∑' p : (Fin n → ℕ) × (Fin n → ℕ), (3 : ℝ) ^ (L + 5) * (wt p.1 * wt p.2 *
        (if PrefixEv AgreeStep 0 L (List.ofFn p.1) (List.ofFn p.2) then (1 : ℝ) else 0)) :=
        Summable.tsum_le_tsum hterm (summable_stratum_term (ZLin L e) e n) hs2
    _ = 3 ^ (L + 5) * prefixMass AgreeStep 0 L n := by rw [tsum_mul_left]; rfl
    _ ≤ 3 ^ (L + 5) * (1 / 3) ^ (L - 0) := by
        gcongr
        exact prefixMass_le AgreeStep 0 (by norm_num)
          (fun k _ l l' hl hl' => agreeStep_weight k l l' hl hl') n L hLn.le
    _ = 243 := by
        rw [Nat.sub_zero, pow_add, mul_comm, ← mul_assoc, ← mul_pow]; norm_num

end NormalNumbers.CollatzMirror.Sibling
