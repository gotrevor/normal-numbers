/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.ZoomRecShape
import NormalNumbers.CollatzMirror.ZoomStrata

/-!
# The sub-recursion is the `v = 1` problem shifted by `L + 1` (lane G, lap 39)

The open node `ZoomRecLowBounded` collects the pairs whose first disagreement `(a, a')` at a level
`L ≤ v_3 e − 2` has `6 ∣ a' − a`.  Lap 38 split it by the tail gap `e₁ = e + (a' − a)/2` into
`lt`/`eq`/`gt` and found the `eq` class undesigned (`tiedRec_cubic_witness`).  This module replaces
that split by the Taylor shape.

**Theorem** (`rec_shape`).  If `3^{L+2} ∣ e`, the words share a prefix of length `L`, and their
next letters satisfy `a ≡ a' mod 6`, then the disk polynomial has the zoom shape **at shift
`L + 1`**: `3^{L+1+min(2k, k+7)} ∣ c_k` for every `k`, and `3^{L+2+2k} ∣ c_k` for `k ≤ 2`.
These are exactly the hypotheses of the shift-`(L+1)` strata engines, although the words share
only `L` letters.  Proof: in `Y = r − 2`,
`Y_k = (Λ U)_k + 3^L((Y+2)^S Q)_k`, `Q = F_e(a :: t, a' :: t') = Λ + 3H`.  With `3^{L+2} ∣ e` the
`Λ`-part has the shift-`(L+1)` bound (`kummer_dvd`, `lam_zero_dvd` one level up).  In the tail,
`9 ∣ e` gives `3^{1 + min(2k,k+7)} ∣ 9^k Λ_i` (`kummer_dvd` at level 1), and
`H = (Y+2)^{a+1} F_{e₁}(t, t')` (or its mirror) with `3 ∣ e₁`, so `3 ∣ H_i` for `i ≤ 2`
(`three_dvd_pairPolyY_coeff`): that is the extra factor `3` of the low shape.

**Consequences.**
* `diskCount_le_of_shapeLinear`: the lap-37 linear engine over an abstract shape (any shift `M`).
* `diskCollOf_recLin_le`: the sub-recursion outside the shift-`(L+1)` quadratic and deep strata
  carries at most `729` per level.
* `not_shiftQuad_of_rec`: the sub-recursion never meets the shift-`L` quadratic stratum.
* Edge `zoomRecLowBounded_of_quad_deep : RecQuadBounded → RecDeepBounded → ZoomRecLowBounded`.

**Probe** (`experiments/collatz_mirror/sibling_l2/zoom10.py`, 6.4M pairs per row; the shape was
asserted on every sampled sub-recursion pair).  Mass of the sub-recursion at levels `L ≤ v − 2`:
shift-`(L+1)` linear part `0.12–0.15` per level (max exactly `3^{L+6}`: `729, 2187, 6561`);
`RecQuad` `0.006–0.034`; `RecDeep` `≤ 0.012` (a handful of pairs).  So the lap-38 `eq` class is not
a new mechanism: its mass is the linear stratum (proved here) plus the quadratic and deep strata
of the `v = 1` problem, shifted by `L + 1`.
-/

namespace NormalNumbers.CollatzMirror.Sibling

open Finset Polynomial
open NormalNumbers.CollatzMirror.Ratio (wt wt_nonneg)

/-! ### Coefficient lemmas -/

/-- If the coefficients `0, …, m` of `P` are divisible by `d`, so are those of `Q * P`. -/
theorem dvd_coeff_mul_of_low {d : ℤ} {P : ℤ[X]} {m : ℕ} (hP : ∀ i, i ≤ m → d ∣ P.coeff i)
    (Q : ℤ[X]) {j : ℕ} (hj : j ≤ m) : d ∣ (Q * P).coeff j := by
  rw [coeff_mul]
  refine Finset.dvd_sum fun x hx => ?_
  have hxk : x.1 + x.2 = j := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  exact dvd_mul_of_dvd_right (hP x.2 (by omega)) _

/-- The low coefficients of `Λ = 1 − (Y+2)^{2e}`: `3^{M+1} ∣ Λ_i` for `i ≤ 2` when `3^{M+1} ∣ e`. -/
theorem lam_low_dvd {M e : ℕ} (he : 3 ^ (M + 1) ∣ e) {i : ℕ} (hi : i ≤ 2) :
    (3 : ℤ) ^ (M + 1) ∣ (1 - (X + C (2 : ℤ)) ^ (2 * e)).coeff i := by
  obtain ⟨f, rfl⟩ := he
  rw [coeff_sub, coeff_X_add_C_pow]
  interval_cases i
  · rw [Polynomial.coeff_one_zero, Nat.choose_zero_right, Nat.sub_zero, Nat.cast_one, mul_one]
    exact dvd_trans (pow_dvd_pow 3 (by omega)) (lam_zero_dvd (dvd_mul_right _ f))
  · rw [coeff_one, if_neg (by norm_num), zero_sub, dvd_neg, Nat.choose_one_right]
    exact dvd_mul_of_dvd_right
      (show (3 : ℤ) ^ (M + 1) ∣ ((2 * (3 ^ (M + 1) * f) : ℕ) : ℤ) from
        ⟨2 * f, by push_cast; ring⟩) _
  · rw [coeff_one, if_neg (by norm_num), zero_sub, dvd_neg, choose_two_eq]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
      (show (3 : ℤ) ^ (M + 1) ∣ ((3 ^ (M + 1) * f : ℕ) : ℤ) from ⟨f, by push_cast; ring⟩) _) _

/-- The Kummer bound for `Λ`: `3^{M + min(2k, k+7)} ∣ 9^k Λ_i` for `i ≤ k` when `3^{M+1} ∣ e`. -/
theorem lam_kummer_dvd {M e i k : ℕ} (he : 3 ^ (M + 1) ∣ e) (hik : i ≤ k) :
    (3 : ℤ) ^ (M + min (2 * k) (k + 7)) ∣ 9 ^ k * (1 - (X + C (2 : ℤ)) ^ (2 * e)).coeff i := by
  have hmin : min (2 * k) (k + 7) ≤ 2 * k := min_le_left _ _
  have h9 : (9 : ℤ) ^ k = 3 ^ (2 * k) := by rw [pow_mul]; norm_num
  rcases Nat.eq_zero_or_pos i with rfl | h0
  · rw [coeff_sub, Polynomial.coeff_one_zero, coeff_X_add_C_pow, Nat.choose_zero_right,
      Nat.sub_zero, Nat.cast_one, mul_one, h9]
    have h1 : (3 : ℤ) ^ M ∣ 1 - 2 ^ (2 * e) :=
      dvd_trans (pow_dvd_pow 3 (by omega)) (lam_zero_dvd he)
    rw [pow_add, mul_comm ((3 : ℤ) ^ M)]
    exact mul_dvd_mul (pow_dvd_pow 3 hmin) h1
  · rw [coeff_sub, coeff_one, if_neg (by omega), zero_sub, coeff_X_add_C_pow, mul_neg,
      dvd_neg, mul_comm ((2 : ℤ) ^ _), ← mul_assoc]
    refine dvd_mul_of_dvd_left ?_ _
    have := kummer_dvd (L := M) (k := k) he h0 hik
    exact_mod_cast this

/-- The tail bracket of a sub-recursion pair: `a ≡ a' mod 6` and `3 ∣ e` give
`3 ∣ H_j` for `j ≤ 2`, `H = (Y+2)^{a+1} W_t − (Y+2)^{2e+a'+1} W_{t'}`. -/
theorem rec_bracket_low_dvd {e a a' : ℕ} (he : 3 ∣ e) (h2 : a % 2 = a' % 2) (h3 : a % 3 = a' % 3)
    (t t' : List ℕ) {j : ℕ} (hj : j ≤ 2) :
    (3 : ℤ) ∣ ((X + C (2 : ℤ)) ^ (a + 1) * wordVal (X + C (2 : ℤ)) t -
      (X + C (2 : ℤ)) ^ (2 * e + a' + 1) * wordVal (X + C (2 : ℤ)) t').coeff j := by
  set Y2 : ℤ[X] := X + C 2 with hY2
  rcases le_or_gt a (2 * e + a') with h | h
  · obtain ⟨f, hf⟩ : ∃ f, 2 * e + a' + 1 = (a + 1) + 2 * f := ⟨(2 * e + a' - a) / 2, by omega⟩
    have hf3 : 3 ∣ f := by omega
    have hH : Y2 ^ (a + 1) * wordVal Y2 t - Y2 ^ (2 * e + a' + 1) * wordVal Y2 t' =
        Y2 ^ (a + 1) * pairPolyY f t t' := by
      rw [hf, pow_add]; unfold pairPolyY; ring
    rw [hH]
    exact dvd_coeff_mul_of_low (fun i hi => three_dvd_pairPolyY_coeff hf3 t t' hi) _ hj
  · obtain ⟨f, hf⟩ : ∃ f, a + 1 = (2 * e + a' + 1) + 2 * f := ⟨(a - 2 * e - a') / 2, by omega⟩
    have hf3 : 3 ∣ f := by omega
    have hH : Y2 ^ (a + 1) * wordVal Y2 t - Y2 ^ (2 * e + a' + 1) * wordVal Y2 t' =
        -(Y2 ^ (2 * e + a' + 1) * pairPolyY f t' t) := by
      rw [hf, pow_add]; unfold pairPolyY; ring
    rw [hH, coeff_neg, dvd_neg]
    exact dvd_coeff_mul_of_low (fun i hi => three_dvd_pairPolyY_coeff hf3 t' t hi) _ hj

/-! ### The shape of the sub-recursion -/

/-- **The sub-recursion has the zoom shape at shift `L + 1`.**  If `3^{L+2} ∣ e`, the words share
a prefix `p` of length `L`, and the next letters satisfy `a ≡ a' mod 6`, then
`3^{L+1+min(2k,k+7)} ∣ c_k` for all `k` and `3^{L+2+2k} ∣ c_k` for `k ≤ 2`: the hypotheses of the
strata engines at shift `L + 1`, one more than the common prefix. -/
@[blueprint (title := "Zoom sub-recursion: a pair with common prefix L and next letters congruent mod 6 has the Taylor shape of shift L + 1 (3^(L+2) | e)")]
theorem rec_shape {L e : ℕ} (he : 3 ^ (L + 2) ∣ e) (p t t' : List ℕ) (hp : p.length = L)
    {a a' : ℕ} (h2 : a % 2 = a' % 2) (h3 : a % 3 = a' % 3) :
    (∀ k, (3 : ℤ) ^ (L + 1 + min (2 * k) (k + 7)) ∣
        (pairPolyS e (p ++ a :: t) (p ++ a' :: t')).coeff k) ∧
      (∀ k, k ≤ 2 → (3 : ℤ) ^ (L + 1 + 1 + 2 * k) ∣
        (pairPolyS e (p ++ a :: t) (p ++ a' :: t')).coeff k) := by
  have he9 : 3 ^ (1 + 1) ∣ e := dvd_trans (pow_dvd_pow 3 (by omega)) he
  have he3 : 3 ∣ e := dvd_trans (dvd_pow_self 3 (by omega)) he
  have he0 : 3 ^ (0 + 1) ∣ e := by simpa using he3
  set Y2 : ℤ[X] := X + C 2 with hY2
  set Λ : ℤ[X] := 1 - Y2 ^ (2 * e) with hΛ
  set U : ℤ[X] := wordVal Y2 p - 3 ^ L * Y2 ^ letterSum p with hU
  set H : ℤ[X] := Y2 ^ (a + 1) * wordVal Y2 t - Y2 ^ (2 * e + a' + 1) * wordVal Y2 t' with hH
  set Q : ℤ[X] := pairPolyY e (a :: t) (a' :: t') with hQdef
  have hz : pairPolyY e (p ++ a :: t) (p ++ a' :: t') =
      Λ * U + C ((3 : ℤ) ^ L) * (Y2 ^ letterSum p * Q) := by
    unfold pairPolyY
    rw [pair_zoom, hp]
    simp only [hΛ, hU, hQdef, pairPolyY, map_pow]
    rw [show (C (3 : ℤ)) = 3 from rfl]; ring
  have hQ : Q = Λ + C 3 * H := by
    rw [hQdef]; unfold pairPolyY
    rw [tail_cons_eq, hΛ, hH, hY2, show (C (3 : ℤ)) = 3 from rfl]
  have h9 : ∀ k : ℕ, (9 : ℤ) ^ k = 3 ^ (2 * k) := fun k => by rw [pow_mul]; norm_num
  have hHlow : ∀ i, i ≤ 2 → (3 : ℤ) ∣ H.coeff i := fun i hi =>
    rec_bracket_low_dvd he3 h2 h3 t t' hi
  constructor
  · intro k
    have hmin : min (2 * k) (k + 7) ≤ 2 * k := min_le_left _ _
    rw [coeff_pairPolyS_eq, hz, coeff_add, coeff_C_mul, mul_add]
    refine dvd_add ?_ ?_
    · rw [coeff_mul, Finset.mul_sum]
      refine Finset.dvd_sum fun x hx => ?_
      have hxk : x.1 + x.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
      rw [← mul_assoc]
      exact dvd_mul_of_dvd_left (lam_kummer_dvd (M := L + 1) he (by omega)) _
    · -- the tail: `3^{1 + min} ∣ 9^k Q_i` for every `i ≤ k`
      have hQi : ∀ i, i ≤ k → (3 : ℤ) ^ (1 + min (2 * k) (k + 7)) ∣ 9 ^ k * Q.coeff i := by
        intro i hi
        rw [hQ, coeff_add, coeff_C_mul, mul_add]
        refine dvd_add (lam_kummer_dvd (M := 1) he9 hi) ?_
        rw [h9, ← mul_assoc, mul_comm ((3 : ℤ) ^ (2 * k)), ← pow_succ']
        exact dvd_mul_of_dvd_left (pow_dvd_pow 3 (by omega)) _
      rw [coeff_mul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.dvd_sum fun x hx => ?_
      have hxk : x.1 + x.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
      have e1 : (9 : ℤ) ^ k * (3 ^ L * ((Y2 ^ letterSum p).coeff x.1 * Q.coeff x.2)) =
          3 ^ L * (Y2 ^ letterSum p).coeff x.1 * (9 ^ k * Q.coeff x.2) := by ring
      rw [e1, show L + 1 + min (2 * k) (k + 7) = L + (1 + min (2 * k) (k + 7)) by ring, pow_add]
      exact mul_dvd_mul (dvd_mul_right _ _) (hQi x.2 (by omega))
  · intro k hk
    have hΛd : ∀ i, i ≤ 2 → (3 : ℤ) ^ (L + 2) ∣ Λ.coeff i := fun i hi =>
      lam_low_dvd (M := L + 1) he hi
    have hQd : ∀ i, i ≤ 2 → (3 : ℤ) ^ 2 ∣ Q.coeff i := by
      intro i hi
      rw [hQ, coeff_add, coeff_C_mul]
      refine dvd_add (dvd_trans (pow_dvd_pow 3 (by omega)) (hΛd i hi)) ?_
      rw [pow_two]; exact mul_dvd_mul_left _ (hHlow i hi)
    have hY : (3 : ℤ) ^ (L + 2) ∣ (pairPolyY e (p ++ a :: t) (p ++ a' :: t')).coeff k := by
      rw [hz, coeff_add, coeff_C_mul]
      refine dvd_add ?_ ?_
      · rw [coeff_mul]
        refine Finset.dvd_sum fun x hx => ?_
        have hxk : x.1 + x.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
        exact dvd_mul_of_dvd_left (hΛd x.1 (by omega)) _
      · rw [pow_add]
        exact mul_dvd_mul_left _ (dvd_coeff_mul_of_low hQd _ hk)
    rw [coeff_pairPolyS_eq, h9, show L + 1 + 1 + 2 * k = 2 * k + (L + 2) by ring, pow_add]
    exact mul_dvd_mul_left _ hY

/-! ### The linear engine over an abstract shape -/

/-- **The linear stratum over an abstract shape (any shift `M`).**  A pair whose disk polynomial
has the zoom shape at shift `M` and lies in neither `ShiftQuad M` nor `ShiftDeep M` has at most
`3^{M+4}` disk roots.  (`diskCount_le_of_shiftLinear` is the case of a common prefix of length
`M`.) -/
theorem diskCount_le_of_shapeLinear {M e n : ℕ} {w w' : List ℕ}
    (hgen : ∀ k, (3 : ℤ) ^ (M + min (2 * k) (k + 7)) ∣ (pairPolyS e w w').coeff k)
    (hlow : ∀ k, k ≤ 2 → (3 : ℤ) ^ (M + 1 + 2 * k) ∣ (pairPolyS e w w').coeff k)
    (hq : ¬ ShiftQuad M e w w') (hd : ¬ ShiftDeep M e w w') :
    diskCount e n w w' ≤ 3 ^ (M + 4) := by
  set F := pairPolyS e w w' with hF
  have h1 : (3 : ℤ) ^ (M + 3) ∣ F.coeff 1 := hlow 1 (by norm_num)
  have h2 : (3 : ℤ) ^ (M + 5) ∣ F.coeff 2 := hlow 2 le_rfl
  have hk3 : ∀ k, 3 ≤ k → (3 : ℤ) ^ (M + 6) ∣ F.coeff k := by
    intro k hk
    have hm : 6 ≤ min (2 * k) (k + 7) := le_min (by omega) (by omega)
    exact dvd_trans (pow_dvd_pow 3 (by omega)) (hgen k)
  rw [diskCount_eq_card_pairPolyS]
  have key : ∃ t u, M + 3 ≤ t ∧ t ≤ M + 5 ∧ ¬ (3 : ℤ) ∣ u ∧ F.coeff 1 = u * 3 ^ t ∧
      ∀ k, 2 ≤ k → (3 : ℤ) ^ (t + 1) ∣ F.coeff k := by
    by_cases h4 : (3 : ℤ) ^ (M + 4) ∣ F.coeff 1
    · by_cases h5 : (3 : ℤ) ^ (M + 5) ∣ F.coeff 1
      · have h62 : (3 : ℤ) ^ (M + 6) ∣ F.coeff 2 := by
          by_contra h; exact hq ⟨h5, h2, h⟩
        have h61 : ¬ (3 : ℤ) ^ (M + 5 + 1) ∣ F.coeff 1 := fun h => hd ⟨h, h62⟩
        obtain ⟨u, hu, hu1⟩ := exists_unit_of_val h5 h61
        refine ⟨M + 5, u, by omega, le_rfl, hu, hu1, fun k hk => ?_⟩
        rcases Nat.lt_or_ge k 3 with h | h
        · obtain rfl : k = 2 := by omega
          exact h62
        · exact hk3 k h
      · obtain ⟨u, hu, hu1⟩ := exists_unit_of_val h4 h5
        refine ⟨M + 4, u, by omega, by omega, hu, hu1, fun k hk => ?_⟩
        rcases Nat.lt_or_ge k 3 with h | h
        · obtain rfl : k = 2 := by omega
          exact h2
        · exact dvd_trans (pow_dvd_pow 3 (by omega)) (hk3 k h)
    · obtain ⟨u, hu, hu1⟩ := exists_unit_of_val h1 h4
      refine ⟨M + 3, u, le_rfl, by omega, hu, hu1, fun k hk => ?_⟩
      rcases Nat.lt_or_ge k 3 with h | h
      · obtain rfl : k = 2 := by omega
        exact dvd_trans (pow_dvd_pow 3 (by omega)) h2
      · exact dvd_trans (pow_dvd_pow 3 (by omega)) (hk3 k h)
  obtain ⟨t, u, ht1, ht2, hu, hu1, hk⟩ := key
  exact (card_roots_le_of_linear (by omega) hu hu1 hk n).trans
    (Nat.pow_le_pow_right (by norm_num) (by omega))

/-! ### The sub-recursion split by the shift-`(L+1)` strata -/

/-- The shape of a sub-recursion pair of `n`-letter words. -/
theorem rec_shape_of_zoomRec {L e n : ℕ} (he : 3 ^ (L + 2) ∣ e) {w w' : List ℕ}
    (hw : w.length = n) (hw' : w'.length = n) (hz : ZoomRec L e w w') :
    (∀ k, (3 : ℤ) ^ (L + 1 + min (2 * k) (k + 7)) ∣ (pairPolyS e w w').coeff k) ∧
      (∀ k, k ≤ 2 → (3 : ℤ) ^ (L + 1 + 1 + 2 * k) ∣ (pairPolyS e w w').coeff k) := by
  obtain ⟨-, hlen, hdw, hdw'⟩ := zoomLevel_decomp hw hw' hz.1
  have := rec_shape he (w.take L) (w.drop (L + 1)) (w'.drop (L + 1)) hlen hz.2.1 hz.2.2
  rwa [← hdw, ← hdw'] at this

/-- **The sub-recursion never meets the shift-`L` quadratic stratum** (`3^{L+6} ∣ c_2`). -/
theorem not_shiftQuad_of_rec {L e n : ℕ} (he : 3 ^ (L + 2) ∣ e) {w w' : List ℕ}
    (hw : w.length = n) (hw' : w'.length = n) (hz : ZoomRec L e w w') :
    ¬ ShiftQuad L e w w' := fun h =>
  h.2.2 (by
    have := (rec_shape_of_zoomRec he hw hw' hz).2 2 le_rfl
    rwa [show L + 1 + 1 + 2 * 2 = L + 6 by ring] at this)

/-- Sub-recursion pairs outside the shift-`(L+1)` quadratic and deep strata. -/
def RecLin (L e : ℕ) (w w' : List ℕ) : Prop :=
  ZoomRec L e w w' ∧ ¬ ShiftQuad (L + 1) e w w' ∧ ¬ ShiftDeep (L + 1) e w w'

/-- Sub-recursion pairs in the shift-`(L+1)` quadratic stratum. -/
def RecQuad (L e : ℕ) (w w' : List ℕ) : Prop := ZoomRec L e w w' ∧ ShiftQuad (L + 1) e w w'

/-- Sub-recursion pairs in the shift-`(L+1)` deep stratum. -/
def RecDeep (L e : ℕ) (w w' : List ℕ) : Prop := ZoomRec L e w w' ∧ ShiftDeep (L + 1) e w w'

open Classical in
/-- **The linear part of the sub-recursion carries at most `729` per level** (`L ≤ v_3 e − 2`). -/
@[blueprint (title := "Zoom sub-recursion: outside the shift-(L+1) quadratic and deep strata it carries at most 729 per level")]
theorem diskCollOf_recLin_le {e L : ℕ} (he : 3 ^ (L + 2) ∣ e) (n : ℕ) :
    diskCollOf (RecLin L) e n ≤ 729 := by
  rcases le_or_gt n L with hnL | hLn
  · unfold diskCollOf
    rw [tsum_congr fun p => by
      rw [if_neg (fun h => by
        have := (zoomLevel_decomp (n := n) (by simp) (by simp) h.1.1).1; omega), mul_zero],
      tsum_zero]
    norm_num
  have hterm : ∀ p : (Fin n → ℕ) × (Fin n → ℕ),
      wt p.1 * wt p.2 * (if RecLin L e (List.ofFn p.1) (List.ofFn p.2) then
        (3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) / 3 ^ n else 0) ≤
      (3 : ℝ) ^ (L + 6) * (wt p.1 * wt p.2 *
        (if PrefixEv AgreeStep 0 L (List.ofFn p.1) (List.ofFn p.2) then (1 : ℝ) else 0)) := by
    intro p
    have hw : 0 ≤ wt p.1 * wt p.2 := mul_nonneg (wt_nonneg _) (wt_nonneg _)
    by_cases hP : RecLin L e (List.ofFn p.1) (List.ofFn p.2)
    · rw [if_pos hP, if_pos (prefixEv_of_take_eq le_rfl hP.1.1.1), mul_one]
      have hc : (diskCount e n (List.ofFn p.1) (List.ofFn p.2) : ℝ) ≤ 3 ^ (L + 5) := by
        obtain ⟨hgen, hlow⟩ := rec_shape_of_zoomRec (n := n) he (by simp) (by simp) hP.1
        have := diskCount_le_of_shapeLinear (n := n) hgen hlow hP.2.1 hP.2.2
        exact_mod_cast this
      have h3 : (3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) / 3 ^ n ≤
          3 ^ (L + 6) := by
        rw [div_le_iff₀ (by positivity), pow_succ, show L + 6 = L + 5 + 1 by ring, pow_succ]
        have : (0 : ℝ) < 3 ^ n := by positivity
        nlinarith
      calc wt p.1 * wt p.2 * ((3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) /
            3 ^ n) ≤ wt p.1 * wt p.2 * 3 ^ (L + 6) := mul_le_mul_of_nonneg_left h3 hw
        _ = _ := by ring
    · rw [if_neg hP, mul_zero]
      positivity
  unfold diskCollOf
  have hs2 : Summable (fun p : (Fin n → ℕ) × (Fin n → ℕ) => (3 : ℝ) ^ (L + 6) * (wt p.1 * wt p.2 *
      (if PrefixEv AgreeStep 0 L (List.ofFn p.1) (List.ofFn p.2) then (1 : ℝ) else 0))) :=
    (summable_wt_ite 1 (by norm_num) _).mul_left _
  calc _ ≤ ∑' p : (Fin n → ℕ) × (Fin n → ℕ), (3 : ℝ) ^ (L + 6) * (wt p.1 * wt p.2 *
        (if PrefixEv AgreeStep 0 L (List.ofFn p.1) (List.ofFn p.2) then (1 : ℝ) else 0)) :=
        Summable.tsum_le_tsum hterm (summable_stratum_term (RecLin L e) e n) hs2
    _ = 3 ^ (L + 6) * prefixMass AgreeStep 0 L n := by rw [tsum_mul_left]; rfl
    _ ≤ 3 ^ (L + 6) * (1 / 3) ^ (L - 0) := by
        gcongr
        exact prefixMass_le AgreeStep 0 (by norm_num)
          (fun k _ l l' hl hl' => agreeStep_weight k l l' hl hl') n L hLn.le
    _ = 729 := by
        rw [Nat.sub_zero, pow_add, mul_comm, ← mul_assoc, ← mul_pow]; norm_num

open Classical in
theorem diskCollOf_zoomRec_le_split (L e n : ℕ) :
    diskCollOf (ZoomRec L) e n ≤
      diskCollOf (RecLin L) e n + diskCollOf (RecQuad L) e n + diskCollOf (RecDeep L) e n := by
  unfold diskCollOf
  have s1 := summable_stratum_term (RecLin L e) e n
  have s2 := summable_stratum_term (RecQuad L e) e n
  have s3 := summable_stratum_term (RecDeep L e) e n
  rw [← Summable.tsum_add s1 s2, ← Summable.tsum_add (s1.add s2) s3]
  refine Summable.tsum_le_tsum (fun p => ?_) (summable_stratum_term (ZoomRec L e) e n)
    ((s1.add s2).add s3)
  have n1 := stratum_term_nonneg (RecLin L e (List.ofFn p.1) (List.ofFn p.2)) e n p
  have n2 := stratum_term_nonneg (RecQuad L e (List.ofFn p.1) (List.ofFn p.2)) e n p
  have n3 := stratum_term_nonneg (RecDeep L e (List.ofFn p.1) (List.ofFn p.2)) e n p
  by_cases hz : ZoomRec L e (List.ofFn p.1) (List.ofFn p.2)
  · rw [if_pos hz]
    by_cases hq : ShiftQuad (L + 1) e (List.ofFn p.1) (List.ofFn p.2)
    · rw [if_pos (show RecQuad L e _ _ from ⟨hz, hq⟩)]; linarith
    · by_cases hd : ShiftDeep (L + 1) e (List.ofFn p.1) (List.ofFn p.2)
      · rw [if_pos (show RecDeep L e _ _ from ⟨hz, hd⟩)]; linarith
      · rw [if_pos (show RecLin L e _ _ from ⟨hz, hq, hd⟩)]; linarith
  · rw [if_neg hz, mul_zero]; linarith

/-! ### The nodes -/

/-- **Node (lap 39), PROVED the same lap: `recQuadBounded` (`ZoomQuadShape.lean`).**  The
shift-`(L+1)` quadratic stratum of the sub-recursion.  Levels
`L + 2 ≤ v_3 e`.  This is the `v = 1` quadratic stratum (`quadStratumBounded`, proved) shifted by
`L + 1`, with the extra prefix event `a ≡ a' mod 6` (weight `2/189`); the port is the shifted
Quad engine over the abstract shape.  Probe (`zoom10.py`, 6.4M pairs): `0.006–0.034` per level. -/
def RecQuadBounded : Prop :=
  ∃ C : ℝ, ∀ e n L : ℕ, 9 ∣ e → L + 2 ≤ e.factorization 3 → diskCollOf (RecQuad L) e n ≤ C * 3 ^ L

/-- **Open node (lap 39): the shift-`(L+1)` deep stratum of the sub-recursion.**  The `v = 1` deep
stratum (`Lin6`, `DeepQuad`, `QuadA7` proved; `Cubic7` open) shifted by `L + 1`, except that
`v_3 c_3 = L + 7` is not forced (the lap-38 `eq` witness `tiedRec_cubic_witness`: `L + 10`).
Probe (`zoom10.py`): `≤ 0.012` per level, a handful of pairs in 25M. -/
def RecDeepBounded : Prop :=
  ∃ C : ℝ, ∀ e n L : ℕ, 9 ∣ e → L + 2 ≤ e.factorization 3 → diskCollOf (RecDeep L) e n ≤ C * 3 ^ L

/-- **Edge (lap 39): the low sub-recursion rests on its shift-`(L+1)` quadratic and deep
strata.** -/
@[blueprint (title := "Zoom sub-recursion: ZoomRecLowBounded follows from the bounds on its shift-(L+1) quadratic and deep strata")]
theorem zoomRecLowBounded_of_quad_deep (hq : RecQuadBounded) (hd : RecDeepBounded) :
    ZoomRecLowBounded := by
  obtain ⟨C₁, hC₁⟩ := hq
  obtain ⟨C₂, hC₂⟩ := hd
  refine ⟨729 + |C₁| + |C₂|, fun e n L h9 hL => ?_⟩
  have he : 3 ^ (L + 2) ∣ e := (pow_dvd_pow 3 hL).trans (Nat.ordProj_dvd e 3)
  have h3L : (1 : ℝ) ≤ 3 ^ L := one_le_pow₀ (by norm_num)
  have h1 := diskCollOf_zoomRec_le_split L e n
  have h2 := diskCollOf_recLin_le he n
  have h3 := (hC₁ e n L h9 hL).trans (mul_le_mul_of_nonneg_right (le_abs_self C₁) (by positivity))
  have h4 := (hC₂ e n L h9 hL).trans (mul_le_mul_of_nonneg_right (le_abs_self C₂) (by positivity))
  have := abs_nonneg C₁; have := abs_nonneg C₂
  nlinarith

/-- **Corollary (lap 39): objective B from `Cubic7Bounded`, the tied-level cancel class and the
sub-recursion's shift-`(L+1)` quadratic and deep strata.** -/
@[blueprint (title := "Objective B: DiskMeanBounded follows from Cubic7Bounded, the tied-level cancel-class bound and the sub-recursion's shifted quadratic and deep strata")]
theorem diskMeanBounded_of_cubic7_cancel_recQuadDeep (hc : Cubic7Bounded)
    (ht : ZoomCancelBounded) (hq : RecQuadBounded) (hd : RecDeepBounded) : DiskMeanBounded :=
  diskMeanBounded_of_cubic7_cancel_recLow hc ht (zoomRecLowBounded_of_quad_deep hq hd)

end NormalNumbers.CollatzMirror.Sibling
