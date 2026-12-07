/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.ZoomCancel

/-!
# The shifted Taylor shape of a zoom level (lane G, lap 37)

For the `v = 1` problem every disk coefficient satisfies `3^{2k} ∣ c_k`
(`three_pow_dvd_coeff_pairPolyS`); the strata engines (Quad, DeepQuad, QuadA, Lin6, the Cubic7
counts) consume exactly this.  At a zoom level the same shape holds **shifted by the level**:

**Theorem** (`zoom_coeff_dvd`).  If `3^{L+1} ∣ e` and the two words share a prefix of length
`L`, then `3^{L + min(2k, k+7)} ∣ c_k` for every `k`.

So a pair at the tied level `L = v_3 e − 1` (or any level `L < v_3 e`) has the `v = 1` Taylor shape
with every valuation raised by `L` (for `k ≤ 7` exactly `3^{L+2k}`; for large `k` a loss of
`⌊log_3 k⌋ − 1` that the engines never see, since they read `c_k`, `k ≥ 4`, only up to `3^{L+9}`).

Proof, in `Y = r − 2` (`c_k = 9^k Y_k`): the zoom identity gives
`Y_k = (Λ·U)_k + 3^L((Y+2)^S F_e(t, t'))_k`, `Λ = 1 − (Y+2)^{2e}`.  The second term is
`3^L·integer`.  In `(Λ U)_k = Σ_i Λ_i U_{k−i}`: `Λ_0 = 1 − 4^e` has `3^{L+2} ∣ Λ_0` (LTE), and
for `i ≥ 1`, `Λ_i = −2^{2e−i} C(2e, i)` with `i·C(2e, i) = 2e·C(2e−1, i−1)`, so
`3^{L+1−v_3 i} ∣ C(2e, i)` (`kummer_dvd`), and `3^{v_3 i} ≤ i ≤ k` absorbs the loss.
-/

namespace NormalNumbers.CollatzMirror.Sibling

open Finset Polynomial

theorem add_six_le_three_pow : ∀ j : ℕ, 2 ≤ j → j + 6 ≤ 3 ^ j
  | 0, h => absurd h (by norm_num)
  | 1, h => absurd h (by norm_num)
  | 2, _ => by norm_num
  | j + 3, _ => by
      have := add_six_le_three_pow (j + 2) (by omega)
      rw [pow_succ]; omega

/-- **Kummer-type bound.**  If `3^{L+1} ∣ e` and `1 ≤ i ≤ k`, then
`3^{L + min(2k, k+7)} ∣ 9^k C(2e, i)`. -/
theorem kummer_dvd {L e i k : ℕ} (he : 3 ^ (L + 1) ∣ e) (hi : 1 ≤ i) (hik : i ≤ k) :
    3 ^ (L + min (2 * k) (k + 7)) ∣ 9 ^ k * (2 * e).choose i := by
  rcases Nat.eq_zero_or_pos e with rfl | he0
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  have h9 : (9 : ℕ) ^ k = 3 ^ (2 * k) := by rw [pow_mul]; norm_num
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  have hid := Nat.add_one_mul_choose_eq (2 * e - 1) i'
  rw [show 2 * e - 1 + 1 = 2 * e by omega] at hid
  have h2 : 3 ^ (L + 1) ∣ (2 * e).choose (i' + 1) * (i' + 1) := by
    rw [← hid]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right he 2) _
  obtain ⟨j, i'', hnd, hi''⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := i' + 1) (by omega) 3
    (by norm_num)
  have hcop : Nat.Coprime (3 ^ (L + 1)) i'' :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 hnd)
  have h3 : 3 ^ (L + 1) ∣ (2 * e).choose (i' + 1) * 3 ^ j := by
    have h2' : 3 ^ (L + 1) ∣ (2 * e).choose (i' + 1) * 3 ^ j * i'' := by
      rw [mul_assoc, ← hi'']; exact h2
    exact hcop.dvd_of_dvd_mul_right h2'
  have hjk : 3 ^ j ≤ k := by
    have hi0 : 0 < i'' := Nat.pos_of_ne_zero (by rintro rfl; simp at hi'')
    have : 3 ^ j ≤ i' + 1 := by rw [hi'']; exact Nat.le_mul_of_pos_right _ hi0
    omega
  have hj2 : 2 ≤ j → j + 6 ≤ k := fun h => (add_six_le_three_pow j h).trans hjk
  rw [h9]
  rcases le_or_gt j (L + 1) with hjL | hjL
  · have h4 : 3 ^ (L + 1 - j) ∣ (2 * e).choose (i' + 1) := by
      have : 3 ^ (L + 1 - j) * 3 ^ j ∣ (2 * e).choose (i' + 1) * 3 ^ j := by
        rwa [← pow_add, Nat.sub_add_cancel hjL]
      exact Nat.dvd_of_mul_dvd_mul_right (by positivity) this
    have h5 : 3 ^ (2 * k + (L + 1 - j)) ∣ 3 ^ (2 * k) * (2 * e).choose (i' + 1) := by
      rw [pow_add]; exact mul_dvd_mul_left _ h4
    refine dvd_trans (pow_dvd_pow 3 ?_) h5
    rcases le_or_gt j 1 with h | h
    · have := min_le_left (2 * k) (k + 7); omega
    · have := hj2 h; have := min_le_right (2 * k) (k + 7); omega
  · refine dvd_trans (pow_dvd_pow 3 ?_) (dvd_mul_right _ _)
    have := hj2 (by omega); have := min_le_right (2 * k) (k + 7); omega

/-- `3^{L+2} ∣ 1 − 4^e` when `3^{L+1} ∣ e`. -/
theorem lam_zero_dvd {L e : ℕ} (he : 3 ^ (L + 1) ∣ e) : (3 : ℤ) ^ (L + 2) ∣ 1 - 2 ^ (2 * e) := by
  obtain ⟨q, rfl⟩ := he
  obtain ⟨m, hm, -⟩ := lte_three_pow_mod (x := 4) (y := 1) (by norm_num) (by norm_num) (L + 1)
  have h1 : (3 : ℤ) ^ (L + 2) ∣ 4 ^ 3 ^ (L + 1) - 1 := by
    rw [one_pow] at hm; rw [hm]; exact ⟨m, by ring⟩
  have h2 := sub_dvd_pow_sub_pow ((4 : ℤ) ^ 3 ^ (L + 1)) 1 q
  rw [one_pow, ← pow_mul] at h2
  rw [show (2 : ℤ) ^ (2 * (3 ^ (L + 1) * q)) = 4 ^ (3 ^ (L + 1) * q) by
    rw [pow_mul]; norm_num, ← dvd_neg, neg_sub]
  exact dvd_trans h1 h2

/-- **The shifted Taylor shape (lap 37).**  If `3^{L+1} ∣ e` and the words share a prefix of
length `L`, every disk coefficient satisfies `3^{L + min(2k, k+7)} ∣ c_k`. -/
@[blueprint (title := "Shifted Taylor shape: a word pair with a common prefix of length L, with 3^(L+1) dividing e, has disk coefficients divisible by 3^(L + min(2k, k+7)), the v = 1 shape raised by L")]
theorem zoom_coeff_dvd {L e : ℕ} (he : 3 ^ (L + 1) ∣ e) (p t t' : List ℕ) (hp : p.length = L)
    (k : ℕ) : (3 : ℤ) ^ (L + min (2 * k) (k + 7)) ∣ (pairPolyS e (p ++ t) (p ++ t')).coeff k := by
  set Y2 : ℤ[X] := X + C 2 with hY2
  set Λ : ℤ[X] := 1 - Y2 ^ (2 * e) with hΛ
  set U : ℤ[X] := wordVal Y2 p - 3 ^ L * Y2 ^ letterSum p with hU
  have hz : pairPolyY e (p ++ t) (p ++ t') =
      Λ * U + C ((3 : ℤ) ^ L) * (Y2 ^ letterSum p * pairPolyY e t t') := by
    unfold pairPolyY
    rw [pair_zoom, hp]
    simp only [hΛ, hU, map_pow]
    rw [show (C (3 : ℤ)) = 3 from rfl]; ring
  have hmin : min (2 * k) (k + 7) ≤ 2 * k := min_le_left _ _
  have h9 : (9 : ℤ) ^ k = 3 ^ (2 * k) := by rw [pow_mul]; norm_num
  rw [coeff_pairPolyS_eq, hz, coeff_add, coeff_C_mul, mul_add]
  refine dvd_add ?_ ?_
  · rw [coeff_mul, Finset.mul_sum]
    refine Finset.dvd_sum fun x hx => ?_
    have hxk : x.1 + x.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    rw [← mul_assoc]
    refine dvd_mul_of_dvd_left ?_ _
    rcases Nat.eq_zero_or_pos x.1 with h0 | h0
    · rw [h0, hΛ, coeff_sub, Polynomial.coeff_one_zero, hY2, coeff_X_add_C_pow, Nat.choose_zero_right,
        Nat.sub_zero, Nat.cast_one, mul_one, h9]
      have h1 : (3 : ℤ) ^ L ∣ 1 - 2 ^ (2 * e) :=
        dvd_trans (pow_dvd_pow 3 (by omega)) (lam_zero_dvd he)
      rw [pow_add, mul_comm ((3 : ℤ) ^ L)]
      exact mul_dvd_mul (pow_dvd_pow 3 hmin) h1
    · rw [hΛ, coeff_sub, coeff_one, if_neg (by omega), zero_sub, hY2, coeff_X_add_C_pow, mul_neg,
        dvd_neg, mul_comm ((2 : ℤ) ^ _), ← mul_assoc]
      refine dvd_mul_of_dvd_left ?_ _
      have := kummer_dvd (L := L) (k := k) he h0 (by omega)
      exact_mod_cast this
  · rw [← mul_assoc, mul_comm ((9 : ℤ) ^ k), mul_assoc, h9, pow_add]
    exact mul_dvd_mul_left _ (dvd_mul_of_dvd_left (pow_dvd_pow 3 hmin) _)

end NormalNumbers.CollatzMirror.Sibling
