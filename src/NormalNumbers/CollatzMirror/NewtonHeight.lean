/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.SingleWordHit
import Mathlib.Data.Nat.Choose.Lucas

/-!
# The Newton height of the disk polynomial (lane G, lap 31)

Write the collision polynomial of a word pair with gap difference `2e` in the disk variable,
`F(s) = h(2 + 9s)`, `h = wordVal X w − X^{2e} wordVal X w'` (`pairPolyS`).  Its coefficients are
`c_k = 9^k h^{[k]}(2)` (Hasse derivatives), and the only term of `h^{[k]}(2)` not divisible by `3` is
the one coming from the leading `1` of the second word: `−C(2e, k) 2^{2e−k}`.

* `coeff_pairPolyS`: `c_k = 9^k (−2^{2e−k} C(2e, k) + 3 m_k)` for `k ≥ 1`.
* `newton_height` (**the Newton height bound**): if `e = 3^v q` with `3 ∤ q`, the coefficient
  `c_{3^v}` has valuation exactly `2·3^v`, because `C(2e, 3^v) ≡ 2q ≢ 0 mod 3` (Lucas).  Every
  coefficient `c_k` with `k > 3^v` has valuation `≥ 2k > 2·3^v`.

So the Newton polygon of `F` on the unit disk has its last minimal vertex at an index `≤ 3^{v_3(e)}`:
by Strassmann, **every word pair has at most `3^{v_3(e)} ≤ e` collision parameters in the disk**,
counted 3-adically, whatever the words.  For `v_3(e) = 1` (`e = 3, 6, 12, 15, …`) the disk
polynomial is, up to a unit, a polynomial of degree at most `3`: its Newton height is at most `6`
(`c_3` has valuation exactly `6`, `c_k` for `k ≥ 4` valuation `≥ 8`).  This reduces the degenerate
gaps to the critical values of polynomials of degree `≤ 3` (lap 31).

Probe (`experiments/collatz_mirror/sibling_l2/newton.py`, `e = 3`, `n = 9`, 200k pairs, exact disk
counts): Newton height / Weierstrass degree `(3, 1)`: frequency `0.807`, mass `2.68`; `(4, 1)`:
`0.139`, `1.50`; `(5, 1)`: `0.006`, `0.06`; `(5, 2)`: `0.044`, `0.15`; `(6, 3)`: `0.004`, `0.011`;
nothing else occurs, as the theorem predicts.  `e = 9` (`v_3 = 2`): heights up to `7`, degrees up
to `3` in the sample (the bound allows `9`).
-/

namespace NormalNumbers.CollatzMirror.Sibling

open Polynomial

theorem map_wordVal {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S) (r : R) :
    ∀ w : List ℕ, f (wordVal r w) = wordVal (f r) w
  | [] => by simp [wordVal]
  | a :: w => by simp [wordVal, map_wordVal f r w, map_ofNat]

/-- Every word value is `1 + 3·(something)`, in any commutative ring. -/
theorem wordVal_eq_one_add_three {R : Type*} [CommRing R] (r : R) :
    ∀ w : List ℕ, ∃ Q : R, wordVal r w = 1 + 3 * Q
  | [] => ⟨0, by simp [wordVal]⟩
  | a :: w => ⟨r ^ (a + 1) * wordVal r w, by simp only [wordVal]; ring⟩

/-- The collision polynomial in the shifted variable `Y = r − 2` (its coefficients are the Hasse
derivatives of `h` at `2`). -/
noncomputable def pairPolyY (e : ℕ) (w w' : List ℕ) : ℤ[X] :=
  wordVal (X + C 2 : ℤ[X]) w - (X + C 2) ^ (2 * e) * wordVal (X + C 2 : ℤ[X]) w'

theorem pairPolyS_eq_comp (e : ℕ) (w w' : List ℕ) :
    pairPolyS e w w' = (pairPolyY e w w').comp (C 9 * X) := by
  have h2 : (compRingHom (C 9 * X : ℤ[X])) (X + C 2) = 2 + 9 * X := by
    simp only [coe_compRingHom, add_comp, X_comp, C_comp]
    rw [show (C (2 : ℤ)) = 2 by rfl, show (C (9 : ℤ)) = 9 by rfl]; ring
  rw [← coe_compRingHom_apply]
  unfold pairPolyY pairPolyS wordPolyS
  rw [map_sub, map_mul, map_pow, map_wordVal, map_wordVal, h2]

theorem coeff_pairPolyS_eq (e : ℕ) (w w' : List ℕ) (k : ℕ) :
    (pairPolyS e w w').coeff k = 9 ^ k * (pairPolyY e w w').coeff k := by
  rw [pairPolyS_eq_comp, comp_C_mul_X_coeff, mul_comm]

/-- **The coefficients of the disk polynomial.**  For `k ≥ 1`,
`c_k = 9^k (−2^{2e−k} C(2e, k) + 3 m)`. -/
theorem coeff_pairPolyY {e k : ℕ} (hk : 1 ≤ k) (w w' : List ℕ) :
    ∃ m : ℤ, (pairPolyY e w w').coeff k = -(2 ^ (2 * e - k) * ((2 * e).choose k : ℤ)) + 3 * m := by
  obtain ⟨Q, hQ⟩ := wordVal_eq_one_add_three (X + C 2 : ℤ[X]) w
  obtain ⟨Q', hQ'⟩ := wordVal_eq_one_add_three (X + C 2 : ℤ[X]) w'
  refine ⟨(Q - (X + C 2) ^ (2 * e) * Q').coeff k, ?_⟩
  have hY : pairPolyY e w w' = 1 - (X + C 2) ^ (2 * e) + 3 * (Q - (X + C 2) ^ (2 * e) * Q') := by
    unfold pairPolyY; rw [hQ, hQ']; ring
  have h3 : (3 : ℤ[X]) = C 3 := rfl
  rw [hY, coeff_add, coeff_sub, coeff_one, if_neg (by omega), coeff_X_add_C_pow, h3, coeff_C_mul]
  ring

theorem coeff_pairPolyS {e k : ℕ} (hk : 1 ≤ k) (w w' : List ℕ) :
    ∃ m : ℤ, (pairPolyS e w w').coeff k =
      9 ^ k * (-(2 ^ (2 * e - k) * ((2 * e).choose k : ℤ)) + 3 * m) := by
  obtain ⟨m, hm⟩ := coeff_pairPolyY (e := e) hk w w'
  exact ⟨m, by rw [coeff_pairPolyS_eq, hm]⟩

/-- Every coefficient `c_k` of the disk polynomial is divisible by `9^k`. -/
theorem nine_pow_dvd_coeff_pairPolyS (e k : ℕ) (w w' : List ℕ) :
    (9 : ℤ) ^ k ∣ (pairPolyS e w w').coeff k := by
  rw [coeff_pairPolyS_eq]; exact dvd_mul_right _ _

/-- Lucas: `C(3^v n, 3^v) ≡ n mod 3`. -/
theorem choose_three_pow_mul_modEq (n : ℕ) :
    ∀ v : ℕ, (3 ^ v * n).choose (3 ^ v) ≡ n [MOD 3]
  | 0 => by simpa using Nat.ModEq.refl n
  | v + 1 => by
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      have hl := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 3)
        (n := 3 ^ (v + 1) * n) (k := 3 ^ (v + 1))
      have h1 : 3 ^ (v + 1) * n % 3 = 0 :=
        Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) n)
      have h2 : 3 ^ (v + 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 3 (by omega))
      have h3 : 3 ^ (v + 1) * n / 3 = 3 ^ v * n := by
        rw [pow_succ, show 3 ^ v * 3 * n = 3 * (3 ^ v * n) by ring]; exact Nat.mul_div_cancel_left _ (by norm_num)
      have h4 : 3 ^ (v + 1) / 3 = 3 ^ v := by
        rw [pow_succ]; exact Nat.mul_div_cancel _ (by norm_num)
      rw [h1, h2, h3, h4, Nat.choose_self, one_mul] at hl
      exact hl.trans (choose_three_pow_mul_modEq n v)

theorem not_three_dvd_choose {v q : ℕ} (hq : ¬ 3 ∣ q) :
    ¬ (3 : ℤ) ∣ ((2 * (3 ^ v * q)).choose (3 ^ v) : ℤ) := by
  have hm := choose_three_pow_mul_modEq (2 * q) v
  rw [show 2 * (3 ^ v * q) = 3 ^ v * (2 * q) by ring]
  intro hd
  have hd' : 3 ∣ (3 ^ v * (2 * q)).choose (3 ^ v) := by exact_mod_cast hd
  have hc : (3 ^ v * (2 * q)).choose (3 ^ v) % 3 = 0 := Nat.mod_eq_zero_of_dvd hd'
  have : 3 ∣ 2 * q := by
    unfold Nat.ModEq at hm
    exact Nat.dvd_of_mod_eq_zero (by omega)
  rcases (Nat.Prime.dvd_mul Nat.prime_three).1 this with h | h
  · omega
  · exact hq h

/-- **The Newton height bound.**  If `e = 3^v q` with `3 ∤ q`, the coefficient `c_{3^v}` of the disk
polynomial of every word pair has valuation exactly `2·3^v`. -/
@[blueprint (title := "Newton height: for e = 3^v q (3 not dividing q) the disk polynomial coefficient c_(3^v) has valuation exactly 2·3^v, for every word pair")]
theorem newton_height {v q : ℕ} (hq : ¬ 3 ∣ q) (w w' : List ℕ) :
    (3 : ℤ) ^ (2 * 3 ^ v) ∣ (pairPolyS (3 ^ v * q) w w').coeff (3 ^ v) ∧
      ¬ (3 : ℤ) ^ (2 * 3 ^ v + 1) ∣ (pairPolyS (3 ^ v * q) w w').coeff (3 ^ v) := by
  have h9 : (9 : ℤ) ^ 3 ^ v = 3 ^ (2 * 3 ^ v) := by rw [pow_mul]; norm_num
  refine ⟨h9 ▸ nine_pow_dvd_coeff_pairPolyS _ _ w w', ?_⟩
  obtain ⟨m, hm⟩ := coeff_pairPolyS (e := 3 ^ v * q) (k := 3 ^ v) (Nat.one_le_pow _ _ (by norm_num)) w w'
  rw [hm, h9, pow_succ]
  intro hd
  have hd' : (3 : ℤ) ∣ -(2 ^ (2 * (3 ^ v * q) - 3 ^ v) * ((2 * (3 ^ v * q)).choose (3 ^ v) : ℤ)) +
      3 * m := (mul_dvd_mul_iff_left (by positivity)).1 hd
  have h1 : (3 : ℤ) ∣ 2 ^ (2 * (3 ^ v * q) - 3 ^ v) * ((2 * (3 ^ v * q)).choose (3 ^ v) : ℤ) := by
    have := dvd_sub hd' (dvd_mul_right (3 : ℤ) m)
    rwa [add_sub_cancel_right, dvd_neg] at this
  rcases (Int.prime_three.dvd_mul).1 h1 with h | h
  · exact absurd (Int.prime_three.dvd_of_dvd_pow h) (by norm_num : ¬ (3 : ℤ) ∣ 2)
  · exact not_three_dvd_choose hq h

/-- Coefficients beyond the Newton height index are strictly more divisible: `3^{2k} ∣ c_k`. -/
theorem three_pow_dvd_coeff_pairPolyS (e k : ℕ) (w w' : List ℕ) :
    (3 : ℤ) ^ (2 * k) ∣ (pairPolyS e w w').coeff k := by
  have h : (3 : ℤ) ^ (2 * k) = 9 ^ k := by rw [pow_mul]; norm_num
  rw [h]; exact nine_pow_dvd_coeff_pairPolyS e k w w'

end NormalNumbers.CollatzMirror.Sibling
