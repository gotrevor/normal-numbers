/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.ZoomSplit

/-!
# The tied level: relative Newton height (lane G, lap 36)

For `e = 3^v q` (`3 ∤ q`, `v ≥ 2`) and a word pair whose common prefix has length `L = v − 1`,
the cubic disk coefficient has valuation **exactly `L + 6`** (`rel_newton_height`), whatever the
tails.  This is the `v_3 e = 1` fact (`newton_height` at `v = 1`: `v_3 c_3 = 6`) shifted by `L`:
the tied level is a shifted copy of the `v = 1` problem, and its shifted `Deep8` stratum
(`3^{L+7} ∣ c_3`) is empty.  So the failure mode flagged at lap 35 (relative Newton height
failing) does not occur.

Proof, in the variable `Y = r − 2` (`c_k = 9^k Y_k`).  The zoom identity gives
`F = Λ·U + 3^L Y₂^S·F_e(t, t')` with `Λ = 1 − (Y+2)^{2e}`, `U = W_p − 3^L (Y+2)^S = 1 + 3R`.
Then `Y_3 = Λ_3 + 3(ΛR)_3 + 3^L ((Y+2)^S F_e(t,t'))_3`; the coefficients `Λ_i`, `i ≤ 3`, are
divisible by `3^{v−1}` (`3 C(2e, 3) = e(2e−1)(2e−2)`, `C(2e, 2) = e(2e−1)`), so the last two terms
are divisible by `3^v`, and `Λ_3 = −2^{2e−3} C(2e, 3)` has valuation exactly `v − 1`.
-/

namespace NormalNumbers.CollatzMirror.Sibling

open Finset Polynomial

theorem coeff_three_mul (f g : ℤ[X]) :
    (f * g).coeff 3 = f.coeff 0 * g.coeff 3 + f.coeff 1 * g.coeff 2 + f.coeff 2 * g.coeff 1 +
      f.coeff 3 * g.coeff 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ]

theorem three_mul_choose_three (f : ℕ) :
    3 * ((2 * (f + 1)).choose 3 : ℤ) = (f + 1) * (2 * f + 1) * (2 * f) := by
  have := Nat.descFactorial_eq_factorial_mul_choose (2 * (f + 1)) 3
  simp [Nat.descFactorial_succ, Nat.factorial] at this
  have h : (2 * (f + 1) - 2) * ((2 * (f + 1) - 1) * (2 * (f + 1))) =
      6 * (2 * (f + 1)).choose 3 := by rw [← this]
  have h2 : (2 * f) * ((2 * f + 1) * (2 * (f + 1))) = 6 * (2 * (f + 1)).choose 3 := by
    rw [← h]; congr 2
  have h3 : ((2 * f) * ((2 * f + 1) * (2 * (f + 1))) : ℤ) = 6 * ((2 * (f + 1)).choose 3 : ℤ) := by
    exact_mod_cast h2
  linarith

theorem choose_two_eq (e : ℕ) : ((2 * e).choose 2 : ℤ) = e * (2 * e - 1) := by
  rw [Nat.choose_two_right]
  rcases e with _ | f
  · simp
  · have : 2 * (f + 1) * (2 * (f + 1) - 1) / 2 = (f + 1) * (2 * f + 1) := by
      rw [show 2 * (f + 1) - 1 = 2 * f + 1 by omega, mul_assoc,
        Nat.mul_div_cancel_left _ (by norm_num)]
    rw [this]; push_cast; ring

/-- `v_3 C(2e, 3) = v − 1` for `e = 3^v q`, `3 ∤ q`, `v ≥ 1`. -/
theorem choose_three_val {v q : ℕ} (hq : ¬ 3 ∣ q) (hv : 1 ≤ v) :
    (3 : ℤ) ^ (v - 1) ∣ ((2 * (3 ^ v * q)).choose 3 : ℤ) ∧
      ¬ (3 : ℤ) ^ v ∣ ((2 * (3 ^ v * q)).choose 3 : ℤ) := by
  have hq0 : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; exact hq (dvd_zero 3))
  obtain ⟨f, hf⟩ : ∃ f, 3 ^ v * q = f + 1 := ⟨3 ^ v * q - 1, by
    have : 0 < 3 ^ v * q := Nat.mul_pos (by positivity) hq0
    omega⟩
  have key := three_mul_choose_three f
  rw [← hf] at key
  have hf' : ((f : ℤ) + 1) = 3 ^ v * q := by exact_mod_cast hf.symm
  rw [hf'] at key
  obtain ⟨u, rfl⟩ : ∃ u, v = u + 1 := ⟨v - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  -- `2f + 1 ≡ 2f ≡ … ` : neither `2f + 1` nor `2f` is divisible by 3, since `f ≡ −1 mod 3`
  have hf3 : (f : ℤ) = 3 * (3 ^ u * q) - 1 := by rw [pow_succ] at hf'; linarith
  have hA : ¬ (3 : ℤ) ∣ 2 * f + 1 := by
    rw [hf3]; generalize (3 : ℤ) ^ u * q = M; intro h; omega
  have hB : ¬ (3 : ℤ) ∣ 2 * f := by
    rw [hf3]; generalize (3 : ℤ) ^ u * q = M; intro h; omega
  have hcop : IsCoprime ((3 : ℤ) ^ (u + 1)) ((2 * f + 1) * (2 * f)) :=
    (((Int.prime_three.coprime_iff_not_dvd).2 (fun h =>
      (Int.prime_three.dvd_mul.1 h).elim hA hB))).pow_left
  constructor
  · have h1 : (3 : ℤ) ^ (u + 1) ∣ 3 * ((2 * (3 ^ (u + 1) * q)).choose 3 : ℤ) :=
      ⟨q * ((2 * f + 1) * (2 * f)), by rw [key]; ring⟩
    rw [pow_succ, mul_comm (3 ^ u)] at h1
    exact (mul_dvd_mul_iff_left (by norm_num)).1 h1
  · intro h
    have h1 : (3 : ℤ) ^ (u + 1) * 3 ∣ 3 ^ (u + 1) * q * ((2 * f + 1) * (2 * f)) := by
      rw [← mul_assoc, ← key]; rw [mul_comm]; exact mul_dvd_mul_left 3 h
    rw [mul_assoc] at h1
    have h2 := (mul_dvd_mul_iff_left (by positivity)).1 h1
    rcases Int.prime_three.dvd_mul.1 h2 with h | h
    · exact hq (by exact_mod_cast h)
    · exact (Int.prime_three.dvd_mul.1 h).elim hA hB

/-- The coefficients `Λ_i`, `i ≤ 3`, of `1 − (Y+2)^{2e}` are divisible by `3^{v−1}`. -/
theorem lam_coeff_dvd {v q : ℕ} (hq : ¬ 3 ∣ q) (hv : 1 ≤ v) {i : ℕ} (hi : i ≤ 3) :
    (3 : ℤ) ^ (v - 1) ∣ (1 - (X + C (2 : ℤ)) ^ (2 * (3 ^ v * q))).coeff i := by
  rw [coeff_sub, coeff_X_add_C_pow]
  have h3v : (3 : ℤ) ^ (v - 1) ∣ 3 ^ v := pow_dvd_pow 3 (by omega)
  interval_cases i
  · have := disk_lambda_dvd (v := v) hq (0 : ℤ)
    simp only [mul_zero, add_zero] at this
    simp only [Polynomial.coeff_one_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.sub_zero]
    exact dvd_trans (pow_dvd_pow 3 (by omega)) this
  · simp only [coeff_one, one_ne_zero, if_false, zero_sub, Nat.choose_one_right, dvd_neg]
    exact dvd_mul_of_dvd_right (dvd_trans h3v ⟨2 * q, by push_cast; ring⟩) _
  · simp only [coeff_one, OfNat.ofNat_ne_zero, if_false, zero_sub, dvd_neg]
    rw [choose_two_eq]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_trans h3v ⟨q, by push_cast; ring⟩) _) _
  · simp only [coeff_one, OfNat.ofNat_ne_zero, if_false, zero_sub, dvd_neg]
    exact dvd_mul_of_dvd_right (choose_three_val hq hv).1 _

/-- **Relative Newton height (lap 36).**  For `e = 3^v q` (`3 ∤ q`, `v ≥ 2`) and a word pair with
common prefix of length `v − 1`, the cubic disk coefficient has valuation exactly `v + 5`. -/
@[blueprint (title := "Relative Newton height: at common-prefix level v_3(e) - 1 the cubic disk coefficient has valuation exactly v_3(e) + 5, the v = 1 Newton height shifted by the level")]
theorem rel_newton_height {v q : ℕ} (hq : ¬ 3 ∣ q) (hv : 2 ≤ v) (p t t' : List ℕ)
    (hp : p.length = v - 1) :
    (3 : ℤ) ^ (v + 5) ∣ (pairPolyS (3 ^ v * q) (p ++ t) (p ++ t')).coeff 3 ∧
      ¬ (3 : ℤ) ^ (v + 6) ∣ (pairPolyS (3 ^ v * q) (p ++ t) (p ++ t')).coeff 3 := by
  set e := 3 ^ v * q with he
  set Y2 : ℤ[X] := X + C 2 with hY2
  set Λ : ℤ[X] := 1 - Y2 ^ (2 * e) with hΛ
  have hΛd : ∀ i, i ≤ 3 → (3 : ℤ) ^ (v - 1) ∣ Λ.coeff i := fun i hi => lam_coeff_dvd hq (by omega) hi
  obtain ⟨Q, hQ⟩ := wordVal_eq_one_add_three Y2 p
  obtain ⟨Q1, hQ1⟩ := wordVal_eq_one_add_three Y2 t
  obtain ⟨Q2, hQ2⟩ := wordVal_eq_one_add_three Y2 t'
  obtain ⟨u, hu⟩ : ∃ u, v - 1 = u + 1 := ⟨v - 2, by omega⟩
  set R : ℤ[X] := Q - 3 ^ u * Y2 ^ letterSum p with hR
  set P2 : ℤ[X] := Λ + 3 * (Q1 - Y2 ^ (2 * e) * Q2) with hP2
  have hz : pairPolyY e (p ++ t) (p ++ t') =
      Λ + 3 * (Λ * R) + C (3 ^ (u + 1)) * (Y2 ^ letterSum p * P2) := by
    unfold pairPolyY
    rw [pair_zoom, hp, hu, hQ, hQ1, hQ2]
    simp only [hΛ, hR, hP2, map_pow]
    rw [show (C (3 : ℤ)) = 3 from rfl]; ring
  have hP2d : ∀ j, j ≤ 3 → (3 : ℤ) ∣ P2.coeff j := by
    intro j hj
    have h3 : (3 : ℤ[X]) = C 3 := rfl
    rw [hP2, coeff_add, h3, coeff_C_mul]
    exact dvd_add (dvd_trans (dvd_pow_self 3 (by omega : v - 1 ≠ 0)) (hΛd j hj)) (dvd_mul_right _ _)
  have hY3 : (pairPolyY e (p ++ t) (p ++ t')).coeff 3 = Λ.coeff 3 +
      3 * (Λ * R).coeff 3 + 3 ^ (u + 1) * (Y2 ^ letterSum p * P2).coeff 3 := by
    rw [hz, coeff_add, coeff_add, coeff_C_mul, show (3 : ℤ[X]) = C 3 from rfl, coeff_C_mul]
  have hA : (3 : ℤ) ^ (u + 1) ∣ (Λ * R).coeff 3 := by
    rw [← hu, coeff_three_mul]
    exact dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_left (hΛd 0 (by omega)) _)
      (dvd_mul_of_dvd_left (hΛd 1 (by omega)) _)) (dvd_mul_of_dvd_left (hΛd 2 (by omega)) _))
      (dvd_mul_of_dvd_left (hΛd 3 le_rfl) _)
  have hB : (3 : ℤ) ∣ (Y2 ^ letterSum p * P2).coeff 3 := by
    rw [coeff_three_mul]
    exact dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (hP2d 3 le_rfl) _)
      (dvd_mul_of_dvd_right (hP2d 2 (by omega)) _)) (dvd_mul_of_dvd_right (hP2d 1 (by omega)) _))
      (dvd_mul_of_dvd_right (hP2d 0 (by omega)) _)
  have hL3 : Λ.coeff 3 = -(2 ^ (2 * e - 3) * ((2 * e).choose 3 : ℤ)) := by
    rw [hΛ, coeff_sub, coeff_X_add_C_pow]; simp [coeff_one]
  obtain ⟨hc1, hc2⟩ := choose_three_val hq (by omega : 1 ≤ v)
  rw [hu] at hc1
  have hc2' : ¬ (3 : ℤ) ^ (u + 2) ∣ ((2 * e).choose 3 : ℤ) := by
    rw [show u + 2 = v by omega]; exact hc2
  -- the tail terms are divisible by `3^{u+2} = 3^v`
  have hT : (3 : ℤ) ^ (u + 2) ∣ 3 * (Λ * R).coeff 3 + 3 ^ (u + 1) * (Y2 ^ letterSum p * P2).coeff 3 := by
    obtain ⟨a, ha⟩ := hA
    obtain ⟨b, hb⟩ := hB
    exact ⟨a + b, by rw [ha, hb]; ring⟩
  have hY : (3 : ℤ) ^ (u + 1) ∣ (pairPolyY e (p ++ t) (p ++ t')).coeff 3 ∧
      ¬ (3 : ℤ) ^ (u + 2) ∣ (pairPolyY e (p ++ t) (p ++ t')).coeff 3 := by
    rw [hY3, add_assoc]
    constructor
    · refine dvd_add ?_ (dvd_trans (pow_dvd_pow 3 (by omega)) hT)
      rw [hL3, dvd_neg]; exact dvd_mul_of_dvd_right hc1 _
    · intro h
      have h' := (dvd_add_left hT).1 h
      rw [hL3, dvd_neg] at h'
      have hcop : IsCoprime ((3 : ℤ) ^ (u + 2)) (2 ^ (2 * e - 3)) := by
        apply IsCoprime.pow; rw [Int.isCoprime_iff_gcd_eq_one]; rfl
      exact hc2' (hcop.dvd_of_dvd_mul_left h')
  rw [coeff_pairPolyS_eq, show (9 : ℤ) ^ 3 = 3 ^ 6 by norm_num,
    show v + 5 = 6 + (u + 1) by omega, show v + 6 = 6 + (u + 2) by omega, pow_add, pow_add]
  exact ⟨mul_dvd_mul_left _ hY.1, fun h => hY.2 ((mul_dvd_mul_iff_left (by norm_num : (3 : ℤ) ^ 6 ≠ 0)).1 (by rwa [pow_add] at h))⟩

end NormalNumbers.CollatzMirror.Sibling
