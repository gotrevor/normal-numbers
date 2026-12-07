/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjugateDrift.CollatzOriginalCarrierBridge

/-!
# Full quadratic residuals and coefficient-truncated transition carries

The full square of a rational run center cannot equal a nonsquare integer.
This does not imply that the coefficient-truncated square carry is nonzero.
The original `3x+1` itinerary of a genuine square root of 41 supplies an exact
zero at cutoff 10. No nonlinear reset is used.
-/

namespace NormalNumbers.ConjugateDrift.CollatzTransitionTruncation

open Finset Polynomial Function
open NormalNumbers.ConjugateDrift.CollatzBorel
open NormalNumbers.ConjugateDrift.CollatzStammer
open NormalNumbers.ConjugateDrift.CollatzCarry
open NormalNumbers.ConjugateDrift.CollatzCarryFamily
open NormalNumbers.ConjugateDrift.CollatzTransitionCarrier
open NormalNumbers.ConjugateDrift.CollatzOriginalCarrierBridge

/-- Stable coefficients of the square of the canonical transition carrier. -/
noncomputable def quadraticCoeff (b : ℕ → Bool) (e : ℕ) : ℚ :=
  ((transitionCarrierQ 3 b (e + 1)) ^ 2).coeff e

theorem quadraticCoeff_eq (b : ℕ → Bool) {e R : ℕ} (h : e < R) :
    quadraticCoeff b e = ((transitionCarrierQ 3 b R) ^ 2).coeff e := by
  apply (coeff_eq_of_X_pow_dvd (R := e + 1) ?_ (Nat.lt_succ_self e)).symm
  apply dvd_trans _ (sub_dvd_pow_sub_pow _ _ 2)
  unfold transitionCarrierQ
  rw [← mul_sub]
  exact dvd_mul_of_dvd_right (X_pow_dvd_bernQ_sub 3 b h) _

theorem bernQ_prefix_congr (q : ℕ) (b c : ℕ → Bool) (R : ℕ)
    (h : ∀ i, i < R → b i = c i) : bernQ q b R = bernQ q c R := by
  ext e
  by_cases he : e < R
  · rw [coeff_bernQ_lt q b e R he, coeff_bernQ_lt q c e R he, h e he]
    have ho : ones b 0 e = ones c 0 e := by
      unfold ones
      congr 1
      apply filter_congr
      intro i hi
      rw [h i ((mem_Ico.mp hi).2.trans he)]
    rw [ho]
  · rw [coeff_bernQ_ge q b R e (by omega), coeff_bernQ_ge q c R e (by omega)]

theorem quadratic_carry_prefix_congr (b c : ℕ → Bool) (d : ℚ) (R : ℕ)
    (h : ∀ i, i < R → b i = c i) :
    carrySum (quadraticCoeff b) d R = carrySum (quadraticCoeff c) d R := by
  unfold carrySum
  congr 1
  apply sum_congr rfl
  intro e he
  rw [quadraticCoeff_eq b (mem_range.mp he), quadraticCoeff_eq c (mem_range.mp he)]
  rw [transitionCarrierQ, transitionCarrierQ, bernQ_prefix_congr 3 b c R h]

/-- The finite prefix `1001001000`, extended by zeros only for computation. -/
def fortyOnePrefix (n : ℕ) : Bool := decide (n = 0 ∨ n = 3 ∨ n = 6)

theorem fortyOnePrefix_carrier :
    transitionCarrierQ 3 fortyOnePrefix 10 =
      (1 - C (1 / 3) * X) + (C (1 / 3) * X ^ 3 - C (1 / 9) * X ^ 4) +
        (C (1 / 9) * X ^ 6 - C (1 / 27) * X ^ 7) := by
  norm_num [transitionCarrierQ, bernQ, fortyOnePrefix, ones, Finset.range_add_one,
    Finset.filter_insert, Finset.filter_singleton]
  simp only [sub_mul, mul_add, mul_sub]
  ext e
  cases e with
  | zero => norm_num [coeff_add, coeff_sub, coeff_C_mul, coeff_X_mul_zero]
  | succ e =>
    by_cases he : e < 7
    · interval_cases e <;>
        norm_num [coeff_add, coeff_sub, coeff_C_mul, coeff_X_mul, coeff_X, coeff_one]
    · have h0 : e ≠ 0 := by omega
      have h3 : e ≠ 3 := by omega
      have h6 : e ≠ 6 := by omega
      have h1' : e + 1 ≠ 1 := by omega
      have h3' : e + 1 ≠ 3 := by omega
      have h4' : e + 1 ≠ 4 := by omega
      have h6' : e + 1 ≠ 6 := by omega
      have h7' : e + 1 ≠ 7 := by omega
      simp [coeff_add, coeff_sub, coeff_C_mul, coeff_X_mul, coeff_X, coeff_one, h0, h3, h6,
        h1', h3', h4', h6', h7']

/-- Exact cancellation in the original transition carrier, before degree 10. -/
@[blueprint (title := "The canonical transition square has a zero carry at the square-root-of-41 prefix")]
theorem fortyOnePrefix_carry_zero :
    carrySum (quadraticCoeff fortyOnePrefix) 41 10 = 0 := by
  unfold carrySum
  have heq : ∀ e ∈ range 10, quadraticCoeff fortyOnePrefix e =
      (((1 - C (1 / 3) * X) + (C (1 / 3) * X ^ 3 - C (1 / 9) * X ^ 4) +
        (C (1 / 9) * X ^ 6 - C (1 / 27) * X ^ 7) : ℚ[X]) ^ 2).coeff e := by
    intro e he
    rw [quadraticCoeff_eq fortyOnePrefix (mem_range.mp he), fortyOnePrefix_carrier]
  rw [sum_congr rfl (fun e he => congrArg (fun a : ℚ => a * 2 ^ e) (heq e he))]
  norm_num [sum_range_succ, pow_two, coeff_mul, Finset.Nat.antidiagonal_succ,
    Finset.Nat.antidiagonal_zero, coeff_sub, coeff_add, coeff_C_mul, coeff_one, coeff_X]

/-- The full polynomial evaluation at the same cutoff remains nonzero. -/
theorem fortyOnePrefix_full_residual :
    (transitionCarrierQ 3 fortyOnePrefix 10).eval 2 ^ 2 - 41 = -20480 / 729 := by
  rw [fortyOnePrefix_carrier]
  norm_num

/-- A deliberately wrong annihilator does not reproduce the planted zero. -/
theorem wrong_annihilator_control :
    carrySum (quadraticCoeff fortyOnePrefix) 17 10 = 24 := by
  have h := fortyOnePrefix_carry_zero
  unfold carrySum at h ⊢
  linarith

/-- Precision of the initial point fixes the bits of any finite orbit segment. -/
theorem orbit_prefix_congr (N : ℕ) (q : ℤ_[2]) :
    ∀ (o c : ℕ → ℤ_[2]) (b a : ℕ → Bool) (z : ℤ_[2]),
      IsOrbit q 1 o b →
      (∀ n, n < N → 2 * c (n + 1) = if a n then q * c n + 1 else c n) →
      o 0 = c 0 + 2 ^ N * z → ∀ n, n < N → b n = a n := by
  induction N with
  | zero => intros; omega
  | succ N ih =>
    intro o c b a z ho hc h0
    have hs := CollatzFiniteState.step_congr 1 (by decide) q (o 0) (c 0)
      (o 1) (c 1) (2 ^ N * z) (b 0) (a 0) (ho 0) (hc 0 (by omega))
      (by rw [h0, pow_succ]; ring)
    have h1 : o 1 = c 1 + 2 ^ N * ((if b 0 then q else 1) * z) := by
      rw [hs.2]; ring
    have ht := ih (fun n => o (n + 1)) (fun n => c (n + 1))
      (fun n => b (n + 1)) (fun n => a (n + 1)) ((if b 0 then q else 1) * z)
      (fun n => ho (n + 1)) (fun n hn => hc (n + 1) (by omega)) h1
    intro n hn
    cases n with
    | zero => exact hs.1
    | succ n => exact ht n (by omega)

/-- The integer comparison orbit through the ten prescribed steps. -/
def prefixOrbit (n : ℕ) : ℕ :=
  [717, 1076, 538, 269, 404, 202, 101, 152, 76, 38, 19].getD n 0

theorem prefixOrbit_steps (n : ℕ) (hn : n < 10) :
    (2 : ℤ_[2]) * prefixOrbit (n + 1) =
      if fortyOnePrefix n then 3 * (prefixOrbit n : ℤ_[2]) + 1 else prefixOrbit n := by
  interval_cases n <;> norm_num [prefixOrbit, fortyOnePrefix]

theorem exists_fortyOne_root_near_prefix :
    ∃ y : ℤ_[2], y ^ 2 = 41 ∧ ‖y - 717‖ = ((2 : ℝ)⁻¹) ^ 10 := by
  have h717 : ‖(717 : ℤ_[2])‖ = 1 :=
    norm_int_eq_one_of_odd (Y := 717) (by norm_num)
  have h1434 : ‖(1434 : ℤ_[2])‖ = (2 : ℝ)⁻¹ := by
    rw [show (1434 : ℤ_[2]) = 2 * 717 by ring, norm_mul, h717, mul_one]
    simpa using PadicInt.norm_p (p := 2)
  have hres : ‖(514048 : ℤ_[2])‖ = ((2 : ℝ)⁻¹) ^ 11 := by
    have h251 : ‖(251 : ℤ_[2])‖ = 1 :=
      norm_int_eq_one_of_odd (Y := 251) (by norm_num)
    rw [show (514048 : ℤ_[2]) = 2 ^ 11 * 251 by norm_num, norm_mul,
      CollatzSubspace.norm_two_pow', h251, mul_one]
  let F : (ℤ_[2])[X] := X ^ 2 - C 41
  have hev : aeval (717 : ℤ_[2]) F = 514048 := by norm_num [F]
  have hder : aeval (717 : ℤ_[2]) F.derivative = 1434 := by norm_num [F]
  obtain ⟨y, hy, hnear, _⟩ := hensels_lemma (p := 2) (F := F) (a := 717) (by
    rw [hev, hder, hres, h1434]
    norm_num)
  have hy41 : y ^ 2 = 41 := sub_eq_zero.mp (by simpa [F] using hy)
  rw [hder, h1434] at hnear
  have hother : ‖y + 717‖ = (2 : ℝ)⁻¹ := by
    have hn : ‖y - 717‖ ≠ ‖(1434 : ℤ_[2])‖ := by rw [h1434]; exact ne_of_lt hnear
    have h := PadicInt.norm_add_eq_max_of_ne hn
    rw [h1434, max_eq_right hnear.le] at h
    convert h using 1 <;> congr 1 <;> ring
  have hprod : (y - 717) * (y + 717) = -514048 := by linear_combination hy41
  have hnorm := congrArg norm hprod
  rw [norm_mul, hother, norm_neg, hres] at hnorm
  refine ⟨y, hy41, ?_⟩
  norm_num at hnorm ⊢
  linarith

theorem fortyOne_not_rat_square (r : ℚ) : r ^ 2 ≠ 41 := by
  intro hr
  have hr' : (r : ℝ) ^ 2 = 41 := by exact_mod_cast hr
  have hi : Irrational (Real.sqrt 41) := by
    simpa using Nat.Prime.irrational_sqrt (p := 41) (by norm_num)
  apply hi
  refine ⟨|r|, ?_⟩
  rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs, hr']

theorem fortyOne_irreducible : Irreducible (X ^ 2 - C 41 : ℚ[X]) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · norm_num [natDegree_X_pow_sub_C]
  · intro r hr
    exact fortyOne_not_rat_square r (sub_eq_zero.mp (by simpa [IsRoot] using hr))

theorem not_isRat_of_sq_eq_fortyOne {x : ℤ_[2]} (hx : x ^ 2 = 41) :
    ¬ CollatzRational.IsRat x := by
  rintro ⟨D, c, hD, hc⟩
  have hsq : ((41 * D ^ 2 : ℤ) : ℤ_[2]) = ((c ^ 2 : ℤ) : ℤ_[2]) := by
    push_cast; rw [← hc, ← hx]; ring
  have hZ : 41 * D ^ 2 = c ^ 2 := Int.cast_injective hsq
  apply fortyOne_not_rat_square ((c : ℚ) / D)
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD
  have hQ : (41 : ℚ) * D ^ 2 = c ^ 2 := by exact_mod_cast hZ
  field_simp
  linarith

/-- Every rational run center avoids the original quadratic root, at every time. -/
theorem full_residual_ne_zero (b : ℕ → Bool) (n : ℕ) :
    (transitionPartialQ 3 b n) ^ 2 - 41 ≠ 0 :=
  fun h => fortyOne_not_rat_square _ (sub_eq_zero.mp h)

/-- The zero carry belongs to an actual original quadratic orbit, despite
nonvanishing of all its full rational-center residuals. This refutes zero-freeness,
not eventual nonvanishing of the coefficient-truncated carries. -/
@[blueprint (title := "A genuine square-root-of-41 Collatz orbit has a zero truncated transition carry")]
theorem exists_quadratic_orbit_zero_carry :
    ∃ (o : ℕ → ℤ_[2]) (b : ℕ → Bool),
      IsOrbit (3 : ℤ_[2]) 1 o b ∧ o 0 ^ 2 = 41 ∧
      (∀ n, n < 10 → b n = fortyOnePrefix n) ∧
      carrySum (quadraticCoeff b) 41 10 = 0 ∧
      (∀ n, (transitionPartialQ 3 b n) ^ 2 - 41 ≠ 0) := by
  obtain ⟨y, hy, hnear⟩ := exists_fortyOne_root_near_prefix
  obtain ⟨o, b, h0, ho⟩ := exists_orbit 3 1 (by decide) (by decide) y
  have hnorm : ‖y - 717‖ ≤ (2 : ℝ) ^ (-(10 : ℤ)) := by
    rw [hnear]; norm_num
  have hdiv : (2 : ℤ_[2]) ^ 10 ∣ y - 717 := by
    simpa only [Ideal.mem_span_singleton, Nat.cast_ofNat] using
      (PadicInt.norm_le_pow_iff_mem_span_pow (y - 717) 10).mp hnorm
  obtain ⟨z, hz⟩ := hdiv
  have hp := orbit_prefix_congr 10 3 o (fun n => (prefixOrbit n : ℤ_[2])) b
    fortyOnePrefix z ho prefixOrbit_steps (by rw [h0]; norm_num [prefixOrbit]; linear_combination hz)
  refine ⟨o, b, ho, by rwa [h0], hp, ?_, full_residual_ne_zero b⟩
  rw [quadratic_carry_prefix_congr b fortyOnePrefix 41 10 hp]
  exact fortyOnePrefix_carry_zero

/-- The same counterexample is on the injective branch, and every full
integral norm carry at both run centers is nonzero. -/
@[blueprint (title := "An injective quadratic orbit has nonzero original norm carries but a zero truncated carry")]
theorem exists_injective_quadratic_zero_carry :
    ∃ (o : ℕ → ℤ_[2]) (b : ℕ → Bool),
      IsOrbit (3 : ℤ_[2]) 1 o b ∧ o 0 ^ 2 = 41 ∧ Injective o ∧
      (∀ h : ℤ, ∀ k, CollatzOriginalNorm.normCarry 41 h b (k + 2) ≠ 0) ∧
      carrySum (quadraticCoeff b) 41 10 = 0 := by
  obtain ⟨o, b, ho, hy, _, hz, _⟩ := exists_quadratic_orbit_zero_carry
  have hirr := not_isRat_of_sq_eq_fortyOne hy
  refine ⟨o, b, ho, hy, ?_, ?_, hz⟩
  · by_contra h
    exact hirr (rational_of_not_injective (R := ℤ_[2]) 3 1 (by decide) o b ho h)
  · exact fun h k => CollatzOriginalNorm.normCarry_ne_zero 41 h (by decide) o b ho hy hirr k

/-- The proposed transfer of full-residual nonvanishing to truncated carries. -/
def QuadraticCarryZeroFree : Prop :=
  ∀ (d : ℤ) (o : ℕ → ℤ_[2]) (b : ℕ → Bool),
    IsOrbit (3 : ℤ_[2]) 1 o b → o 0 ^ 2 = d →
    Irreducible (X ^ 2 - C (d : ℚ)) →
    (∀ n, (transitionPartialQ 3 b n) ^ 2 - d ≠ 0) →
    ∀ R, 0 < R → carrySum (quadraticCoeff b) d R ≠ 0

@[blueprint (title := "Original quadratic nonvanishing does not transfer to coefficient-truncated carries")]
theorem not_quadraticCarryZeroFree : ¬ QuadraticCarryZeroFree := by
  intro h
  obtain ⟨o, b, ho, hy, _, hz, hfull⟩ := exists_quadratic_orbit_zero_carry
  exact h 41 o b ho hy (by norm_num; exact fortyOne_irreducible) hfull 10 (by omega) hz

end NormalNumbers.ConjugateDrift.CollatzTransitionTruncation
