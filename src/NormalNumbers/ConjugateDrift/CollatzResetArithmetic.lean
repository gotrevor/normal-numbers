/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjugateDrift.CollatzResetBounds

/-!
# Denominator and dyadic divisibility of reset carries

An integer polynomial in a reset prefix costs only degree times the literal `01` count
in its q-power denominator. Its root congruence supplies the remaining dyadic factor.
-/

namespace NormalNumbers.ConjugateDrift.CollatzResetArithmetic

open Finset Polynomial
open NormalNumbers.ConjugateDrift.CollatzCarry
open NormalNumbers.ConjugateDrift.CollatzRunReset
open NormalNumbers.ConjugateDrift.CollatzTransitionCarrier
open NormalNumbers.ConjugateDrift.CollatzResetCancellation
open NormalNumbers.ConjugateDrift.CollatzResetLinear
open NormalNumbers.ConjugateDrift.CollatzResetCount
open NormalNumbers.ConjugateDrift.CollatzResetBounds

noncomputable def resetCarrierZ (q : ℕ) (b : ℕ → Bool) (R : ℕ) : ℤ[X] :=
  ∑ e ∈ range R, C (jump b e * (q : ℤ) ^ (zeroOneCount b R - zeroOneCount b e)) * X ^ e

theorem resetCarrierZ_map (q : ℕ) (hq : 1 ≤ q) (b : ℕ → Bool) (R : ℕ) :
    (resetCarrierZ q b R).map (Int.castRingHom ℚ) =
      C ((q : ℚ) ^ zeroOneCount b R) * resetCarrierQ q b R := by
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  rw [resetCarrierZ, resetCarrierQ, Polynomial.map_sum, Finset.mul_sum]
  apply sum_congr rfl
  intro e he
  have hle := zeroOneCount_mono b (mem_range.mp he).le
  rw [Polynomial.map_mul, map_C, Polynomial.map_pow, map_X, ← mul_assoc, ← C_mul]
  congr 2
  change ((jump b e * (q : ℤ) ^ (zeroOneCount b R - zeroOneCount b e) : ℤ) : ℚ) = _
  push_cast
  rw [resetCoeffQ]
  have hp : (q : ℚ) ^ zeroOneCount b R =
      q ^ (zeroOneCount b R - zeroOneCount b e) * q ^ zeroOneCount b e := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [hp]
  field_simp

noncomputable def resetCarryZ (q : ℕ) (F : ℤ[X]) (b : ℕ → Bool) (R : ℕ) : ℤ[X] :=
  ∑ j ∈ range (F.natDegree + 1),
    C (F.coeff j * (q : ℤ) ^ (zeroOneCount b R * (F.natDegree - j))) *
      resetCarrierZ q b R ^ j

theorem int_comp_eq_sum (F : ℤ[X]) (f : ℚ[X]) :
    (F.map (Int.castRingHom ℚ)).comp f =
      ∑ j ∈ range (F.natDegree + 1), C (F.coeff j : ℚ) * f ^ j := by
  rw [comp, eval₂_map, eval₂_eq_sum_range]
  rfl

theorem resetCarryZ_map (q : ℕ) (hq : 1 ≤ q) (F : ℤ[X]) (b : ℕ → Bool) (R : ℕ) :
    (resetCarryZ q F b R).map (Int.castRingHom ℚ) =
      C ((q : ℚ) ^ (F.natDegree * zeroOneCount b R)) *
        ((F.map (Int.castRingHom ℚ)).comp (resetCarrierQ q b R)) := by
  rw [resetCarryZ, Polynomial.map_sum, int_comp_eq_sum, Finset.mul_sum]
  apply sum_congr rfl
  intro j hj
  have hjD : j ≤ F.natDegree := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [Polynomial.map_mul, Polynomial.map_pow, resetCarrierZ_map q hq,
    map_C, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, ← mul_assoc, ← C_mul]
  congr 2
  have he : zeroOneCount b R * (F.natDegree - j) + zeroOneCount b R * j =
      F.natDegree * zeroOneCount b R := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hjD, Nat.mul_comm]
  simp only [eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  rw [← pow_mul, mul_assoc, ← pow_add, he]
  ring

theorem resetCarryZ_coeff (q : ℕ) (hq : 1 ≤ q) (F : ℤ[X]) (b : ℕ → Bool)
    (R e : ℕ) (he : e < R) :
    ((resetCarryZ q F b R).coeff e : ℚ) =
      (q : ℚ) ^ (F.natDegree * zeroOneCount b R) *
        resetPolynomialCoeff q b (F.map (Int.castRingHom ℚ)) e := by
  have h := congrArg (fun p : ℚ[X] => p.coeff e) (resetCarryZ_map q hq F b R)
  simpa only [coeff_map, eq_intCast, coeff_C_mul,
    resetPolynomialCoeff_eq q b _ e R he] using h

/-- Reset sums and prefixes belong to the 2-adic integers. -/
theorem reset_sum_norm_le_one (q : ℕ) (ho : Odd q) (b : ℕ → Bool) (y : ℚ_[2])
    (hy : HasSum (fun e => (resetCoeffQ q b e : ℚ_[2]) * 2 ^ e) y) : ‖y‖ ≤ 1 := by
  have h := norm_dyadic_tail_le (fun e => (resetCoeffQ q b e : ℚ_[2]))
    (fun e => by rcases resetCoeffQ_zero_or_unit q ho b e with h | h <;> simp [h]) y hy 0
  simpa using h

noncomputable def resetCoeffZ2 (q : ℕ) (ho : Odd q) (b : ℕ → Bool) (e : ℕ) : ℤ_[2] :=
  ⟨(resetCoeffQ q b e : ℚ_[2]), by
    rcases resetCoeffQ_zero_or_unit q ho b e with h | h <;> simp [h]⟩

noncomputable def resetPrefixZ2 (q : ℕ) (ho : Odd q) (b : ℕ → Bool) (R : ℕ) : ℤ_[2] :=
  ∑ e ∈ range R, resetCoeffZ2 q ho b e * 2 ^ e

theorem coe_resetPrefixZ2 (q : ℕ) (ho : Odd q) (b : ℕ → Bool) (R : ℕ) :
    (resetPrefixZ2 q ho b R : ℚ_[2]) =
      ∑ e ∈ range R, (resetCoeffQ q b e : ℚ_[2]) * 2 ^ e := by
  simp only [resetPrefixZ2, PadicInt.coe_sum, PadicInt.coe_mul, PadicInt.coe_pow]
  rfl

theorem reset_prefix_dvd (q : ℕ) (ho : Odd q) (b : ℕ → Bool) (y : ℤ_[2])
    (hy : HasSum (fun e => (resetCoeffQ q b e : ℚ_[2]) * 2 ^ e) (y : ℚ_[2])) (R : ℕ) :
    (2 : ℤ_[2]) ^ R ∣ resetPrefixZ2 q ho b R - y := by
  have h := norm_dyadic_tail_le (fun e => (resetCoeffQ q b e : ℚ_[2]))
    (fun e => by rcases resetCoeffQ_zero_or_unit q ho b e with h | h <;> simp [h])
    (y : ℚ_[2]) hy R
  have hn : ‖resetPrefixZ2 q ho b R - y‖ ≤ (2 : ℝ) ^ (-(R : ℤ)) := by
    simpa [PadicInt.norm_def, PadicInt.coe_sub, coe_resetPrefixZ2,
      norm_sub_rev, zpow_neg, inv_pow] using h
  simpa only [Ideal.mem_span_singleton, Nat.cast_ofNat] using
    (PadicInt.norm_le_pow_iff_mem_span_pow (resetPrefixZ2 q ho b R - y) R).mp hn

theorem resetCarrierZ_eval (q : ℕ) (ho : Odd q) (b : ℕ → Bool) (R : ℕ) :
    (((resetCarrierZ q b R).eval 2 : ℤ) : ℤ_[2]) =
      (q : ℤ_[2]) ^ zeroOneCount b R * resetPrefixZ2 q ho b R := by
  have h := congrArg (Polynomial.eval (2 : ℚ)) (resetCarrierZ_map q ho.pos b R)
  have hQ : (((resetCarrierZ q b R).eval 2 : ℤ) : ℚ) =
      (q : ℚ) ^ zeroOneCount b R * ∑ e ∈ range R, resetCoeffQ q b e * 2 ^ e := by
    simpa [eval_map, eval₂_at_apply, resetCarrierQ, eval_finsetSum] using h
  apply PadicInt.ext
  simp only [PadicInt.coe_intCast, PadicInt.coe_mul, PadicInt.coe_pow,
    PadicInt.coe_natCast, coe_resetPrefixZ2]
  exact_mod_cast hQ

theorem resetCarryZ_eval (q : ℕ) (ho : Odd q) (F : ℤ[X]) (b : ℕ → Bool) (R : ℕ) :
    (((resetCarryZ q F b R).eval 2 : ℤ) : ℤ_[2]) =
      (q : ℤ_[2]) ^ (F.natDegree * zeroOneCount b R) *
        aeval (resetPrefixZ2 q ho b R) F := by
  simp only [resetCarryZ, eval_finsetSum, eval_mul, eval_C, eval_pow]
  push_cast
  rw [aeval_eq_sum_range, Finset.mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [resetCarrierZ_eval q ho, mul_pow, ← pow_mul]
  have hjD : j ≤ F.natDegree := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have he : zeroOneCount b R * (F.natDegree - j) + zeroOneCount b R * j =
      F.natDegree * zeroOneCount b R := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hjD, Nat.mul_comm]
  simp only [zsmul_eq_mul]
  rw [← he, pow_add]
  ring

/-- The integer numerator inherits the exact dyadic root congruence. -/
theorem resetCarryZ_eval_dvd (q : ℕ) (ho : Odd q) (F : ℤ[X]) (b : ℕ → Bool)
    (y : ℤ_[2])
    (hy : HasSum (fun e => (resetCoeffQ q b e : ℚ_[2]) * 2 ^ e) (y : ℚ_[2]))
    (hroot : aeval y F = 0) (R : ℕ) :
    (2 : ℤ) ^ R ∣ (resetCarryZ q F b R).eval 2 := by
  apply int_dvd_of_padic
  rw [resetCarryZ_eval q ho]
  apply dvd_mul_of_dvd_right
  have h := (reset_prefix_dvd q ho b y hy R).trans
    (sub_dvd_eval_sub (resetPrefixZ2 q ho b R) y (F.map (Int.castRingHom ℤ_[2])))
  simp only [eval_map] at h
  change (2 : ℤ_[2]) ^ R ∣ aeval (resetPrefixZ2 q ho b R) F - aeval y F at h
  simpa only [hroot, sub_zero] using h

/-- Integer reset annihilators satisfy both denominator clearing and dyadic divisibility,
with exactly degree times the literal `01` count as exponent budget. -/
@[blueprint (title := "Signed reset carries clear denominators at degree times the 01 count")]
theorem reset_carry_div_int (q : ℕ) (ho : Odd q) (F : ℤ[X]) (b : ℕ → Bool)
    (y : ℤ_[2])
    (hy : HasSum (fun e => (resetCoeffQ q b e : ℚ_[2]) * 2 ^ e) (y : ℚ_[2]))
    (hroot : aeval y F = 0) (R : ℕ) :
    ∃ m : ℤ, carrySum (resetPolynomialCoeff q b (F.map (Int.castRingHom ℚ))) 0 R *
      (q : ℚ) ^ (F.natDegree * zeroOneCount b R) = 2 ^ R * m := by
  let H := resetCarryZ q F b R
  obtain ⟨m₁, hm₁⟩ := resetCarryZ_eval_dvd q ho F b y hy hroot R
  have hsplit : H.eval 2 = ∑ e ∈ range R, H.coeff e * 2 ^ e +
      2 ^ R * ∑ e ∈ range (H.natDegree + 1), H.coeff (R + e) * 2 ^ e := by
    rw [eval_eq_sum_range' (n := R + (H.natDegree + 1)) (by omega), sum_range_add, mul_sum]
    congr 1
    exact sum_congr rfl fun e _ => by rw [pow_add]; ring
  refine ⟨m₁ - ∑ e ∈ range (H.natDegree + 1), H.coeff (R + e) * 2 ^ e, ?_⟩
  have hS : carrySum (resetPolynomialCoeff q b (F.map (Int.castRingHom ℚ))) 0 R *
      (q : ℚ) ^ (F.natDegree * zeroOneCount b R) =
      ((∑ e ∈ range R, H.coeff e * 2 ^ e : ℤ) : ℚ) := by
    simp only [carrySum, sub_zero, Finset.sum_mul, Int.cast_sum, Int.cast_mul,
      Int.cast_pow, Int.cast_ofNat]
    apply sum_congr rfl
    intro e he
    rw [show H = resetCarryZ q F b R from rfl, resetCarryZ_coeff q ho.pos F b R e
      (mem_range.mp he)]
    ring
  rw [hS]
  have hZ : ∑ e ∈ range R, H.coeff e * 2 ^ e =
      2 ^ R * (m₁ - ∑ e ∈ range (H.natDegree + 1), H.coeff (R + e) * 2 ^ e) := by
    change H.eval 2 = 2 ^ R * m₁ at hm₁
    rw [hsplit] at hm₁
    linear_combination hm₁
  exact_mod_cast hZ

/-- A fixed positive natural scale clears every coefficient of a rational polynomial. -/
theorem exists_nat_polynomial_scale (P : ℚ[X]) :
    ∃ d : ℕ, 1 ≤ d ∧ ∃ F : ℤ[X], F.map (Int.castRingHom ℚ) = C (d : ℚ) * P := by
  obtain ⟨z, hz, hF⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) P
  have hz0 : z ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hz
  let F := IsLocalization.integerNormalization (nonZeroDivisors ℤ) P
  refine ⟨z.natAbs ^ 2, pow_pos (Int.natAbs_pos.mpr hz0) 2, C z * F, ?_⟩
  have hab : ((z.natAbs ^ 2 : ℕ) : ℚ) = (z : ℚ) ^ 2 := by
    simp only [Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs]
  rw [hab, Polynomial.map_mul, map_C]
  change C (z : ℚ) * (F.map (algebraMap ℤ ℚ)) = _
  rw [show F.map (algebraMap ℤ ℚ) = z • P from hF]
  simp only [zsmul_eq_mul, ← C_eq_intCast, ← mul_assoc, ← C_mul, pow_two]

theorem scaled_reset_carry_div (q : ℕ) (ho : Odd q) (b : ℕ → Bool) (y : ℚ_[2])
    (hy : HasSum (fun e => (resetCoeffQ q b e : ℚ_[2]) * 2 ^ e) y)
    (P : ℚ[X]) (hroot : aeval y P = 0)
    (d : ℕ) (hd : 1 ≤ d) (F : ℤ[X])
    (hF : F.map (Int.castRingHom ℚ) = C (d : ℚ) * P) (R : ℕ) :
    ∃ m : ℤ, carrySum (scaledResetPolynomialCoeff d q b P) 0 R *
      (q : ℚ) ^ (P.natDegree * zeroOneCount b R) = 2 ^ R * m := by
  have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hdeg : F.natDegree = P.natDegree := by
    have h := congrArg Polynomial.natDegree hF
    rw [natDegree_map_eq_of_injective (Int.cast_injective), natDegree_C_mul hdQ] at h
    exact h
  let yZ : ℤ_[2] := ⟨y, reset_sum_norm_le_one q ho b y hy⟩
  have hrootQ : aeval y F = 0 := by
    have h := congrArg (aeval y) hF
    rw [show Int.castRingHom ℚ = algebraMap ℤ ℚ from rfl,
      aeval_map_algebraMap, map_mul, aeval_C, hroot, mul_zero] at h
    exact h
  have hrootZ : aeval yZ F = 0 := by
    apply PadicInt.ext
    simp only [aeval_eq_sum_range] at hrootQ ⊢
    simpa only [PadicInt.coe_sum, PadicInt.coe_mul, PadicInt.coe_pow,
      zsmul_eq_mul, PadicInt.coe_intCast, PadicInt.coe_zero] using hrootQ
  have hc : resetPolynomialCoeff q b (F.map (Int.castRingHom ℚ)) =
      scaledResetPolynomialCoeff d q b P := by
    funext e
    simp [hF, resetPolynomialCoeff, scaledResetPolynomialCoeff, mul_comp,
      C_comp, coeff_C_mul]
  simpa only [hdeg, hc] using reset_carry_div_int q ho F b yZ hy hrootZ R

/-- The denominator hypothesis in the nonlinear count is automatic for every actual reset root. -/
@[blueprint (title := "Every reset annihilator has a fixed scale and the literal transition denominator budget")]
theorem exists_scaled_reset_carry_div (q : ℕ) (ho : Odd q) (b : ℕ → Bool) (y : ℚ_[2])
    (hy : HasSum (fun e => (resetCoeffQ q b e : ℚ_[2]) * 2 ^ e) y)
    (P : ℚ[X]) (hroot : aeval y P = 0) :
    ∃ d : ℕ, 1 ≤ d ∧ ∀ R, ∃ m : ℤ,
      carrySum (scaledResetPolynomialCoeff d q b P) 0 R *
        (q : ℚ) ^ (P.natDegree * zeroOneCount b R) = 2 ^ R * m := by
  obtain ⟨d, hd, F, hF⟩ := exists_nat_polynomial_scale P
  exact ⟨d, hd, scaled_reset_carry_div q ho b y hy P hroot d hd F hF⟩

end NormalNumbers.ConjugateDrift.CollatzResetArithmetic
