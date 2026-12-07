/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjugateDrift.CollatzResetCancellationStable
import Mathlib.Analysis.Normed.Group.Ultra

/-!
# Linear annihilators of the signed reset

The reducible quadratic cancellation control does not extend to the minimal
polynomial of a rational reset value. Every nonzero reset coefficient is a
2-adic unit. The first omitted nonzero term therefore dominates the entire
remaining tail, regardless of signs. This proves noncancellation for every
itinerary and every odd multiplier, not merely for short periodic controls.
-/

namespace NormalNumbers.ConjugateDrift.CollatzResetLinear

open Finset Filter Topology Polynomial
open NormalNumbers.ConjugateDrift.CollatzCarry
open NormalNumbers.ConjugateDrift.CollatzRunReset
open NormalNumbers.ConjugateDrift.CollatzResetCancellation
open NormalNumbers.ConjugateDrift.CollatzTransitionCarrier

theorem norm_two_padic : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := by
  simpa using Padic.norm_p (p := 2)

theorem summable_dyadic_units (a : ℕ → ℚ_[2]) (ha : ∀ e, ‖a e‖ ≤ 1) :
    Summable (fun e => a e * 2 ^ e) := by
  apply Summable.of_norm_bounded
    (summable_geometric_of_lt_one (by norm_num) (by norm_num) :
      Summable (fun e : ℕ => ((2 : ℝ)⁻¹) ^ e))
  intro e
  rw [norm_mul, norm_pow, norm_two_padic]
  exact mul_le_of_le_one_left (by positivity) (ha e)

/-- The tail bound uses the ultrametric inequality, so there is no factor two. -/
theorem norm_dyadic_tail_le (a : ℕ → ℚ_[2]) (ha : ∀ e, ‖a e‖ ≤ 1)
    (y : ℚ_[2]) (hy : HasSum (fun e => a e * 2 ^ e) y) (R : ℕ) :
    ‖y - ∑ e ∈ range R, a e * 2 ^ e‖ ≤ ((2 : ℝ)⁻¹) ^ R := by
  rw [← hy.tsum_eq, ← hy.summable.sum_add_tsum_nat_add R, add_sub_cancel_left]
  apply IsUltrametricDist.norm_tsum_le_of_forall_le
  intro i
  rw [norm_mul, norm_pow, norm_two_padic]
  exact (mul_le_of_le_one_left (by positivity) (ha (i + R))).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))

/-- A unit at the first omitted position cannot be cancelled by later terms. -/
theorem dyadic_prefix_ne_of_unit (a : ℕ → ℚ_[2]) (ha : ∀ e, ‖a e‖ ≤ 1)
    (y : ℚ_[2]) (hy : HasSum (fun e => a e * 2 ^ e) y) (e : ℕ)
    (he : ‖a e‖ = 1) : y ≠ ∑ i ∈ range e, a i * 2 ^ i := by
  intro h
  have hb := norm_dyadic_tail_le a ha y hy (e + 1)
  rw [sum_range_succ, h, sub_add_cancel_left, norm_neg, norm_mul, norm_pow,
    he, one_mul, norm_two_padic, pow_succ] at hb
  have hp : (0 : ℝ) < ((2 : ℝ)⁻¹) ^ e := by positivity
  norm_num at hb

/-- For zero-or-unit coefficients, a prefix equals the sum exactly when the tail vanishes. -/
@[blueprint (title := "A signed dyadic unit series has no cancelling nonzero tail")]
theorem dyadic_prefix_eq_iff (a : ℕ → ℚ_[2])
    (ha : ∀ e, a e = 0 ∨ ‖a e‖ = 1) (y : ℚ_[2])
    (hy : HasSum (fun e => a e * 2 ^ e) y) (R : ℕ) :
    y = ∑ e ∈ range R, a e * 2 ^ e ↔ ∀ e, R ≤ e → a e = 0 := by
  classical
  have hle : ∀ e, ‖a e‖ ≤ 1 := by
    intro e
    rcases ha e with h | h <;> simp [h]
  constructor
  · intro h
    by_contra htail
    push_neg at htail
    let e := Nat.find htail
    have he : R ≤ e ∧ a e ≠ 0 := Nat.find_spec htail
    have hz : ∀ i, R ≤ i → i < e → a i = 0 := by
      intro i hi hie
      exact not_not.mp (fun hn => Nat.find_min htail hie ⟨hi, hn⟩)
    have hp : (∑ i ∈ range e, a i * 2 ^ i) = ∑ i ∈ range R, a i * 2 ^ i := by
      symm
      apply sum_subset (range_mono he.1)
      intro i hi hR
      rw [hz i (by simpa using hR) (mem_range.mp hi), zero_mul]
    exact dyadic_prefix_ne_of_unit a hle y hy e ((ha e).resolve_left he.2) (h.trans hp.symm)
  · intro h
    rw [← hy.tsum_eq, ← hy.summable.sum_add_tsum_nat_add R]
    have hz : (fun i => a (i + R) * 2 ^ (i + R)) = fun _ => (0 : ℚ_[2]) := by
      funext i
      rw [h (i + R) (by omega), zero_mul]
    rw [hz, tsum_zero, add_zero]

theorem norm_natCast_odd (q : ℕ) (hq : Odd q) : ‖(q : ℚ_[2])‖ = 1 := by
  have h := CollatzStammer.norm_int_eq_one_of_odd (Y := (q : ℤ)) (by exact_mod_cast hq)
  simpa [PadicInt.norm_def] using h

theorem resetCoeffQ_zero_or_unit (q : ℕ) (hq : Odd q) (b : ℕ → Bool) (e : ℕ) :
    (resetCoeffQ q b e : ℚ_[2]) = 0 ∨ ‖(resetCoeffQ q b e : ℚ_[2])‖ = 1 := by
  have hj : jump b e = 0 ∨ jump b e = 1 ∨ jump b e = -1 := by
    cases e with
    | zero => cases hb : b 0 <;> simp [jump, hb]
    | succ e => cases hb : b e <;> cases hb' : b (e + 1) <;> simp [jump, hb, hb']
  rcases hj with hj | hj | hj
  · left
    simp [resetCoeffQ, hj]
  · right
    simp [resetCoeffQ, hj, norm_inv, norm_pow, norm_natCast_odd q hq]
  · right
    simp [resetCoeffQ, hj, norm_inv, norm_pow, norm_natCast_odd q hq]

theorem summable_reset (q : ℕ) (hq : Odd q) (b : ℕ → Bool) :
    Summable (fun e => (resetCoeffQ q b e : ℚ_[2]) * 2 ^ e) := by
  apply summable_dyadic_units
  intro e
  rcases resetCoeffQ_zero_or_unit q hq b e with h | h <;> simp [h]

/-- The exact zero test for the carry of the monic linear annihilator `T-r`. -/
@[blueprint (title := "A rational signed reset has zero linear carry exactly on a zero tail")]
theorem reset_linear_carry_zero_iff (q : ℕ) (hq : Odd q) (b : ℕ → Bool) (r : ℚ)
    (hr : HasSum (fun e => (resetCoeffQ q b e : ℚ_[2]) * 2 ^ e) (r : ℚ_[2])) (R : ℕ) :
    carrySum (resetCoeffQ q b) r R = 0 ↔ ∀ e, R ≤ e → resetCoeffQ q b e = 0 := by
  have h := dyadic_prefix_eq_iff (fun e => (resetCoeffQ q b e : ℚ_[2]))
    (resetCoeffQ_zero_or_unit q hq b) (r : ℚ_[2]) hr R
  rw [carrySum, sub_eq_zero]
  constructor
  · intro he e heR
    have ht := h.mp (by exact_mod_cast he.symm) e heR
    exact_mod_cast ht
  · intro ht
    have he := h.mpr (fun e heR => by exact_mod_cast ht e heR)
    exact_mod_cast he.symm

@[blueprint (title := "Infinite reset support excludes every zero of its minimal linear carry")]
theorem reset_linear_carry_ne_zero (q : ℕ) (hq : Odd q) (b : ℕ → Bool) (r : ℚ)
    (hr : HasSum (fun e => (resetCoeffQ q b e : ℚ_[2]) * 2 ^ e) (r : ℚ_[2]))
    (hinf : ∀ M, ∃ e, M ≤ e ∧ resetCoeffQ q b e ≠ 0) (R : ℕ) :
    carrySum (resetCoeffQ q b) r R ≠ 0 := by
  intro h
  obtain ⟨e, he, hne⟩ := hinf R
  exact hne ((reset_linear_carry_zero_iff q hq b r hr R).mp h e he)

theorem reset_infinite_support_of_injective (q : ℕ) (hq : Odd q)
    (o : ℕ → ℤ_[2]) (b : ℕ → Bool) (horb : CollatzBorel.IsOrbit (q : ℤ_[2]) 1 o b)
    (hinj : Function.Injective o) : ∀ M, ∃ e, M ≤ e ∧ resetCoeffQ q b e ≠ 0 := by
  intro M
  obtain ⟨i, hi, hrise⟩ := CollatzRiseCarrier.inf_rise_of_injective q hq o b horb hinj M
  have hb := (CollatzRiseCarrier.rise_eq_true_iff b i).mp hrise
  refine ⟨i + 1, by omega, (resetCoeffQ_succ_ne_zero_iff q hq.pos b i).mpr ?_⟩
  simp [hb.1, hb.2]

@[blueprint (title := "Injective orbits with rational reset values have no zero linear carries")]
theorem reset_linear_carry_ne_zero_of_injective (q : ℕ) (hq : Odd q)
    (o : ℕ → ℤ_[2]) (b : ℕ → Bool) (horb : CollatzBorel.IsOrbit (q : ℤ_[2]) 1 o b)
    (hinj : Function.Injective o) (r : ℚ)
    (hr : HasSum (fun e => (resetCoeffQ q b e : ℚ_[2]) * 2 ^ e) (r : ℚ_[2])) (R : ℕ) :
    carrySum (resetCoeffQ q b) r R ≠ 0 :=
  reset_linear_carry_ne_zero q hq b r hr (reset_infinite_support_of_injective q hq o b horb hinj) R

/-- The stable coefficient of a polynomial applied to the signed reset series. -/
noncomputable def resetPolynomialCoeff (q : ℕ) (b : ℕ → Bool) (P : ℚ[X]) (e : ℕ) : ℚ :=
  (P.comp (resetCarrierQ q b (e + 1))).coeff e

theorem resetPolynomialCoeff_eq (q : ℕ) (b : ℕ → Bool) (P : ℚ[X]) (e R : ℕ) (he : e < R) :
    resetPolynomialCoeff q b P e = (P.comp (resetCarrierQ q b R)).coeff e := by
  have hd := (X_pow_dvd_resetCarrierQ_sub q b (by omega : e + 1 ≤ R)).trans
    (sub_dvd_eval_sub (resetCarrierQ q b R) (resetCarrierQ q b (e + 1)) (P.map C))
  have hz := X_pow_dvd_iff.mp hd e (by omega)
  have heq : (P.comp (resetCarrierQ q b R)).coeff e =
      (P.comp (resetCarrierQ q b (e + 1))).coeff e := by
    simpa [eval_map, comp, coeff_sub, sub_eq_zero] using hz
  exact heq.symm

theorem resetPolynomialCoeff_linear (q : ℕ) (b : ℕ → Bool) (r : ℚ) (e : ℕ) :
    resetPolynomialCoeff q b (X - C r) e = resetCoeffQ q b e - if e = 0 then r else 0 := by
  simp [resetPolynomialCoeff, sub_comp, X_comp, C_comp, coeff_sub,
    coeff_resetCarrierQ_lt q b e (e + 1) (by omega), coeff_C]

theorem linear_polynomial_carry_eq (q : ℕ) (b : ℕ → Bool) (r : ℚ) (R : ℕ) (hR : 0 < R) :
    carrySum (resetPolynomialCoeff q b (X - C r)) 0 R = carrySum (resetCoeffQ q b) r R := by
  simp only [carrySum, resetPolynomialCoeff_linear, sub_mul, sum_sub_distrib, sub_zero]
  simp [ite_mul, hR]

/-- This is the actual polynomial carry interface used by the minimal-polynomial question. -/
@[blueprint (title := "Every degree-one monic reset annihilator has bounded carry zeros")]
theorem monic_degree_one_carry_ne_zero (q : ℕ) (hq : Odd q) (b : ℕ → Bool)
    (y : ℚ_[2]) (hy : HasSum (fun e => (resetCoeffQ q b e : ℚ_[2]) * 2 ^ e) y)
    (hinf : ∀ M, ∃ e, M ≤ e ∧ resetCoeffQ q b e ≠ 0)
    (P : ℚ[X]) (hmonic : P.Monic) (hdeg : P.natDegree = 1)
    (hroot : aeval y P = 0) (R : ℕ) (hR : 0 < R) :
    carrySum (resetPolynomialCoeff q b P) 0 R ≠ 0 := by
  have hP : P = X - C (-P.coeff 0) := by
    calc P = X + C (P.coeff 0) := hmonic.eq_X_add_C hdeg
      _ = X - C (-P.coeff 0) := by simp
  have hy' : y = ((-P.coeff 0 : ℚ) : ℚ_[2]) := by
    rw [hP] at hroot
    simpa using sub_eq_zero.mp (by simpa using hroot : y - ((-P.coeff 0 : ℚ) : ℚ_[2]) = 0)
  rw [hP, linear_polynomial_carry_eq q b (-P.coeff 0) R hR]
  apply reset_linear_carry_ne_zero q hq b (-P.coeff 0) _ hinf R
  simpa only [← hy'] using hy

/-- Open nonlinear remainder (no proof mechanism yet).
The signed reset itself fixes the coefficient sizes and denominator budget. The
annihilator must be monic and irreducible; arbitrary multiples are refuted by
`quadraticCarrySum_zero_cutoffs_unbounded`. The degree-one case is proved above.
Even a proof here still needs pointwise reset algebraicity on the original orbit. -/
def NonlinearResetCarryZeros : Prop :=
  ∀ (q : ℕ), 3 ≤ q → Odd q → ∀ (b : ℕ → Bool) (y : ℚ_[2]),
    HasSum (fun e => (resetCoeffQ q b e : ℚ_[2]) * 2 ^ e) y →
    (∀ M, ∃ e, M ≤ e ∧ resetCoeffQ q b e ≠ 0) →
    ∀ P : ℚ[X], P.Monic → Irreducible P → 2 ≤ P.natDegree → aeval y P = 0 →
      ∃ L, ∀ R, L ≤ R → carrySum (resetPolynomialCoeff q b P) 0 R ≠ 0

/-- The exact complete-pair control for the minimal polynomial `T-2`. -/
theorem alternating_linear_carry_odd (k : ℕ) :
    carrySum (resetCoeffQ 3 alternating01) 2 (2 * k + 1) =
      -2 * (4 / 3 : ℚ) ^ k := by
  have h := alternatingResetPoly_eval_two k
  simp only [alternatingResetPoly, resetCarrierQ, eval_finsetSum, eval_mul,
    eval_C, eval_pow, eval_X] at h
  unfold carrySum
  linarith

theorem alternating_linear_carry_even (k : ℕ) :
    carrySum (resetCoeffQ 3 alternating01) 2 (2 * (k + 1)) =
      -(4 / 3 : ℚ) ^ (k + 1) := by
  rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, carrySum_succ,
    alternating_linear_carry_odd, resetCoeffQ_alternating_odd]
  have hp : (2 : ℚ) ^ (2 * k + 1) = 2 * 4 ^ k := by
    rw [pow_add, pow_one, pow_mul]
    norm_num
    ring
  have hprod : (1 / 3 : ℚ) ^ k * 4 ^ k = (4 / 3 : ℚ) ^ k := by
    rw [← mul_pow]
    norm_num
  rw [hp]
  calc -2 * (4 / 3 : ℚ) ^ k + (1 / 3 : ℚ) ^ (k + 1) * (2 * 4 ^ k) =
      -2 * (4 / 3 : ℚ) ^ k + (2 / 3) * ((1 / 3 : ℚ) ^ k * 4 ^ k) := by
        rw [pow_succ]
        ring
    _ = -(4 / 3 : ℚ) ^ (k + 1) := by rw [hprod, pow_succ]; ring

@[blueprint (title := "The alternating reset cancels quadratically but never minimally")]
theorem alternating_minimal_control (R : ℕ) :
    Irreducible (X - C 2 : ℚ[X]) ∧
      (X - C 2 : ℚ[X]).eval 2 = 0 ∧
      carrySum (resetCoeffQ 3 alternating01) 2 R ≠ 0 := by
  refine ⟨irreducible_X_sub_C 2, by simp, ?_⟩
  rcases Nat.even_or_odd R with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · cases k with
    | zero => norm_num [carrySum]
    | succ k =>
      rw [show k + 1 + (k + 1) = 2 * (k + 1) by omega, alternating_linear_carry_even]
      exact neg_ne_zero.mpr (by positivity)
  · rw [show 2 * k + 1 = 2 * k + 1 by rfl, alternating_linear_carry_odd]
    exact mul_ne_zero (by norm_num) (by positivity)

/-- Finite support is essential: the zero itinerary has vanishing linear carries. -/
theorem constant_zero_control (R : ℕ) :
    carrySum (resetCoeffQ 3 (fun _ => false)) 0 R = 0 := by
  have hz : ∀ e, resetCoeffQ 3 (fun _ => false) e = 0 := by
    intro e
    cases e <;> simp [resetCoeffQ, jump]
  simp [carrySum, hz]

/-- The first seven bits in the exact inverse-reset probe for a square root of 17.
Only this finite prefix is asserted here; its zero extension is not a square-root reset. -/
def seventeenPrefix (e : ℕ) : Bool := decide (e < 3 ∨ e = 4 ∨ e = 5)

theorem seventeenPrefix_carrier :
    resetCarrierQ 3 seventeenPrefix 7 = 1 - X ^ 3 + C (1 / 3) * X ^ 4 - C (1 / 3) * X ^ 6 := by
  norm_num [resetCarrierQ, sum_range_succ, resetCoeffQ, jump, zeroOneCount, seventeenPrefix,
    Finset.range_add_one, Finset.filter_insert, Finset.filter_singleton]
  ring

/-- Irreducibility does not by itself exclude a finite cancellation: this prefix
has carry zero at 7 for `T^2-17`, while its value is a Hensel approximation to a root.
This does not assert infinitely many zeros or a value for the zero-extended itinerary. -/
@[blueprint (title := "A square-root-compatible prefix has zero irreducible quadratic carry")]
theorem seventeenPrefix_carry_zero :
    carrySum (resetPolynomialCoeff 3 seventeenPrefix (X ^ 2 - C 17)) 0 7 = 0 := by
  unfold carrySum
  have heq : ∀ e ∈ range 7, resetPolynomialCoeff 3 seventeenPrefix (X ^ 2 - C 17) e =
      ((1 - X ^ 3 + C (1 / 3) * X ^ 4 - C (1 / 3) * X ^ 6 : ℚ[X]) ^ 2 - C 17).coeff e := by
    intro e he
    rw [resetPolynomialCoeff_eq 3 seventeenPrefix _ e 7 (mem_range.mp he),
      sub_comp, pow_comp, X_comp, C_comp, seventeenPrefix_carrier]
  rw [sum_congr rfl (fun e he => congrArg (fun a : ℚ => a * 2 ^ e) (heq e he))]
  norm_num [sum_range_succ, pow_two, coeff_mul, Finset.Nat.antidiagonal_succ,
    Finset.Nat.antidiagonal_zero, coeff_sub, coeff_add, coeff_C_mul, coeff_one]

theorem seventeenPrefix_eval_control :
    (resetCarrierQ 3 seventeenPrefix 7).eval 2 = -23 ∧
      (-23 : ℚ) ^ 2 - 17 = 2 ^ 9 := by
  rw [seventeenPrefix_carrier]
  norm_num

theorem seventeen_irreducible : Irreducible (X ^ 2 - C 17 : ℚ[X]) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · norm_num [natDegree_X_pow_sub_C]
  · intro r hr
    have hs : r ^ 2 = 17 := sub_eq_zero.mp (by simpa [IsRoot] using hr)
    have hs' : (r : ℝ) ^ 2 = 17 := by exact_mod_cast hs
    have hi : Irrational (Real.sqrt 17) := by
      simpa using Nat.Prime.irrational_sqrt (p := 17) (by norm_num)
    apply hi
    refine ⟨|r|, ?_⟩
    rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs, hs']

/-- The finite cancellation prefix is compatible with an actual irrational 2-adic root:
its value `-23` agrees with that root modulo `2^8`. This is a local root certificate,
not a claim about the sum of the zero-extended prefix. -/
@[blueprint (title := "The cancelling quadratic prefix lies within 2^-8 of a root of 17")]
theorem exists_seventeen_root_near_prefix :
    ∃ y : ℤ_[2], y ^ 2 = 17 ∧ ‖y - (-23)‖ = ((2 : ℝ)⁻¹) ^ 8 := by
  have h23 : ‖(-23 : ℤ_[2])‖ = 1 := by
    exact CollatzStammer.norm_int_eq_one_of_odd (Y := -23) (by norm_num)
  have h46 : ‖(-46 : ℤ_[2])‖ = (2 : ℝ)⁻¹ := by
    rw [show (-46 : ℤ_[2]) = 2 * (-23) by ring, norm_mul, h23, mul_one]
    simpa using PadicInt.norm_p (p := 2)
  have h512 : ‖(512 : ℤ_[2])‖ = ((2 : ℝ)⁻¹) ^ 9 := by
    rw [← show (2 : ℤ_[2]) ^ 9 = 512 by norm_num]
    exact CollatzSubspace.norm_two_pow' 9
  let F : (ℤ_[2])[X] := X ^ 2 - C 17
  have hev : aeval (-23 : ℤ_[2]) F = 512 := by norm_num [F]
  have hder : aeval (-23 : ℤ_[2]) F.derivative = -46 := by norm_num [F]
  obtain ⟨y, hy, hnear, _⟩ := hensels_lemma (p := 2) (F := F) (a := -23) (by
    rw [hev, hder, h512, h46]
    norm_num)
  have hy17 : y ^ 2 = 17 := sub_eq_zero.mp (by simpa [F] using hy)
  rw [hder, h46] at hnear
  have hother : ‖y - 23‖ = (2 : ℝ)⁻¹ := by
    have hn : ‖y - (-23)‖ ≠ ‖(-46 : ℤ_[2])‖ := by rw [h46]; exact ne_of_lt hnear
    have h := PadicInt.norm_add_eq_max_of_ne hn
    rw [h46, max_eq_right hnear.le] at h
    convert h using 1 <;> congr 1 <;> ring
  have hprod : (y - (-23)) * (y - 23) = -512 := by linear_combination hy17
  have hnorm := congrArg norm hprod
  rw [norm_mul, hother, norm_neg, h512] at hnorm
  refine ⟨y, hy17, ?_⟩
  norm_num at hnorm ⊢
  linarith

/-- One inverse-reset step. The state records the preceding bit: a rise applies
`qx-1`, a fall applies `x+1`, and an unchanged bit applies `x`, before division by two.
This is the local existence prerequisite for realizing a specified square-root value. -/
theorem inverse_reset_step_exists (q : ℕ) (hq : Odd q) (x : ℤ_[2]) (previous : Bool) :
    ∃ (z : ℤ_[2]) (next : Bool),
      2 * z = if previous then (if next then x else x + 1)
        else (if next then q * x - 1 else x) := by
  cases previous with
  | false =>
    obtain ⟨o, b, h0, ho⟩ := CollatzBorel.exists_orbit (q : ℤ) (-1)
      (by exact_mod_cast hq) (by decide) x
    refine ⟨o 1, b 0, ?_⟩
    simpa [h0, sub_eq_add_neg] using ho 0
  | true =>
    obtain ⟨o, b, h0, ho⟩ := CollatzBorel.exists_orbit 1 1 (by decide) (by decide) x
    refine ⟨o 1, !(b 0), ?_⟩
    cases hb : b 0 <;> simpa [hb, h0] using ho 0

end NormalNumbers.ConjugateDrift.CollatzResetLinear
