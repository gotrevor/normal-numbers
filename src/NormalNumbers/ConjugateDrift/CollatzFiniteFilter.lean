/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjugateDrift.CollatzTransitionCarrier

/-!
# Every fixed finite Bernstein filter retains unbounded denominators

For any nonzero rational polynomial `H`, filtering an initial run of `L+1`
ones leaves the coefficient `leadingCoeff H / q^(L+1)` at degree
`natDegree H + L`.  The word has no `01` occurrence.  Consequently no budget
depending only on that occurrence count clears the coefficients, even after
an arbitrary fixed nonzero rational rescaling.  No interior-cancellation
hypothesis is needed for this boundary obstruction.
-/

namespace NormalNumbers.ConjugateDrift.CollatzFiniteFilter

open Polynomial Finset
open NormalNumbers.ConjugateDrift.CollatzCarryFamily
open NormalNumbers.ConjugateDrift.CollatzTransitionCarrier

/-- A fixed polynomial filter, read at a truncation long enough to determine the coefficient. -/
noncomputable def filteredCoeffQ (q : ℕ) (H : ℚ[X]) (b : ℕ → Bool) (e : ℕ) : ℚ :=
  (H * bernQ q b (e + 1)).coeff e

/-- A fixed rational multiplier is allowed to clear the filter's own denominators;
the remaining exponent budget may be any function of the number of `01` occurrences. -/
def FiniteFilterDenominatorControlled (q : ℕ) (H : ℚ[X]) : Prop :=
  ∃ a : ℚ, a ≠ 0 ∧ ∃ budget : ℕ → ℕ,
    ∀ (b : ℕ → Bool) (e : ℕ), ∃ z : ℤ,
      a * filteredCoeffQ q H b e * (q : ℚ) ^ budget (zeroOneCount b e) = z

/-- An initial run contains no `01`, regardless of the observation horizon. -/
theorem zeroOneCount_initialOnes_all (L N : ℕ) :
    zeroOneCount (initialOnes L) N = 0 := by
  apply Finset.card_eq_zero.mpr
  rw [Finset.filter_eq_empty_iff]
  intro i _
  simp only [initialOnes, decide_eq_false_iff_not, decide_eq_true_eq]
  omega

/-- The Bernstein polynomial of an initial run is supported below the end of that run. -/
theorem natDegree_bernQ_initialOnes_le (q L R : ℕ) :
    (bernQ q (initialOnes (L + 1)) R).natDegree ≤ L := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  by_cases hir : i < R
  · rw [coeff_bernQ_lt q _ i R hir]
    simp [initialOnes, show ¬ i < L + 1 by omega]
  · exact coeff_bernQ_ge q _ R i (by omega)

/-- The trailing boundary of any nonzero finite filter retains the full odd-run denominator. -/
theorem filteredCoeffQ_initialOnes_boundary (q : ℕ) (H : ℚ[X]) (L : ℕ) :
    filteredCoeffQ q H (initialOnes (L + 1)) (H.natDegree + L) =
      H.leadingCoeff * ((q : ℚ) ^ (L + 1))⁻¹ := by
  unfold filteredCoeffQ
  rw [coeff_mul_add_eq_of_natDegree_le le_rfl (natDegree_bernQ_initialOnes_le q L _),
    coeff_natDegree, coeff_bernQ_lt q _ L _ (by omega)]
  simp [initialOnes, ones_initialOnes_of_le (by omega : L ≤ L + 1)]

/-- In the interior of a long all-one run, any finite filter evaluates at `q`. -/
theorem filteredCoeffQ_initialOnes_interior (q : ℕ) (hq : 1 ≤ q) (H : ℚ[X])
    (L n : ℕ) (hd : H.natDegree ≤ n) (hn : n < L) :
    filteredCoeffQ q H (initialOnes L) n = ((q : ℚ) ^ (n + 1))⁻¹ * H.eval (q : ℚ) := by
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  unfold filteredCoeffQ
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    eval_eq_sum_range' (by omega : H.natDegree < n + 1), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Finset.mem_range] at hi
  rw [coeff_bernQ_lt q _ (n - i) (n + 1) (by omega),
    ones_initialOnes_of_le (by omega : n - i ≤ L)]
  simp only [initialOnes, show n - i < L by omega, decide_true, if_true]
  have hp : (q : ℚ) ^ (n + 1) = q ^ (n - i + 1) * q ^ i := by
    rw [← pow_add]
    congr 1
    omega
  rw [hp]
  field_simp
  <;> ring

/-- Cancelling even one full interior position of a long run is exactly the root condition. -/
theorem cancels_initialOnes_interior_iff (q : ℕ) (hq : 1 ≤ q) (H : ℚ[X])
    (L n : ℕ) (hd : H.natDegree ≤ n) (hn : n < L) :
    filteredCoeffQ q H (initialOnes L) n = 0 ↔ H.eval (q : ℚ) = 0 := by
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  rw [filteredCoeffQ_initialOnes_interior q hq H L n hd hn]
  simp [hq0]

/-- All finite filters cancelling the geometric interior are multiples of `q-X`. -/
theorem eval_eq_zero_iff_transition_factor (q : ℕ) (H : ℚ[X]) :
    H.eval (q : ℚ) = 0 ↔ ∃ G : ℚ[X], H = (C (q : ℚ) - X) * G := by
  constructor
  · intro h
    obtain ⟨G, hG⟩ := (dvd_iff_isRoot.mpr h : (X - C (q : ℚ)) ∣ H)
    refine ⟨-G, ?_⟩
    rw [hG]
    ring
  · rintro ⟨G, rfl⟩
    simp

/-- The complete class of filters cancelling all long all-one interiors. -/
theorem cancels_long_one_runs_iff (q : ℕ) (hq : 1 ≤ q) (H : ℚ[X]) :
    (∀ L n : ℕ, H.natDegree ≤ n → n < L →
      filteredCoeffQ q H (initialOnes L) n = 0) ↔
      ∃ G : ℚ[X], H = (C (q : ℚ) - X) * G := by
  rw [← eval_eq_zero_iff_transition_factor]
  constructor
  · intro h
    exact (cancels_initialOnes_interior_iff q hq H (H.natDegree + 1) H.natDegree
      le_rfl (by omega)).mp (h _ _ le_rfl (by omega))
  · intro h L n hd hn
    exact (cancels_initialOnes_interior_iff q hq H L n hd hn).mpr h

/-- A nonzero fixed rational number divided by arbitrarily large powers cannot always be integral. -/
theorem exists_nonintegral_div_pow (q : ℕ) (hq : 2 ≤ q) (a : ℚ) (ha : a ≠ 0) :
    ∃ L : ℕ, ¬ ∃ z : ℤ, a * ((q : ℚ) ^ (L + 1))⁻¹ = z := by
  have hq1 : (1 : ℚ) < q := by exact_mod_cast (by omega : 1 < q)
  have hq0 : (0 : ℚ) < q := by positivity
  obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt |a| hq1
  refine ⟨L, ?_⟩
  rintro ⟨z, hz⟩
  have hsmall : |(z : ℚ)| < 1 := by
    rw [← hz, abs_mul, abs_inv, abs_of_pos (pow_pos hq0 _)]
    apply (mul_inv_lt_iff₀ (pow_pos hq0 _)).mpr
    simpa using hL.trans_le (pow_le_pow_right₀ hq1.le (by omega : L ≤ L + 1))
  have hz0 : z = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hsmall)
  rw [hz0, Int.cast_zero] at hz
  exact mul_ne_zero ha (inv_ne_zero (pow_ne_zero _ hq0.ne')) hz

/-- **No nonzero fixed finite filter has a word-count denominator budget.**
The initial-one-run boundary defeats even an arbitrary fixed rational rescaling.
This is stronger than the cancellation-filter obstruction: no cancellation premise is needed. -/
@[blueprint (title := "Every nonzero fixed finite Bernstein filter fails the 01-count denominator test")]
theorem not_finiteFilterDenominatorControlled (q : ℕ) (hq : 2 ≤ q)
    (H : ℚ[X]) (hH : H ≠ 0) : ¬ FiniteFilterDenominatorControlled q H := by
  rintro ⟨a, ha, budget, hbudget⟩
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hc : a * H.leadingCoeff * (q : ℚ) ^ budget 0 ≠ 0 :=
    mul_ne_zero (mul_ne_zero ha (leadingCoeff_ne_zero.mpr hH)) (pow_ne_zero _ hq0)
  obtain ⟨L, hL⟩ := exists_nonintegral_div_pow q hq
    (a * H.leadingCoeff * (q : ℚ) ^ budget 0) hc
  obtain ⟨z, hz⟩ := hbudget (initialOnes (L + 1)) (H.natDegree + L)
  rw [zeroOneCount_initialOnes_all, filteredCoeffQ_initialOnes_boundary] at hz
  apply hL
  refine ⟨z, ?_⟩
  calc
    a * H.leadingCoeff * (q : ℚ) ^ budget 0 * ((q : ℚ) ^ (L + 1))⁻¹ =
        a * (H.leadingCoeff * ((q : ℚ) ^ (L + 1))⁻¹) * (q : ℚ) ^ budget 0 := by ring
    _ = z := hz

/-- The zero filter is an essential excluded boundary of the obstruction. -/
theorem finiteFilterDenominatorControlled_zero (q : ℕ) :
    FiniteFilterDenominatorControlled q 0 := by
  refine ⟨1, one_ne_zero, fun _ => 0, ?_⟩
  intro b e
  exact ⟨0, by simp [filteredCoeffQ]⟩

/-- The nonexpanding base `q=1` passes for the identity filter, so `q≥2` is essential. -/
theorem finiteFilterDenominatorControlled_one_one :
    FiniteFilterDenominatorControlled 1 1 := by
  refine ⟨1, one_ne_zero, fun _ => 0, ?_⟩
  intro b e
  by_cases hb : b e = true
  · exact ⟨1, by simp [filteredCoeffQ, coeff_bernQ_lt 1 b e (e + 1) (by omega), hb]⟩
  · exact ⟨0, by simp [filteredCoeffQ, coeff_bernQ_lt 1 b e (e + 1) (by omega), hb]⟩

/-- Exact classification of the fixed polynomial filters passing the denominator test. -/
theorem finiteFilterDenominatorControlled_iff (q : ℕ) (hq : 2 ≤ q) (H : ℚ[X]) :
    FiniteFilterDenominatorControlled q H ↔ H = 0 := by
  constructor
  · intro h
    by_contra hH
    exact not_finiteFilterDenominatorControlled q hq H hH h
  · rintro rfl
    exact finiteFilterDenominatorControlled_zero q

end NormalNumbers.ConjugateDrift.CollatzFiniteFilter
