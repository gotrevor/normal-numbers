/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjugateDrift.CollatzResetLinear

/-!
# Counting the signed reset carry

The nonlinear reset conjecture supplies exactly the hypothesis that the abstract carry-gap
argument needs after positivity is removed: eventual nonvanishing of the carry.  This file
records the remaining counting interface.  It also proves the finite combinatorial fact that
the signed reset has at most twice as many nonzero coefficients as `01` transitions.
-/

namespace NormalNumbers.ConjugateDrift.CollatzResetCount

open Function Finset Polynomial
open NormalNumbers.ConjugateDrift.CollatzCarry
open NormalNumbers.ConjugateDrift.CollatzCarryFamily
open NormalNumbers.ConjugateDrift.CollatzTransitionCarrier
open NormalNumbers.ConjugateDrift.CollatzRunReset
open NormalNumbers.ConjugateDrift.CollatzRiseCarrier
open NormalNumbers.ConjugateDrift.CollatzResetCancellation
open NormalNumbers.ConjugateDrift.CollatzResetLinear

/-- Number of nonzero signed changes among the first `N` reset coefficients. -/
def resetSupportCount (b : ℕ → Bool) (N : ℕ) : ℕ :=
  ((range N).filter (fun e => jump b e ≠ 0)).card

theorem resetSupportCount_succ (b : ℕ → Bool) (N : ℕ) :
    resetSupportCount b (N + 1) = resetSupportCount b N +
      if jump b N ≠ 0 then 1 else 0 := by
  unfold resetSupportCount
  rw [range_add_one]
  by_cases h : jump b N ≠ 0
  · rw [filter_insert, if_pos h, if_pos h, card_insert_of_notMem (by simp)]
  · rw [filter_insert, if_neg h, if_neg h, add_zero]

/-- Exact finite balance: changes plus the terminal bit equal twice the initial bits and rises.
This is the binary path identity `#changes + endpoint = 2 (initial + #rises)`. -/
theorem resetSupportCount_balance (b : ℕ → Bool) : ∀ N,
    resetSupportCount b (N + 1) + (if b N then 1 else 0) =
      2 * ((if b 0 then 1 else 0) + zeroOneCount b N) := by
  intro N
  induction N with
  | zero =>
      rw [resetSupportCount_succ]
      cases h : b 0 <;> simp [resetSupportCount, jump, zeroOneCount, h]
  | succ N ih =>
      rw [resetSupportCount_succ, zeroOneCount_succ]
      cases h₀ : b N <;> cases h₁ : b (N + 1) <;>
        simp [h₀, h₁, jump, rise] at ih ⊢ <;> omega

theorem zeroOneCount_mono (b : ℕ → Bool) : Monotone (zeroOneCount b) := by
  intro M N hMN
  unfold zeroOneCount
  apply Finset.card_le_card
  intro e he
  simp only [mem_filter, mem_range] at he ⊢
  exact ⟨he.1.trans_le hMN, he.2⟩

/-- A signed reset prefix has at most twice as many nonzero coefficients as rises, up to the
single initial-run allowance. -/
theorem resetSupportCount_le (b : ℕ → Bool) (N : ℕ) :
    resetSupportCount b N ≤ 2 * (zeroOneCount b N + 1) := by
  cases N with
  | zero => simp [resetSupportCount]
  | succ N =>
      change resetSupportCount b (N + 1) ≤ 2 * (zeroOneCount b (N + 1) + 1)
      have h := resetSupportCount_balance b N
      have hm : zeroOneCount b N ≤ zeroOneCount b (N + 1) :=
        zeroOneCount_mono b (by omega)
      split_ifs at h <;> omega

theorem resetCoeffQ_ne_zero_iff_jump (q : ℕ) (hq : 1 ≤ q) (b : ℕ → Bool) (e : ℕ) :
    resetCoeffQ q b e ≠ 0 ↔ jump b e ≠ 0 := by
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  simp [resetCoeffQ, hq0]

/-- The reset coefficient support is controlled by the literal `01` count. -/
@[blueprint (title := "Signed reset support costs at most twice the 01 count")]
theorem card_resetCoeffQ_support (q : ℕ) (hq : 1 ≤ q) (b : ℕ → Bool) (N : ℕ) :
    ((range N).filter (fun e => resetCoeffQ q b e ≠ 0)).card ≤
      2 * (zeroOneCount b N + 1) := by
  rw [show ((range N).filter (fun e => resetCoeffQ q b e ≠ 0)).card =
      resetSupportCount b N by
    unfold resetSupportCount
    congr 1
    ext e
    simp [resetCoeffQ_ne_zero_iff_jump q hq b e]]
  exact resetSupportCount_le b N

theorem coeff_resetCarrierQ_ge (q : ℕ) (b : ℕ → Bool) (N e : ℕ) (he : N ≤ e) :
    (resetCarrierQ q b N).coeff e = 0 := by
  rw [resetCarrierQ, finsetSum_coeff]
  apply sum_eq_zero
  intro i hi
  simp only [mem_range] at hi
  simp [coeff_C_mul, show e ≠ i by omega]

theorem card_support_resetCarrierQ (q : ℕ) (hq : 1 ≤ q) (b : ℕ → Bool) (N : ℕ) :
    (resetCarrierQ q b N).support.card ≤ 2 * (zeroOneCount b N + 1) := by
  refine (Finset.card_le_card ?_).trans (card_resetCoeffQ_support q hq b N)
  intro e he
  rw [mem_support_iff] at he
  have heN : e < N := by
    by_contra h
    exact he (coeff_resetCarrierQ_ge q b N e (not_lt.mp h))
  simp only [mem_filter, mem_range, heN, true_and]
  rwa [coeff_resetCarrierQ_lt q b e N heN] at he

/-- Stable polynomial coefficients inherit a polynomial support bound from the sparse reset.
The degree exponent is the only loss incurred by composition. -/
@[blueprint (title := "Polynomial reset carry support remains controlled by the 01 count")]
theorem card_resetPolynomialCoeff_support (q : ℕ) (hq : 1 ≤ q) (b : ℕ → Bool)
    (P : ℚ[X]) (N : ℕ) :
    ((range N).filter (fun e => resetPolynomialCoeff q b P e ≠ 0)).card ≤
      (P.natDegree + 1) * (2 * (zeroOneCount b N + 1) + 1) ^ P.natDegree := by
  have hsum : ∀ (s : Finset ℕ) (f : ℕ → ℚ[X]),
      (∑ j ∈ s, f j).support.card ≤ ∑ j ∈ s, (f j).support.card := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [sum_insert ha, sum_insert ha]
      exact (Finset.card_le_card support_add).trans
        ((Finset.card_union_le _ _).trans (by omega))
  have hpow : ∀ (p : ℚ[X]) (j : ℕ), (p ^ j).support.card ≤ p.support.card ^ j := by
    intro p j
    induction j with
    | zero =>
      rw [pow_zero, pow_zero, ← C_1]
      exact (Finset.card_le_card (support_C_subset 1)).trans (by simp)
    | succ j ih =>
      rw [pow_succ, pow_succ]
      exact card_support_mul_le.trans (Nat.mul_le_mul_right _ ih)
  let B := 2 * (zeroOneCount b N + 1) + 1
  calc
    ((range N).filter (fun e => resetPolynomialCoeff q b P e ≠ 0)).card
        ≤ (P.comp (resetCarrierQ q b N)).support.card := by
          apply Finset.card_le_card
          intro e he
          simp only [mem_filter, mem_range] at he
          rw [mem_support_iff, ← resetPolynomialCoeff_eq q b P e N he.1]
          exact he.2
    _ ≤ ∑ j ∈ P.support,
        (C (P.coeff j) * resetCarrierQ q b N ^ j).support.card := by
          rw [comp_eq_sum_left, Polynomial.sum_def]
          exact hsum _ _
    _ ≤ ∑ _j ∈ P.support, B ^ P.natDegree := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [← smul_eq_C_mul]
          refine (Finset.card_le_card (support_smul _ _)).trans ((hpow _ j).trans ?_)
          calc
            (resetCarrierQ q b N).support.card ^ j
                ≤ B ^ j := Nat.pow_le_pow_left
                  ((card_support_resetCarrierQ q hq b N).trans (Nat.le_succ _)) j
            _ ≤ B ^ P.natDegree := Nat.pow_le_pow_right (by omega)
              (le_natDegree_of_mem_supp j hj)
    _ = P.support.card * B ^ P.natDegree := by simp
    _ ≤ (P.natDegree + 1) * B ^ P.natDegree :=
          Nat.mul_le_mul_right _ (card_supp_le_succ_natDegree P)
    _ = (P.natDegree + 1) * (2 * (zeroOneCount b N + 1) + 1) ^ P.natDegree := rfl

/-- Clear the fixed rational denominator of the annihilating polynomial separately from the
run-dependent power of `q`. -/
noncomputable def scaledResetPolynomialCoeff (d q : ℕ) (b : ℕ → Bool)
    (P : ℚ[X]) (e : ℕ) : ℚ :=
  (d : ℚ) * resetPolynomialCoeff q b P e

theorem carrySum_scaledResetPolynomialCoeff (d q : ℕ) (b : ℕ → Bool)
    (P : ℚ[X]) (R : ℕ) :
    carrySum (scaledResetPolynomialCoeff d q b P) 0 R =
      (d : ℚ) * carrySum (resetPolynomialCoeff q b P) 0 R := by
  unfold carrySum scaledResetPolynomialCoeff
  simp only [sub_zero, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  ring

/-- Exact conditional payoff of `NonlinearResetCarryZeros`. Once the fixed denominator, the
`q`-power divisibility, and an archimedean carry bound are supplied, the signed carry argument
counts reset transitions. No coefficient-positivity hypothesis remains. -/
@[blueprint (title := "Eventual nonlinear reset noncancellation feeds the signed carry count")]
theorem resetCarry_count_of_nonlinearResetCarryZeros
    (hzeros : NonlinearResetCarryZeros) (q : ℕ) (hq : 3 ≤ q) (ho : Odd q)
    (b : ℕ → Bool) (y : ℚ_[2])
    (hy : HasSum (fun e => (resetCoeffQ q b e : ℚ_[2]) * 2 ^ e) y)
    (hinf : ∀ M, ∃ e, M ≤ e ∧ resetCoeffQ q b e ≠ 0)
    (P : ℚ[X]) (hmonic : P.Monic) (hirr : Irreducible P)
    (hdeg : 2 ≤ P.natDegree) (hroot : aeval y P = 0)
    (d : ℕ) (hd : 1 ≤ d) (C : ℚ) (K : ℕ → ℕ) (hK : Monotone K)
    (hdiv : ∀ R, ∃ m : ℤ,
      carrySum (scaledResetPolynomialCoeff d q b P) 0 R * (q : ℚ) ^ K R = 2 ^ R * m)
    (hbd : ∀ R, |carrySum (scaledResetPolynomialCoeff d q b P) 0 R| ≤ C * 2 ^ R) :
    ∃ L : ℕ, ∀ N G : ℕ, C * q ^ K N < 2 ^ G →
      N < L + ((P.natDegree + 1) *
        (2 * (zeroOneCount b N + 1) + 1) ^ P.natDegree + 1) * G := by
  have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  obtain ⟨L₀, hL₀⟩ := hzeros q hq ho b y hy hinf P hmonic hirr hdeg hroot
  have hlate : ∃ L, ∀ R, L ≤ R →
      carrySum (scaledResetPolynomialCoeff d q b P) 0 R ≠ 0 := by
    refine ⟨L₀, fun R hR => ?_⟩
    rw [carrySum_scaledResetPolynomialCoeff]
    exact mul_ne_zero hdQ (hL₀ R hR)
  obtain ⟨L, hL⟩ := carry_count_q_of_eventually_ne_zero q (by omega)
    (scaledResetPolynomialCoeff d q b P) 0 C K hK hlate hdiv hbd
  refine ⟨L, fun N G hG => ?_⟩
  have hs := card_resetPolynomialCoeff_support q (by omega) b P N
  have heq : ((range N).filter
      (fun e => scaledResetPolynomialCoeff d q b P e ≠ 0)).card =
      ((range N).filter (fun e => resetPolynomialCoeff q b P e ≠ 0)).card := by
    congr 1
    ext e
    simp [scaledResetPolynomialCoeff, hdQ]
  have hcount := hL N G hG
  rw [heq] at hcount
  exact hcount.trans_le
    (Nat.add_le_add_left (Nat.mul_le_mul_right G (Nat.succ_le_succ hs)) L)

end NormalNumbers.ConjugateDrift.CollatzResetCount
