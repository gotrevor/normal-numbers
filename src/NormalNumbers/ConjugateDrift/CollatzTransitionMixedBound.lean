/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjugateDrift.CollatzTransitionTruncation
import NormalNumbers.ConjugateDrift.CollatzResetCount

/-!
# The mixed count delivered by the canonical quadratic carry method

The quadratic support is bounded by the square of the transition count.
Even granting eventual nonvanishing, dyadic divisibility after clearing
`3^(2*ones)`, and the usual archimedean bound, the carry-gap argument delivers
`N ≤ L + c*(01(N)+1)^2*(ones(N)+1)`. These analytical inputs are explicit
hypotheses here, not consequences of full-residual nonvanishing.

The geometric-run control satisfies this mixed estimate but violates every
polynomial inverse transition bound. Thus this output alone cannot establish
the campaign's transition target.
-/

namespace NormalNumbers.ConjugateDrift.CollatzTransitionMixedBound

open Finset Polynomial Function
open NormalNumbers.ConjugateDrift.CollatzCarry
open NormalNumbers.ConjugateDrift.CollatzCarryFamily
open NormalNumbers.ConjugateDrift.CollatzStammer
open NormalNumbers.ConjugateDrift.CollatzTransitionCarrier
open NormalNumbers.ConjugateDrift.CollatzTransitionTruncation
open NormalNumbers.ConjugateDrift.CollatzRunReset
open NormalNumbers.ConjugateDrift.CollatzResetCount
open NormalNumbers.ConjugateDrift.CollatzTransitionBalanced

theorem transitionCoeff_eq (b : ℕ → Bool) {e R : ℕ} (h : e < R) :
    transitionCoeffQ 3 b e = (transitionCarrierQ 3 b R).coeff e := by
  apply (coeff_eq_of_X_pow_dvd (R := e + 1) ?_ (Nat.lt_succ_self e)).symm
  unfold transitionCarrierQ
  rw [← mul_sub]
  exact dvd_mul_of_dvd_right (X_pow_dvd_bernQ_sub 3 b h) _

theorem transitionCoeff_ne_zero_iff_jump (b : ℕ → Bool) (e : ℕ) :
    transitionCoeffQ 3 b e ≠ 0 ↔ jump b e ≠ 0 := by
  cases e with
  | zero =>
    rw [transitionCoeffQ_zero 3 (by omega)]
    cases h₀ : b 0 <;> simp [jump, h₀]
  | succ n =>
    rw [transitionCoeffQ_succ_ne_zero_iff 3 (by omega)]
    cases h₀ : b n <;> cases h₁ : b (n + 1) <;> simp [jump, h₀, h₁]

theorem transitionCarrier_coeff_gt (b : ℕ → Bool) (R e : ℕ) (he : R < e) :
    (transitionCarrierQ 3 b R).coeff e = 0 := by
  cases e with
  | zero => omega
  | succ n =>
    rw [transitionCarrierQ, sub_mul, coeff_sub, coeff_C_mul, coeff_X_mul,
      coeff_bernQ_ge 3 b R (n + 1) (by omega), coeff_bernQ_ge 3 b R n (by omega)]
    simp

/-- One possible terminal boundary is the only extra support of the finite
polynomial beyond its stable transition coefficients. -/
theorem card_transitionCarrier_support (b : ℕ → Bool) (N : ℕ) :
    (transitionCarrierQ 3 b N).support.card ≤ 2 * (zeroOneCount b N + 1) + 1 := by
  have hsub : (transitionCarrierQ 3 b N).support ⊆
      insert N ((range N).filter (fun e => jump b e ≠ 0)) := by
    intro e he
    rw [mem_support_iff] at he
    by_cases hN : e = N
    · simp [hN]
    · have heN : e < N := by
        by_contra hn
        exact he (transitionCarrier_coeff_gt b N e (by omega))
      apply mem_insert_of_mem
      refine mem_filter.mpr ⟨mem_range.mpr heN, ?_⟩
      rw [← transitionCoeff_ne_zero_iff_jump, transitionCoeff_eq b heN]
      exact he
  exact (card_le_card hsub).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right (resetSupportCount_le b N) 1))

/-- Quadratic composition costs only a square in the literal transition count. -/
@[blueprint (title := "Canonical quadratic carry support is quadratic in the 01 count")]
theorem card_quadraticCoeff_support (b : ℕ → Bool) (N : ℕ) :
    ((range N).filter (fun e => quadraticCoeff b e ≠ 0)).card ≤
      (2 * (zeroOneCount b N + 1) + 1) ^ 2 := by
  calc
    ((range N).filter (fun e => quadraticCoeff b e ≠ 0)).card
        ≤ ((transitionCarrierQ 3 b N) ^ 2).support.card := by
          apply card_le_card
          intro e he
          simp only [mem_filter, mem_range] at he
          rw [mem_support_iff, ← quadraticCoeff_eq b he.1]
          exact he.2
    _ ≤ (transitionCarrierQ 3 b N).support.card ^ 2 := by
          rw [pow_two, pow_two]
          exact card_support_mul_le
    _ ≤ (2 * (zeroOneCount b N + 1) + 1) ^ 2 :=
          Nat.pow_le_pow_left (card_transitionCarrier_support b N) 2

/-- The exact mixed output of the signed carry-gap argument. Nonvanishing and
the two analytic estimates are deliberately explicit; full-square nonvanishing
does not discharge the first hypothesis. -/
@[blueprint (title := "Quadratic transition carry data yield a mixed transition and odd-depth bound")]
theorem mixed_count_of_carry_data (b : ℕ → Bool) (d C : ℚ)
    (hne : ∃ L, ∀ R, L ≤ R → carrySum (quadraticCoeff b) d R ≠ 0)
    (hdiv : ∀ R, ∃ m : ℤ,
      carrySum (quadraticCoeff b) d R * 3 ^ (2 * ones b 0 R) = 2 ^ R * m)
    (hbd : ∀ R, |carrySum (quadraticCoeff b) d R| ≤ C * 2 ^ R) :
    ∃ L c : ℕ, ∀ N,
      N ≤ L + c * (zeroOneCount b N + 1) ^ 2 * (ones b 0 N + 1) := by
  obtain ⟨L, hL⟩ := carry_count_q_of_eventually_ne_zero 3 (by omega)
    (quadraticCoeff b) d C (fun R => 2 * ones b 0 R)
    (fun a c hac => Nat.mul_le_mul_left _ (ones_mono b hac)) hne hdiv hbd
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℕ, C < 2 ^ c₀ :=
    pow_unbounded_of_one_lt _ (by norm_num)
  refine ⟨L, 10 * (4 + c₀), fun N => ?_⟩
  let t := ones b 0 N
  let r := zeroOneCount b N + 1
  have hG : C * (3 : ℚ) ^ (2 * t) < 2 ^ (4 * t + c₀) := by
    calc C * (3 : ℚ) ^ (2 * t) < 2 ^ c₀ * 3 ^ (2 * t) :=
          mul_lt_mul_of_pos_right hc₀ (by positivity)
      _ ≤ 2 ^ c₀ * (2 ^ 2) ^ (2 * t) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity)
      _ = 2 ^ (4 * t + c₀) := by rw [← pow_mul, ← pow_add]; ring_nf
  have hcount := hL N (4 * t + c₀) hG
  have hs := card_quadraticCoeff_support b N
  have hr : 1 ≤ r := by dsimp [r]; omega
  have hs' : ((range N).filter (fun e => quadraticCoeff b e ≠ 0)).card + 1 ≤
      10 * r ^ 2 := by
    change _ ≤ (2 * r + 1) ^ 2 at hs
    have hp : (2 * r + 1) ^ 2 ≤ (3 * r) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    have hr2 : 1 ≤ r ^ 2 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have ht : 4 * t + c₀ ≤ (4 + c₀) * (t + 1) := by nlinarith
  have hm := Nat.mul_le_mul hs' ht
  have he : 10 * r ^ 2 * ((4 + c₀) * (t + 1)) =
      10 * (4 + c₀) * r ^ 2 * (t + 1) := by ring
  rw [he] at hm
  exact hcount.le.trans (Nat.add_le_add_left hm L)

/-- The mixed estimate already follows from a linear lower count of odd steps,
without any transition information. -/
theorem mixed_count_of_linear_ones (b : ℕ → Bool) (L c : ℕ)
    (h : ∀ N, N ≤ L + c * (ones b 0 N + 1)) :
    ∀ N, N ≤ L + c * (zeroOneCount b N + 1) ^ 2 * (ones b 0 N + 1) := by
  intro N
  have hs : 1 ≤ (zeroOneCount b N + 1) ^ 2 :=
    Nat.one_le_pow _ _ (Nat.succ_pos _)
  apply (h N).trans
  apply Nat.add_le_add_left
  simpa only [Nat.mul_one] using
    Nat.mul_le_mul_right (ones b 0 N + 1) (Nat.mul_le_mul_left c hs)

theorem mixed_count_geometric :
    ∀ N, N ≤ 3 + 8 * (zeroOneCount geometric N + 1) ^ 2 * (ones geometric 0 N + 1) := by
  apply mixed_count_of_linear_ones
  intro N
  have h := geometric_letter_linear N true
  change N ≤ 3 + 8 * ones geometric 0 N at h
  omega

/-- The expected mixed output does not force polynomial transition growth,
even when supplemented with the full repetition-window bound. -/
@[blueprint (title := "The mixed quadratic count does not imply polynomial transition growth")]
theorem not_transition_polynomial_of_mixed_count :
    ¬ ∀ b : ℕ → Bool,
      (∃ L c : ℕ, ∀ N,
        N ≤ L + c * (zeroOneCount b N + 1) ^ 2 * (ones b 0 N + 1)) →
      (∃ D K : ℕ, ∀ u v ℓ : ℕ, 0 < v → v ≤ ℓ →
        (∀ k, u ≤ k → k + v < u + ℓ → b (k + v) = b k) →
        17 * (u + ℓ) ≤ 27 * D * (u + v) + K) →
      ∃ D L c : ℕ, ∀ N, N ≤ L + c * (zeroOneCount b N + 1) ^ D := by
  intro h
  obtain ⟨D, L, c, hc⟩ := h geometric ⟨3, 8, mixed_count_geometric⟩
    full_periodic_window_bound_geometric
  obtain ⟨N, hN⟩ := no_polynomial_transition_bound_geometric D L c
  exact (not_le.mpr hN) (hc N)

end NormalNumbers.ConjugateDrift.CollatzTransitionMixedBound
