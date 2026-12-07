/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.LnTwoRoutes.PadeIntegral
import NormalNumbers.LnTwoRoutes.PadeError
import NormalNumbers.LnTwoRuns
import NormalNumbers.LnTwoPrimeWindow
import NormalNumbers.MasterMaze
import NormalNumbers.LnTwoRoutes.PadeCost

/-!
# Bounded-width cheap dyadic synthesis forces linear runs in ln 2

`BoundedCheapDyadic n`: integers `u_j` on a window of width `w ≤ n + 1` starting at
`n`, with `∑ u_j A_{n+j} = 2^m`, `∑ u_j B_{n+j} ∈ ℤ` and `padeErrorBudget ≤ 1`.

* `near_integer_of_bounded`: then `m ≤ 11 n` and `|2^m ln 2 - z| ≤ (10/11)^n`.
  (`A_i ≤ 6^i`, `|u_j| ≤ 5^(n+j)`, and `5^i E_i ≤ (10/11)^i` from `PadeError.E_le`.)
* `run_of_bounded`: hence ln 2 has a run of `n / 8` equal binary digits starting at
  a position `m ≤ 11 n`.
* `eventually_not_bounded_of_isNormal`: if ln 2 is normal in base 2, no such
  synthesis exists for all large `n` (runs at position `p` are `o(p)`).

Scope (weight): an obstruction to the bounded-width search only.  It says nothing about
`PadeCheapDyadic`, whose width is unbounded, and it does not prove anything about the
digits of ln 2 unconditionally beyond the run implication.
-/

namespace NormalNumbers.LnTwoRoutes.PadeRun

open Filter Finset NormalNumbers NormalNumbers.MasterConjectures
open NormalNumbers.LnTwoRoutes.PadeIntegral (delannoy padePair_fst_eq term)
open NormalNumbers.LnTwoRoutes.PadeError (E E_eq E_le E_pos)

/-- Cheap exact dyadic synthesis on a window of width at most `n + 1`. -/
def BoundedCheapDyadic (n : ℕ) : Prop :=
  ∃ (w m : ℕ) (u : ℕ → ℤ) (z : ℤ), w ≤ n + 1 ∧
    (∑ j ∈ range w, (u j : ℚ) * (padePair (n + j)).1) = 2 ^ m ∧
    (∑ j ∈ range w, (u j : ℚ) * (padePair (n + j)).2) = z ∧
    padeErrorBudget n w u ≤ 1

lemma delannoy_le (n : ℕ) : delannoy n ≤ 6 ^ n := by
  have h3 : (3 : ℕ) ^ n = ∑ k ∈ range (n + 1), 2 ^ k * n.choose k := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, add_pow]
    simp
  calc delannoy n ≤ ∑ k ∈ range (n + 1), n.choose k * 2 ^ (n + k) :=
        sum_le_sum fun k _ => Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)
    _ = 2 ^ n * ∑ k ∈ range (n + 1), 2 ^ k * n.choose k := by
        rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
    _ = 6 ^ n := by rw [← h3, ← mul_pow]; norm_num

lemma fst_le (i : ℕ) : ((padePair i).1 : ℝ) ≤ 6 ^ i := by
  rw [padePair_fst_eq]
  have := delannoy_le i
  push_cast
  exact_mod_cast this

lemma fst_nonneg (i : ℕ) : (0 : ℝ) ≤ (padePair i).1 := by
  rw [padePair_fst_eq]; push_cast; positivity

lemma weighted_E_le {n i : ℕ} (hi : n ≤ i) : (5 : ℝ) ^ i * E i ≤ (10 / 11) ^ n := by
  have h1 := E_le i
  have hl : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h5 : (0 : ℝ) < 5 ^ i := by positivity
  calc (5 : ℝ) ^ i * E i ≤ 5 ^ i * ((2 / 11) ^ i * Real.log 2) :=
        mul_le_mul_of_nonneg_left h1 h5.le
    _ = (10 / 11) ^ i * Real.log 2 := by rw [← mul_assoc, ← mul_pow]; norm_num
    _ ≤ (10 / 11) ^ i * 1 := mul_le_mul_of_nonneg_left hl (by positivity)
    _ ≤ (10 / 11) ^ n := by
        rw [mul_one]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hi

/-- A bounded-width cheap synthesis puts `2^m ln 2` within `(10/11)^n` of an integer,
with `m ≤ 11 n`. -/
theorem near_integer_of_bounded {n : ℕ} (h : BoundedCheapDyadic n) :
    ∃ (m : ℕ) (z : ℤ), m ≤ 11 * n ∧ |(2 : ℝ) ^ m * Real.log 2 - z| ≤ (10 / 11) ^ n := by
  obtain ⟨w, m, u, z, hw, hA, hB, hbud⟩ := h
  have hA' := congrArg (fun q : ℚ => (q : ℝ)) hA
  have hB' := congrArg (fun q : ℚ => (q : ℝ)) hB
  have hbud' : (∑ j ∈ range w, |(u j : ℝ)| / 5 ^ (n + j)) ≤ 1 := by
    have hb := (Rat.cast_le (K := ℝ)).2 hbud
    simpa [padeErrorBudget] using hb
  push_cast at hA' hB'
  -- each coefficient is at most 5^(n+j)
  have hu : ∀ j ∈ range w, |(u j : ℝ)| ≤ 5 ^ (n + j) := by
    intro j hj
    have hs := Finset.single_le_sum (f := fun j => |(u j : ℝ)| / 5 ^ (n + j))
      (fun j _ => by positivity) hj
    have h5 : (0 : ℝ) < 5 ^ (n + j) := by positivity
    have := hs.trans hbud'
    rwa [div_le_one h5] at this
  refine ⟨m, z, ?_, ?_⟩
  · -- the exponent bound
    have hm : (2 : ℝ) ^ m ≤ 2 ^ (11 * n) := by
      rw [← hA']
      calc (∑ j ∈ range w, (u j : ℝ) * (padePair (n + j)).1)
          ≤ ∑ j ∈ range w, |(u j : ℝ)| * (padePair (n + j)).1 := by
            apply sum_le_sum; intro j _
            exact mul_le_mul_of_nonneg_right (le_abs_self _) (fst_nonneg _)
        _ ≤ ∑ j ∈ range w, (5 : ℝ) ^ (n + j) * 6 ^ (n + j) := by
            apply sum_le_sum; intro j hj
            exact mul_le_mul (hu j hj) (fst_le _) (fst_nonneg _) (by positivity)
        _ ≤ ∑ j ∈ range w, (30 : ℝ) ^ (2 * n) := by
            apply sum_le_sum; intro j hj
            have hj' : n + j ≤ 2 * n := by simp at hj; omega
            rw [← mul_pow]; norm_num
            exact pow_le_pow_right₀ (by norm_num) hj'
        _ = w * (30 : ℝ) ^ (2 * n) := by simp
        _ ≤ 2 ^ n * (32 : ℝ) ^ (2 * n) := by
            apply mul_le_mul _ (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
              (by positivity) (by positivity)
            have : w < 2 ^ n + 1 := by have := Nat.lt_two_pow_self (n := n); omega
            have : (w : ℝ) ≤ 2 ^ n := by exact_mod_cast (by omega : w ≤ 2 ^ n)
            exact this
        _ = 2 ^ (11 * n) := by
            rw [show (32 : ℝ) = 2 ^ 5 by norm_num, ← pow_mul, ← pow_add]; ring_nf
    exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 hm
  · -- the distance bound
    have hsum : (2 : ℝ) ^ m * Real.log 2 - z = ∑ j ∈ range w, (u j : ℝ) * E (n + j) := by
      simp only [E_eq, mul_sub, sum_sub_distrib, ← mul_assoc, ← sum_mul]
      rw [hA', hB']
    rw [hsum]
    calc |∑ j ∈ range w, (u j : ℝ) * E (n + j)|
        ≤ ∑ j ∈ range w, |(u j : ℝ)| * E (n + j) := by
          refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun j _ => ?_))
          rw [abs_mul, abs_of_pos (E_pos _)]
      _ = ∑ j ∈ range w, |(u j : ℝ)| / 5 ^ (n + j) * (5 ^ (n + j) * E (n + j)) := by
          refine sum_congr rfl fun j _ => ?_
          field_simp
      _ ≤ ∑ j ∈ range w, |(u j : ℝ)| / 5 ^ (n + j) * (10 / 11) ^ n := by
          apply sum_le_sum; intro j _
          exact mul_le_mul_of_nonneg_left (weighted_E_le (by omega)) (by positivity)
      _ = (∑ j ∈ range w, |(u j : ℝ)| / 5 ^ (n + j)) * (10 / 11) ^ n := by rw [sum_mul]
      _ ≤ 1 * (10 / 11) ^ n := mul_le_mul_of_nonneg_right hbud' (by positivity)
      _ = (10 / 11) ^ n := one_mul _

/-- Non-vacuity control: the repo's exact finite witness (n = 8, width 8, m = 21)
is a bounded-width cheap synthesis.  The forced run there has length `8 / 8 = 1`,
so the theorem bites only as `n` grows. -/
theorem boundedCheapDyadic_eight : BoundedCheapDyadic 8 := by
  obtain ⟨u, z, hA, hB, hb⟩ := PadeCost.best_witness_passes
  exact ⟨8, 21, u, z, by norm_num, hA, hB, by linarith⟩

/-- A bounded-width cheap synthesis at level `n ≥ 8` forces a run of `n / 8` equal
binary digits of ln 2 starting at a position `m ≤ 11 n`. -/
theorem run_of_bounded {n : ℕ} (hn : 8 ≤ n) (h : BoundedCheapDyadic n) :
    ∃ m : ℕ, m ≤ 11 * n ∧
      (OccursAt 2 (Real.log 2) (List.replicate (n / 8) 0) m ∨
        OccursAt 2 (Real.log 2) (List.replicate (n / 8) 1) m) := by
  obtain ⟨m, z, hm, hd⟩ := near_integer_of_bounded h
  refine ⟨m, hm, ?_⟩
  set k := n / 8 with hk
  have hk1 : 1 ≤ k := by omega
  have hsmall : ((10 : ℝ) / 11) ^ n < 1 / 2 ^ k := by
    calc ((10 : ℝ) / 11) ^ n ≤ (10 / 11) ^ (8 * k) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = ((10 / 11) ^ 8) ^ k := by rw [pow_mul]
      _ < (1 / 2) ^ k := by
          apply pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
      _ = 1 / 2 ^ k := by rw [one_div_pow]
  have hhalf : (1 : ℝ) / 2 ^ k ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le (by norm_num)
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk1
  set e := (2 : ℝ) ^ m * Real.log 2 - z with he
  have hlt : |e| < 1 / 2 ^ k := lt_of_le_of_lt hd hsmall
  have horb : orbit 2 (Real.log 2) m = Int.fract ((2 : ℝ) ^ m * Real.log 2) := by
    simp [orbit, mul_comm]
  rcases le_or_gt 0 e with h0 | h0
  · left
    rw [occursAt_replicate_zero_iff, horb]
    have hf : Int.fract ((2 : ℝ) ^ m * Real.log 2) = e := by
      rw [Int.fract_eq_iff]
      refine ⟨h0, by rw [abs_of_nonneg h0] at hlt; linarith, z, by rw [he]; ring⟩
    rw [hf]
    exact ⟨h0, by rwa [abs_of_nonneg h0] at hlt⟩
  · right
    rw [occursAt_replicate_one_iff, horb]
    have hf : Int.fract ((2 : ℝ) ^ m * Real.log 2) = 1 + e := by
      rw [Int.fract_eq_iff]
      rw [abs_of_neg h0] at hlt
      refine ⟨by linarith, by linarith, z - 1, by push_cast; rw [he]; ring⟩
    rw [hf]
    rw [abs_of_neg h0] at hlt
    exact ⟨by linarith, by linarith⟩

/-- If ln 2 is normal in base 2, bounded-width cheap dyadic synthesis fails for all
large `n`. -/
theorem eventually_not_bounded_of_isNormal (hN : IsNormal 2 (Real.log 2)) :
    ∀ᶠ n in atTop, ¬ BoundedCheapDyadic n := by
  have r0 := run_sublinear_of_isNormal (le_refl 2) hN 0 (by norm_num) (1 / 200) (by norm_num)
  have r1 := run_sublinear_of_isNormal (le_refl 2) hN 1 (by norm_num) (1 / 200) (by norm_num)
  obtain ⟨M0, hM0⟩ := eventually_atTop.1 r0
  obtain ⟨M1, hM1⟩ := eventually_atTop.1 r1
  set M := max M0 M1
  filter_upwards [eventually_ge_atTop (15 * M + 21)] with n hn hB
  obtain ⟨m, hm, hrun⟩ := run_of_bounded (by omega) hB
  set k := n / 8
  set j := M - m
  have hjk : j ≤ k := by omega
  have key : ∀ d, (∀ p, M ≤ p → ∀ k', OccursAt 2 (Real.log 2) (List.replicate k' d) p →
      (k' : ℝ) ≤ 1 / 200 * p) → OccursAt 2 (Real.log 2) (List.replicate k d) m → False := by
    intro d hd hocc
    have hs := occursAt_replicate_suffix hjk hocc
    have hle := hd (m + j) (by omega) (k - j) hs
    have hnat : 200 * (k - j) ≤ m + j := by
      have : (200 : ℝ) * ((k - j : ℕ) : ℝ) ≤ ((m + j : ℕ) : ℝ) := by
        push_cast at hle ⊢; linarith
      exact_mod_cast this
    omega
  rcases hrun with h0 | h1
  · exact key 0 (fun p hp => hM0 p (le_trans (le_max_left _ _) hp)) h0
  · exact key 1 (fun p hp => hM1 p (le_trans (le_max_right _ _) hp)) h1

end NormalNumbers.LnTwoRoutes.PadeRun
