/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FamilyFloor

/-!
# Uniform early `11` across the integer square-root family

Read `../../../MAZE.md` and `docs/sqrt-two-routes/square-runs.md` (E7, family floor).

`EarlyElevenWindow C` (open node, evidence below): every large non-square `N` has `11` within the
first `C · log₂ N` binary digits of `fract (√N)`.  Since `√(2 · 4^t) = 2^t √2`, it gives `√2` an
`11` in every window `[t, t + C (2t + 1))` (`sqrtTwo_eleven_window_of_early`): linear gaps
between occurrences, a quantitative form of the target.

Evidence (`experiments/early_eleven.py`): for every dyadic block `[2^k, 2^(k+1))`, `k ≤ 20`, the
worst first-`11` time is `3.3·k` on average (`66` at `k = 20`), matching the maximum of the same
number of uniform random waiting times (`64` at `k = 20`; predicted slope
`1 / log₂(2/φ) = 3.27`).  So `C = 4` is the Borel-Cantelli-plausible constant and the family shows
no structural obstruction.  Weight: a reformulation with a quantitative payoff, not a mechanism.
-/

namespace NormalNumbers.SqrtTwoRoutes.EarlyEleven

open NormalNumbers MultiImageRigidity TriplePin FamilyFloor

/-- **Open node.**  Every large non-square `N` has `11` early in `fract (√N)`. -/
def EarlyElevenWindow (C : ℕ) : Prop :=
  ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ¬ IsSquare N →
    ∃ i, i < C * (Nat.log 2 N + 1) ∧ OccursAt 2 (Real.sqrt N) [1, 1] i

theorem sqrt_two_mul_four_pow (t : ℕ) :
    Real.sqrt ((2 * 4 ^ t : ℕ) : ℝ) = 2 ^ t * Real.sqrt 2 := by
  push_cast
  rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) ^ t = (2 ^ t) ^ 2 by rw [← pow_mul, mul_comm t 2, pow_mul]; norm_num,
    Real.sqrt_sq (by positivity), mul_comm]

theorem not_isSquare_two_mul_four_pow (t : ℕ) : ¬ IsSquare (2 * 4 ^ t) := by
  rintro ⟨r, hr⟩
  apply irrational_sqrt_two
  refine ⟨(r : ℚ) / 2 ^ t, ?_⟩
  have h := sqrt_two_mul_four_pow t
  rw [hr] at h
  push_cast at h
  rw [Real.sqrt_mul_self (by positivity)] at h
  push_cast
  rw [h]
  field_simp

theorem log_two_mul_four_pow (t : ℕ) : Nat.log 2 (2 * 4 ^ t) = 2 * t + 1 := by
  rw [show 2 * 4 ^ t = 2 ^ (2 * t + 1) by rw [pow_succ, pow_mul]; norm_num [mul_comm]]
  exact Nat.log_pow (by norm_num) _

/-- **Payoff**: `EarlyElevenWindow C` puts an `11` of `√2` in every window `[t, t + C (2t + 2))`. -/
theorem sqrtTwo_eleven_window_of_early {C : ℕ} (h : EarlyElevenWindow C) :
    ∃ T, ∀ t, T ≤ t → ∃ n, t ≤ n ∧ n < t + C * (2 * t + 2) ∧
      OccursAt 2 (Real.sqrt 2) [1, 1] n := by
  obtain ⟨N0, hN0⟩ := h
  refine ⟨N0, fun t ht => ?_⟩
  have hle : N0 ≤ 2 * 4 ^ t := by
    have : t < 4 ^ t := Nat.lt_pow_self (by norm_num)
    omega
  obtain ⟨i, hi, hocc⟩ := hN0 _ hle (not_isSquare_two_mul_four_pow t)
  rw [log_two_mul_four_pow] at hi
  rw [sqrt_two_mul_four_pow, occursAt_pair_iff, dg_two_pow_mul, dg_two_pow_mul] at hocc
  refine ⟨i + t, by omega, by nlinarith, ?_⟩
  rw [occursAt_pair_iff, show i + t + 1 = i + 1 + t by ring]
  exact hocc

/-- The window form implies the target. -/
theorem sqrtTwo_eleven_of_early {C : ℕ} (h : EarlyElevenWindow C) (M : ℕ) :
    ∃ n, M ≤ n ∧ OccursAt 2 (Real.sqrt 2) [1, 1] n := by
  obtain ⟨T, hT⟩ := sqrtTwo_eleven_window_of_early h
  obtain ⟨n, hn, -, hocc⟩ := hT (max M T) (le_max_right _ _)
  exact ⟨n, le_trans (le_max_left _ _) hn, hocc⟩

end NormalNumbers.SqrtTwoRoutes.EarlyEleven
