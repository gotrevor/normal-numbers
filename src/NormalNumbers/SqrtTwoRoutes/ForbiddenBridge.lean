/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.ForbiddenEscape
import NormalNumbers.SqrtTwoRoutes.WindowDeficit

/-!
# The `(7, 0, 0)` maximal set and the ones count of `√2`: an arithmetic bridge

A trapped orbit avoids the three forbidden
words `111, 1011, 1101`, and every four-bit word of weight `≥ 3` contains one of them, so every late
four-bit window of `x` carries at most two ones.  The existing algebraic window deficit
(`WindowDeficit.window_deficit`, `k = 4`, `p = 2`, `d = 2`, polynomial `X² - 2`) then gives a
`√N` margin below `N / 2` for the ones count.

* `four_cap`: every four-cell path inside `c700` reads at most two ones (kernel, all 120 starts).
* `trapped_cap`: if the orbit of `x` stays in `c700` from `N` on, every window of four digits of
  `x` at `n ≥ N` has at most two ones.  Every real `x`.
* `trapped_deficit`: if `√2` is trapped in `c700`, then `4 S(N) + c √N ≤ 2N` for some `c > 0` and
  all large `N`, `S = onesCount √2`.
* **`escape_of_oscillation`**: the one-sided oscillation estimate
  `∀ ε > 0, arbitrarily late N with N/2 - S(N) < ε √N` gives `Escapes c700 √2`.
  `escape_of_half`: the special case of arbitrarily late `N` with `S(N) ≥ N / 2`.
* Controls: `cap_sharp` (the cap two is attained by a readable word, `0101`), `cap_needs_c700`
  (the maximal set of key `(5, 7, 7)` reads `1111`: the cap is specific to `c700`).

**Weight.**  A bridge, not a contradiction: `trapped_deficit` is the existing algebraic deficit for
a two-ones-per-four cap, and no new density input enters.  The needed arithmetic input is the
one-sided oscillation estimate in `escape_of_oscillation`, which is OPEN for `√2` (it would follow
from, but is much weaker than, frequency `1/2` of ones with error `o(√N)` along a subsequence).
The five-word escape criterion (`ForbiddenEscape.escape700`) stays primary; this file covers only
the three weight words `111, 1011, 1101`.
-/

namespace NormalNumbers.SqrtTwoRoutes.ForbiddenBridge

open NormalNumbers TriplePin DepthOneKeys TrioMaximalComponents ForbiddenEscape OnesTransfer
open Polynomial

/-- **Four-cell paths inside `c700` read at most two ones.** -/
theorem four_cap : ∀ c < 120, ∀ i < 2, ∀ j < 2, ∀ k < 2,
    (c700.testBit c && c700.testBit ((2 * c + i) % 120) &&
      c700.testBit ((2 * ((2 * c + i) % 120) + j) % 120) &&
      c700.testBit ((2 * ((2 * ((2 * c + i) % 120) + j) % 120) + k) % 120)) = true →
    c / 60 + (2 * c + i) % 120 / 60 + (2 * ((2 * c + i) % 120) + j) % 120 / 60 +
      (2 * ((2 * ((2 * c + i) % 120) + j) % 120) + k) % 120 / 60 ≤ 2 := by
  decide +kernel

lemma succ_bit (x : ℝ) (n : ℕ) : ∃ i < 2, cell x (n + 1) = (2 * cell x n + i) % 120 := by
  rcases cell_succ x n with h | h
  · exact ⟨0, by norm_num, by simpa using h⟩
  · exact ⟨1, by norm_num, h⟩

/-- **A trapped orbit has at most two ones in every late four-bit window.** -/
theorem trapped_cap {x : ℝ} {N : ℕ} (H : ∀ n, N ≤ n → c700.testBit (cell x n) = true) :
    ∀ n ≥ N, ∑ r ∈ Finset.range 4, dg x (n + r) ≤ 2 := by
  intro n hn
  obtain ⟨i, hi, h1⟩ := succ_bit x n
  obtain ⟨j, hj, h2⟩ := succ_bit x (n + 1)
  obtain ⟨k, hk, h3⟩ := succ_bit x (n + 2)
  have key := four_cap (cell x n) (cell_bounds x n).2.2 i hi j hj k hk
  rw [← h1, ← h2, ← h3] at key
  have hm : ∀ r, c700.testBit (cell x (n + r)) = true := fun r => H _ (by omega)
  have := key (by simp only [hm 1, hm 2, hm 3, H n hn, Bool.and_self])
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero,
    DepthOneKeys.dg_cell]
  exact this

/-- **If `√2` is trapped in `c700`, its ones count sits a `√N` margin below `N / 2`.** -/
theorem trapped_deficit (hT : ¬ Escapes c700 (Real.sqrt 2)) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      4 * (onesCount (Real.sqrt 2) N : ℝ) + c * Real.sqrt N ≤ 2 * N := by
  have hT' : ∃ M, ∀ n, M ≤ n → c700.testBit (cell (Real.sqrt 2) n) = true := by
    by_contra h
    push Not at h
    exact hT fun M => by
      obtain ⟨n, hn, hb⟩ := h M
      exact ⟨n, hn, by simpa using hb⟩
  obtain ⟨M, H⟩ := hT'
  have hP : (X ^ 2 - C 2 : ℚ[X]) ≠ 0 := X_pow_sub_C_ne_zero (by norm_num) _
  have hPd : (X ^ 2 - C 2 : ℚ[X]).natDegree ≤ 2 := by rw [natDegree_X_pow_sub_C]
  have hPx : aeval (Real.sqrt 2) (X ^ 2 - C 2 : ℚ[X]) = 0 := by
    simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  obtain ⟨c, hc, N₀, h⟩ := WindowDeficit.window_deficit irrational_sqrt_two hP hPd hPx
    (k := 4) (p := 2) (M := M) (by norm_num) (trapped_cap H)
  refine ⟨c, hc, N₀, fun N hN => ?_⟩
  have := h N hN
  have e : (N : ℝ) ^ ((1 : ℝ) / (2 : ℕ)) = Real.sqrt N := by
    rw [Real.sqrt_eq_rpow]; norm_num
  rw [e] at this
  push_cast at this
  linarith

/-- **Escape from the one-sided oscillation estimate.** -/
theorem escape_of_oscillation
    (h : ∀ ε : ℝ, 0 < ε → ∀ N₀ : ℕ, ∃ N ≥ N₀,
      (N : ℝ) / 2 - onesCount (Real.sqrt 2) N < ε * Real.sqrt N) :
    Escapes c700 (Real.sqrt 2) := by
  by_contra hT
  obtain ⟨c, hc, N₀, hd⟩ := trapped_deficit hT
  obtain ⟨N, hN, hlt⟩ := h (c / 4) (by positivity) N₀
  have := hd N hN
  nlinarith

/-- **Escape from arbitrarily late `N` with at least `N / 2` ones.** -/
theorem escape_of_half (h : ∀ N₀ : ℕ, ∃ N ≥ N₀, N ≤ 2 * onesCount (Real.sqrt 2) N) :
    Escapes c700 (Real.sqrt 2) := by
  refine escape_of_oscillation fun ε hε N₀ => ?_
  obtain ⟨N, hN, hle⟩ := h (N₀ + 1)
  refine ⟨N, by omega, ?_⟩
  have hle' : (N : ℝ) ≤ 2 * onesCount (Real.sqrt 2) N := by exact_mod_cast hle
  have : 0 < ε * Real.sqrt N :=
    mul_pos hε (Real.sqrt_pos.2 (by exact_mod_cast (show 0 < N by omega)))
  linarith

/-- Control: the cap two is attained inside `c700`. -/
theorem cap_sharp : readable c700 [0, 1, 0, 1] = true := by decide +kernel

/-- Discriminating control: the cap is specific to `c700`.  Another maximal set, of witness key
`(5, 7, 7)`, reads `1111`, so its trapped orbits get no window cap from this argument. -/
theorem cap_needs_c700 : ∃ p ∈ maxima, p.1 = (5, 7, 7) ∧ readable p.2 [1, 1, 1, 1] = true := by
  decide +kernel

end NormalNumbers.SqrtTwoRoutes.ForbiddenBridge
