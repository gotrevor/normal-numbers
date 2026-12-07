/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.AllPhaseFixedGap

/-!
# +91 at infinitely many cuts

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts").  Same method as
`AllPhaseFixedGap.plus57` (`slow_infinitely`), with a larger witness found by an
exhaustive DFS over the bits of `s` (`experiments/allphase/plusm_search.c`, cross-checked against
`plusm_search.py`, which reproduces `s = 6773441` at `m = 57`).

`witness91`: `s = 3943937479039` (42 bits) is prime and `A = ⌊2^91 s/√2⌋` is fibbinary with
`2^91 s/√2 - A < 3/4`; at `m = 92` the prefix contains `11` (exact).  It is the best
prime in an exhaustive scan of `2^24 ≤ s < 2^44` at `m ≥ 60`.  `plus91`: infinitely many cuts
have a unit avoiding `11` for `ℓ + 91` digits, and an all-phase certificate for `11` at any of
them forces `0^45` in `√2` at the cut.

**POSITIVE (kernel), unconditional.**  A larger constant in the same theorem shape as `plus57`:
still a fixed delay, not one growing with `ℓ`.  Primality is by `norm_num` under a raised
`maxRecDepth` (a recursion limit, no extra axioms; about 80 s).
-/

namespace NormalNumbers.SqrtTwoRoutes.PlusNinetyOne

open NormalNumbers.SqrtTwoRoutes.Newton NormalNumbers.SqrtTwoRoutes.AllPhase
  NormalNumbers.SqrtTwoRoutes.AllPhasePell NormalNumbers.SqrtTwoRoutes.AllPhaseFixedGap

set_option maxRecDepth 1000000 in
theorem prime91 : Nat.Prime 3943937479039 := by norm_num

theorem witness91 :
    (6904697066471165915726298899575489253409 : ℕ) &&&
        ((6904697066471165915726298899575489253409 : ℕ) >>> 1) = 0 ∧
    ((6904697066471165915726298899575489253409 : ℕ) : ℝ) * √2 < 2 ^ 91 * (3943937479039 : ℕ) ∧
    (2 : ℝ) ^ 91 * (3943937479039 : ℕ) <
      ((6904697066471165915726298899575489253409 : ℕ) + 3 / 4) * √2 := by
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hs0 : (0 : ℝ) ≤ √2 := Real.sqrt_nonneg 2
  refine ⟨by decide, ?_, ?_⟩
  -- v4.36 port: unify at reducible transparency; at default transparency the `<` unfolds to
  -- `Real.lt` and the check evaluates `2 ^ 91` (`Real` arithmetic is no longer irreducible here).
  · with_reducible refine lt_of_pow_lt_pow_left₀ 2 ?_ ?_
    · with_reducible exact mul_nonneg (pow_nonneg zero_le_two _) (Nat.cast_nonneg _)
    rw [mul_pow, h2]; norm_num
  · with_reducible refine lt_of_pow_lt_pow_left₀ 2 ?_ ?_
    · with_reducible exact mul_nonneg (add_nonneg (Nat.cast_nonneg _) (by norm_num)) hs0
    rw [mul_pow, mul_pow, h2]; norm_num

-- v4.36 port: the `constructorNameAsVariable` linter recurses through `2 ^ 91`.
set_option linter.constructorNameAsVariable false in
/-- **+91 at infinitely many cuts, unconditionally.** -/
theorem plus91 (N₀ : ℕ) :
    ∃ N, N₀ ≤ N ∧ SlowUnit (q N) (N - e N + 91 + 1) ∧
      ∀ C, Certified N C → AllPhaseCert (q N) C [1, 1] →
        OccursAt 2 (√2) (List.replicate 45 0) N := by
  obtain ⟨hA, hlo, hhi⟩ := witness91
  obtain ⟨N, hN, hslow⟩ :=
    slow_infinitely 91 3943937479039 6904697066471165915726298899575489253409 prime91 hA
      -- v4.36 port: check `hlo`/`hhi` at reducible transparency; at default the `<` unfolds to
      -- `Real.lt` and the check evaluates `(2:ℝ) ^ 91`.
      (by with_reducible exact hlo) (by with_reducible exact hhi) (max N₀ 4)
  refine ⟨N, le_trans (le_max_left _ _) hN, hslow, fun C hcert ha => ?_⟩
  obtain ⟨s, h0, hsq, hco, hsl⟩ := hslow
  obtain ⟨v, hv, hocc⟩ := ha s h0 hsq hco
  simp only [List.length_cons, List.length_nil] at hv
  have hL : N - e N + 91 + 1 ≤ v + 2 := by
    by_contra h; exact hsl v (by omega) hocc
  exact zeros_of_long N C 45 (le_trans (le_max_right _ _) hN) hcert (by omega)

end NormalNumbers.SqrtTwoRoutes.PlusNinetyOne
