/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.BinFourthMoment

/-!
# The exact refinement step of the quartic bin ledger

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", off-resonance sieve).
Bins are `BinFourthMoment.bucket` (subset phases `F_S/√2` in `[b/Q, (b+1)/Q)`, integer lifts).

* `bucket_split`: for `0 ≤ b < Q`, coarse bin `b` is the disjoint union of fine bins `2b` and
  `2b + 1` at `2Q`, so `n_b = n'_(2b) + n'_(2b+1)`.
* `refine_sum` (any counts) and `refine_quartic` (the buckets): with `g_j = n_j - μ` and the Haar
  coefficient `δ_j = n'_(2j) - n'_(2j+1)`,
  `Σ_(i<2Q) (n'_i - μ/2)^4 = (1/8) Σ_(j<Q) (g_j^4 + 6 g_j^2 δ_j^2 + δ_j^4)`.
  So the normalized quartic `R = S4/μ^4` changes by exactly `2 (1 + 6A + B)` under refinement,
  `A = Σ g²δ²/S4`, `B = Σ δ⁴/S4` (Gaussian ideal `8`).

**POSITIVE (kernel), exact, unconditional.**  The refinement half of the ledger
(`experiments/allphase/quartic_recursion_ledger.py`).  The doubling half has no exact analogue at a
fixed bin scale (the translate `P_r + a_r` is not a whole-bin shift), and the Haar quartic `B` is an
open input.
-/

namespace NormalNumbers.SqrtTwoRoutes.BinRefine

open Finset BinFourthMoment

theorem quartic_pair (u v μ : ℝ) :
    (u - μ / 2) ^ 4 + (v - μ / 2) ^ 4 =
      ((u + v - μ) ^ 4 + 6 * (u + v - μ) ^ 2 * (u - v) ^ 2 + (u - v) ^ 4) / 8 := by
  ring

theorem sum_range_two_mul (f : ℕ → ℝ) (Q : ℕ) :
    ∑ i ∈ range (2 * Q), f i = ∑ j ∈ range Q, (f (2 * j) + f (2 * j + 1)) := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [show 2 * (Q + 1) = 2 * Q + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ]
    ring

/-- **Refinement identity** for arbitrary fine counts `n`. -/
theorem refine_sum (n : ℕ → ℝ) (Q : ℕ) (μ : ℝ) :
    ∑ i ∈ range (2 * Q), (n i - μ / 2) ^ 4 =
      (1 / 8) * ∑ j ∈ range Q, ((n (2 * j) + n (2 * j + 1) - μ) ^ 4 +
        6 * (n (2 * j) + n (2 * j + 1) - μ) ^ 2 * (n (2 * j) - n (2 * j + 1)) ^ 2 +
          (n (2 * j) - n (2 * j + 1)) ^ 4) := by
  rw [sum_range_two_mul, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [quartic_pair]
  ring

/-- **A coarse bin is two fine bins**, disjointly. -/
theorem bucket_split (r Q : ℕ) (hQ : 0 < Q) (b : ℕ) :
    (bucket r Q b).card =
      (bucket r (2 * Q) ((2 * b : ℕ) : ℤ)).card +
        (bucket r (2 * Q) ((2 * b + 1 : ℕ) : ℤ)).card := by
  classical
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hunion : bucket r Q b =
      bucket r (2 * Q) ((2 * b : ℕ) : ℤ) ∪ bucket r (2 * Q) ((2 * b + 1 : ℕ) : ℤ) := by
    ext S
    simp only [bucket, mem_union, mem_filter]
    push_cast
    constructor
    · rintro ⟨hS, n, h1, h2⟩
      by_cases hc : 2 * (Q : ℝ) * ((PrimeAvgDecay.Fv S : ℝ) / √2 + n) < 2 * b + 1
      · exact Or.inl ⟨hS, n, by linarith, hc⟩
      · exact Or.inr ⟨hS, n, by linarith, by linarith⟩
    · rintro (⟨hS, n, h1, h2⟩ | ⟨hS, n, h1, h2⟩)
      · exact ⟨hS, n, by linarith, by linarith⟩
      · exact ⟨hS, n, by linarith, by linarith⟩
  have hdisj : Disjoint (bucket r (2 * Q) ((2 * b : ℕ) : ℤ))
      (bucket r (2 * Q) ((2 * b + 1 : ℕ) : ℤ)) := by
    rw [Finset.disjoint_left]
    intro S h1 h2
    simp only [bucket, mem_filter] at h1 h2
    push_cast at h1 h2
    obtain ⟨_, n, a1, a2⟩ := h1
    obtain ⟨_, n', c1, c2⟩ := h2
    have hlt : (n : ℝ) < n' := by
      rcases lt_or_ge (n : ℝ) n' with h | h
      · exact h
      · nlinarith
    have hlt' : n + 1 ≤ n' := by exact_mod_cast hlt
    have hle : (n : ℝ) + 1 ≤ n' := by exact_mod_cast hlt'
    nlinarith
  rw [hunion, card_union_of_disjoint hdisj]

/-- **Refinement identity for the buckets.** -/
theorem refine_quartic (r Q : ℕ) (hQ : 0 < Q) (μ : ℝ) :
    ∑ i ∈ range (2 * Q), (((bucket r (2 * Q) i).card : ℝ) - μ / 2) ^ 4 =
      (1 / 8) * ∑ j ∈ range Q,
        ((((bucket r Q j).card : ℝ) - μ) ^ 4 +
          6 * (((bucket r Q j).card : ℝ) - μ) ^ 2 *
            (((bucket r (2 * Q) ((2 * j : ℕ) : ℤ)).card : ℝ) -
              (bucket r (2 * Q) ((2 * j + 1 : ℕ) : ℤ)).card) ^ 2 +
          (((bucket r (2 * Q) ((2 * j : ℕ) : ℤ)).card : ℝ) -
              (bucket r (2 * Q) ((2 * j + 1 : ℕ) : ℤ)).card) ^ 4) := by
  rw [refine_sum (fun i => ((bucket r (2 * Q) (i : ℤ)).card : ℝ)) Q μ]
  refine congrArg _ (sum_congr rfl fun j _ => ?_)
  have h := bucket_split r Q hQ j
  have hc : ((bucket r Q j).card : ℝ) = ((bucket r (2 * Q) ((2 * j : ℕ) : ℤ)).card : ℝ) +
      (bucket r (2 * Q) ((2 * j + 1 : ℕ) : ℤ)).card := by exact_mod_cast h
  rw [hc]

end NormalNumbers.SqrtTwoRoutes.BinRefine
