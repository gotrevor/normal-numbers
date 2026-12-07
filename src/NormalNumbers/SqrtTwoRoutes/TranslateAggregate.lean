/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.TranslateRecurrence

/-!
# Recurrence from five aggregated statistics

The 42 certificates (`TranslateRecurrenceData`) weigh the translate streams only through
the rotated sums `rot m = Σ_{j ∈ {1,2,4,8}} z m j`, so `member_of_translates` already follows
from five statistics: the plain trio `x, 3x, 5x` and, for `m = 1, 3`, the TOTAL ones count of
the four streams `m x + j/15`.  Balance of each of the four implies balance of their total, so
this hypothesis is implied by the eleven-stream one (no nonconverse is proved here).

* `escape_of_score`: the `late_escape` telescoping, abstracted to the single input
  `denom · Σ score ≤ cost · N` at arbitrarily large `N` (same proof).
* `member_of_rotated`: if at arbitrarily large `N` each of `x, 3x, 5x` has ones count within
  `N/215` of `N/2`, and for `m = 1, 3` the four streams `m x + j/15` have total ones within
  `4N/215` of `2N`, then one fixed member of the trio has all eight triples recurrent.

Numerics (`experiments/hexcount/translate_subset_lp.py`, `translate_min_subset.py`, 360 cells
times the phase `n mod 4`): with individual streams and phase-tracked potentials, every single
translate stream can be dropped but no five suffice (minimum six of the eight, four choices),
while each plain stream is necessary (dropping `x`, `3x`, `5x` leaves 8, 3, 1 of the 42 sets
uncertified).  Nothing about `√2`; the five statistics are OPEN for `√2`.
-/

namespace NormalNumbers.SqrtTwoRoutes.TranslateRecurrence

open NormalNumbers TriplePin OnesTransfer DepthOneKeys TrioMaximalComponents UniversalEscapeWord

/-- `late_escape`, with the frequency input abstracted to the score bound. -/
theorem escape_of_score {q : C} (hq : check q = true) {x : ℝ}
    (freq : ∀ L, ∃ N ≥ L, denom * (∑ n ∈ Finset.range N, score q (fine x n)) ≤ cost q * N) :
    Escapes q.mask x := by
  by_contra hx
  obtain ⟨M, ht⟩ := BalanceDrift.trapped_of_not_escapes hx
  have ha (n : ℕ) (hn : M ≤ n) : active q (fine x n) = true := by
    simpa only [active, coarse] using ht n hn
  have edge (n : ℕ) (hn : M ≤ n) :
      height q (fine x (n + 1)) - height q (fine x n) ≤
        denom * score q (fine x n) - (cost q + 1) := by
    have one := (List.all_eq_true.mp hq) (fine x n) (List.mem_range.mpr (fine_bounds x n).2.2)
    simp only [ha n hn, Bool.not_true, Bool.false_or, Bool.and_eq_true,
      List.all_eq_true] at one
    have mem : fine x (n + 1) ∈ [2 * fine x n % 360, (2 * fine x n + 1) % 360] := by
      simpa using fine_succ x n
    simpa only [ha (n + 1) (by omega), Bool.not_true, Bool.false_or, decide_eq_true_eq] using
      one.2 _ mem
  let F (N : ℕ) := denom * (∑ n ∈ Finset.range N, score q (fine x n)) -
    (cost q + 1) * N - height q (fine x N)
  have mono (N : ℕ) (hn : M ≤ N) : F M ≤ F N := by
    induction N, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      have e := edge n hn
      apply le_trans ih
      dsimp only [F]
      rw [Finset.sum_range_succ, Nat.cast_succ]
      linarith
  obtain ⟨N, hN, h2⟩ := freq (M + (F M).natAbs + 1)
  have h1 := mono N (by omega)
  have h3 : 0 ≤ height q (fine x N) := by unfold height; positivity
  have H : (F M) ≤ -(N : ℤ) := by
    calc
      _ ≤ F N := h1
      _ ≤ _ := by dsimp only [F]; linarith
  have habs : -(↑(F M).natAbs : ℤ) ≤ F M := by rw [Int.natCast_natAbs]; exact neg_abs_le _
  omega

private theorem bounded' (w s b : ℤ) (h : denom * |s| ≤ b) : denom * (w * s) ≤ |w| * b := by
  calc
    _ ≤ denom * |w * s| := mul_le_mul_of_nonneg_left (le_abs_self _) (by decide)
    _ = |w| * (denom * |s|) := by rw [abs_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (abs_nonneg _)

/-- The score bound from the five aggregated statistics. -/
theorem upper_rot (q : C) (x : ℝ) (N : ℕ)
    (h0 : ∀ m, (m = 1 ∨ m = 3 ∨ m = 5) → denom * |pre m 0 x N| ≤ 2 * N)
    (hr : ∀ m, (m = 1 ∨ m = 3) → denom * |rotatedPre m x N| ≤ 8 * N) :
    denom * (∑ n ∈ Finset.range N, score q (fine x n)) ≤ cost q * N := by
  rw [decompose, cost]
  linarith only [bounded' q.a _ _ (h0 1 (by decide)), bounded' q.b _ _ (h0 3 (by decide)),
    bounded' q.c _ _ (h0 5 (by decide)), bounded' q.e _ _ (hr 1 (by decide)),
    bounded' q.f _ _ (hr 3 (by decide))]

theorem rotatedPre_count (m : ℕ) (x : ℝ) (N : ℕ) :
    rotatedPre m x N = 2 * ((onesCount (stream m 1 x) N : ℤ) + onesCount (stream m 2 x) N +
      onesCount (stream m 4 x) N + onesCount (stream m 8 x) N) - 4 * N := by
  simp only [rotatedPre, pre_count]; ring

/-- **Five aggregated statistics force a fully recurrent trio member.** -/
theorem member_of_rotated {x : ℝ}
    (freq : ∀ L : ℕ, ∃ N ≥ L,
      (∀ m : ℕ, (m = 1 ∨ m = 3 ∨ m = 5) → |(onesCount ((m : ℝ) * x) N : ℝ) - N / 2| ≤ N / 215) ∧
      (∀ m : ℕ, (m = 1 ∨ m = 3) →
        |((onesCount (stream m 1 x) N + onesCount (stream m 2 x) N +
          onesCount (stream m 4 x) N + onesCount (stream m 8 x) N : ℕ) : ℝ) - 2 * N| ≤
            4 * N / 215)) :
    (∀ t < 8, Rec3 x t) ∨ (∀ t < 8, Rec3 (3 * x) t) ∨ ∀ t < 8, Rec3 (5 * x) t := by
  rw [member_iff_escapes]
  intro p hp
  obtain ⟨q, hq, eq⟩ := List.any_eq_true.mp (List.all_eq_true.mp coverage p hp)
  rw [← beq_iff_eq.mp eq]
  apply escape_of_score (all_checked q hq)
  intro L
  obtain ⟨N, hn, hf0, hfr⟩ := freq L
  refine ⟨N, hn, upper_rot q x N (fun m hm => ?_) (fun m hm => ?_)⟩
  · have b := abs_le.mp (hf0 m hm)
    have hs : stream m 0 x = (m : ℝ) * x := by simp [stream]
    rw [pre_count, denom, hs]
    have br : (215 : ℝ) * |2 * (onesCount ((m : ℝ) * x) N : ℝ) - N| ≤ 2 * N := by
      rw [show (215 : ℝ) * |2 * (onesCount ((m : ℝ) * x) N : ℝ) - N| =
        |215 * (2 * (onesCount ((m : ℝ) * x) N : ℝ) - N)| by rw [abs_mul]; norm_num, abs_le]
      constructor <;> linarith [b.1, b.2]
    exact_mod_cast br
  · have b := abs_le.mp (hfr m hm)
    push_cast at b
    rw [rotatedPre_count, denom]
    have br : (215 : ℝ) * |2 * ((onesCount (stream m 1 x) N : ℝ) + onesCount (stream m 2 x) N +
        onesCount (stream m 4 x) N + onesCount (stream m 8 x) N) - 4 * N| ≤ 8 * N := by
      rw [← abs_of_pos (show (0 : ℝ) < 215 by norm_num), ← abs_mul, abs_le]
      constructor <;> linarith [b.1, b.2]
    exact_mod_cast br

end NormalNumbers.SqrtTwoRoutes.TranslateRecurrence
