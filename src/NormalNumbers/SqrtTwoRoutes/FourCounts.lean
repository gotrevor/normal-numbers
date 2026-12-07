/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FourCountsData
import NormalNumbers.SqrtTwoRoutes.SixTriples

/-!
# Four ordinary counts force a full triple dictionary in one of `x`, `3x`, `5x`

Certificates: `four_local_triples.json`.  At arbitrarily large common `N`, count

1. the ones of `x`, 2. the ones of `3x` (digits `0..N-1`),
3. the adjacent digit changes of `x`, 4. those of `5x` (starts `0..N-1`).

If all four lie within `N/27` of `N/2`, some fixed member of `x, 3x, 5x` has all eight triples
recurrent (`member_of_four`).  No shifted auxiliary reals and no time phase: only binary pair
statistics of the original three numbers on a common subsequence.

* `col_sum1..4`: each column sum over the 120-cell orbit is `2 count - N` (`dg_code`, from
  `occurs_code`).
* every maximal set has a certificate with margin `≥ 1/13 > 2/27` (`fs_checked`, kernel), so the
  orbit escapes it by `SixPhase.tele_loose` at scale `A = 27`, `K = 2 norm`.

Nothing is claimed about these frequencies for `√2`.
-/

namespace NormalNumbers.SqrtTwoRoutes.FourCounts

open NormalNumbers TriplePin OnesTransfer DepthOneKeys TrioMaximalComponents UniversalEscapeWord

/-- Adjacent digit changes of `y` at starts `n < N`. -/
noncomputable def changes (y : ℝ) (N : ℕ) : ℕ :=
  ((Finset.range N).filter fun n => dg y n ≠ dg y (n + 1)).card

/-- The cell's triple code reads digits `n` and `n + 1` of `m x`. -/
theorem dg_code {m : ℕ} (hm : m = 1 ∨ m = 3 ∨ m = 5) (x : ℝ) (n : ℕ) :
    dg ((m : ℝ) * x) n = code m (cell x n) / 4 % 2 ∧
      dg ((m : ℝ) * x) (n + 1) = code m (cell x n) / 2 % 2 := by
  have o := occurs_code hm x n
  unfold dg
  exact ⟨by simpa [word3] using o 0 (by simp [word3]), by simpa [word3] using o 1 (by simp [word3])⟩

theorem sum_sgn (P : ℕ → Prop) [DecidablePred P] (N : ℕ) :
    ∑ n ∈ Finset.range N, sgn (decide (P n)) = 2 * (((Finset.range N).filter P).card : ℤ) - N := by
  have e (n : ℕ) : sgn (decide (P n)) = 2 * (if P n then (1 : ℤ) else 0) - 1 := by
    unfold sgn; split_ifs <;> simp_all
  simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one]
  rw [Finset.card_filter]
  push_cast
  ring

theorem first_iff {t : ℕ} (ht : t < 8) : (t / 4 == 1) = decide (t / 4 % 2 = 1) := by
  interval_cases t <;> decide

theorem pair_iff {t : ℕ} (ht : t < 8) :
    (t / 2 == 1 || t / 2 == 2) = decide (t / 4 % 2 ≠ t / 2 % 2) := by
  interval_cases t <;> decide

theorem col_one {m : ℕ} (hm : m = 1 ∨ m = 3 ∨ m = 5) (x : ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range N, sgn (code m (cell x n) / 4 == 1) =
      2 * (onesCount ((m : ℝ) * x) N : ℤ) - N := by
  unfold onesCount
  rw [← sum_sgn]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [first_iff (code_lt m _), (dg_code hm x n).1]

theorem col_pair {m : ℕ} (hm : m = 1 ∨ m = 3 ∨ m = 5) (x : ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range N, sgn (code m (cell x n) / 2 == 1 || code m (cell x n) / 2 == 2) =
      2 * (changes ((m : ℝ) * x) N : ℤ) - N := by
  unfold changes
  rw [← sum_sgn]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [pair_iff (code_lt m _), (dg_code hm x n).1, (dg_code hm x n).2]

/-- The score sum is the weighted sum of the four centered counts. -/
theorem score_sum (q : F4) (x : ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range N, q.score (cell x n) =
      q.s1 * (2 * (onesCount x N : ℤ) - N) + q.s2 * (2 * (onesCount (3 * x) N : ℤ) - N) +
        q.s3 * (2 * (changes x N : ℤ) - N) + q.s4 * (2 * (changes (5 * x) N : ℤ) - N) := by
  have h1 := col_one (m := 1) (Or.inl rfl) x N
  have h3 := col_one (m := 3) (Or.inr (Or.inl rfl)) x N
  have p1 := col_pair (m := 1) (Or.inl rfl) x N
  have p5 := col_pair (m := 5) (Or.inr (Or.inr rfl)) x N
  push_cast at h1 h3 p1 p5
  rw [one_mul] at h1 p1
  simp only [F4.score, c1, c2, c3, c4, Finset.sum_add_distrib, ← Finset.mul_sum, h1, h3, p1, p5]

private theorem bounded27 (w s b : ℤ) (h : 27 * |s| ≤ b) : 27 * (w * s) ≤ |w| * b := by
  calc
    _ ≤ 27 * |w * s| := mul_le_mul_of_nonneg_left (le_abs_self _) (by decide)
    _ = |w| * (27 * |s|) := by rw [abs_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (abs_nonneg _)

theorem centered {c N : ℕ} (h : |(c : ℝ) - N / 2| ≤ N / 27) : 27 * |2 * (c : ℤ) - N| ≤ 2 * N := by
  have b := abs_le.mp h
  have br : (27 : ℝ) * |2 * (c : ℝ) - N| ≤ 2 * N := by
    rw [← abs_of_pos (show (0 : ℝ) < 27 by norm_num), ← abs_mul, abs_le]
    constructor <;> linarith [b.1, b.2]
  exact_mod_cast br

/-- The certificate along a trapped stretch of the orbit. -/
theorem orbit_step {q : F4} (hq : q.check = true) (x : ℝ) (n : ℕ)
    (ha : q.mask.testBit (cell x n) = true) (hb : q.mask.testBit (cell x (n + 1)) = true) :
    q.ht (cell x (n + 1)) - q.ht (cell x n) ≤ q.score (cell x n) - q.gain := by
  unfold F4.check at hq
  have one := List.all_eq_true.mp hq (cell x n) (List.mem_range.mpr (cell_bounds x n).2.2)
  simp only [ha, Bool.not_true, Bool.false_or, List.all_eq_true] at one
  have mem : cell x (n + 1) ∈ [2 * cell x n % 120, (2 * cell x n + 1) % 120] := by
    simpa using cell_succ x n
  have := one _ mem
  simpa only [hb, Bool.not_true, Bool.false_or, decide_eq_true_eq] using this

/-- **Four ordinary counts suffice.**  If at arbitrarily large `N` the ones of `x` and of `3x`
and the adjacent changes of `x` and of `5x` (starts `n < N`) are all within `N/27` of `N/2`, some
member of `x, 3x, 5x` has all eight binary triples recurrent. -/
theorem member_of_four {x : ℝ}
    (h : ∀ L : ℕ, ∃ N ≥ L, |(onesCount x N : ℝ) - N / 2| ≤ N / 27 ∧
      |(onesCount (3 * x) N : ℝ) - N / 2| ≤ N / 27 ∧ |(changes x N : ℝ) - N / 2| ≤ N / 27 ∧
      |(changes (5 * x) N : ℝ) - N / 2| ≤ N / 27) :
    (∀ t < 8, Rec3 x t) ∨ (∀ t < 8, Rec3 (3 * x) t) ∨ ∀ t < 8, Rec3 (5 * x) t := by
  rw [member_iff_escapes]
  intro p hp
  obtain ⟨q, hq, eq⟩ := List.any_eq_true.mp (List.all_eq_true.mp fs_coverage p hp)
  rw [← beq_iff_eq.mp eq]
  have hc := List.all_eq_true.mp fs_checked q hq
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  by_contra hx
  obtain ⟨M, ht⟩ := BalanceDrift.trapped_of_not_escapes hx
  exact SixPhase.tele_loose (σ := fun n => q.score (cell x n)) (η := fun n => q.ht (cell x n))
    (g := q.gain) (A := 27) (K := 2 * q.norm) (C := 0) (M := M)
    (fun n hn => orbit_step hc.1 x n (ht n hn) (ht (n + 1) (by omega)))
    (fun n => by unfold F4.ht; positivity) (by decide)
    (fun L => by
      obtain ⟨N, hN, h1, h2, h3, h4⟩ := h L
      refine ⟨N, hN, ?_⟩
      rw [score_sum]
      simp only [F4.norm]
      linarith only [bounded27 q.s1 _ _ (centered h1), bounded27 q.s2 _ _ (centered h2),
        bounded27 q.s3 _ _ (centered h3), bounded27 q.s4 _ _ (centered h4)])
    (by linarith [hc.2])

end NormalNumbers.SqrtTwoRoutes.FourCounts
