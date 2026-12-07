/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.AllPhasePell

/-!
# Subset sums of Pell pairs: a uniform one-sided approximation

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", off-resonance sieve).

`px j + py j √2 = (1 + √2)^j` (`px 0 = 1`, `py 0 = 0`, `px (j+1) = px j + 2 py j`,
`py (j+1) = px j + py j`), so the conjugate is `px j - py j √2 = (1 - √2)^j` (`conj`).  For a finite
index set `J` whose least element `n` is odd, put `F = Σ_J px` and `y = Σ_J py`.  Then
`y √2 - F = Σ_J (-1)^(j+1) (√2 - 1)^j` has leading term `+(√2 - 1)^n` and a tail of absolute sum
`< (√2 - 1)^n/√2`, so EVERY member of the family satisfies

  `0 < y √2 - F < (1 + 1/√2) (√2 - 1)^n`  (`subset_gap`),

with no Fourier or mass input.  `good_of_subset`: if moreover `F` is fibbinary and
`2^m (1 + 1/√2) (√2 - 1)^n < 1/4`, the pair is `AllPhasePell.Good m`.  Whether such subset sums are
fibbinary, and whether their `y` avoid the primes of a core, is the open part.

**POSITIVE (kernel), elementary.**  The approximation is uniform over the family; nothing is
claimed about fibbinary membership.
-/

namespace NormalNumbers.SqrtTwoRoutes.MultiPell

open Finset

/-- Pell pairs `(px j, py j)` with `px j + py j √2 = (1 + √2)^j`. -/
def pp : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | j + 1 => ((pp j).1 + 2 * (pp j).2, (pp j).1 + (pp j).2)
/-- Pell numerators. -/
def px (j : ℕ) : ℕ := (pp j).1
/-- Pell denominators. -/
def py (j : ℕ) : ℕ := (pp j).2

theorem px_zero : px 0 = 1 := rfl
theorem py_zero : py 0 = 0 := rfl
theorem px_succ (j : ℕ) : px (j + 1) = px j + 2 * py j := rfl
theorem py_succ (j : ℕ) : py (j + 1) = px j + py j := rfl

theorem conj (j : ℕ) : (px j : ℝ) - py j * √2 = (1 - √2) ^ j := by
  induction j with
  | zero => simp [px_zero, py_zero]
  | succ j ih =>
    have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    simp only [px_succ, py_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, pow_succ, ← ih]
    linear_combination (-(py j : ℝ)) * h2

theorem py_pos (j : ℕ) (hj : 1 ≤ j) : 0 < py j := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have : 0 < px i := by
    induction i with
    | zero => simp [px_zero]
    | succ i ih => rw [px_succ]; omega
  rw [py_succ]; omega

/-- **Uniform one-sided approximation for subset sums of Pell pairs.** -/
theorem subset_gap (J : Finset ℕ) (n : ℕ) (hn : n ∈ J) (hodd : n % 2 = 1)
    (hmin : ∀ j ∈ J, n ≤ j) :
    0 < (∑ j ∈ J, (py j : ℝ)) * √2 - ∑ j ∈ J, (px j : ℝ) ∧
      (∑ j ∈ J, (py j : ℝ)) * √2 - ∑ j ∈ J, (px j : ℝ) < (1 + 1 / √2) * (√2 - 1) ^ n := by
  set r : ℝ := √2 - 1 with hr
  have hs1 : (1 : ℝ) < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2 : √2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hr0 : 0 < r := by rw [hr]; linarith
  have hr1 : r < 1 := by rw [hr]; linarith
  -- the value is the signed sum of conjugate powers
  have hval : (∑ j ∈ J, (py j : ℝ)) * √2 - ∑ j ∈ J, (px j : ℝ) =
      ∑ j ∈ J, (-1) ^ (j + 1) * r ^ j := by
    rw [sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    have := conj j
    have e : (1 - √2) = (-1) * r := by rw [hr]; ring
    rw [e, mul_pow] at this
    rw [pow_succ]
    linarith
  rw [hval, ← add_sum_erase J _ hn]
  have hlead : (-1 : ℝ) ^ (n + 1) * r ^ n = r ^ n := by
    rw [show n + 1 = 2 * ((n + 1) / 2) by omega, pow_mul]; norm_num
  rw [hlead]
  -- the tail
  set T := J.erase n with hT
  have hTgt : ∀ j ∈ T, n + 1 ≤ j := fun j hj => by
    have := hmin j (mem_of_mem_erase hj)
    have := ne_of_mem_erase hj
    omega
  set M := T.sup id + 1 with hM
  have hsub : T ⊆ Ico (n + 1) (n + 1 + M) := by
    intro j hj
    rw [mem_Ico]
    have : j ≤ T.sup id := le_sup (f := id) hj
    exact ⟨hTgt j hj, by omega⟩
  have habs : |∑ j ∈ T, (-1 : ℝ) ^ (j + 1) * r ^ j| ≤ ∑ j ∈ T, r ^ j := by
    refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun j _ => ?_))
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (pow_pos hr0 _)]
  have hgeom : ∑ j ∈ T, r ^ j < r ^ n / √2 := by
    calc ∑ j ∈ T, r ^ j ≤ ∑ j ∈ Ico (n + 1) (n + 1 + M), r ^ j :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => (pow_pos hr0 _).le
      _ = r ^ (n + 1) * ∑ i ∈ range M, r ^ i := by
          rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, mul_sum]
          refine sum_congr rfl fun i _ => ?_
          rw [pow_add]
      _ = r ^ (n + 1) * ((1 - r ^ M) / (1 - r)) := by
          congr 1
          rw [eq_div_iff (by linarith), geom_sum_mul_neg]
      _ < r ^ (n + 1) * (1 / (1 - r)) := by
          refine mul_lt_mul_of_pos_left ?_ (pow_pos hr0 _)
          exact div_lt_div_of_pos_right (by linarith [pow_pos hr0 M]) (by linarith)
      _ = r ^ n / √2 := by
          have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
          have hne : (1 - r) ≠ 0 := by linarith
          have hs0 : √2 ≠ 0 := by positivity
          rw [pow_succ]
          field_simp
          rw [hr]
          nlinarith [h2]
  have h1 := neg_abs_le (∑ j ∈ T, (-1 : ℝ) ^ (j + 1) * r ^ j)
  have h2 := le_abs_self (∑ j ∈ T, (-1 : ℝ) ^ (j + 1) * r ^ j)
  have hrn : 0 < r ^ n := pow_pos hr0 _
  have hhalf : r ^ n / √2 < r ^ n := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith
  constructor
  · linarith
  · have : (1 + 1 / √2) * r ^ n = r ^ n + r ^ n / √2 := by ring
    linarith

/-- **Every fibbinary member at sufficient accuracy is a `Good m` pair.** -/
theorem good_of_subset (m : ℕ) (J : Finset ℕ) (n : ℕ) (hn : n ∈ J) (hodd : n % 2 = 1)
    (hmin : ∀ j ∈ J, n ≤ j)
    (hacc : 2 ^ m * ((1 + 1 / √2) * (√2 - 1) ^ n) < 1 / 4)
    (hfib : (∑ j ∈ J, px j) &&& ((∑ j ∈ J, px j) >>> 1) = 0) :
    AllPhasePell.Good m (∑ j ∈ J, px j, ∑ j ∈ J, py j) := by
  obtain ⟨hlo, hhi⟩ := subset_gap J n hn hodd hmin
  have hn1 : 1 ≤ n := by omega
  refine ⟨?_, hfib, ?_, ?_⟩
  · exact lt_of_lt_of_le (py_pos n hn1) (single_le_sum (fun _ _ => Nat.zero_le _) hn)
  · push_cast; linarith
  · push_cast
    calc (2 : ℝ) ^ m * ((∑ j ∈ J, (py j : ℝ)) * √2 - ∑ j ∈ J, (px j : ℝ))
        ≤ 2 ^ m * ((1 + 1 / √2) * (√2 - 1) ^ n) :=
          mul_le_mul_of_nonneg_left hhi.le (by positivity)
      _ < 1 / 4 := hacc

end NormalNumbers.SqrtTwoRoutes.MultiPell
