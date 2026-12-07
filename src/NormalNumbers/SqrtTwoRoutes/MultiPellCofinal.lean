/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.MultiPellJointHead

/-!
# Feasible heads are cofinal: the legal-head theorems without the feasibility input

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", multi-Pell family).

* `pell_norm`: `px j ^ 2 - 2 py j ^ 2 = (-1)^j`; `seven_px_le`: `7 px j ≤ 10 py j` for `j ≥ 3`.
* `feasible_cofinal`: for `H ≥ 10 py (n+1) + 4 + px n`, one of `H`, `4H` satisfies the feasibility
  input of `MultiPellHead.legal_head`.  Exact: with `j` least such that `px j ≥ H`, either
  `px (j+1) ≥ 4H` (then `py j ≥ 7H/6`, so `H` is feasible) or the least index for `4H` is `j + 2`
  and `py (j+2) = 2 px j + 3 py j ≥ 4.1 H` (so `4H` is).  No irrationality or density input.
* `joint_head_unbounded`: `MultiPellJointHead.joint_head` for numerators of every size.
* `legal_head_unbounded`: `MultiPellHead.legal_head_family` for numerators of every size.

**POSITIVE (kernel), elementary.**
-/

namespace NormalNumbers.SqrtTwoRoutes.MultiPellCofinal

open Finset MultiPell MultiPellHead

theorem pell_norm (j : ℕ) : (px j : ℤ) ^ 2 - 2 * (py j : ℤ) ^ 2 = (-1) ^ j := by
  induction j with
  | zero => simp [px_zero, py_zero]
  | succ j ih =>
    rw [px_succ, py_succ, pow_succ]
    push_cast
    linear_combination (-1 : ℤ) * ih

theorem seven_px_le (j : ℕ) (hj : 3 ≤ j) : 7 * px j ≤ 10 * py j := by
  have hn := pell_norm j
  have h5 : 5 ≤ py j := by
    have := MultiPellJointHead.py_mono hj
    have h3 : py 3 = 5 := rfl
    omega
  have hs : (-1 : ℤ) ^ j ≤ 1 := by
    rcases neg_one_pow_eq_or ℤ j with h | h <;> simp [h]
  have h5' : (5 : ℤ) ≤ py j := by exact_mod_cast h5
  have : (49 : ℤ) * (px j) ^ 2 ≤ 100 * (py j) ^ 2 := by nlinarith
  have hx : (0 : ℤ) ≤ px j := by positivity
  have hy : (0 : ℤ) ≤ py j := by positivity
  have : (7 : ℤ) * px j ≤ 10 * py j := by nlinarith
  exact_mod_cast this

/-- Feasibility from the least Pell numerator reaching `H`. -/
theorem feasible_of (n H j : ℕ) (hmin : ∀ i < j, px i < H) (hnj : n < j)
    (hy : H + py (n + 1) ≤ py j) : H ≤ px n + ∑ i ∈ coins n H, px i := by
  have hsub : Ico (n + 1) j ⊆ coins n H := by
    intro i hi
    rw [mem_Ico] at hi
    have hpi := hmin i hi.2
    have := le_px i
    simp only [coins, mem_filter, mem_Ioo]
    exact ⟨⟨by omega, by omega⟩, hpi⟩
  have hle := sum_le_sum_of_subset (f := px) hsub
  have hsplit := sum_range_add_sum_Ico px (show n + 1 ≤ j by omega)
  rw [sum_range_px, sum_range_px] at hsplit
  omega

/-- **Feasible heads are cofinal**: of `H` and `4H` (both large), one is feasible. -/
theorem feasible_cofinal (n H : ℕ) (hH : 10 * py (n + 1) + 4 + px n ≤ H) :
    H ≤ px n + ∑ i ∈ coins n H, px i ∨ 4 * H ≤ px n + ∑ i ∈ coins n (4 * H), px i := by
  have hex : ∃ j, H ≤ px j := ⟨H, le_px H⟩
  set j := Nat.find hex
  have hj : H ≤ px j := Nat.find_spec hex
  have hmin : ∀ i < j, px i < H := fun i hi => not_le.1 (Nat.find_min hex hi)
  have hj3 : 3 ≤ j := by
    by_contra h
    have h2 := px_mono (show j ≤ 2 by omega)
    have : px 2 = 3 := rfl
    omega
  have hnj : n < j := by
    by_contra h
    have := px_mono (show j ≤ n by omega)
    omega
  have h7 := seven_px_le j hj3
  have hc := MultiPellJointHead.py_mono (show n + 1 ≤ j by omega)
  by_cases hA : 4 * H ≤ px (j + 1)
  · left
    refine feasible_of n H j hmin hnj ?_
    rw [px_succ] at hA
    omega
  · right
    push Not at hA
    have h1 : px (j + 1) = px j + 2 * py j := px_succ j
    have h2 : px (j + 2) = px (j + 1) + 2 * py (j + 1) := px_succ (j + 1)
    have h3 : py (j + 1) = px j + py j := py_succ j
    have h4 : py (j + 2) = px (j + 1) + py (j + 1) := py_succ (j + 1)
    refine feasible_of n (4 * H) (j + 2) ?_ (by omega) (by omega)
    intro i hi
    rcases Nat.lt_or_ge i (j + 1) with h | h
    · have := px_mono (show i ≤ j + 1 by omega)
      omega
    · have : i = j + 1 := by omega
      subst this
      exact hA

theorem three_le_two_four_pow (x : ℕ) : 3 * x ≤ 2 * 4 ^ x := by
  induction x with
  | zero => simp
  | succ x ih =>
    have : 1 ≤ 4 ^ x := Nat.one_le_pow _ _ (by norm_num)
    rw [pow_succ]
    omega

/-- A valid guard exponent always exists. -/
theorem exists_guard (m : ℕ) : ∃ s, 3 * py (m + 1) ≤ 2 * 4 ^ s :=
  ⟨py (m + 1), three_le_two_four_pow _⟩

open scoped Classical in
/-- **Legal head with every joint residue pair, for numerators of every size.** -/
theorem joint_head_unbounded (n M b k m s N : ℕ) (hodd : n % 2 = 1) (hM : 2 ≤ M)
    (hb : M ≤ 2 ^ b) (hk : 12 * (2 * b + 1) * (2 * b + 3) ≤ k) (hm : n + k < m)
    (hD : 3 * py (m + 1) ≤ 2 * 4 ^ s) (A B : ℤ) :
    ∃ J : Finset ℕ, n ∈ J ∧ (∀ j ∈ J, n ≤ j) ∧
      Legal ((∑ j ∈ J, px j) >>> (2 * s + 2)) ∧
      N ≤ ∑ j ∈ J, px j ∧
      (M : ℤ) ∣ (∑ j ∈ J, (px j : ℤ)) - A ∧ (M : ℤ) ∣ (∑ j ∈ J, (py j : ℤ)) - B ∧
      0 < (∑ j ∈ J, (py j : ℝ)) * √2 - ∑ j ∈ J, (px j : ℝ) ∧
      (∑ j ∈ J, (py j : ℝ)) * √2 - ∑ j ∈ J, (px j : ℝ) < (1 + 1 / √2) * (√2 - 1) ^ n := by
  set q := N + 10 * py (m + 1) + 4 + px m
  have hq : q < 4 ^ q := Nat.lt_pow_self (by norm_num)
  have hs : 1 ≤ 4 ^ s := Nat.one_le_pow _ _ (by norm_num)
  have hH : 10 * py (m + 1) + 4 + px m ≤ 4 ^ s * 4 ^ q := by
    have : 4 ^ q ≤ 4 ^ s * 4 ^ q := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hN : N ≤ 4 ^ s * 4 ^ q := by
    have : 4 ^ q ≤ 4 ^ s * 4 ^ q := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have finish : ∀ q', 4 ^ s * 4 ^ q ≤ 4 ^ s * 4 ^ q' →
      4 ^ s * 4 ^ q' ≤ px m + ∑ i ∈ coins m (4 ^ s * 4 ^ q'), px i →
      ∃ J : Finset ℕ, n ∈ J ∧ (∀ j ∈ J, n ≤ j) ∧
      Legal ((∑ j ∈ J, px j) >>> (2 * s + 2)) ∧
      N ≤ ∑ j ∈ J, px j ∧
      (M : ℤ) ∣ (∑ j ∈ J, (px j : ℤ)) - A ∧ (M : ℤ) ∣ (∑ j ∈ J, (py j : ℤ)) - B ∧
      0 < (∑ j ∈ J, (py j : ℝ)) * √2 - ∑ j ∈ J, (px j : ℝ) ∧
      (∑ j ∈ J, (py j : ℝ)) * √2 - ∑ j ∈ J, (px j : ℝ) < (1 + 1 / √2) * (√2 - 1) ^ n := by
    intro q' hle hfeas
    obtain ⟨J, h1, h2, h3, h4, h5⟩ :=
      MultiPellJointHead.joint_head n M b k m s q' hodd hM hb hk hm hD (by omega) hfeas A B
    exact ⟨J, h1, h2, h3, by omega, h5⟩
  rcases feasible_cofinal m (4 ^ s * 4 ^ q) hH with h | h
  · exact finish q le_rfl h
  · have e : 4 * (4 ^ s * 4 ^ q) = 4 ^ s * 4 ^ (q + 1) := by ring
    rw [e] at h
    exact finish (q + 1) (by rw [← e]; omega) h

open scoped Classical in
/-- **The legal head for anchor `n` itself, for numerators of every size** (no residue
control; the unresolved bits are the bottom `2s`, `3 py (n+1) ≤ 2 4^s`). -/
theorem legal_head_unbounded (n s N : ℕ) (hodd : n % 2 = 1) (hD : 3 * py (n + 1) ≤ 2 * 4 ^ s) :
    ∃ J : Finset ℕ, n ∈ J ∧ (∀ j ∈ J, n ≤ j) ∧
      Legal ((∑ j ∈ J, px j) >>> (2 * s)) ∧ N ≤ ∑ j ∈ J, px j ∧
      0 < (∑ j ∈ J, (py j : ℝ)) * √2 - ∑ j ∈ J, (px j : ℝ) ∧
      (∑ j ∈ J, (py j : ℝ)) * √2 - ∑ j ∈ J, (px j : ℝ) < (1 + 1 / √2) * (√2 - 1) ^ n := by
  set q := N + 10 * py (n + 1) + 4 + px n
  have hq : q < 4 ^ q := Nat.lt_pow_self (by norm_num)
  have hs : 1 ≤ 4 ^ s := Nat.one_le_pow _ _ (by norm_num)
  have h4 : 4 ^ q ≤ 4 ^ s * 4 ^ q := Nat.le_mul_of_pos_left _ (by omega)
  have hH : 10 * py (n + 1) + 4 + px n ≤ 4 ^ s * 4 ^ q := by omega
  have finish : ∀ q', 4 ^ s * 4 ^ q ≤ 4 ^ s * 4 ^ q' →
      4 ^ s * 4 ^ q' ≤ px n + ∑ i ∈ coins n (4 ^ s * 4 ^ q'), px i →
      ∃ J : Finset ℕ, n ∈ J ∧ (∀ j ∈ J, n ≤ j) ∧
      Legal ((∑ j ∈ J, px j) >>> (2 * s)) ∧ N ≤ ∑ j ∈ J, px j ∧
      0 < (∑ j ∈ J, (py j : ℝ)) * √2 - ∑ j ∈ J, (px j : ℝ) ∧
      (∑ j ∈ J, (py j : ℝ)) * √2 - ∑ j ∈ J, (px j : ℝ) < (1 + 1 / √2) * (√2 - 1) ^ n := by
    intro q' hle hfeas
    obtain ⟨J, h1, h2, -, h3, h4, -, h5⟩ :=
      legal_head_family n s q' hodd hD (by omega) hfeas
    exact ⟨J, h1, h2, h3, by omega, h5⟩
  rcases feasible_cofinal n (4 ^ s * 4 ^ q) hH with h | h
  · exact finish q le_rfl h
  · have e : 4 * (4 ^ s * 4 ^ q) = 4 ^ s * 4 ^ (q + 1) := by ring
    rw [e] at h
    exact finish (q + 1) (by rw [← e]; omega) h

end NormalNumbers.SqrtTwoRoutes.MultiPellCofinal
