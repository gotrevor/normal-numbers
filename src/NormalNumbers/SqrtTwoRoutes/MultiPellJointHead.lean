/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.MultiPellHead
import NormalNumbers.SqrtTwoRoutes.MultiPellChar

/-!
# Legal head and joint residues together, through one guard digit

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", multi-Pell family).

Reserve the anchor `n`, the block `n+1, …, n+k` for `MultiPellChar.joint_cells`, and build the
head of `MultiPellHead.legal_head` from an anchor `m > n + k`.  The head is
`Fh = 4^s A + r` with `A` a sum of distinct powers of four (so `A % 4 ≤ 1`) and `r < 4^s`; every
low addition `L = px n + Σ_T px` is below `py m < 4^s`.  So `Fh + L` and `Fh` agree above bit
`2s + 2` FOR EVERY low choice (`guard`), and the low block can be spent on any residue pair.

* `joint_head`: every residue pair `(F mod M, y mod M)` is realized by some `J` with least element
  `n`, `F = Σ_J px` legal above bit `2s + 2`, and `MultiPell.subset_gap`'s approximation.

**POSITIVE (kernel), elementary.**  Feasibility of the head is an input, as in `legal_head`.
Nothing is claimed about the bits between `log₂ M` and `2s + 2`.
-/

namespace NormalNumbers.SqrtTwoRoutes.MultiPellJointHead

open Finset MultiPell MultiPellHead MultiPellChar

theorem py_mono : Monotone py := monotone_nat_of_le_succ fun i => by rw [py_succ]; omega

theorem legal_shiftRight (a k : ℕ) (h : Legal a) : Legal (a >>> k) := by
  unfold Legal at *
  apply Nat.eq_of_testBit_eq
  intro i
  have := congrArg (fun x => x.testBit (k + i)) h
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.zero_testBit] at this ⊢
  rw [show 1 + (k + i) = k + (1 + i) by ring] at this
  exact this

theorem sum_four_pow_mod (Q : Finset ℕ) : (∑ e ∈ Q, 4 ^ e) % 4 ≤ 1 := by
  have key : ∀ Q : Finset ℕ, (∑ e ∈ Q, 4 ^ e) % 4 = if 0 ∈ Q then 1 else 0 := by
    intro Q
    induction Q using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [sum_insert ha]
      by_cases h0 : a = 0
      · subst h0
        simp only [ha, if_false] at ih
        simp only [mem_insert, true_or, if_true, pow_zero]
        omega
      · have h4 : 4 ^ a % 4 = 0 := by
          obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
          rw [pow_succ]
          simp
        have : (0 ∈ insert a s) ↔ (0 ∈ s) := by simp [mem_insert, Ne.symm h0]
        rw [if_congr this rfl rfl]
        omega
  rw [key]
  split_ifs <;> omega

/-- **The guard digit.** -/
theorem guard (s A r L : ℕ) (hA : A % 4 ≤ 1) (hr : r < 4 ^ s) (hL : L < 4 ^ s) :
    (4 ^ s * A + r + L) >>> (2 * s + 2) = A / 4 := by
  rw [Nat.shiftRight_eq_div_pow, show 2 * s + 2 = 2 * (s + 1) by ring, pow_mul,
    show (2 : ℕ) ^ 2 = 4 by norm_num]
  have hA' : A = 4 * (A / 4) + A % 4 := (Nat.div_add_mod A 4).symm
  have e : 4 ^ s * A + r + L = 4 ^ (s + 1) * (A / 4) + (4 ^ s * (A % 4) + r + L) := by
    conv_lhs => rw [hA']
    ring
  have hlt : 4 ^ s * (A % 4) + r + L < 4 ^ (s + 1) := by
    have : 4 ^ s * (A % 4) ≤ 4 ^ s * 1 := Nat.mul_le_mul_left _ hA
    rw [pow_succ]
    omega
  rw [e, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hlt, add_zero]

open scoped Classical in
/-- **Legal head with every joint residue pair.** -/
theorem joint_head (n M b k m s q : ℕ) (hodd : n % 2 = 1) (hM : 2 ≤ M) (hb : M ≤ 2 ^ b)
    (hk : 12 * (2 * b + 1) * (2 * b + 3) ≤ k) (hm : n + k < m)
    (hD : 3 * py (m + 1) ≤ 2 * 4 ^ s) (hlt : px m < 4 ^ s * 4 ^ q)
    (hfeas : 4 ^ s * 4 ^ q ≤ px m + ∑ i ∈ coins m (4 ^ s * 4 ^ q), px i) (A B : ℤ) :
    ∃ J : Finset ℕ, n ∈ J ∧ (∀ j ∈ J, n ≤ j) ∧
      Legal ((∑ j ∈ J, px j) >>> (2 * s + 2)) ∧
      4 ^ s * 4 ^ q ≤ ∑ j ∈ J, px j ∧
      (M : ℤ) ∣ (∑ j ∈ J, (px j : ℤ)) - A ∧ (M : ℤ) ∣ (∑ j ∈ J, (py j : ℤ)) - B ∧
      0 < (∑ j ∈ J, (py j : ℝ)) * √2 - ∑ j ∈ J, (px j : ℝ) ∧
      (∑ j ∈ J, (py j : ℝ)) * √2 - ∑ j ∈ J, (px j : ℝ) < (1 + 1 / √2) * (√2 - 1) ^ n := by
  obtain ⟨P, hP, Q, hQ, r, hr, eh⟩ := legal_head m s q hD hlt hfeas
  set Fh := px m + ∑ i ∈ P, px i with hFh
  set Yh := py m + ∑ i ∈ P, py i with hYh
  -- the low block realizes the translated residue pair
  have hcnt := joint_cells M b hM hb (n + 1) k hk (A - px n - Fh) (B - py n - Yh)
  have hpos : 0 < cnt M (Ico (n + 1) (n + 1 + k)) (A - px n - Fh) (B - py n - Yh) := by
    have : (0 : ℝ) < 2 ^ k / (2 * M ^ 2) := by positivity
    exact_mod_cast this.trans_le hcnt
  unfold cnt at hpos
  obtain ⟨T, hT⟩ := card_pos.1 hpos
  rw [mem_filter, mem_powerset] at hT
  obtain ⟨hTsub, hTx, hTy⟩ := hT
  have hTlo : ∀ j ∈ T, n < j ∧ j < m := fun j hj => by
    have := mem_Ico.1 (hTsub hj)
    omega
  have hPhi : ∀ j ∈ P, m < j := fun j hj => by
    have := hP hj
    simp only [coins, mem_filter, mem_Ioo] at this
    omega
  have hmP : m ∉ P := fun h => lt_irrefl _ (hPhi m h)
  have hdisj : Disjoint T (insert m P) := by
    rw [disjoint_left]
    intro j hj hj'
    rcases mem_insert.1 hj' with rfl | hj'
    · exact lt_irrefl _ (hTlo j hj).2
    · exact lt_irrefl _ ((hTlo j hj).2.trans (hPhi j hj'))
  have hnU : n ∉ T ∪ insert m P := by
    intro h
    rcases mem_union.1 h with h | h
    · exact lt_irrefl _ (hTlo n h).1
    · rcases mem_insert.1 h with h | h
      · omega
      · have := hPhi n h
        omega
  set J := insert n (T ∪ insert m P) with hJ
  have hsum : ∀ f : ℕ → ℕ, ∑ j ∈ J, f j = f n + ∑ j ∈ T, f j + (f m + ∑ j ∈ P, f j) := by
    intro f
    rw [hJ, sum_insert hnU, sum_union hdisj, sum_insert hmP]
    ring
  have hmin : ∀ j ∈ J, n ≤ j := by
    intro j hj
    rcases mem_insert.1 hj with rfl | hj
    · exact le_rfl
    rcases mem_union.1 hj with hj | hj
    · exact (hTlo j hj).1.le
    rcases mem_insert.1 hj with rfl | hj
    · omega
    · have := hPhi j hj
      omega
  -- the low addition is below the guard
  have hL : px n + ∑ j ∈ T, px j < 4 ^ s := by
    have h1 : px n + ∑ j ∈ T, px j ≤ ∑ j ∈ range m, px j := by
      rw [← sum_insert (fun h => lt_irrefl _ (hTlo n h).1)]
      refine sum_le_sum_of_subset fun j hj => mem_range.2 ?_
      rcases mem_insert.1 hj with rfl | hj
      · omega
      · exact (hTlo j hj).2
    rw [sum_range_px] at h1
    have h2 := py_mono (show m ≤ m + 1 by omega)
    have h3 : 1 ≤ py (m + 1) := py_pos (m + 1) (by omega)
    omega
  obtain ⟨g1, g2⟩ := subset_gap J n (mem_insert_self _ _) hodd hmin
  refine ⟨J, mem_insert_self _ _, hmin, ?_, ?_, ?_, ?_, g1, g2⟩
  · have e : ∑ j ∈ J, px j = 4 ^ s * (4 ^ q + ∑ e ∈ Q, 4 ^ e) + r + (px n + ∑ j ∈ T, px j) := by
      rw [hsum, ← hFh, eh]
      ring
    have hqQ : q ∉ Q := fun h => by simpa using hQ h
    have hA : 4 ^ q + ∑ e ∈ Q, 4 ^ e = ∑ e ∈ insert q Q, 4 ^ e := (sum_insert hqQ).symm
    rw [e, guard s _ r _ (by rw [hA]; exact sum_four_pow_mod _) hr hL, ← Nat.shiftRight_eq_div_pow
      (n := 2), hA] at *
    · exact legal_shiftRight _ 2 (legal_sum_four_pow _)
  · rw [hsum, ← hFh, eh]
    have : 4 ^ s * 4 ^ q ≤ 4 ^ s * (4 ^ q + ∑ e ∈ Q, 4 ^ e) :=
      Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
    omega
  · have e : (∑ j ∈ J, (px j : ℤ)) - A = (∑ j ∈ T, (px j : ℤ)) - (A - px n - Fh) := by
      have := hsum px
      have : (∑ j ∈ J, (px j : ℤ)) = px n + ∑ j ∈ T, (px j : ℤ) + Fh := by
        rw [hFh]; exact_mod_cast this
      rw [this]
      ring
    rw [e]
    exact hTx
  · have e : (∑ j ∈ J, (py j : ℤ)) - B = (∑ j ∈ T, (py j : ℤ)) - (B - py n - Yh) := by
      have := hsum py
      have : (∑ j ∈ J, (py j : ℤ)) = py n + ∑ j ∈ T, (py j : ℤ) + Yh := by
        rw [hYh]; exact_mod_cast this
      rw [this]
      ring
    rw [e]
    exact hTy

end NormalNumbers.SqrtTwoRoutes.MultiPellJointHead
