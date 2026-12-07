/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.ParityWords
import NormalNumbers.SqrtTwoRoutes.PowThreeCells

/-!
# Balanced lags do not force words of width four or five

The negative control for `ParityWords` (blocks from
`LagPairControls`).  With the 16-bit blocks
`A = 0000100101110111` and `B = 0000111011101001`, the irrational
`x = blockReal 16 (sel IsPow2 A B)` (`lag_control`) has

* exactly `8K` ones and exactly `8K` lag-`j` mismatches for every `j = 1, …, 5` among the
  first `16K` starts, for every `K` (so all six statistics are EXACTLY balanced);
* no occurrence of `0110` and no occurrence of `00000` anywhere.

Every window of width at most `17` starting in block `k` lies in blocks `k, k + 1`, so all
checks run over the four pairs `AA, AB, BA, BB` (`pairs_ok`, kernel).  Hence the width-4 and
width-5 cases of `ParityWords.word_lower` genuinely need the non-consecutive lower-order moments
(the blocks leave `S_{0,1,3}` or `S_{0,2,3}` at `N/2`, `experiments/trio_components/
parity_words_check.py`).  Nothing about `√2`.
-/

namespace NormalNumbers.SqrtTwoRoutes.LagControls

open NormalNumbers TriplePin PeriodicSound DiophantineControl PowThreeCells TripleParity

/-- Block `A = 0000100101110111`. -/
def A : ℕ := 2423
/-- Block `B = 0000111011101001`. -/
def B : ℕ := 3817

/-- Digit `i < 32` of the concatenation `P Q`. -/
def pd (P Q i : ℕ) : ℕ := if i < 16 then bitP 16 P i else bitP 16 Q (i - 16)

/-- The checks on one pair. -/
def pairOK (P Q : ℕ) : Bool :=
  ((List.range 16).filter fun r => pd P Q r == 1).length == 8 &&
  (List.range 5).all (fun j => ((List.range 16).filter fun r =>
    pd P Q r != pd P Q (r + (j + 1))).length == 8) &&
  (List.range 16).all fun r =>
    !(pd P Q r == 0 && pd P Q (r + 1) == 1 && pd P Q (r + 2) == 1 && pd P Q (r + 3) == 0) &&
    !(pd P Q r == 0 && pd P Q (r + 1) == 0 && pd P Q (r + 2) == 0 && pd P Q (r + 3) == 0 &&
      pd P Q (r + 4) == 0)

theorem pairs_ok : pairOK A A && pairOK A B && pairOK B A && pairOK B B = true := by
  decide +kernel

theorem A_ne_B : A ≠ B := by decide
theorem hA : A + 2 ≤ 2 ^ 16 := by decide
theorem hB : B + 2 ≤ 2 ^ 16 := by decide

/-- The block sequence. -/
noncomputable def D : ℕ → ℕ := sel IsPow2 A B

/-- The control. -/
noncomputable def x : ℝ := blockReal 16 D

theorem D_cases (k : ℕ) : D k = A ∨ D k = B := sel_cases IsPow2 A B k

theorem D_bound (k : ℕ) : D k + 2 ≤ 2 ^ 16 := by
  rcases D_cases k with h | h <;> rw [h]; exacts [hA, hB]

theorem pair_ok (k : ℕ) : pairOK (D k) (D (k + 1)) = true := by
  have h := pairs_ok
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  rcases D_cases k with e | e <;> rcases D_cases (k + 1) with f | f <;> rw [e, f] <;> assumption

/-- Digits near block `k` are the pair digits. -/
theorem dg_pair (k i : ℕ) (hi : i < 32) : dg x (16 * k + i) = pd (D k) (D (k + 1)) i := by
  unfold pd x
  split_ifs with h
  · exact dg_blockReal (by norm_num) D_bound k i h
  · have := dg_blockReal (by norm_num) D_bound (k + 1) (i - 16) (by omega)
    rw [show 16 * (k + 1) + (i - 16) = 16 * k + i by omega] at this
    exact this

/-- A count over `16 K` starts, block by block. -/
theorem block_count (P : ℕ → Prop) [DecidablePred P] (c : ℕ)
    (hb : ∀ k, ((Finset.range 16).filter fun r => P (16 * k + r)).card = c) (K : ℕ) :
    ((Finset.range (16 * K)).filter P).card = c * K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show 16 * (K + 1) = 16 * K + 16 by ring, Finset.card_filter, Finset.sum_range_add,
      ← Finset.card_filter, ih, ← Finset.card_filter, hb K]
    ring

theorem list_count (f : ℕ → Bool) (n : ℕ) :
    ((List.range n).filter f).length = ((Finset.range n).filter fun r => f r = true).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih, Finset.card_filter,
      Finset.card_filter, Finset.sum_range_succ]
    cases h : f n <;> simp [h]

theorem ones_eq (K : ℕ) : ones (dg x) (16 * K) = 8 * K := by
  unfold ones
  refine block_count _ 8 (fun k => ?_) K
  have h := pair_ok k
  simp only [pairOK, Bool.and_eq_true, beq_iff_eq] at h
  rw [← h.1.1, list_count]
  congr 1
  exact Finset.filter_congr fun r hr => by
    rw [dg_pair k r (by simp at hr; omega)]; simp

theorem lag_eq (K j : ℕ) (hj1 : 1 ≤ j) (hj5 : j ≤ 5) : lagc (dg x) j (16 * K) = 8 * K := by
  unfold lagc
  refine block_count _ 8 (fun k => ?_) K
  have h := pair_ok k
  simp only [pairOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  have hl := h.1.2 (j - 1) (by omega)
  rw [show j - 1 + 1 = j by omega] at hl
  rw [← hl, list_count]
  congr 1
  exact Finset.filter_congr fun r hr => by
    simp only [Finset.mem_range] at hr
    rw [dg_pair k r (by omega), show 16 * k + r + j = 16 * k + (r + j) by ring,
      dg_pair k (r + j) (by omega)]
    simp

theorem no_words (n : ℕ) : ¬ OccursAt 2 x [0, 1, 1, 0] n ∧ ¬ OccursAt 2 x [0, 0, 0, 0, 0] n := by
  have h := pair_ok (n / 16)
  simp only [pairOK, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  have hr := h.2 (n % 16) (Nat.mod_lt _ (by norm_num))
  have e (j : ℕ) (hj : j ≤ 4) : digitOf 2 (Int.fract x) (n + j) =
      pd (D (n / 16)) (D (n / 16 + 1)) (n % 16 + j) := by
    have := dg_pair (n / 16) (n % 16 + j) (by have := Nat.mod_lt n (show 16 > 0 by norm_num); omega)
    rw [show 16 * (n / 16) + (n % 16 + j) = n + j by omega] at this
    exact this
  simp only [Bool.not_and] at hr
  constructor
  · intro ho
    have h0 := ho 0 (by simp); have h1 := ho 1 (by simp); have h2 := ho 2 (by simp)
    have h3 := ho 3 (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2 h3
    rw [e 0 (by norm_num)] at h0; rw [e 1 (by norm_num)] at h1
    rw [e 2 (by norm_num)] at h2; rw [e 3 (by norm_num)] at h3
    simp only [add_zero] at h0
    simp_all
  · intro ho
    have h0 := ho 0 (by simp); have h1 := ho 1 (by simp); have h2 := ho 2 (by simp)
    have h3 := ho 3 (by simp); have h4 := ho 4 (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2 h3 h4
    rw [e 0 (by norm_num)] at h0; rw [e 1 (by norm_num)] at h1
    rw [e 2 (by norm_num)] at h2; rw [e 3 (by norm_num)] at h3; rw [e 4 (by norm_num)] at h4
    simp only [add_zero] at h0
    simp_all

/-- **Balanced lags do not force width four or five.** -/
theorem lag_control : ∃ x : ℝ, Irrational x ∧
    (∀ K, ones (dg x) (16 * K) = 8 * K ∧
      ∀ j, 1 ≤ j → j ≤ 5 → lagc (dg x) j (16 * K) = 8 * K) ∧
    (∀ n, ¬ OccursAt 2 x [0, 1, 1, 0] n) ∧ ∀ n, ¬ OccursAt 2 x [0, 0, 0, 0, 0] n :=
  ⟨x, sel_irrational_p (by norm_num) pow2_aperiodic A_ne_B hA hB,
    fun K => ⟨ones_eq K, fun j h1 h5 => lag_eq K j h1 h5⟩,
    fun n => (no_words n).1, fun n => (no_words n).2⟩

end NormalNumbers.SqrtTwoRoutes.LagControls
