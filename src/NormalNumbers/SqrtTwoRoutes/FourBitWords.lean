/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.IrrationalSplit

/-!
# No single word of width `≥ 4` is forced into `x, 3x, 5x` by irrationality 🧱

At width three the trio keys
split sharply (`IrrationalSplit.sharp_split`).  At width four nothing is forced:

* **`four_witnesses`**: four explicit irrationals `x₀, …, x₃` such that every binary word `W` of
  length `≥ 4` is absent, at EVERY position, from all three of `xᵢ, 3xᵢ, 5xᵢ` for some `i`.
* **`not_forced`**: hence for no such `W` does every irrational `x` show `W` in one of
  `x, 3x, 5x` (not even once).

Proof.  A four-bit word `w` at position `n` of `m x` forces the overlapping triples
`code m (cell x n) = w / 2` and `code m (cell x (n+1)) = w % 8` (`occurs_split`, with
`DepthOneKeys.occurs_code` and `IrrationalKeys.word3_unique`), so it is excluded by an EDGE
predicate on the 120-cell walk (`edgeOK`).  `escape_of_edges` is `IrrationalSplit.escape_of_loops`
with an edge predicate in place of a cell predicate: two closed walks from `c` of the same length
`L` give `t = blockReal L B` (`U'` at the powers of two, `U` elsewhere), irrational, and every edge
of the cell path of `x = (c + t)/120` lies on one of the two loops (the junction edge closes a
loop at `c`).  The four controls `(c, L, U, U')` and their word lists come from an
independent 120-cell edge check (its reproducer not used here); `controls_ok` re-checks them by
`decide +kernel` and `controls_cover` checks that the four lists cover all sixteen words.  Longer
words reduce to their four-bit prefix (`occurs_take`).

Numerics: `experiments/four_bit_controls_check.py` (checker: edge safety, the partition,
teeth showing each list is exactly the set of four-bit words the loops avoid, and exact-rational
digits of the four `x` in all three streams over 40 blocks: listed words absent, unlisted present).

**Weight.**  A control statement about irrationality alone: it says any proof that a particular
word of width `≥ 4` recurs in one of `√2, 3√2, 5√2` must use more than irrationality of the
input.  The four witnesses are explicit lacunary-block numbers, not claimed algebraic or
transcendental.  Nothing about `√2`'s own digits.  The pooled-mask census (which SETS of
four-bit words can be omitted together) is a different question and is not addressed.
No novelty claimed.
-/

namespace NormalNumbers.SqrtTwoRoutes.FourBitWords

open NormalNumbers TriplePin TwoFrequency PeriodicSound DepthOneKeys NinePhaseKeys IrrationalKeys
open IrrationalSplit

/-! ## Four-bit words and their two overlapping triples -/

/-- The binary four-bit word with code `w` (most significant bit first). -/
def word4 (w : ℕ) : List ℕ := [w / 8 % 2, w / 4 % 2, w / 2 % 2, w % 2]

/-- **A four-bit occurrence is two overlapping triple occurrences.** -/
theorem occurs_split {y : ℝ} {w n : ℕ} (h : OccursAt 2 y (word4 w) n) :
    OccursAt 2 y (word3 (w / 2)) n ∧ OccursAt 2 y (word3 (w % 8)) (n + 1) := by
  have h0 := h 0 (by simp [word4])
  have h1 := h 1 (by simp [word4])
  have h2 := h 2 (by simp [word4])
  have h3 := h 3 (by simp [word4])
  simp only [word4, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2 h3
  constructor
  · intro j hj
    simp only [word3, List.length_cons, List.length_nil] at hj
    interval_cases j
    · simp only [word3, List.getElem_cons_zero]; rw [h0]; omega
    · simp only [word3, List.getElem_cons_succ, List.getElem_cons_zero]; rw [h1]; omega
    · simp only [word3, List.getElem_cons_succ, List.getElem_cons_zero]; rw [h2]
  · intro j hj
    simp only [word3, List.length_cons, List.length_nil] at hj
    interval_cases j
    · simp only [word3, List.getElem_cons_zero]
      rw [show n + 1 + 0 = n + 1 by omega, h1]; omega
    · simp only [word3, List.getElem_cons_succ, List.getElem_cons_zero]
      rw [show n + 1 + 1 = n + 2 by omega, h2]; omega
    · simp only [word3, List.getElem_cons_succ, List.getElem_cons_zero]
      rw [show n + 1 + 2 = n + 3 by omega, h3]; omega

/-! ## The edge predicate -/

/-- The edge `c → d` cannot carry the four-bit word `w` in any of `x, 3x, 5x`. -/
def edgeOK (w c d : ℕ) : Bool :=
  !(code 1 c == w / 2 && code 1 d == w % 8) && !(code 3 c == w / 2 && code 3 d == w % 8) &&
    !(code 5 c == w / 2 && code 5 d == w % 8)

/-- The edge `c → d` is safe for every word of `ws`. -/
def edgesOK (ws : List ℕ) (c d : ℕ) : Bool := ws.all fun w => edgeOK w c d

/-- A safe edge shows none of the three streams' four-bit word `w` at `n`. -/
theorem not_occurs_of_edge {x : ℝ} {n w : ℕ} (hw : w < 16)
    (h : edgeOK w (cell x n) (cell x (n + 1)) = true) :
    ¬ OccursAt 2 x (word4 w) n ∧ ¬ OccursAt 2 (3 * x) (word4 w) n ∧
      ¬ OccursAt 2 (5 * x) (word4 w) n := by
  unfold edgeOK at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne,
    ne_eq] at h
  have hw2 : w / 2 < 8 := by omega
  have hw8 : w % 8 < 8 := by omega
  have key : ∀ m : ℕ, (m = 1 ∨ m = 3 ∨ m = 5) → OccursAt 2 ((m : ℝ) * x) (word4 w) n →
      code m (cell x n) = w / 2 ∧ code m (cell x (n + 1)) = w % 8 := by
    intro m hm ho
    obtain ⟨o1, o2⟩ := occurs_split ho
    exact ⟨word3_unique (code_lt _ _) hw2 (occurs_code hm x n) o1,
      word3_unique (code_lt _ _) hw8 (occurs_code hm x (n + 1)) o2⟩
  refine ⟨fun ho => ?_, fun ho => ?_, fun ho => ?_⟩
  · obtain ⟨a, b⟩ := key 1 (Or.inl rfl) (by simpa using ho)
    rcases h.1.1 with h' | h' <;> exact h' (by assumption)
  · obtain ⟨a, b⟩ := key 3 (Or.inr (Or.inl rfl)) (by exact_mod_cast ho)
    rcases h.1.2 with h' | h' <;> exact h' (by assumption)
  · obtain ⟨a, b⟩ := key 5 (Or.inr (Or.inr rfl)) (by exact_mod_cast ho)
    rcases h.2 with h' | h' <;> exact h' (by assumption)

/-! ## Escape from two loops under an edge predicate -/

/-- `U` is a closed walk at `c` of `L` edges, each safe for `ws`. -/
def loopE (ws : List ℕ) (c U L : ℕ) : Bool :=
  walkL c U L L == c && (List.range L).all fun r => edgesOK ws (walkL c U L r) (walkL c U L (r + 1))

theorem loopE_spec {ws : List ℕ} {c U L : ℕ} (h : loopE ws c U L = true) :
    walkL c U L L = c ∧ ∀ r < L, edgesOK ws (walkL c U L r) (walkL c U L (r + 1)) = true := by
  unfold loopE at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  exact ⟨h.1, fun r hr => h.2 r hr⟩

/-- **Escape from two loop blocks, edge version**: blocks `U'` at the powers of two and `U`
elsewhere give an irrational `x` all of whose cell-path edges are safe for `ws`. -/
theorem escape_of_edges {ws : List ℕ} {c L U U' : ℕ} (hc : c < 120) (hL : 1 ≤ L)
    (hne : U ≠ U') (hU : U + 2 ≤ 2 ^ L) (hU' : U' + 2 ≤ 2 ^ L)
    (cU : loopE ws c U L = true) (cU' : loopE ws c U' L = true) :
    ∃ x : ℝ, Irrational x ∧ ∀ n, edgesOK ws (cell x n) (cell x (n + 1)) = true := by
  set B : ℕ → ℕ := FiveBitEscape.blk U U' with hBdef
  have hB : ∀ k, B k + 2 ≤ 2 ^ L := fun k => by
    rcases FiveBitEscape.blk_cases U U' k with h | h <;> rw [hBdef, h] <;> omega
  have hcB : ∀ k, loopE ws c (B k) L = true := fun k => by
    rcases FiveBitEscape.blk_cases U U' k with h | h <;> rw [hBdef, h] <;> assumption
  set t := blockReal L B
  have ht0 : 0 ≤ t := blockReal_nonneg
  have ht1 : t < 1 := blockReal_lt_one hL hB
  have hirr : Irrational t := by
    by_contra hx
    obtain ⟨n₀, q, hq, hper⟩ := digit_period_of_rational hx
    obtain ⟨j, hj', hj1, hj2⟩ := pow2_not_periodic n₀ q hq
    have hblk : B (j + q) = B j := by
      apply word_eq_of_bits (p := L) (by have := hB (j + q); omega) (by have := hB j; omega)
      intro r hr
      rw [← dg_blockReal hL hB _ r hr, ← dg_blockReal hL hB _ r hr]
      have := digit_period_iter hper L (L * j + r - n₀)
      have hpj : n₀ ≤ L * j + r := by nlinarith
      rw [show L * j + r - n₀ + n₀ = L * j + r by omega,
        show L * j + r + q * L = L * (j + q) + r by ring] at this
      exact this
    simp only [hBdef, FiveBitEscape.blk, if_pos hj1, if_neg hj2] at hblk
    exact hne hblk
  have hdig : ∀ k r, r < L → dg t (L * k + r) = bitL L (B k) r := by
    intro k r hr
    rw [dg_blockReal hL hB k r hr]; rfl
  have hwalk : ∀ k, (∀ r, r ≤ L → path c t (L * k + r) = walkL c (B k) L r) ∧
      path c t (L * k) = c := by
    intro k
    induction k with
    | zero =>
      have h0 : path c t 0 = c := rfl
      refine ⟨fun r hr => ?_, by simpa using h0⟩
      induction r with
      | zero => show path c t (L * 0 + 0) = c; simpa using h0
      | succ r ihr =>
        show (2 * path c t (L * 0 + r) + dg t (L * 0 + r)) % 120 =
          (2 * walkL c (B 0) L r + bitL L (B 0) r) % 120
        rw [ihr (by omega), hdig 0 r (by omega)]
    | succ k ih =>
      have hstart : path c t (L * (k + 1)) = c := by
        have := ih.1 L le_rfl
        rw [show L * k + L = L * (k + 1) by ring] at this
        rw [this]
        exact (loopE_spec (hcB k)).1
      refine ⟨fun r hr => ?_, hstart⟩
      induction r with
      | zero => show path c t (L * (k + 1) + 0) = c; simpa using hstart
      | succ r ihr =>
        show (2 * path c t (L * (k + 1) + r) + dg t (L * (k + 1) + r)) % 120 =
          (2 * walkL c (B (k + 1)) L r + bitL L (B (k + 1)) r) % 120
        rw [ihr (by omega), hdig (k + 1) r (by omega)]
  refine ⟨(c + t) / 120, ?_, fun n => ?_⟩
  · have h1 : Irrational ((c : ℝ) + t) := by
      simpa [add_comm] using hirr.add_natCast c
    simpa using h1.div_natCast (m := 120) (by norm_num)
  · rw [cell_eq_path hc ht0 ht1 n, cell_eq_path hc ht0 ht1 (n + 1)]
    have hr : n % L < L := Nat.mod_lt n (by omega)
    have hn : n = L * (n / L) + n % L := (Nat.div_add_mod n L).symm
    have hn1 : n + 1 = L * (n / L) + (n % L + 1) := by omega
    rw [hn1, hn, (hwalk (n / L)).1 (n % L) (by omega), ← hn, (hwalk (n / L)).1 (n % L + 1) hr]
    exact (loopE_spec (hcB (n / L))).2 (n % L) hr

/-! ## The four controls -/

/-- Controls `((c, L, U, U'), words)`. -/
def controls : List ((ℕ × ℕ × ℕ × ℕ) × List ℕ) := [
  ((51, 9, 99, 219), [5, 12]),
  ((17, 9, 73, 313), [3, 10]),
  ((119, 8, 15, 135), [0, 1, 2, 4, 6, 8]),
  ((0, 7, 0, 120), [7, 9, 11, 13, 14, 15])]

/-- One control checks. -/
def controlOK (e : (ℕ × ℕ × ℕ × ℕ) × List ℕ) : Bool :=
  decide (e.1.1 < 120 ∧ 1 ≤ e.1.2.1 ∧ e.1.2.2.1 ≠ e.1.2.2.2 ∧ e.1.2.2.1 + 2 ≤ 2 ^ e.1.2.1 ∧
    e.1.2.2.2 + 2 ≤ 2 ^ e.1.2.1 ∧ ∀ w ∈ e.2, w < 16) &&
    loopE e.2 e.1.1 e.1.2.2.1 e.1.2.1 && loopE e.2 e.1.1 e.1.2.2.2 e.1.2.1

theorem controls_ok : controls.all controlOK = true := by decide +kernel

/-- The four lists cover all sixteen four-bit words. -/
theorem controls_cover : ∀ w < 16, ∃ i : Fin 4, w ∈ (controls.get ⟨i, by simp [controls]⟩).2 := by
  decide +kernel

/-- **Each control is an irrational avoiding its listed words everywhere in all three streams.** -/
theorem control_escape {e : (ℕ × ℕ × ℕ × ℕ) × List ℕ} (he : e ∈ controls) :
    ∃ x : ℝ, Irrational x ∧ ∀ w ∈ e.2, ∀ n, ¬ OccursAt 2 x (word4 w) n ∧
      ¬ OccursAt 2 (3 * x) (word4 w) n ∧ ¬ OccursAt 2 (5 * x) (word4 w) n := by
  have h := List.all_eq_true.1 controls_ok e he
  unfold controlOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hc, hL, hne, hU, hU', hws⟩, cU⟩, cU'⟩ := h
  obtain ⟨x, hx, hall⟩ := escape_of_edges hc hL hne hU hU' cU cU'
  refine ⟨x, hx, fun w hw n => not_occurs_of_edge (hws w hw) ?_⟩
  exact List.all_eq_true.1 (hall n) w hw

/-! ## All widths `≥ 4` -/

/-- An occurrence of `W` gives an occurrence of any prefix. -/
theorem occurs_take {y : ℝ} {W : List ℕ} {n : ℕ} (k : ℕ) (h : OccursAt 2 y W n) :
    OccursAt 2 y (W.take k) n := by
  intro j hj
  rw [List.getElem_take]
  exact h j (by simp at hj; omega)

/-- The four-bit prefix of a binary word of length `≥ 4` is `word4` of its value. -/
theorem take_four {W : List ℕ} (hW : 4 ≤ W.length) (hd : ∀ d ∈ W, d < 2) :
    W.take 4 = word4 (8 * W[0] + 4 * W[1] + 2 * W[2] + W[3]) := by
  have b0 := hd _ (List.getElem_mem (show 0 < W.length by omega))
  have b1 := hd _ (List.getElem_mem (show 1 < W.length by omega))
  have b2 := hd _ (List.getElem_mem (show 2 < W.length by omega))
  have b3 := hd _ (List.getElem_mem (show 3 < W.length by omega))
  apply List.ext_getElem
  · simp [word4]; omega
  · intro j hj _
    simp only [List.length_take] at hj
    rw [List.getElem_take]
    have hj4 : j < 4 := by omega
    interval_cases j <;> simp [word4] <;> omega

/-- **Four irrationals witness every word of width `≥ 4`**: there are four irrationals such that
every binary word `W` of length `≥ 4` is missing, at every position, from all three of
`xᵢ, 3xᵢ, 5xᵢ` for one `i`. -/
theorem four_witnesses : ∃ xs : Fin 4 → ℝ, (∀ i, Irrational (xs i)) ∧
    ∀ W : List ℕ, 4 ≤ W.length → (∀ d ∈ W, d < 2) → ∃ i, ∀ n,
      ¬ OccursAt 2 (xs i) W n ∧ ¬ OccursAt 2 (3 * xs i) W n ∧ ¬ OccursAt 2 (5 * xs i) W n := by
  have hE : ∀ i : Fin 4, ∃ x : ℝ, Irrational x ∧
      ∀ w ∈ (controls.get ⟨i, by simp [controls]⟩).2, ∀ n, ¬ OccursAt 2 x (word4 w) n ∧
        ¬ OccursAt 2 (3 * x) (word4 w) n ∧ ¬ OccursAt 2 (5 * x) (word4 w) n :=
    fun i => control_escape (List.get_mem _ _)
  choose xs hirr havoid using hE
  refine ⟨xs, hirr, fun W hW hd => ?_⟩
  set w := 8 * W[0] + 4 * W[1] + 2 * W[2] + W[3] with hwdef
  have hw16 : w < 16 := by
    have b0 := hd _ (List.getElem_mem (show 0 < W.length by omega))
    have b1 := hd _ (List.getElem_mem (show 1 < W.length by omega))
    have b2 := hd _ (List.getElem_mem (show 2 < W.length by omega))
    have b3 := hd _ (List.getElem_mem (show 3 < W.length by omega))
    omega
  obtain ⟨i, hi⟩ := controls_cover w hw16
  have ht := take_four hW hd
  refine ⟨i, fun n => ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩⟩
  · have := occurs_take 4 h; rw [ht] at this; exact (havoid i w hi n).1 this
  · have := occurs_take 4 h; rw [ht] at this; exact (havoid i w hi n).2.1 this
  · have := occurs_take 4 h; rw [ht] at this; exact (havoid i w hi n).2.2 this

/-- **No word of width `≥ 4` is forced**: for every binary `W` of length `≥ 4` some irrational
`x` shows `W` in none of `x, 3x, 5x`, at any position. -/
theorem not_forced (W : List ℕ) (hW : 4 ≤ W.length) (hd : ∀ d ∈ W, d < 2) :
    ¬ ∀ x : ℝ, Irrational x → ∃ n, OccursAt 2 x W n ∨ OccursAt 2 (3 * x) W n ∨
      OccursAt 2 (5 * x) W n := by
  intro H
  obtain ⟨xs, hirr, hav⟩ := four_witnesses
  obtain ⟨i, hi⟩ := hav W hW hd
  obtain ⟨n, hn⟩ := H (xs i) (hirr i)
  rcases hn with h | h | h
  · exact (hi n).1 h
  · exact (hi n).2.1 h
  · exact (hi n).2.2 h

/-- Teeth: a wrong control (word `0` added to the first list) fails the check. -/
theorem control_teeth : controlOK ((51, 9, 99, 219), [0, 5, 12]) = false := by decide +kernel

end NormalNumbers.SqrtTwoRoutes.FourBitWords
