/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FourCounts
import NormalNumbers.SqrtTwoRoutes.UniversalIrrational

/-!
# Each of the four counts is needed, even for irrational `x`

`FourCounts.member_of_four` uses four counts: ones of `x`, ones of `3x`, adjacent changes of
`x`, adjacent changes of `5x`.  For each one, here is an IRRATIONAL `x` whose other three counts
are within `N/27` of `N/2` at arbitrarily large `N` (every multiple of the block length), while
no member of `x, 3x, 5x` has all eight triples recurrent (`each_needed`).

Blocks (`FourCountControls`): `U = A^r D` and
`V = D A^r`, two distinct closed walks of the same length `p` from a start cell `j₀` of the
120-cell grid; `x = (j₀ + blockReal p (sel IsPow2 U V)) / 120` follows them cell by cell
(`UniversalIrrational.cell_eq_path`, `walk_blocks`), and is irrational by
`PowThreeCells.sel_irrational_p`.  Each of `x, 3x, 5x` misses a triple at every visited cell
(`not_member`, via `occurs_code`, `word3_unique`).  The two blocks have equal sums of the three
retained columns, each with `27 |S| ≤ 2p` (`dropOK`, kernel), so at `N = p K` each retained
centered count is `K S` (`block_sum`).  Data `experiments/trio_components/four_drops_emit.py`.

Lengths `p = 47, 94, 19, 30` for dropping ones of `x`, ones of `3x`, changes of `x`, changes of
`5x`.  Nothing about `√2`.
-/

namespace NormalNumbers.SqrtTwoRoutes.FourDrops

open NormalNumbers TriplePin OnesTransfer DepthOneKeys TrioMaximalComponents UniversalEscapeWord
  PeriodicSound DiophantineControl PowThreeCells FourCounts

/-- The four columns. -/
def col : ℕ → ℕ → ℤ
  | 0 => c1
  | 1 => c2
  | 2 => c3
  | _ => c4

/-- The four statistics of `member_of_four`. -/
def Ok (j : ℕ) (x : ℝ) (N : ℕ) : Prop :=
  match j with
  | 0 => |(onesCount x N : ℝ) - N / 2| ≤ N / 27
  | 1 => |(onesCount (3 * x) N : ℝ) - N / 2| ≤ N / 27
  | 2 => |(changes x N : ℝ) - N / 2| ≤ N / 27
  | _ => |(changes (5 * x) N : ℝ) - N / 2| ≤ N / 27

/-- One drop witness: dropped index, start cell, block length, two blocks, absent triples. -/
structure Drop where
  d : ℕ
  j₀ : ℕ
  p : ℕ
  U : ℕ
  V : ℕ
  t1 : ℕ
  t3 : ℕ
  t5 : ℕ

/-- The sum of column `j` along the walk of block `W`. -/
def bsum (j₀ p W j : ℕ) : ℤ := ((List.range p).map fun r => col j (walkQ 120 j₀ p W r)).sum

/-- The walk avoids the three triples. -/
def avoids (e : Drop) (W : ℕ) : Bool :=
  (List.range e.p).all fun r => code 1 (walkQ 120 e.j₀ e.p W r) != e.t1 &&
    code 3 (walkQ 120 e.j₀ e.p W r) != e.t3 && code 5 (walkQ 120 e.j₀ e.p W r) != e.t5

/-- The witness checks. -/
def dropOK (e : Drop) : Bool :=
  decide (e.j₀ < 120) && decide (1 ≤ e.p) && e.U != e.V && decide (e.U + 2 ≤ 2 ^ e.p) &&
    decide (e.V + 2 ≤ 2 ^ e.p) && walkQ 120 e.j₀ e.p e.U e.p == e.j₀ &&
    walkQ 120 e.j₀ e.p e.V e.p == e.j₀ && decide (e.t1 < 8) && decide (e.t3 < 8) &&
    decide (e.t5 < 8) && avoids e e.U && avoids e e.V &&
    (List.range 4).all fun j => j == e.d || (bsum e.j₀ e.p e.U j == bsum e.j₀ e.p e.V j &&
      decide (27 * |bsum e.j₀ e.p e.U j| ≤ 2 * e.p))

/-- The four witnesses, in drop order. -/
def drops : List Drop := [
  ⟨0, 2, 47, 49672054713706, 116936295471706, 7, 5, 5⟩,
  ⟨1, 3, 94, 4229793752907337318309487691, 11232387956162133635420075691, 2, 7, 5⟩,
  ⟨2, 6, 19, 34638, 319758, 2, 0, 7⟩,
  ⟨3, 48, 30, 576, 603979776, 0, 0, 2⟩]

theorem drops_ok : drops.map Drop.d = [0, 1, 2, 3] ∧ drops.all dropOK = true := by
  decide +kernel

/-- **Teeth**: in each witness the dropped statistic is outside `N/27` per block. -/
theorem teeth : drops.all (fun e => decide (2 * e.p < 27 * |bsum e.j₀ e.p e.U e.d|)) = true := by
  decide +kernel

/-! ## The realization -/

theorem list_sum_range (f : ℕ → ℤ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ r ∈ Finset.range n, f r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]
    simp

theorem bsum_eq (j₀ p W j : ℕ) :
    bsum j₀ p W j = ∑ r ∈ Finset.range p, col j (walkQ 120 j₀ p W r) := list_sum_range _ p

/-- A triple absent from every cell is not recurrent. -/
theorem not_rec {m : ℕ} (hm : m = 1 ∨ m = 3 ∨ m = 5) {x : ℝ} {t : ℕ} (ht : t < 8)
    (hc : ∀ n, code m (cell x n) ≠ t) : ¬ Rec3 ((m : ℝ) * x) t := by
  intro h
  obtain ⟨n, -, ho⟩ := h 0
  exact hc n (word3_unique (code_lt m _) ht (occurs_code hm x n) ho)

theorem witness (e : Drop) (h : dropOK e = true) : ∃ x : ℝ, Irrational x ∧
    ¬ ((∀ t < 8, Rec3 x t) ∨ (∀ t < 8, Rec3 (3 * x) t) ∨ ∀ t < 8, Rec3 (5 * x) t) ∧
    ∀ L : ℕ, ∃ N ≥ L, ∀ j < 4, j ≠ e.d → Ok j x N := by
  simp only [dropOK, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq,
    List.all_eq_true, List.mem_range, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hj, hp⟩, hne⟩, hU⟩, hV⟩, hwU⟩, hwV⟩, h1⟩, h3⟩, h5⟩, aU⟩, aV⟩, hs⟩ := h
  set B : ℕ → ℕ := sel IsPow2 e.U e.V with hBdef
  have hB : ∀ k, B k + 2 ≤ 2 ^ e.p := fun k => by
    rcases sel_cases IsPow2 e.U e.V k with h | h <;> rw [hBdef, h] <;> omega
  have hBc : ∀ k, B k = e.U ∨ B k = e.V := fun k => sel_cases IsPow2 e.U e.V k
  -- the walks close
  have hclose : ∀ k, walkQ 120 e.j₀ e.p (B k) e.p = e.j₀ := fun k => by
    rcases hBc k with h | h <;> rw [h] <;> assumption
  set t := blockReal e.p B
  have ht0 : 0 ≤ t := blockReal_nonneg
  have ht1 : t < 1 := blockReal_lt_one hp hB
  have hirr : Irrational t := sel_irrational_p hp pow2_aperiodic hne hU hV
  set x : ℝ := (e.j₀ + t) / 120
  -- the cell path is the block walks
  have hwalk : ∀ k, (∀ r, r ≤ e.p → pathQ 120 e.j₀ t (e.p * k + r) = walkQ 120 e.j₀ e.p (B k) r)
      ∧ pathQ 120 e.j₀ t (e.p * k) = e.j₀ := by
    have hdig : ∀ k r, r < e.p → dg t (e.p * k + r) = bitP e.p (B k) r := by
      intro k r hr
      rw [dg_blockReal hp hB k r hr]; rfl
    intro k
    induction k with
    | zero =>
      have h0 : pathQ 120 e.j₀ t 0 = e.j₀ := rfl
      refine ⟨fun r hr => ?_, h0⟩
      induction r with
      | zero => show pathQ 120 e.j₀ t (e.p * 0 + 0) = e.j₀; simpa using h0
      | succ r ihr =>
        show stepQ 120 (pathQ 120 e.j₀ t (e.p * 0 + r)) (dg t (e.p * 0 + r)) =
          stepQ 120 (walkQ 120 e.j₀ e.p (B 0) r) _
        rw [ihr (by omega), hdig 0 r (by omega)]
    | succ k ih =>
      have hstart : pathQ 120 e.j₀ t (e.p * (k + 1)) = e.j₀ := by
        have := ih.1 e.p le_rfl
        rw [show e.p * k + e.p = e.p * (k + 1) by ring] at this
        rw [this]
        exact hclose k
      refine ⟨fun r hr => ?_, hstart⟩
      induction r with
      | zero => show pathQ 120 e.j₀ t (e.p * (k + 1) + 0) = e.j₀; simpa using hstart
      | succ r ihr =>
        show stepQ 120 (pathQ 120 e.j₀ t (e.p * (k + 1) + r)) (dg t (e.p * (k + 1) + r))
          = stepQ 120 (walkQ 120 e.j₀ e.p (B (k + 1)) r) _
        rw [ihr (by omega), hdig (k + 1) r (by omega)]
  have hcell : ∀ n, cell x n = walkQ 120 e.j₀ e.p (B (n / e.p)) (n % e.p) := fun n => by
    rw [UniversalIrrational.cell_eq_path hj ht0 ht1]
    conv_lhs => rw [(Nat.div_add_mod n e.p).symm]
    exact (hwalk (n / e.p)).1 (n % e.p) (Nat.mod_lt _ (by omega)).le
  have havoid : ∀ n, code 1 (cell x n) ≠ e.t1 ∧ code 3 (cell x n) ≠ e.t3 ∧
      code 5 (cell x n) ≠ e.t5 := fun n => by
    rw [hcell n]
    have hr := Nat.mod_lt n (show 0 < e.p by omega)
    rcases hBc (n / e.p) with h | h <;> rw [h]
    · have := List.all_eq_true.mp aU (n % e.p) (List.mem_range.mpr hr)
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at this
      exact ⟨this.1.1, this.1.2, this.2⟩
    · have := List.all_eq_true.mp aV (n % e.p) (List.mem_range.mpr hr)
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at this
      exact ⟨this.1.1, this.1.2, this.2⟩
  refine ⟨x, ?_, ?_, ?_⟩
  · have h1 : Irrational ((e.j₀ : ℝ) + t) := by simpa [add_comm] using hirr.add_natCast e.j₀
    simpa using h1.div_natCast (m := 120) (by norm_num)
  · rintro (hm | hm | hm)
    · have := not_rec (m := 1) (Or.inl rfl) h1 (fun n => (havoid n).1)
      rw [Nat.cast_one, one_mul] at this
      exact this (hm _ h1)
    · have := not_rec (m := 3) (Or.inr (Or.inl rfl)) h3 (fun n => (havoid n).2.1)
      push_cast at this
      exact this (hm _ h3)
    · have := not_rec (m := 5) (Or.inr (Or.inr rfl)) h5 (fun n => (havoid n).2.2)
      push_cast at this
      exact this (hm _ h5)
  · -- block sums
    have block (j : ℕ) (hj4 : j < 4) (hjd : j ≠ e.d) (K : ℕ) :
        ∑ n ∈ Finset.range (e.p * K), col j (cell x n) = K * bsum e.j₀ e.p e.U j := by
      have hsj := hs j hj4
      simp only [hjd, false_or] at hsj
      induction K with
      | zero => simp
      | succ K ih =>
        rw [show e.p * (K + 1) = e.p * K + e.p by ring, Finset.sum_range_add, ih]
        have hk : ∑ r ∈ Finset.range e.p, col j (cell x (e.p * K + r)) =
            bsum e.j₀ e.p e.U j := by
          rw [bsum_eq]
          have hblk : ∑ r ∈ Finset.range e.p, col j (cell x (e.p * K + r)) =
              ∑ r ∈ Finset.range e.p, col j (walkQ 120 e.j₀ e.p (B K) r) := by
            refine Finset.sum_congr rfl fun r hr => ?_
            rw [UniversalIrrational.cell_eq_path hj ht0 ht1,
              (hwalk K).1 r (Finset.mem_range.mp hr).le]
          rw [hblk]
          rcases hBc K with h | h <;> rw [h]
          rw [← bsum_eq, ← bsum_eq, hsj.1]
        rw [hk]
        push_cast
        ring
    intro L
    refine ⟨e.p * L, by nlinarith, fun j hj hjd => ?_⟩
    have hsj := hs j hj
    simp only [hjd, false_or] at hsj
    have hb := block j hj hjd L
    set S := bsum e.j₀ e.p e.U j
    have key (c : ℕ) (hc : 2 * (c : ℤ) - ↑(e.p * L) = L * S) :
        |(c : ℝ) - ↑(e.p * L) / 2| ≤ ↑(e.p * L) / 27 := by
      have hc' : 2 * (c : ℝ) - ↑(e.p * L) = L * S := by exact_mod_cast hc
      have hS : 27 * |(S : ℝ)| ≤ 2 * e.p := by exact_mod_cast hsj.2
      have hL : (0 : ℝ) ≤ L := by positivity
      have e2 : (c : ℝ) - ↑(e.p * L) / 2 = L * S / 2 := by linarith
      rw [e2, abs_div, abs_mul, abs_of_nonneg hL, abs_two]
      push_cast
      rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
      nlinarith [abs_nonneg (S : ℝ)]
    interval_cases j
    · apply key
      rw [← hb]
      have := col_one (m := 1) (Or.inl rfl) x (e.p * L)
      rw [Nat.cast_one, one_mul] at this
      rw [← this]; rfl
    · apply key
      rw [← hb]
      have := col_one (m := 3) (Or.inr (Or.inl rfl)) x (e.p * L)
      simp only [Nat.cast_ofNat] at this
      rw [← this]; rfl
    · apply key
      rw [← hb]
      have := col_pair (m := 1) (Or.inl rfl) x (e.p * L)
      rw [Nat.cast_one, one_mul] at this
      rw [← this]; rfl
    · apply key
      rw [← hb]
      have := col_pair (m := 5) (Or.inr (Or.inr rfl)) x (e.p * L)
      simp only [Nat.cast_ofNat] at this
      rw [← this]; rfl

/-- **Each of the four counts is needed**: for each `d < 4` an irrational `x` meets the other
three counts within `N/27` at arbitrarily large `N`, with no fully recurrent trio member. -/
theorem each_needed (d : ℕ) (hd : d < 4) : ∃ x : ℝ, Irrational x ∧
    ¬ ((∀ t < 8, Rec3 x t) ∨ (∀ t < 8, Rec3 (3 * x) t) ∨ ∀ t < 8, Rec3 (5 * x) t) ∧
    ∀ L : ℕ, ∃ N ≥ L, ∀ j < 4, j ≠ d → Ok j x N := by
  obtain ⟨hd', hall⟩ := drops_ok
  have hmem : drops[d]'(by simp [drops]; omega) ∈ drops := List.getElem_mem _
  have hdd : (drops[d]'(by simp [drops]; omega)).d = d := by
    interval_cases d <;> rfl
  rw [← hdd]
  exact witness _ (List.all_eq_true.mp hall _ hmem)

end NormalNumbers.SqrtTwoRoutes.FourDrops
