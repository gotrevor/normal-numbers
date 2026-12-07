/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.TripleCountSix
import NormalNumbers.SqrtTwoRoutes.FiveBitEscape
import NormalNumbers.SqrtTwoRoutes.TripleCountSixIffData

/-!
# Six recurrent triples, exactly characterized by six word lists

Read `TripleCountSix.lean`, `TripleCountFive.lean`, `TripleCountSixIffData.lean`.

`TripleCountFive` shows that for an irrational `x`, one of `x, 3x, 5x` has at least five recurrent
binary triples, and that five is sharp.  This file characterizes exactly when six is reached, in
terms of the unscaled binary digits of `x` alone.  Let
* `A = {11, 101, 1001}`, `B = {11, 101, 0000}`, `C = {111, 010, 101, 10001, 00000}`,
* `A', B', C'` their bitwise complements (`sixLists`).

Eventually avoiding `A` means that late gaps between ones are at least four; avoiding `B`, that
they are three or four; avoiding `C`, that one-runs have length exactly two and zero-runs length
two or four.  `six_iff_lists`: for irrational `x`, some `m ∈ {1, 3, 5}` has at least six recurrent
triples in `m x` if and only if every one of the six lists has a word recurring in `x`.

**The cell graph.**  Let `c n = ⌊480 · frac(2^n x)⌋` (`cellQ 480 x n`).  One doubling sends cell
`i` to `2i` or `2i + 1` modulo `480`.  Since `8 · 1 · 60 = 8 · 3 · 20 = 8 · 5 · 12 = 32 · 15 = 480`,
the triples of `x, 3x, 5x` at `n` are exactly `c n / 60, c n / 20, c n / 12 (mod 8)`
(`tv_cell480`), and the five digits of `x` at `n` are those of `c n / 15` (`word_cell`).  A word
of length at most five occurs in `x` at `n` iff it is a prefix of that five-bit word
(`occurs_iff_prefix`).

**Reverse direction** (`six_of_lists`).  If each of `x, 3x, 5x` has at most five recurrent triples,
pad the recurrent triple values to five-element masks (`pad`, `mask_of_pad`).  Late cells then lie
in the allowed set of a reverse certificate dominating the masks (`cover_ok`, `cover_sound`).  The
packed rank is non-increasing along allowed edges, hence eventually constant; a rank `≡ 0 (mod 8)`
makes the orbit eventually deterministic, hence periodic, so `x` is rational; a rank `≡ k + 1`
makes every late five-bit word of `x` avoid list `k` (`path_sound`).

**Forward direction** (`lists_of_six`).  If `x` eventually avoids a list, the late cells lie in the
cells whose five-bit word avoids it.  The forward certificate's rank is eventually constant; an
even rank class has no internal edge, so the eventual rank is odd, and its three label masks have
at most five bits each (`fmasks_ok`).  Every recurrent triple of `m x` shows up as a late label, so
each of `x, 3x, 5x` has at most five recurrent triples (`card_le_of_late`).  Irrationality is not
used in this direction.

The certificates were generated offline by a Python script that is not in the repo; only the
`decide +kernel` checks of `TripleCountSixIffData` are trusted.  Failing controls: `certs_teeth`,
`fcerts_teeth` (the all-zero rank fails every certificate), `pcerts_teeth`, and `c_needed`,
`c'_needed`: for one five-element mask triple each, every checked reverse certificate must use
the tag of `C` (resp. `C'`), since the allowed graph has a branching closed walk (`walk_tag`) whose
cells avoid no other list.  So `C` and `C'` cannot be dropped from the family while keeping this
certificate method; this is a statement about certificates, not a constructed counterexample `x`.

Scope.  Proved, with no hypothesis `Prop`s:
* `six_of_lists`: for irrational `x`, if each list of `sixLists` has a word recurring in `x`, then
  some `m ∈ {1, 3, 5}` has at least six recurrent triples in `m x`.
* `lists_of_six`: for every real `x` and every list `L ∈ sixLists` none of whose words recurs in
  `x`, each of `x, 3x, 5x` has at most five recurrent triples.
* `six_iff_lists`: the equivalence, for irrational `x`.
* `at_most_one_avoided`: an irrational `x` eventually avoids at most one of the six lists (pair
  certificates `pcerts`: the cells avoiding two lists carry no branching strongly connected
  component, so the orbit would be eventually periodic).
* `not_six_iff_unique`: for irrational `x`, none of `x, 3x, 5x` has six recurrent triples iff `x`
  eventually avoids exactly one of the six lists.

Weight.  This is a generic finite criterion: it trades the six-triple question for the three
multiples `x, 3x, 5x` for six recurrence disjunctions about the unscaled digits of `x`.  It does
not decide any of these disjunctions for `√2`, which is the open arithmetic step; nothing is said
about frequencies or waiting times.
-/

namespace NormalNumbers.SqrtTwoRoutes.TripleCountSixIff

open NormalNumbers TriplePin TwoFrequency WindowedBlock PowThreeBridge TripleCountFive
  TripleCountSix

/-! ## Cells, labels and words -/

/-- **Exact triples from level-`480` cells.**  If `8 m k = 480`, the triple of `m y` at `n` is
`c n / k mod 8`. -/
theorem tv_cell480 (y : ℝ) {m k : ℕ} (hmk : 8 * m * k = 480) (n : ℕ) :
    4 * dg ((m : ℝ) * y) n + 2 * dg ((m : ℝ) * y) (n + 1) + dg ((m : ℝ) * y) (n + 2) =
      cellQ 480 y n / k % 8 := by
  have hk : 0 < k := by rcases Nat.eq_zero_or_pos k with h | h <;> [simp [h] at hmk; exact h]
  have h3 := EightFloor.three_bits ((m : ℝ) * y) n
  rw [WindowedBlock.orb_mul, EightFloor.floor_8_fract] at h3
  have hb := cellQ_bounds 480 y n
  set c := cellQ 480 y n
  set t := orb y n
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hmkr : (8 : ℝ) * m * k = 480 := by exact_mod_cast hmk
  have e8 : (8 : ℝ) * ((m : ℝ) * t) = 480 * t / k := by
    rw [eq_div_iff hkr.ne', ← hmkr]; ring
  have hq' := Nat.div_mul_le_self c k
  have hq2' : c + 1 ≤ (c / k + 1) * k := by
    have := Nat.lt_mul_div_succ c hk; rw [mul_comm]; omega
  generalize c / k = q at hq' hq2' ⊢
  have hq : (q : ℝ) * k ≤ c := by exact_mod_cast hq'
  have hq2 : (c : ℝ) + 1 ≤ ((q : ℝ) + 1) * k := by exact_mod_cast hq2'
  push_cast at hb
  have hfl : ⌊8 * ((m : ℝ) * t)⌋ = ((q : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff, e8, le_div_iff₀ hkr, div_lt_iff₀ hkr, Int.cast_natCast]
    constructor <;> nlinarith
  rw [hfl] at h3
  have : ((q % 8 : ℕ) : ℤ) = ((q : ℕ) : ℤ) % 8 := by push_cast; rfl
  omega

theorem tv_one (x : ℝ) (n : ℕ) :
    4 * dg (((1 : ℕ) : ℝ) * x) n + 2 * dg (((1 : ℕ) : ℝ) * x) (n + 1) +
      dg (((1 : ℕ) : ℝ) * x) (n + 2) = l1 (cellQ 480 x n) :=
  tv_cell480 x (m := 1) (k := 60) (by norm_num) n

theorem tv_three (x : ℝ) (n : ℕ) :
    4 * dg (((3 : ℕ) : ℝ) * x) n + 2 * dg (((3 : ℕ) : ℝ) * x) (n + 1) +
      dg (((3 : ℕ) : ℝ) * x) (n + 2) = l3 (cellQ 480 x n) :=
  tv_cell480 x (m := 3) (k := 20) (by norm_num) n

theorem tv_five (x : ℝ) (n : ℕ) :
    4 * dg (((5 : ℕ) : ℝ) * x) n + 2 * dg (((5 : ℕ) : ℝ) * x) (n + 1) +
      dg (((5 : ℕ) : ℝ) * x) (n + 2) = l5 (cellQ 480 x n) :=
  tv_cell480 x (m := 5) (k := 12) (by norm_num) n

/-- The five-bit window `⌊32 · frac(2^n y)⌋` from the level-`480` cell. -/
theorem floor32_cell (y : ℝ) (n : ℕ) : ⌊32 * orb y n⌋ = ((cellQ 480 y n / 15 : ℕ) : ℤ) := by
  have hb := cellQ_bounds 480 y n
  set c := cellQ 480 y n
  set t := orb y n
  have hq' := Nat.div_mul_le_self c 15
  have hq2' : c + 1 ≤ (c / 15 + 1) * 15 := by
    have := Nat.lt_mul_div_succ c (by norm_num : 0 < 15); rw [mul_comm]; omega
  generalize c / 15 = q at hq' hq2' ⊢
  have hq : (q : ℝ) * 15 ≤ c := by exact_mod_cast hq'
  have hq2 : (c : ℝ) + 1 ≤ ((q : ℝ) + 1) * 15 := by exact_mod_cast hq2'
  push_cast at hb
  rw [Int.floor_eq_iff]
  push_cast
  constructor <;> linarith

/-- **The five digits of `y` at `n` are the five-bit word `c n / 15`.** -/
theorem word_cell (y : ℝ) (n : ℕ) :
    dig5 (cellQ 480 y n / 15) =
      [dg y n, dg y (n + 1), dg y (n + 2), dg y (n + 3), dg y (n + 4)] := by
  have key := FiveBitEscape.five_bits y n
  rw [floor32_cell] at key
  have d0 := dg_le y n
  have d1 := dg_le y (n + 1)
  have d2 := dg_le y (n + 2)
  have d3 := dg_le y (n + 3)
  have d4 := dg_le y (n + 4)
  generalize cellQ 480 y n / 15 = v at key ⊢
  unfold dig5
  simp only [List.cons.injEq, and_true]
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

/-- **A word of length at most five occurs at `n` iff it is a prefix of the five-bit word.** -/
theorem occurs_iff_prefix (y : ℝ) {w : List ℕ} (hw : w.length ≤ 5) (n : ℕ) :
    OccursAt 2 y w n ↔ w <+: dig5 (cellQ 480 y n / 15) := by
  rw [word_cell, List.prefix_iff_getElem]
  have key : ∀ j (hj : j < 5),
      [dg y n, dg y (n + 1), dg y (n + 2), dg y (n + 3), dg y (n + 4)][j]'(by simpa using hj) =
        dg y (n + j) := by
    intro j hj
    interval_cases j <;> rfl
  constructor
  · intro h
    refine ⟨by simpa using hw, fun j hj => ?_⟩
    rw [key j (by omega)]
    exact (h j hj).symm
  · rintro ⟨_, h⟩ j hj
    have := h j hj
    rw [key j (by omega)] at this
    exact this.symm

theorem lens : ∀ k < 6, ∀ w ∈ sixLists.getD k [], w.length ≤ 5 := by decide

theorem getD_mem : ∀ k < 6, sixLists.getD k [] ∈ sixLists := by decide

theorem idx_of_mem : ∀ L ∈ sixLists, ∃ k < 6, sixLists.getD k [] = L := by decide

theorem not_occurs_of_avoidsB {y : ℝ} {k n : ℕ} (hk : k < 6)
    (h : avoidsB k (cellQ 480 y n / 15) = true) {w : List ℕ} (hw : w ∈ sixLists.getD k []) :
    ¬ OccursAt 2 y w n := by
  intro ho
  rw [occurs_iff_prefix y (lens k hk w hw)] at ho
  unfold avoidsB at h
  rw [List.all_eq_true] at h
  have := h w hw
  rw [← List.isPrefixOf_iff_prefix] at ho
  rw [ho] at this
  exact absurd this (by decide)

theorem avoidsB_of_not_occurs {y : ℝ} {k n : ℕ} (hk : k < 6)
    (h : ∀ w ∈ sixLists.getD k [], ¬ OccursAt 2 y w n) :
    avoidsB k (cellQ 480 y n / 15) = true := by
  unfold avoidsB
  rw [List.all_eq_true]
  intro w hw
  have := h w hw
  rw [occurs_iff_prefix y (lens k hk w hw), ← List.isPrefixOf_iff_prefix, Bool.not_eq_true] at this
  rw [this]
  rfl

/-- `x` eventually avoids the list `L`: no word of `L` recurs in `x`. -/
def EventuallyAvoids (x : ℝ) (L : List (List ℕ)) : Prop := ∀ w ∈ L, ¬ Recurs x w

/-- Eventual avoidance of list `k`, read on the cells. -/
theorem late_avoids {x : ℝ} {k : ℕ} (hk : k < 6) (hav : ∀ w ∈ sixLists.getD k [], ¬ Recurs x w) :
    ∃ N, ∀ n ≥ N, avoidsB k (cellQ 480 x n / 15) = true := by
  have hN : ∀ w ∈ sixLists.getD k [], ∃ N, ∀ n ≥ N, ¬ OccursAt 2 x w n := by
    intro w hw
    have := hav w hw
    unfold Recurs at this
    push Not at this
    exact this
  choose! Nf hNf using hN
  exact ⟨(sixLists.getD k []).toFinset.sup Nf, fun n hn =>
    avoidsB_of_not_occurs hk (fun w hw => hNf w hw n
      (le_trans (Finset.le_sup (List.mem_toFinset.mpr hw)) hn))⟩

/-! ## Masks -/

theorem subM_bit {s a v : ℕ} (h : subM s a = true) (hv : s.testBit v = true) :
    a.testBit v = true := by
  unfold subM at h
  rw [beq_iff_eq] at h
  rw [← h, Nat.testBit_and] at hv
  exact (Bool.and_eq_true _ _ ▸ hv).2

theorem sub_full : ∀ s ∈ fives, subM s 255 = true := by decide

/-- Every five-element label set is read by a five-bit mask. -/
theorem mask_of_pad : ∀ S ∈ (Finset.range 8).powersetCard 5, ∃ s ∈ fives,
    ∀ v ∈ S, s.testBit v = true := by
  decide +kernel

theorem cover_sound {cs : List (ℕ × ℕ × ℕ × ℕ)} (h : cover cs = true) {s1 s3 s5 : ℕ}
    (h1 : s1 ∈ fives) (h3 : s3 ∈ fives) (h5 : s5 ∈ fives) :
    ∃ c ∈ cs, subM s1 c.1 = true ∧ subM s3 c.2.1 = true ∧ subM s5 c.2.2.1 = true := by
  unfold cover at h
  rw [List.all_eq_true] at h
  have H := h s1 h1
  simp only [Bool.or_eq_true, List.any_eq_true, List.mem_filter, List.all_eq_true,
    Bool.and_eq_true, beq_iff_eq] at H
  rcases H with ⟨c, ⟨hc, hs1⟩, e3, e5⟩ | H
  · refine ⟨c, hc, hs1, ?_, ?_⟩
    · rw [e3]; exact sub_full s3 h3
    · rw [e5]; exact sub_full s5 h5
  rcases H s5 h5 with ⟨c, ⟨⟨hc, hs1⟩, hs5⟩, e3⟩ | H'
  · exact ⟨c, hc, hs1, by rw [e3]; exact sub_full s3 h3, hs5⟩
  obtain ⟨c, ⟨⟨hc, hs1⟩, hs5⟩, hs3⟩ := H' s3 h3
  exact ⟨c, hc, hs1, hs3, hs5⟩

/-- At most five bits in every label mask of every forward certificate. -/
theorem fmasks_ok : ∀ k < 6, ∀ v < 32, ∀ j < 3,
    ((Finset.range 8).filter (fun b => (fmask (fcerts.getD k (0, 0)).2 v j).testBit b = true)).card
      ≤ 5 := by
  decide +kernel

/-! ## Soundness along a cell path -/

theorem nodeOK_spec {a b d r i : ℕ} (h : nodeOK a b d r i = true) (hi : inA a b d i = true) :
    (inA a b d (2 * i % 480) = true → rk r (2 * i % 480) ≤ rk r i) ∧
    (inA a b d ((2 * i + 1) % 480) = true → rk r ((2 * i + 1) % 480) ≤ rk r i) ∧
    (rk r i % 8 = 0 → ¬ (inA a b d (2 * i % 480) = true ∧ inA a b d ((2 * i + 1) % 480) = true ∧
      rk r (2 * i % 480) = rk r i ∧ rk r ((2 * i + 1) % 480) = rk r i)) ∧
    (rk r i % 8 ≠ 0 → rk r i % 8 ≤ 6 ∧ avoidsB (rk r i % 8 - 1) (i / 15) = true) := by
  unfold nodeOK at h
  rw [hi] at h
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
  · rcases h1 with h1 | h1
    · rw [e] at h1; exact absurd h1 (by decide)
    · exact h1
  · rcases h2 with h2 | h2
    · rw [e] at h2; exact absurd h2 (by decide)
    · exact h2
  · rintro ⟨e0, e1, e2, e3⟩
    rw [if_pos e, e0, e1] at h3
    simp [e2, e3] at h3
  · rw [if_neg e] at h3
    simpa using h3

/-- **Reverse path soundness.**  A cell path that eventually stays in the allowed set of a checked
reverse certificate is eventually periodic, or eventually shows only five-bit words avoiding one
of the six lists. -/
theorem path_sound {c : ℕ → ℕ} {a b d r N : ℕ} (hok : certOK (a, b, d, r) = true)
    (hlt : ∀ n, c n < 480)
    (hstep : ∀ n, c (n + 1) = 2 * c n % 480 ∨ c (n + 1) = (2 * c n + 1) % 480)
    (hA : ∀ n ≥ N, inA a b d (c n) = true) :
    (∃ a p, 0 < p ∧ ∀ n ≥ a, c (n + p) = c n) ∨
      ∃ k < 6, ∃ n₀, ∀ n ≥ n₀, avoidsB k (c n / 15) = true := by
  have hnode : ∀ n, nodeOK a b d r (c n) = true := fun n => by
    unfold certOK at hok
    rw [List.all_eq_true] at hok
    exact hok _ (List.mem_range.mpr (hlt n))
  have hspec := fun n (hn : n ≥ N) => nodeOK_spec (hnode n) (hA n hn)
  have hmono : ∀ n ≥ N, rk r (c (n + 1)) ≤ rk r (c n) := by
    intro n hn
    have s := hspec n hn
    have A1 := hA (n + 1) (by omega)
    rcases hstep n with e | e <;> rw [e] at A1 ⊢
    · exact s.1 A1
    · exact s.2.1 A1
  obtain ⟨n₀, hn₀, hconst⟩ := eventually_const (R := fun n => rk r (c n)) hmono
  by_cases h0 : rk r (c n₀) % 8 = 0
  · left
    refine PowThreeCert.eventually_periodic_of_det (q := 480) (N := n₀) (fun n _ => hlt n) ?_
    intro n hn n' hn' he
    by_contra hne
    have s := hspec n (by omega)
    have R0 := hconst n hn
    have A1 := hA (n + 1) (by omega)
    have A2 := hA (n' + 1) (by omega)
    have R1 := hconst (n + 1) (by omega)
    have R2 := hconst (n' + 1) (by omega)
    rw [← R0] at R1 R2
    rw [R0] at s
    have s3 := s.2.2.1 h0
    rw [← R0] at s3
    rcases hstep n with e1 | e1 <;> rcases hstep n' with e2 | e2 <;> rw [← he] at e2
    · exact hne (e1.trans e2.symm)
    · rw [e1] at A1 R1; rw [e2] at A2 R2; exact s3 ⟨A1, A2, R1, R2⟩
    · rw [e1] at A1 R1; rw [e2] at A2 R2; exact s3 ⟨A2, A1, R2, R1⟩
    · exact hne (e1.trans e2.symm)
  · right
    have s0 := (hspec n₀ hn₀).2.2.2 h0
    refine ⟨rk r (c n₀) % 8 - 1, by omega, n₀, fun n hn => ?_⟩
    have s := (hspec n (by omega)).2.2.2
    rw [hconst n hn] at s
    exact (s h0).2

theorem fnodeOK_spec {k r t i : ℕ} (h : fnodeOK k r t i = true) (hi : avoidsB k (i / 15) = true) :
    (avoidsB k (2 * i % 480 / 15) = true → frk r (2 * i % 480) ≤ frk r i) ∧
    (avoidsB k ((2 * i + 1) % 480 / 15) = true → frk r ((2 * i + 1) % 480) ≤ frk r i) ∧
    (frk r i % 2 = 0 →
      (avoidsB k (2 * i % 480 / 15) = true → frk r (2 * i % 480) ≠ frk r i) ∧
      (avoidsB k ((2 * i + 1) % 480 / 15) = true → frk r ((2 * i + 1) % 480) ≠ frk r i)) ∧
    (frk r i % 2 ≠ 0 → (fmask t (frk r i) 0).testBit (l1 i) = true ∧
      (fmask t (frk r i) 1).testBit (l3 i) = true ∧
      (fmask t (frk r i) 2).testBit (l5 i) = true) := by
  unfold fnodeOK at h
  rw [hi] at h
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
  · rcases h1 with h1 | h1
    · rw [e] at h1; exact absurd h1 (by decide)
    · exact h1
  · rcases h2 with h2 | h2
    · rw [e] at h2; exact absurd h2 (by decide)
    · exact h2
  · rw [if_pos e] at h3
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not] at h3
    obtain ⟨h3a, h3b⟩ := h3
    refine ⟨fun ea => ?_, fun eb => ?_⟩
    · rcases h3a with h | h
      · rw [ea] at h; exact absurd h (by decide)
      · exact h
    · rcases h3b with h | h
      · rw [eb] at h; exact absurd h (by decide)
      · exact h
  · rw [if_neg e] at h3
    simpa only [Bool.and_eq_true, and_assoc] using h3

/-- **Forward path soundness.**  A cell path that eventually shows only five-bit words avoiding
list `k` eventually shows only labels in the three masks of a fixed rank class. -/
theorem fpath_sound {c : ℕ → ℕ} {k r t N : ℕ}
    (hok : (List.range 480).all (fnodeOK k r t) = true) (hlt : ∀ n, c n < 480)
    (hstep : ∀ n, c (n + 1) = 2 * c n % 480 ∨ c (n + 1) = (2 * c n + 1) % 480)
    (hA : ∀ n ≥ N, avoidsB k (c n / 15) = true) :
    ∃ n₀, ∃ v < 32, ∀ n ≥ n₀, (fmask t v 0).testBit (l1 (c n)) = true ∧
      (fmask t v 1).testBit (l3 (c n)) = true ∧ (fmask t v 2).testBit (l5 (c n)) = true := by
  have hnode : ∀ n, fnodeOK k r t (c n) = true := fun n => by
    rw [List.all_eq_true] at hok
    exact hok _ (List.mem_range.mpr (hlt n))
  have hspec := fun n (hn : n ≥ N) => fnodeOK_spec (hnode n) (hA n hn)
  have hmono : ∀ n ≥ N, frk r (c (n + 1)) ≤ frk r (c n) := by
    intro n hn
    have s := hspec n hn
    have A1 := hA (n + 1) (by omega)
    rcases hstep n with e | e <;> rw [e] at A1 ⊢
    · exact s.1 A1
    · exact s.2.1 A1
  obtain ⟨n₀, hn₀, hconst⟩ := eventually_const (R := fun n => frk r (c n)) hmono
  have hodd : frk r (c n₀) % 2 ≠ 0 := by
    intro hev
    have s := (hspec n₀ hn₀).2.2.1 hev
    have A1 := hA (n₀ + 1) (by omega)
    have R1 := hconst (n₀ + 1) (by omega)
    rcases hstep n₀ with e | e <;> rw [e] at A1 R1
    · exact s.1 A1 R1
    · exact s.2 A1 R1
  refine ⟨n₀, frk r (c n₀), Nat.mod_lt _ (by norm_num), fun n hn => ?_⟩
  have s := (hspec n (by omega)).2.2.2
  rw [hconst n hn] at s
  exact s hodd

/-! ## Counting recurrent triples -/

theorem val_lt : ∀ w ∈ triples, val w < 8 := by decide

theorem val_inj : ∀ a ∈ triples, ∀ b ∈ triples, val a = val b → a = b := by decide

/-- If every late triple value of `z` lies in a mask with at most five bits, `z` has at most five
recurrent triples. -/
theorem card_le_of_late {z : ℝ} {M : ℕ}
    (hM : ((Finset.range 8).filter (fun b => M.testBit b = true)).card ≤ 5) (n₀ : ℕ)
    (h : ∀ n ≥ n₀, M.testBit (4 * dg z n + 2 * dg z (n + 1) + dg z (n + 2)) = true) :
    (recTriples z).card ≤ 5 := by
  refine le_trans (Finset.card_le_card_of_injOn val (fun w hw => ?_) (fun w1 hw1 w2 hw2 he => ?_))
    hM
  · obtain ⟨hwt, hr⟩ := mem_recTriples.mp hw
    obtain ⟨n, hn, ho⟩ := hr n₀
    have hb := h n hn
    rw [tv_of_occurs hwt ho] at hb
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (val_lt w hwt), hb⟩)
  · exact val_inj w1 (mem_recTriples.mp hw1).1 w2 (mem_recTriples.mp hw2).1 he

/-! ## The main theorems -/

/-- **Reverse direction.**  If `x` is irrational and each of the six lists has a word recurring in
`x`, then one of `x, 3x, 5x` has at least six of the eight binary triples recurring. -/
theorem six_of_lists (x : ℝ) (hx : Irrational x) (h : ∀ L ∈ sixLists, ∃ w ∈ L, Recurs x w) :
    ∃ m ∈ ({1, 3, 5} : Finset ℕ), 6 ≤ (recTriples ((m : ℝ) * x)).card := by
  by_contra hno
  push Not at hno
  have c1 := hno 1 (by simp)
  have c3 := hno 3 (by simp)
  have c5 := hno 5 (by simp)
  obtain ⟨S1, hS1, hV1⟩ := pad (image_val_sub (((1 : ℕ) : ℝ) * x))
    (le_trans Finset.card_image_le (by omega))
  obtain ⟨S3, hS3, hV3⟩ := pad (image_val_sub (((3 : ℕ) : ℝ) * x))
    (le_trans Finset.card_image_le (by omega))
  obtain ⟨S5, hS5, hV5⟩ := pad (image_val_sub (((5 : ℕ) : ℝ) * x))
    (le_trans Finset.card_image_le (by omega))
  obtain ⟨s1, hs1, hb1⟩ := mask_of_pad S1 hS1
  obtain ⟨s3, hs3, hb3⟩ := mask_of_pad S3 hS3
  obtain ⟨s5, hs5, hb5⟩ := mask_of_pad S5 hS5
  obtain ⟨⟨a, b, d, r⟩, hc, ha, hb, hd⟩ := cover_sound cover_ok hs1 hs3 hs5
  obtain ⟨N1, hN1⟩ := late_in (((1 : ℕ) : ℝ) * x)
  obtain ⟨N3, hN3⟩ := late_in (((3 : ℕ) : ℝ) * x)
  obtain ⟨N5, hN5⟩ := late_in (((5 : ℕ) : ℝ) * x)
  have hA : ∀ n ≥ N1 + N3 + N5, inA a b d (cellQ 480 x n) = true := by
    intro n hn
    have i1 := hN1 n (by omega)
    have i3 := hN3 n (by omega)
    have i5 := hN5 n (by omega)
    rw [tv_one] at i1
    rw [tv_three] at i3
    rw [tv_five] at i5
    simp only [inA, Bool.and_eq_true]
    exact ⟨⟨subM_bit ha (hb1 _ (hV1 i1)), subM_bit hb (hb3 _ (hV3 i3))⟩,
      subM_bit hd (hb5 _ (hV5 i5))⟩
  rcases path_sound (certs_ok _ hc) (cellQ_lt (by norm_num) x) (cellQ_step (by norm_num) x) hA
    with ⟨p0, p, hp, hper⟩ | ⟨k, hk, n₀, hav⟩
  · exact not_irrational_of_cell_periodic (by norm_num) hp hper hx
  · obtain ⟨w, hw, hrec⟩ := h _ (getD_mem k hk)
    obtain ⟨n, hn, ho⟩ := hrec n₀
    exact not_occurs_of_avoidsB hk (hav n hn) hw ho

/-- **Forward direction.**  If `x` eventually avoids one of the six lists (no word of it recurs),
then each of `x, 3x, 5x` has at most five recurrent triples.  No irrationality is needed. -/
theorem lists_of_six (x : ℝ) {L : List (List ℕ)} (hL : L ∈ sixLists)
    (hav : ∀ w ∈ L, ¬ Recurs x w) :
    ∀ m ∈ ({1, 3, 5} : Finset ℕ), (recTriples ((m : ℝ) * x)).card ≤ 5 := by
  obtain ⟨k, hk, rfl⟩ := idx_of_mem L hL
  obtain ⟨N, hA⟩ := late_avoids hk hav
  obtain ⟨n₀, v, hv, hlate⟩ := fpath_sound (fcerts_ok k hk) (cellQ_lt (by norm_num) x)
    (cellQ_step (by norm_num) x) hA
  intro m hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl
  · exact card_le_of_late (fmasks_ok k hk v hv 0 (by norm_num)) n₀
      (fun n hn => by rw [tv_one]; exact (hlate n hn).1)
  · exact card_le_of_late (fmasks_ok k hk v hv 1 (by norm_num)) n₀
      (fun n hn => by rw [tv_three]; exact (hlate n hn).2.1)
  · exact card_le_of_late (fmasks_ok k hk v hv 2 (by norm_num)) n₀
      (fun n hn => by rw [tv_five]; exact (hlate n hn).2.2)

/-- **Six recurrent triples, exactly.**  For irrational `x`, some `m ∈ {1, 3, 5}` has at least six
recurrent triples in `m x` iff each of the six lists `A, B, C, A', B', C'` has a word recurring in
`x`. -/
theorem six_iff_lists (x : ℝ) (hx : Irrational x) :
    (∃ m ∈ ({1, 3, 5} : Finset ℕ), 6 ≤ (recTriples ((m : ℝ) * x)).card) ↔
      ∀ L ∈ sixLists, ∃ w ∈ L, Recurs x w := by
  refine ⟨fun ⟨m, hm, h6⟩ L hL => ?_, six_of_lists x hx⟩
  by_contra hno
  push Not at hno
  have := lists_of_six x hL hno m hm
  omega

/-! ## At most one list is avoided -/

/-- **Pair path soundness.**  A cell path that eventually shows only five-bit words avoiding both
lists of a checked pair certificate is eventually periodic. -/
theorem ppath_sound {c : ℕ → ℕ} {k k' r N : ℕ}
    (hok : (List.range 480).all (pnodeOK k k' r) = true) (hlt : ∀ n, c n < 480)
    (hstep : ∀ n, c (n + 1) = 2 * c n % 480 ∨ c (n + 1) = (2 * c n + 1) % 480)
    (hA : ∀ n ≥ N, pal k k' (c n) = true) :
    ∃ a p, 0 < p ∧ ∀ n ≥ a, c (n + p) = c n := by
  have hnode : ∀ n ≥ N, pnodeOK k k' r (c n) = true := fun n _ => by
    rw [List.all_eq_true] at hok
    exact hok _ (List.mem_range.mpr (hlt n))
  have hspec : ∀ n ≥ N,
      (pal k k' (2 * c n % 480) = true → prk r (2 * c n % 480) ≤ prk r (c n)) ∧
      (pal k k' ((2 * c n + 1) % 480) = true → prk r ((2 * c n + 1) % 480) ≤ prk r (c n)) ∧
      ¬ (pal k k' (2 * c n % 480) = true ∧ pal k k' ((2 * c n + 1) % 480) = true ∧
        prk r (2 * c n % 480) = prk r (c n) ∧ prk r ((2 * c n + 1) % 480) = prk r (c n)) := by
    intro n hn
    have h := hnode n hn
    unfold pnodeOK at h
    rw [hA n hn] at h
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine ⟨fun e => ?_, fun e => ?_, ?_⟩
    · rcases h1 with h1 | h1
      · rw [e] at h1; exact absurd h1 (by decide)
      · exact h1
    · rcases h2 with h2 | h2
      · rw [e] at h2; exact absurd h2 (by decide)
      · exact h2
    · rintro ⟨e0, e1, e2, e3⟩
      rw [e0, e1] at h3
      simp [e2, e3] at h3
  have hmono : ∀ n ≥ N, prk r (c (n + 1)) ≤ prk r (c n) := by
    intro n hn
    have s := hspec n hn
    have A1 := hA (n + 1) (by omega)
    rcases hstep n with e | e <;> rw [e] at A1 ⊢
    · exact s.1 A1
    · exact s.2.1 A1
  obtain ⟨n₀, hn₀, hconst⟩ := eventually_const (R := fun n => prk r (c n)) hmono
  refine PowThreeCert.eventually_periodic_of_det (q := 480) (N := n₀) (fun n _ => hlt n) ?_
  intro n hn n' hn' he
  by_contra hne
  have s3 := (hspec n (by omega)).2.2
  have R0 := hconst n hn
  have A1 := hA (n + 1) (by omega)
  have A2 := hA (n' + 1) (by omega)
  have R1 := hconst (n + 1) (by omega)
  have R2 := hconst (n' + 1) (by omega)
  rw [← R0] at R1 R2
  rcases hstep n with e1 | e1 <;> rcases hstep n' with e2 | e2 <;> rw [← he] at e2
  · exact hne (e1.trans e2.symm)
  · rw [e1] at A1 R1; rw [e2] at A2 R2; exact s3 ⟨A1, A2, R1, R2⟩
  · rw [e1] at A1 R1; rw [e2] at A2 R2; exact s3 ⟨A2, A1, R2, R1⟩
  · exact hne (e1.trans e2.symm)

theorem not_both_lt {x : ℝ} (hx : Irrational x) {k k' : ℕ} (hk' : k' < 6) (hkk : k < k')
    (h : EventuallyAvoids x (sixLists.getD k [])) (h' : EventuallyAvoids x (sixLists.getD k' [])) :
    False := by
  obtain ⟨⟨k0, k1, r⟩, hc, e0, e1⟩ := pcerts_cover k (by omega) k' hk' hkk
  simp only at e0 e1
  subst e0 e1
  obtain ⟨N, hN⟩ := late_avoids (by omega) h
  obtain ⟨N', hN'⟩ := late_avoids hk' h'
  obtain ⟨p0, p, hp, hper⟩ := ppath_sound (N := N + N') (pcerts_ok _ hc)
    (cellQ_lt (by norm_num) x) (cellQ_step (by norm_num) x)
    (fun n hn => by simp only [pal, Bool.and_eq_true]; exact ⟨hN n (by omega), hN' n (by omega)⟩)
  exact not_irrational_of_cell_periodic (by norm_num) hp hper hx

/-- **An irrational eventually avoids at most one of the six lists.** -/
theorem at_most_one_avoided (x : ℝ) (hx : Irrational x) {L L' : List (List ℕ)}
    (hL : L ∈ sixLists) (hL' : L' ∈ sixLists) (hne : L ≠ L') :
    ¬ (EventuallyAvoids x L ∧ EventuallyAvoids x L') := by
  rintro ⟨h, h'⟩
  obtain ⟨k, hk, rfl⟩ := idx_of_mem L hL
  obtain ⟨k', hk', rfl⟩ := idx_of_mem L' hL'
  have hkk : k ≠ k' := fun e => hne (e ▸ rfl)
  rcases Nat.lt_or_gt_of_ne hkk with hlt | hlt
  · exact not_both_lt hx hk' hlt h h'
  · exact not_both_lt hx hk hlt h' h

/-- **Exactly one list is avoided below six.**  For irrational `x`, none of `x, 3x, 5x` has six
recurrent triples iff `x` eventually avoids exactly one of the six lists. -/
theorem not_six_iff_unique (x : ℝ) (hx : Irrational x) :
    (¬ ∃ m ∈ ({1, 3, 5} : Finset ℕ), 6 ≤ (recTriples ((m : ℝ) * x)).card) ↔
      ∃! L, L ∈ sixLists ∧ EventuallyAvoids x L := by
  rw [six_iff_lists x hx]
  constructor
  · intro h
    push Not at h
    obtain ⟨L, hL, hav⟩ := h
    refine ⟨L, ⟨hL, hav⟩, fun L' ⟨hL', hav'⟩ => ?_⟩
    by_contra hne
    exact at_most_one_avoided x hx hL' hL hne ⟨hav', hav⟩
  · rintro ⟨L, ⟨hL, hav⟩, -⟩ h
    obtain ⟨w, hw, hr⟩ := h L hL
    exact hav w hw hr

/-! ## Failing controls: lists `C` and `C'` are needed -/

/-- Ranks that never increase around a closed walk are constant on it. -/
theorem cycle_const {f : ℕ → ℕ} {p : ℕ} (hp : 0 < p) (h : ∀ j < p, f ((j + 1) % p) ≤ f j) :
    ∀ j < p, f j = f 0 := by
  have down : ∀ j < p, f j ≤ f 0 := by
    intro j hj
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      have := h j (by omega)
      rw [Nat.mod_eq_of_lt hj] at this
      exact le_trans this (ih (by omega))
  have up : ∀ d < p, f (p - 1) ≤ f (p - 1 - d) := by
    intro d hd
    induction d with
    | zero => simp
    | succ d ih =>
      have := h (p - 1 - (d + 1)) (by omega)
      rw [show (p - 1 - (d + 1) + 1) % p = p - 1 - d by
        rw [Nat.mod_eq_of_lt (by omega)]; omega] at this
      exact le_trans (ih (by omega)) this
  have wrap : f 0 ≤ f (p - 1) := by
    have := h (p - 1) (by omega)
    rwa [show (p - 1 + 1) % p = 0 by rw [Nat.sub_add_cancel hp, Nat.mod_self]] at this
  intro j hj
  have := up (p - 1 - j) (by omega)
  rw [show p - 1 - (p - 1 - j) = j by omega] at this
  exact le_antisymm (down j hj) (le_trans wrap this)

/-- **A branching closed walk forces a list tag.**  If an allowed closed walk carries a node with
both children on the walk, every checked reverse certificate for the masks gives the whole walk
one rank, with a nonzero tag whose list every walk cell avoids. -/
theorem walk_tag {a b d r : ℕ} (hok : ∀ i < 480, nodeOK a b d r i = true) {cyc : List ℕ}
    (hp : 0 < cyc.length) (hlt : ∀ j < cyc.length, cyc.getD j 0 < 480)
    (hin : ∀ j < cyc.length, inA a b d (cyc.getD j 0) = true)
    (hst : ∀ j < cyc.length,
      cyc.getD ((j + 1) % cyc.length) 0 = 2 * cyc.getD j 0 % 480 ∨
        cyc.getD ((j + 1) % cyc.length) 0 = (2 * cyc.getD j 0 + 1) % 480)
    {j0 j1 j2 : ℕ} (h0 : j0 < cyc.length) (h1 : j1 < cyc.length) (h2 : j2 < cyc.length)
    (e1 : cyc.getD j1 0 = 2 * cyc.getD j0 0 % 480)
    (e2 : cyc.getD j2 0 = (2 * cyc.getD j0 0 + 1) % 480) :
    rk r (cyc.getD 0 0) % 8 ≠ 0 ∧ rk r (cyc.getD 0 0) % 8 ≤ 6 ∧
      ∀ j < cyc.length, avoidsB (rk r (cyc.getD 0 0) % 8 - 1) (cyc.getD j 0 / 15) = true := by
  have spec := fun j (hj : j < cyc.length) => nodeOK_spec (hok _ (hlt j hj)) (hin j hj)
  have hc : ∀ j < cyc.length, rk r (cyc.getD j 0) = rk r (cyc.getD 0 0) :=
    cycle_const (f := fun j => rk r (cyc.getD j 0)) hp (fun j hj => by
    have hn := hin _ (Nat.mod_lt (j + 1) hp)
    rcases hst j hj with e | e <;> rw [e] at hn ⊢
    · exact (spec j hj).1 hn
    · exact (spec j hj).2.1 hn)
  have ht : rk r (cyc.getD 0 0) % 8 ≠ 0 := by
    intro h00
    have s := (spec j0 h0).2.2.1 (by rw [hc j0 h0]; exact h00)
    apply s
    rw [← e1, ← e2, hc j1 h1, hc j2 h2, hc j0 h0]
    exact ⟨e1 ▸ hin j1 h1, e2 ▸ hin j2 h2, rfl, rfl⟩
  have s0 := (spec 0 hp).2.2.2 ht
  refine ⟨ht, s0.1, fun j hj => ?_⟩
  have s := (spec j hj).2.2.2
  rw [hc j hj] at s
  exact (s ht).2

/-- A closed walk through the branching component of the allowed graph for the masks
`{0, 1, 3, 4, 6}`, `{1, 2, 3, 4, 6}`, `{1, 3, 4, 6, 7}` of `x, 3x, 5x`. -/
def cWalk : List ℕ :=
  [22, 45, 91, 182, 365, 251, 23, 47, 95, 191, 382, 285, 91, 182, 365,
   251, 23, 47, 95, 191, 383, 287, 95, 191, 382, 285, 91, 182, 365, 251]

/-- The same for the masks `{1, 3, 4, 6, 7}`, `{1, 3, 4, 5, 6}`, `{0, 1, 3, 4, 6}`. -/
def cWalk' : List ℕ :=
  [96, 192, 384, 288, 97, 194, 388, 297, 114, 228, 456, 432, 384, 288, 97,
   194, 388, 297, 114, 228, 457, 434, 388, 297, 114, 228, 456, 432, 384, 288]

theorem cWalk_facts : cWalk.length = 30 ∧ (∀ j < 30, cWalk.getD j 0 < 480) ∧
    (∀ j < 30, inA 91 94 218 (cWalk.getD j 0) = true) ∧
    (∀ j < 30, cWalk.getD ((j + 1) % 30) 0 = 2 * cWalk.getD j 0 % 480 ∨
      cWalk.getD ((j + 1) % 30) 0 = (2 * cWalk.getD j 0 + 1) % 480) ∧
    cWalk.getD 0 0 = 2 * cWalk.getD 5 0 % 480 ∧
    cWalk.getD 6 0 = (2 * cWalk.getD 5 0 + 1) % 480 ∧
    ∀ k < 6, (∀ j < 30, avoidsB k (cWalk.getD j 0 / 15) = true) → k = 2 := by
  decide +kernel

theorem cWalk'_facts : cWalk'.length = 30 ∧ (∀ j < 30, cWalk'.getD j 0 < 480) ∧
    (∀ j < 30, inA 218 122 91 (cWalk'.getD j 0) = true) ∧
    (∀ j < 30, cWalk'.getD ((j + 1) % 30) 0 = 2 * cWalk'.getD j 0 % 480 ∨
      cWalk'.getD ((j + 1) % 30) 0 = (2 * cWalk'.getD j 0 + 1) % 480) ∧
    cWalk'.getD 0 0 = 2 * cWalk'.getD 3 0 % 480 ∧
    cWalk'.getD 4 0 = (2 * cWalk'.getD 3 0 + 1) % 480 ∧
    ∀ k < 6, (∀ j < 30, avoidsB k (cWalk'.getD j 0 / 15) = true) → k = 5 := by
  decide +kernel

/-- **Control: `C` is needed.**  Every checked reverse certificate for the five-element masks
`{0, 1, 3, 4, 6}`, `{1, 2, 3, 4, 6}`, `{1, 3, 4, 6, 7}` uses the tag of list `C`; no certificate
over the other five lists exists for this mask triple. -/
theorem c_needed (r : ℕ) (hok : ∀ i < 480, nodeOK 91 94 218 r i = true) :
    ∃ i < 480, inA 91 94 218 i = true ∧ rk r i % 8 = 3 := by
  obtain ⟨hl, hlt, hin, hst, e1, e2, hk⟩ := cWalk_facts
  obtain ⟨t0, t6, tav⟩ := walk_tag hok (by omega) (hl ▸ hlt) (hl ▸ hin) (hl ▸ hst)
    (j0 := 5) (j1 := 0) (j2 := 6) (by omega) (by omega) (by omega) e1 e2
  have := hk _ (by omega) (fun j hj => tav j (by omega))
  exact ⟨_, hlt 0 (by norm_num), hin 0 (by norm_num), by omega⟩

/-- **Control: `C'` is needed** (the complementary mask triple). -/
theorem c'_needed (r : ℕ) (hok : ∀ i < 480, nodeOK 218 122 91 r i = true) :
    ∃ i < 480, inA 218 122 91 i = true ∧ rk r i % 8 = 6 := by
  obtain ⟨hl, hlt, hin, hst, e1, e2, hk⟩ := cWalk'_facts
  obtain ⟨t0, t6, tav⟩ := walk_tag hok (by omega) (hl ▸ hlt) (hl ▸ hin) (hl ▸ hst)
    (j0 := 3) (j1 := 0) (j2 := 4) (by omega) (by omega) (by omega) e1 e2
  have := hk _ (by omega) (fun j hj => tav j (by omega))
  exact ⟨_, hlt 0 (by norm_num), hin 0 (by norm_num), by omega⟩

end NormalNumbers.SqrtTwoRoutes.TripleCountSixIff
