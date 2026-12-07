/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.SpliceWalk888
import NormalNumbers.SqrtTwoRoutes.SpliceWalk444
import NormalNumbers.SqrtTwoRoutes.SpliceWalk248
import NormalNumbers.SqrtTwoRoutes.SpliceWalk882

/-!
# The walk avoids `11` in every menu multiple: automaton legality in Lean

Read `SpliceWalk888.lean`.  This removes the Python dependency
"the block word is the automaton walk" from the `WalkExponent*` closures.

* `stepM`, `runM`: the single-multiplier automaton of `survey.automaton`.  The state is
  (carry, previous digit of `m·k`); reading a digit `b` of `k` (least significant first) writes
  `(m b + c) mod 2` and refuses a `1` after a `1`.
* **`runM_no11`** (semantics): a legal run from `(c, d)` over the digits of `k` writes exactly
  the digits of `m k + c`, with no two adjacent `1`s below `2^|w|`.
* `runM_append`, `runM_rep`, `reverse_rep`: runs compose, and a block that closes its cycle can be
  repeated any number of times.
* `chain43`, `chain55`, `chain67` (`decide`): the connectors link the entry states
  `(0,0) → e₁ → … → e₄`, and every stage word closes its cycle at its entry state.
* **`no11`**: for all lap counts `r₄, r₃, r₂, r₁` and every `m ∈ {43, 55, 67}`, the word satisfies
  `walk · 2^n = K` (`bval_natLSB`) and `m K` has no adjacent `1`s below `2^n`.  That is, the
  fractional digits `1 … n` of `m · walk` contain no `11`.  `word888`, `word444`, `word248`,
  `word882` (`rfl`): every shape's walk is one of these words.
* `control`: the same word fails for `m = 1` and `m = 3`.

So in each `WalkExponent*` theorem, `walk p` is a dyadic real whose menu multiples avoid `11`
over its whole length.  That is the defining property of the walk, now kernel-checked.
-/

namespace NormalNumbers.SqrtTwoRoutes.SpliceAutomaton

open NormalNumbers.SqrtTwoRoutes.SpliceWalk888

/-- One step of the multiplier automaton for `m`, reading digit `b` of `k` (least significant
first): state `(carry, previous digit of m·k)`; the new digit may not follow a `1` with a `1`. -/
def stepM (m : ℕ) (s : ℕ × ℕ) (b : ℕ) : Option (ℕ × ℕ) :=
  if (m * b + s.1) % 2 * s.2 = 0 then some ((m * b + s.1) / 2, (m * b + s.1) % 2) else none

def runM (m : ℕ) : ℕ × ℕ → List ℕ → Option (ℕ × ℕ)
  | s, [] => some s
  | s, b :: bs => (stepM m s b).bind fun t => runM m t bs

theorem runM_append (m : ℕ) (s : ℕ × ℕ) (A B : List ℕ) :
    runM m s (A ++ B) = (runM m s A).bind fun t => runM m t B := by
  induction A generalizing s with
  | nil => simp [runM]
  | cons a A ih =>
    simp only [List.cons_append, runM]
    cases stepM m s a with
    | none => rfl
    | some t => simp [ih]

theorem runM_rep (m : ℕ) (s : ℕ × ℕ) (u : List ℕ) (h : runM m s u = some s) (r : ℕ) :
    runM m s (rep r u) = some s := by
  induction r with
  | zero => simp [rep, runM]
  | succ r ih =>
    have : rep (r + 1) u = u ++ rep r u := by simp [rep, List.replicate_succ]
    rw [this, runM_append, h]; simpa using ih

theorem reverse_rep (r : ℕ) (u : List ℕ) : (rep r u).reverse = rep r u.reverse := by
  induction r with
  | zero => simp [rep]
  | succ r ih =>
    have h1 : rep (r + 1) u = u ++ rep r u := by simp [rep, List.replicate_succ]
    have h2 : rep (r + 1) u.reverse = rep r u.reverse ++ u.reverse := by
      simp only [rep, List.replicate_succ']
      simp
    rw [h1, List.reverse_append, ih, h2]

/-- The integer with least-significant-first digits `w`. -/
def natLSB : List ℕ → ℕ
  | [] => 0
  | b :: bs => b + 2 * natLSB bs

/-- **Semantics.**  A legal run from `(c, d)` over the digits of `k` writes the digits of `m k + c`
with no two adjacent `1`s below `2^|w|`. -/
theorem runM_no11 (m : ℕ) (w : List ℕ) : ∀ (c d : ℕ) (s' : ℕ × ℕ), runM m (c, d) w = some s' →
    ∀ i, i + 1 < w.length →
      ¬ ((m * natLSB w + c).testBit i = true ∧ (m * natLSB w + c).testBit (i + 1) = true) := by
  induction w with
  | nil => intro c d s' _ i hi; simp at hi
  | cons b bs ih =>
    intro c d s' hrun i hi
    simp only [runM, stepM] at hrun
    have hleg : (m * b + c) % 2 * d = 0 := by
      by_contra h; simp [h] at hrun
    rw [if_pos hleg, Option.bind_some] at hrun
    have hsplit : m * natLSB (b :: bs) + c =
        (m * b + c) % 2 + 2 * (m * natLSB bs + (m * b + c) / 2) := by
      have h1 := Nat.mod_add_div (m * b + c) 2
      show m * (b + 2 * natLSB bs) + c = _
      rw [mul_add, mul_left_comm]; omega
    generalize ht : m * b + c = t at hleg hrun hsplit
    rw [hsplit]
    have bit0 : (t % 2 + 2 * (m * natLSB bs + t / 2)).testBit 0 = decide (t % 2 = 1) := by
      rw [Nat.testBit_zero, show (t % 2 + 2 * (m * natLSB bs + t / 2)) % 2 = t % 2 by omega]
    have bitS : ∀ j, (t % 2 + 2 * (m * natLSB bs + t / 2)).testBit (j + 1) =
        (m * natLSB bs + t / 2).testBit j := by
      intro j; rw [Nat.testBit_succ]; congr 1; omega
    cases i with
    | zero =>
      rw [bit0, bitS 0]
      cases bs with
      | nil => simp at hi
      | cons b' bs' =>
        simp only [runM, stepM] at hrun
        have hleg' : (m * b' + t / 2) % 2 * (t % 2) = 0 := by
          by_contra h; simp [h] at hrun
        rw [Nat.testBit_zero]
        have : (m * natLSB (b' :: bs') + t / 2) % 2 = (m * b' + t / 2) % 2 := by
          show (m * (b' + 2 * natLSB bs') + t / 2) % 2 = _
          rw [mul_add, mul_left_comm]; omega
        rw [this]
        intro ⟨h1, h2⟩
        simp at h1 h2
        rw [h1, h2] at hleg'; simp at hleg'
    | succ j =>
      rw [bitS j, bitS (j + 1)]
      exact ih (t / 2) (t % 2) s' hrun j (by simp at hi; omega)

theorem natLSB_append (A B : List ℕ) : natLSB (A ++ B) = natLSB A + 2 ^ A.length * natLSB B := by
  induction A with
  | nil => simp [natLSB]
  | cons a A ih => simp only [List.cons_append, natLSB, ih, List.length_cons, pow_succ]; ring

/-- The most-significant-first value times `2^|w|` is the integer with those digits. -/
theorem bval_natLSB (w : List ℕ) : bval w * 2 ^ w.length = natLSB w.reverse := by
  induction w with
  | nil => simp [bval, natLSB]
  | cons b w ih =>
    rw [List.reverse_cons, natLSB_append, List.length_reverse]
    simp only [bval, List.length_cons, pow_succ, natLSB]
    push_cast; rw [← ih]; field_simp; ring

/-- The walk word with arbitrary lap counts `r₄, r₃, r₂, r₁` (every shape is one of these). -/
def wordGen (r4 r3 r2 r1 : ℕ) : List ℕ :=
  rep r4 u4 ++ c3 ++ rep r3 u3 ++ c2 ++ rep r2 u2 ++ c1 ++ rep r1 u1 ++ c0

/-- The `m = 43` component of the chain: connectors link the entry states and every stage word
closes its cycle (kernel-checked). -/
theorem chain43 :
    runM 43 (0, 0) c0.reverse = some (22, 0) ∧ runM 43 (22, 0) u1.reverse = some (22, 0) ∧
    runM 43 (22, 0) c1.reverse = some (28, 1) ∧ runM 43 (28, 1) u2.reverse = some (28, 1) ∧
    runM 43 (28, 1) c2.reverse = some (14, 1) ∧ runM 43 (14, 1) u3.reverse = some (14, 1) ∧
    runM 43 (14, 1) c3.reverse = some (40, 0) ∧ runM 43 (40, 0) u4.reverse = some (40, 0) := by
  decide

/-- The `m = 55` component of the chain: connectors link the entry states and every stage word
closes its cycle (kernel-checked). -/
theorem chain55 :
    runM 55 (0, 0) c0.reverse = some (28, 0) ∧ runM 55 (28, 0) u1.reverse = some (28, 0) ∧
    runM 55 (28, 0) c1.reverse = some (36, 1) ∧ runM 55 (36, 1) u2.reverse = some (36, 1) ∧
    runM 55 (36, 1) c2.reverse = some (18, 1) ∧ runM 55 (18, 1) u3.reverse = some (18, 1) ∧
    runM 55 (18, 1) c3.reverse = some (51, 0) ∧ runM 55 (51, 0) u4.reverse = some (51, 0) := by
  decide

/-- The `m = 67` component of the chain: connectors link the entry states and every stage word
closes its cycle (kernel-checked). -/
theorem chain67 :
    runM 67 (0, 0) c0.reverse = some (34, 1) ∧ runM 67 (34, 1) u1.reverse = some (34, 1) ∧
    runM 67 (34, 1) c1.reverse = some (44, 1) ∧ runM 67 (44, 1) u2.reverse = some (44, 1) ∧
    runM 67 (44, 1) c2.reverse = some (22, 1) ∧ runM 67 (22, 1) u3.reverse = some (22, 1) ∧
    runM 67 (22, 1) c3.reverse = some (62, 1) ∧ runM 67 (62, 1) u4.reverse = some (62, 1) := by
  decide

theorem legal (m : ℕ) (hm : m = 43 ∨ m = 55 ∨ m = 67) (r4 r3 r2 r1 : ℕ) :
    ∃ s', runM m (0, 0) (wordGen r4 r3 r2 r1).reverse = some s' := by
  rcases hm with rfl | rfl | rfl
  · obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := chain43
    exact ⟨_, by simp only [wordGen, List.reverse_append, reverse_rep, runM_append, h0, h2, h4, h6,
      runM_rep _ _ _ h1, runM_rep _ _ _ h3, runM_rep _ _ _ h5, runM_rep _ _ _ h7,
      Option.bind_some]; rfl⟩
  · obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := chain55
    exact ⟨_, by simp only [wordGen, List.reverse_append, reverse_rep, runM_append, h0, h2, h4, h6,
      runM_rep _ _ _ h1, runM_rep _ _ _ h3, runM_rep _ _ _ h5, runM_rep _ _ _ h7,
      Option.bind_some]; rfl⟩
  · obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := chain67
    exact ⟨_, by simp only [wordGen, List.reverse_append, reverse_rep, runM_append, h0, h2, h4, h6,
      runM_rep _ _ _ h1, runM_rep _ _ _ h3, runM_rep _ _ _ h5, runM_rep _ _ _ h7,
      Option.bind_some]; rfl⟩

/-- **The walk avoids `11` in every menu multiple.**  For every lap count, `walk = K / 2^n` with
`K = natLSB` of the reversed word, and for `m ∈ {43, 55, 67}` the integer `m K` has no two adjacent
`1` bits below `2^n`: the fractional digits `1 … n` of `m · walk` contain no `11`. -/
theorem no11 (r4 r3 r2 r1 : ℕ) (m : ℕ) (hm : m = 43 ∨ m = 55 ∨ m = 67) :
    bval (wordGen r4 r3 r2 r1) * 2 ^ (wordGen r4 r3 r2 r1).length =
        natLSB (wordGen r4 r3 r2 r1).reverse ∧
      ∀ i, i + 1 < (wordGen r4 r3 r2 r1).length →
        ¬ ((m * natLSB (wordGen r4 r3 r2 r1).reverse).testBit i = true ∧
          (m * natLSB (wordGen r4 r3 r2 r1).reverse).testBit (i + 1) = true) := by
  refine ⟨bval_natLSB _, fun i hi => ?_⟩
  obtain ⟨s', hs⟩ := legal m hm r4 r3 r2 r1
  have := runM_no11 m _ 0 0 s' hs i (by rwa [List.length_reverse])
  simpa using this

/-- The `(8,8,8)` walk is `wordGen (13 p) (8 p) (52 p) (8 p)`. -/
theorem word888 (p : ℕ) : word p = wordGen (13 * p) (8 * p) (52 * p) (8 * p) := rfl

/-- The other shapes, with lap counts `(13 p, d₃ p, 13 d₂ p / 2, d₁ p)`. -/
theorem word444 (p : ℕ) : SpliceWalk444.word p = wordGen (13 * p) (4 * p) (26 * p) (4 * p) := rfl
theorem word248 (p : ℕ) : SpliceWalk248.word p = wordGen (13 * p) (8 * p) (26 * p) (2 * p) := rfl
theorem word882 (p : ℕ) : SpliceWalk882.word p = wordGen (13 * p) (2 * p) (52 * p) (8 * p) := rfl

/-- Controls: the same word fails for multipliers outside the menu.  `m = 1` (the walk itself
starts `…11` at its lowest digits) and `m = 3` reach a forbidden `11`. -/
theorem control : runM 1 (0, 0) (wordGen 1 1 1 1).reverse = none ∧
    runM 3 (0, 0) (wordGen 1 1 1 1).reverse = none := by
  decide

end NormalNumbers.SqrtTwoRoutes.SpliceAutomaton
