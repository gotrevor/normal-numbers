/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.TermCountFloor

/-!
# The trio-failure classes are two-gap tails

The four `x`-quint classes under trio failure (`TermCountFloor.xq`, the
`EightQuints.xw`) are exactly forbidden-word sets.  Write `b` for the "marked"
bit (`1` for classes 0 and 1, `0` for their complements 2 and 3).

* `Gap34 d b M`: from `M` on, no `bb`, no `b b' b`, no four consecutive `b'` (`b' = 1 - b`), i.e.
  the marked bits are isolated with every gap `3` or `4` (blocks `100`, `1000`).
* `Gap45 d b M`: additionally no `b b' b' b`, and no five consecutive `b'`: gaps `4` or `5`
  (blocks `1000`, `10000`).
* `iff34`, `iff45`: the generic equivalences.
* **`class_iff`**: for every real `z`, the five-bit windows of `z` at every `n >= M` lie in
  class `1` / `2` / `0` / `3` iff the digits of `z` satisfy `Gap34 · 1 M` / `Gap34 · 0 M` /
  `Gap45 · 1 M` / `Gap45 · 0 M`.

With `EightQuints.seven_iff`, trio failure of an irrational `x` is therefore:
eventually `x` or `1 - x` is a concatenation of `100`, `1000` or of `1000`, `10000`.  These sets
have entropy about `0.29` and `0.22` bits.

Weight.  An exact combinatorial description of the failure set, no arithmetic.  The gaps `>= 3`
are what make `3x = x + 2x` and `5x = x + 4x` carry-free.  Nothing
about `sqrt 2`.
-/

namespace NormalNumbers.SqrtTwoRoutes.TwoGapTail

open NormalNumbers TriplePin TwoFrequency EightBridge MultPhase SevenSheets TermCountFloor

/-- Marked bits `b` isolated with gaps `3` or `4`, from `M` on. -/
def Gap34 (d : ℕ → ℕ) (b M : ℕ) : Prop :=
  ∀ n ≥ M, ¬ (d n = b ∧ d (n + 1) = b) ∧ ¬ (d n = b ∧ d (n + 1) ≠ b ∧ d (n + 2) = b) ∧
    ¬ (d n ≠ b ∧ d (n + 1) ≠ b ∧ d (n + 2) ≠ b ∧ d (n + 3) ≠ b)

/-- Marked bits `b` isolated with gaps `4` or `5`, from `M` on. -/
def Gap45 (d : ℕ → ℕ) (b M : ℕ) : Prop :=
  ∀ n ≥ M, ¬ (d n = b ∧ d (n + 1) = b) ∧ ¬ (d n = b ∧ d (n + 1) ≠ b ∧ d (n + 2) = b) ∧
    ¬ (d n = b ∧ d (n + 1) ≠ b ∧ d (n + 2) ≠ b ∧ d (n + 3) = b) ∧
    ¬ (d n ≠ b ∧ d (n + 1) ≠ b ∧ d (n + 2) ≠ b ∧ d (n + 3) ≠ b ∧ d (n + 4) ≠ b)

/-- The window predicate at the first position of a five-bit value. -/
def head34 (b v : ℕ) : Prop :=
  ¬ (wk 5 v 0 = b ∧ wk 5 v 1 = b) ∧ ¬ (wk 5 v 0 = b ∧ wk 5 v 1 ≠ b ∧ wk 5 v 2 = b) ∧
    ¬ (wk 5 v 0 ≠ b ∧ wk 5 v 1 ≠ b ∧ wk 5 v 2 ≠ b ∧ wk 5 v 3 ≠ b)

def head45 (b v : ℕ) : Prop :=
  ¬ (wk 5 v 0 = b ∧ wk 5 v 1 = b) ∧ ¬ (wk 5 v 0 = b ∧ wk 5 v 1 ≠ b ∧ wk 5 v 2 = b) ∧
    ¬ (wk 5 v 0 = b ∧ wk 5 v 1 ≠ b ∧ wk 5 v 2 ≠ b ∧ wk 5 v 3 = b) ∧
    ¬ (wk 5 v 0 ≠ b ∧ wk 5 v 1 ≠ b ∧ wk 5 v 2 ≠ b ∧ wk 5 v 3 ≠ b ∧ wk 5 v 4 ≠ b)

instance (b v : ℕ) : Decidable (head34 b v) := by unfold head34; infer_instance
instance (b v : ℕ) : Decidable (head45 b v) := by unfold head45; infer_instance

/-- Every class word satisfies the head predicate. -/
theorem head_of_mem : (∀ v ∈ xq 1, head34 1 v) ∧ (∀ v ∈ xq 2, head34 0 v) ∧
    (∀ v ∈ xq 0, head45 1 v) ∧ (∀ v ∈ xq 3, head45 0 v) := by decide

/-- Five-bit values whose four suffix starts all satisfy the head predicate. -/
def all34 (b v : ℕ) : Prop :=
  head34 b v ∧ ¬ (wk 5 v 1 = b ∧ wk 5 v 2 = b) ∧ ¬ (wk 5 v 2 = b ∧ wk 5 v 3 = b) ∧
    ¬ (wk 5 v 3 = b ∧ wk 5 v 4 = b) ∧ ¬ (wk 5 v 1 = b ∧ wk 5 v 2 ≠ b ∧ wk 5 v 3 = b) ∧
    ¬ (wk 5 v 2 = b ∧ wk 5 v 3 ≠ b ∧ wk 5 v 4 = b) ∧
    ¬ (wk 5 v 1 ≠ b ∧ wk 5 v 2 ≠ b ∧ wk 5 v 3 ≠ b ∧ wk 5 v 4 ≠ b)

def all45 (b v : ℕ) : Prop :=
  head45 b v ∧ ¬ (wk 5 v 1 = b ∧ wk 5 v 2 = b) ∧ ¬ (wk 5 v 2 = b ∧ wk 5 v 3 = b) ∧
    ¬ (wk 5 v 3 = b ∧ wk 5 v 4 = b) ∧ ¬ (wk 5 v 1 = b ∧ wk 5 v 2 ≠ b ∧ wk 5 v 3 = b) ∧
    ¬ (wk 5 v 2 = b ∧ wk 5 v 3 ≠ b ∧ wk 5 v 4 = b) ∧
    ¬ (wk 5 v 1 = b ∧ wk 5 v 2 ≠ b ∧ wk 5 v 3 ≠ b ∧ wk 5 v 4 = b)

instance (b v : ℕ) : Decidable (all34 b v) := by unfold all34; infer_instance
instance (b v : ℕ) : Decidable (all45 b v) := by unfold all45; infer_instance

/-- **The classes are exactly the forbidden-word sets.** -/
theorem mem_of_all : (∀ v < 32, all34 1 v → v ∈ xq 1) ∧ (∀ v < 32, all34 0 v → v ∈ xq 2) ∧
    (∀ v < 32, all45 1 v → v ∈ xq 0) ∧ (∀ v < 32, all45 0 v → v ∈ xq 3) := by
  -- v4.36 port: the instance for the whole conjunction no longer synthesizes; one per conjunct.
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

theorem window_digits {z : ℝ} (n : ℕ) :
    ∃ v : ℕ, v < 32 ∧ ⌊(2 : ℝ) ^ 5 * orb z n⌋ = (v : ℤ) ∧ ∀ i < 5, dg z (n + i) = wk 5 v i := by
  refine ⟨⌊(2 : ℝ) ^ 5 * orb z n⌋.toNat, ?_, ?_, ?_⟩
  · have := floor_pow_lt z n 5
    have h0 := floor_pow_nonneg z n 5
    omega
  · exact (Int.toNat_of_nonneg (floor_pow_nonneg z n 5)).symm
  · exact digits_of_code (Int.toNat_of_nonneg (floor_pow_nonneg z n 5)).symm

/-- In class `c` from `M` on. -/
def InClass (z : ℝ) (c M : ℕ) : Prop := ∀ n ≥ M, ∃ w ∈ xq c, ⌊(2 : ℝ) ^ 5 * orb z n⌋ = (w : ℤ)

theorem head_at {z : ℝ} {c M : ℕ} (h : InClass z c M) {n : ℕ} (hn : n ≥ M) :
    ∃ v ∈ xq c, ∀ i < 5, dg z (n + i) = wk 5 v i := by
  obtain ⟨w, hw, he⟩ := h n hn
  exact ⟨w, hw, digits_of_code he⟩

theorem digs {z : ℝ} {n v : ℕ} (hd : ∀ i < 5, dg z (n + i) = wk 5 v i) :
    dg z n = wk 5 v 0 ∧ dg z (n + 1) = wk 5 v 1 ∧ dg z (n + 2) = wk 5 v 2 ∧
      dg z (n + 3) = wk 5 v 3 ∧ dg z (n + 4) = wk 5 v 4 :=
  ⟨by simpa using hd 0 (by norm_num), hd 1 (by norm_num), hd 2 (by norm_num),
    hd 3 (by norm_num), hd 4 (by norm_num)⟩

/-- Generic `{3,4}` equivalence for a class `c` with marked bit `b`. -/
theorem iff34 {c b : ℕ} (hh : ∀ v ∈ xq c, head34 b v) (ha : ∀ v < 32, all34 b v → v ∈ xq c)
    (z : ℝ) (M : ℕ) : InClass z c M ↔ Gap34 (dg z) b M := by
  constructor
  · intro h n hn
    obtain ⟨v, hv, hd⟩ := head_at h hn
    obtain ⟨h0, h1, h2, h3, -⟩ := digs hd
    have := hh v hv
    unfold head34 at this
    rw [h0, h1, h2, h3]
    exact this
  · intro h n hn
    obtain ⟨v, hv, he, hd⟩ := window_digits (z := z) n
    obtain ⟨h0, h1, h2, h3, h4⟩ := digs hd
    refine ⟨v, ha v hv ?_, he⟩
    have g0 := h n hn
    have g1 := h (n + 1) (by omega)
    have g2 := h (n + 2) (by omega)
    have g3 := h (n + 3) (by omega)
    simp only [add_assoc, Nat.reduceAdd] at g1 g2 g3
    rw [h0, h1, h2, h3] at g0
    rw [h1, h2, h3, h4] at g1
    rw [h2, h3, h4] at g2
    rw [h3, h4] at g3
    exact ⟨g0, g1.1, g2.1, g3.1, g1.2.1, g2.2.1, g1.2.2⟩

/-- Generic `{4,5}` equivalence for a class `c` with marked bit `b`. -/
theorem iff45 {c b : ℕ} (hh : ∀ v ∈ xq c, head45 b v) (ha : ∀ v < 32, all45 b v → v ∈ xq c)
    (z : ℝ) (M : ℕ) : InClass z c M ↔ Gap45 (dg z) b M := by
  constructor
  · intro h n hn
    obtain ⟨v, hv, hd⟩ := head_at h hn
    obtain ⟨h0, h1, h2, h3, h4⟩ := digs hd
    have := hh v hv
    unfold head45 at this
    rw [h0, h1, h2, h3, h4]
    exact this
  · intro h n hn
    obtain ⟨v, hv, he, hd⟩ := window_digits (z := z) n
    obtain ⟨h0, h1, h2, h3, h4⟩ := digs hd
    refine ⟨v, ha v hv ?_, he⟩
    have g0 := h n hn
    have g1 := h (n + 1) (by omega)
    have g2 := h (n + 2) (by omega)
    have g3 := h (n + 3) (by omega)
    simp only [add_assoc, Nat.reduceAdd] at g1 g2 g3
    rw [h0, h1, h2, h3, h4] at g0
    rw [h1, h2, h3, h4] at g1
    rw [h2, h3, h4] at g2
    rw [h3, h4] at g3
    exact ⟨g0, g1.1, g2.1, g3.1, g1.2.1, g2.2.1, g1.2.2.1⟩

/-- **The four trio-failure classes are the two-gap tails** (marked bit `1` for classes 1, 0;
`0` for their complements 2, 3). -/
theorem class_iff (z : ℝ) (M : ℕ) :
    (InClass z 1 M ↔ Gap34 (dg z) 1 M) ∧ (InClass z 2 M ↔ Gap34 (dg z) 0 M) ∧
      (InClass z 0 M ↔ Gap45 (dg z) 1 M) ∧ (InClass z 3 M ↔ Gap45 (dg z) 0 M) :=
  ⟨iff34 head_of_mem.1 mem_of_all.1 z M, iff34 head_of_mem.2.1 mem_of_all.2.1 z M,
    iff45 head_of_mem.2.2.1 mem_of_all.2.2.1 z M, iff45 head_of_mem.2.2.2 mem_of_all.2.2.2 z M⟩

end NormalNumbers.SqrtTwoRoutes.TwoGapTail
