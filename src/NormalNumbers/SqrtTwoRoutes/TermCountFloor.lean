/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunFloor
import NormalNumbers.SqrtTwoRoutes.SignedTermChanges
import NormalNumbers.SqrtTwoRoutes.TrioLagSharp

/-!
# Every trio-failure prefix needs linearly many signed dictionary terms (B1, composed)

Composes `SignedTermChanges.count` (dictionary half) with
`RunFloor.window_floor` (failure-language half).

* `changes_nat`: on a natural number, `changes n` is the plain count of adjacent bit changes
  among bits `0..n`; `changes_bchg`: `changes (K - 1) A = bchg K A`.
* `changes_mod`: `changes n` depends only on the residue modulo `2^(n+1)`.
* Class data (`xq`, `q3`, `q5`): the four `x`-quint classes (from an unpublished draft, not part of
  this repository) and the eight `3x`/`5x` lists.  `lists_avoid` (kernel): none contains
  `0` or `31`.  `avoid_of_mem`: late quints in such a list satisfy the `window_floor` hypothesis.
* **`term_floor`**: if every five-bit window of a real `z` at `n >= M` avoids `{0, 31}`, then
  every list of signed shifted terms `d 2^e` (arbitrary `e`, every `popcount |d| <= C`) whose
  sum is congruent modulo `2^(5T+1)` to the `(5T+1)`-bit window of `z` at `M` has at least
  `T / (2C)` terms: `T <= 2 C (number of terms)`.
* Controls: `positive_instance`, the floor holds for the irrational class-1 stream
  `x = 3 TrioLagSharp.y` from `M = 0`; `zero_control`, for `z = 0` the EMPTY list represents
  every window, so the quint hypothesis cannot be dropped.

Weight.  Scoped to the crude term-count majorant.  Under trio failure each member's late prefix
residues need `>= c N` signed dictionary terms, so a squaring argument of BBCP shape (a universal
upper bound `w(A)` on the failure language, then `w(A)^2 >= w(A^2) >=` the ones band) cannot
reach a contradiction with any such weight: the language bound is already linear.  It does not
address weights outside this term-count form, nor arguments whose universal step bounds the
weight by a hit count (`PairSqrtCount.ones_le_two_hits`).  Nothing about `sqrt 2`.
-/

namespace NormalNumbers.SqrtTwoRoutes.TermCountFloor

open NormalNumbers TwoFrequency EightBridge RunFloor SignedTermChanges

theorem edge_nat (A : ℕ) : edge (A : ℤ) = if A.testBit 0 = A.testBit 1 then 0 else 1 := by
  unfold edge
  simp only [Nat.testBit_eq_decide_div_mod_eq, pow_zero, Nat.div_one, pow_one]
  have h1 := Nat.mod_lt A (by norm_num : 0 < 2)
  have h2 := Nat.mod_lt (A / 2) (by norm_num : 0 < 2)
  split_ifs with ha hb hb <;> simp only [decide_eq_decide] at hb <;> omega

/-- On a natural number, `changes n` counts adjacent bit changes among bits `0..n`. -/
theorem changes_nat (n A : ℕ) :
    changes n (A : ℤ) = ∑ j ∈ Finset.range n, if A.testBit j = A.testBit (j + 1) then 0 else 1 := by
  induction n generalizing A with
  | zero => simp [changes]
  | succ n ih =>
    rw [changes, show (A : ℤ) / 2 = ((A / 2 : ℕ) : ℤ) by push_cast; rfl, ih, edge_nat,
      Finset.sum_range_succ', add_comm]
    simp only [Nat.testBit_div_two]

theorem changes_bchg (K A : ℕ) : changes (K - 1) (A : ℤ) = bchg K A := by
  rw [changes_nat]; rfl

/-- `changes n` reads only the residue modulo `2^(n+1)`. -/
theorem changes_mod (n : ℕ) (a q : ℤ) : changes n (a + 2 ^ (n + 1) * q) = changes n a := by
  induction n generalizing a q with
  | zero => simp [changes]
  | succ n ih =>
    have e2 : (2 : ℤ) ^ (n + 1 + 1) * q = 2 * (2 ^ (n + 1) * q) := by ring
    set R := (2 : ℤ) ^ (n + 1) * q
    have hd : (a + 2 ^ (n + 1 + 1) * q) / 2 = a / 2 + 2 ^ (n + 1) * q := by rw [e2]; omega
    have hR : R = 2 * (2 ^ n * q) := by simp only [R]; ring
    have he : edge (a + 2 ^ (n + 1 + 1) * q) = edge a := by
      unfold edge
      rw [e2, hR]
      have h1 : (a + 2 * (2 * (2 ^ n * q))) % 2 = a % 2 := by omega
      have h2 : (a + 2 * (2 * (2 ^ n * q))) / 2 % 2 = a / 2 % 2 := by omega
      rw [h1, h2]
    rw [changes, changes, he, hd, ih]

/-! ## Class data -/

/-- The four `x`-quint classes under trio failure. -/
def xq : ℕ → List ℕ
  | 0 => [1, 2, 4, 8, 16, 17]
  | 1 => [2, 4, 8, 9, 17, 18]
  | 2 => [13, 14, 22, 23, 27, 29]
  | 3 => [14, 15, 23, 27, 29, 30]
  | _ => []

/-- The allowed `3x` quints per class. -/
def q3 : ℕ → List ℕ
  | 0 => [3, 6, 12, 17, 19, 24, 25]
  | 1 => [6, 12, 13, 19, 22, 25, 27]
  | 2 => [4, 6, 9, 12, 18, 19, 25]
  | 3 => [6, 7, 12, 14, 19, 25, 28]
  | _ => []

/-- The allowed `5x` quints per class. -/
def q5 : ℕ → List ℕ
  | 0 => [5, 9, 10, 18, 20, 21]
  | 1 => [10, 11, 13, 21, 22, 26, 27]
  | 2 => [4, 5, 9, 10, 18, 20, 21]
  | 3 => [10, 11, 13, 21, 22, 26]
  | _ => []

/-- No class list contains `00000` or `11111`. -/
theorem lists_avoid : ∀ i < 4, (0 ∉ xq i ∧ 31 ∉ xq i) ∧ (0 ∉ q3 i ∧ 31 ∉ q3 i) ∧
    (0 ∉ q5 i ∧ 31 ∉ q5 i) := by
  -- v4.36 port: `Decidable (∀ i < 4, …)` no longer synthesizes here; decide each `i`.
  intro i hi
  interval_cases i <;> decide

/-- Late quints in a list avoiding `0` and `31` meet the `window_floor` hypothesis. -/
theorem avoid_of_mem {z : ℝ} {M : ℕ} {L : List ℕ} (hL : 0 ∉ L ∧ 31 ∉ L)
    (h : ∀ n ≥ M, ∃ w ∈ L, ⌊(2 : ℝ) ^ 5 * orb z n⌋ = (w : ℤ)) :
    ∀ n ≥ M, ⌊(2 : ℝ) ^ 5 * orb z n⌋ ≠ 0 ∧ ⌊(2 : ℝ) ^ 5 * orb z n⌋ ≠ 31 := by
  intro n hn
  obtain ⟨w, hw, he⟩ := h n hn
  rw [he]
  constructor
  · intro e
    have : w = 0 := by exact_mod_cast e
    exact hL.1 (this ▸ hw)
  · intro e
    have : w = 31 := by exact_mod_cast e
    exact hL.2 (this ▸ hw)

/-! ## The composed floor -/

/-- **Every signed dictionary representation of a failure prefix residue has `>= T/(2C)`
terms.** -/
theorem term_floor {z : ℝ} {M : ℕ}
    (h : ∀ n ≥ M, ⌊(2 : ℝ) ^ 5 * orb z n⌋ ≠ 0 ∧ ⌊(2 : ℝ) ^ 5 * orb z n⌋ ≠ 31)
    (T C : ℕ) (terms : List (ℤ × ℕ)) (hC : ∀ t ∈ terms, t.1.natAbs.bitIndices.length ≤ C)
    (hrep : ∃ q : ℤ, value terms = ⌊(2 : ℝ) ^ (5 * T + 1) * orb z M⌋ + 2 ^ (5 * T + 1) * q) :
    T ≤ 2 * C * terms.length := by
  obtain ⟨q, hq⟩ := hrep
  set A := ⌊(2 : ℝ) ^ (5 * T + 1) * orb z M⌋
  have hA : A = ((A.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg (floor_pow_nonneg z M _)).symm
  have h1 := count (5 * T) C terms hC
  rw [hq, show 5 * T + 1 = 5 * T + 1 from rfl, changes_mod, hA,
    show 5 * T = 5 * T + 1 - 1 by omega, changes_bchg] at h1
  exact (window_floor h T).trans h1

/-! ## Controls -/

/-- Positive instance: the irrational class-1 stream `x = 3 y` meets the hypothesis from `0`. -/
theorem positive_instance (T C : ℕ) (terms : List (ℤ × ℕ))
    (hC : ∀ t ∈ terms, t.1.natAbs.bitIndices.length ≤ C)
    (hrep : ∃ q : ℤ, value terms =
      ⌊(2 : ℝ) ^ (5 * T + 1) * orb (3 * TrioLagSharp.y) 0⌋ + 2 ^ (5 * T + 1) * q) :
    T ≤ 2 * C * terms.length := by
  refine term_floor (avoid_of_mem (L := xq 1) ((lists_avoid 1 (by norm_num)).1)
    (fun n _ => ?_)) T C terms hC hrep
  obtain ⟨w, hw, he⟩ := TrioLagSharp.class_quints n
  exact ⟨w, hw, he⟩

/-- Discriminating control: for `z = 0` the empty list represents every window. -/
theorem zero_control (T : ℕ) :
    ∃ q : ℤ, value [] = ⌊(2 : ℝ) ^ (5 * T + 1) * orb 0 0⌋ + 2 ^ (5 * T + 1) * q :=
  ⟨0, by simp [value, orb]⟩

end NormalNumbers.SqrtTwoRoutes.TermCountFloor
