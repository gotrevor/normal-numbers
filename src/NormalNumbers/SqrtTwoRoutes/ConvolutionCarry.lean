/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Architect
import Mathlib.Tactic
import NormalNumbers.MazeVacuous
import NormalNumbers.Disjunctive

/-!
# Convolution carries of `y² = 2` under eventually isolated ones

Read `../../../MAZE.md` and `docs/sqrt-two-routes/convolution-carry.md`.

Write `y = ∑ aᵢ 2⁻ⁱ` with bits `aᵢ` (`a 0 = 1` for `y = √2`), and let
`conv a m = ∑_{i+j=m} aᵢ aⱼ` be the integer self-convolution.  The forward carry of the
identity `y² = 2` (target `10.000…`) is

  `carry a 0 = 1`,  `carry a (n+1) = 2·carry a n − conv a n`,

i.e. `carry a n = 2ⁿ − ∑_{j<n} conv a j · 2^(n−1−j)`.  For the true digits it is the incoming
tail `∑_{j≥n} conv a j · 2^(n−1−j)`, an integer in `[0, n+2]`.

Findings recorded here:

* `conv_add_conv_succ_le` — **the two-column bound** (arrangement-sensitive): if the ones are
  isolated beyond `M`, then `conv k + conv (k+1) ≤ #ones(< k+2) + D_M`, with `D_M` the number of
  adjacent `11` pairs in the prefix `[0, M+1]`.  Counting alone gives only `2·#ones`.
* `two_col_carry_bound` — the same bound in carry coordinates.
* `twoColCarryBound_vacuous` — **the bound is vacuous against the square identity**: it holds
  for the forward carry of *every* bit sequence isolated beyond `M`, including the fake
  `y = 4/3 = 1.0101…` (`fake_isolated`, `fake_carry_escapes`).  So no contradiction can come
  from it; any contradiction must use the growth bound on the carry.
* `sq_eq_two_iff_carry_bounded` (admitted) — the growth bound `0 ≤ carry n ≤ n+2` *is*
  the identity `y² = 2`.
* `AxiomCCarry` — Axiom C of `docs/conditional-disjunctivity.md` §3 in these coordinates (open).
-/

namespace NormalNumbers.SqrtTwoRoutes.ConvCarry

open Finset

/-- The integer self-convolution column `∑_{i+j=m} aᵢ aⱼ`. -/
def conv (a : ℕ → ℕ) (m : ℕ) : ℕ := ∑ i ∈ range (m + 1), a i * a (m - i)

/-- The forward carry of the identity `y² = 2`, as an unconstrained integer recursion. -/
def carry (a : ℕ → ℕ) : ℕ → ℤ
  | 0 => 1
  | n + 1 => 2 * carry a n - conv a n

/-- `a` is a bit sequence. -/
def IsBits (a : ℕ → ℕ) : Prop := ∀ i, a i ≤ 1

/-- The ones of `a` are isolated beyond depth `M` (no `11` starting after `M`). -/
def IsolatedBeyond (M : ℕ) (a : ℕ → ℕ) : Prop := ∀ i, M < i → a i * a (i + 1) = 0

/-- Number of ones among `a 0, …, a (n-1)`. -/
def ones (a : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ range n, a i

/-- Prefix defect: the number of adjacent `11` pairs starting in `[0, M]`. -/
def prefixDefect (a : ℕ → ℕ) (M : ℕ) : ℕ := ∑ j ∈ range (M + 1), a j * a (j + 1)

lemma bit_add_le (x y : ℕ) (hx : x ≤ 1) (hy : y ≤ 1) : x + y ≤ 1 + x * y := by
  interval_cases x <;> interval_cases y <;> simp

/-- **Two-column bound.**  Isolation beyond `M` gives each one at most one partner in two
adjacent columns, except for partners inside a prefix `11` pair. -/
@[blueprint (title := "Isolated ones give each one at most one partner in two adjacent convolution columns")]
theorem conv_add_conv_succ_le (a : ℕ → ℕ) (M : ℕ) (ha : IsBits a)
    (hiso : IsolatedBeyond M a) (k : ℕ) :
    conv a k + conv a (k + 1) ≤ ones a (k + 2) + prefixDefect a M := by
  -- split off the last term of the (k+1)-column
  have hsplit : conv a (k + 1) =
      ∑ i ∈ range (k + 1), a i * a (k - i + 1) + a (k + 1) * a 0 := by
    unfold conv
    rw [Finset.sum_range_succ, Nat.sub_self]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [show k + 1 - i = k - i + 1 by omega]
  -- pointwise: a i (a (k-i) + a (k-i+1)) ≤ a i + a (k-i) a (k-i+1)
  have hpt : ∀ i ∈ range (k + 1),
      a i * a (k - i) + a i * a (k - i + 1) ≤ a i + a (k - i) * a (k - i + 1) := by
    intro i _
    have h1 := bit_add_le (a (k - i)) (a (k - i + 1)) (ha _) (ha _)
    have hai := ha i
    interval_cases (a i) <;> omega
  -- the defect sum over j ≤ k only sees j ≤ M
  have hdef : ∑ i ∈ range (k + 1), a (k - i) * a (k - i + 1) ≤ prefixDefect a M := by
    have hrefl : (∑ i ∈ range (k + 1), a (k - i) * a (k - i + 1)) =
        ∑ j ∈ range (k + 1), a j * a (j + 1) := by
      rw [← Finset.sum_range_reflect (fun j => a j * a (j + 1)) (k + 1)]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [show k + 1 - 1 - i = k - i by omega]
    rw [hrefl]
    unfold prefixDefect
    rw [← sum_filter_of_ne (p := fun j => j ≤ M) (s := range (k + 1))]
    · apply sum_le_sum_of_subset
      intro j hj
      simp only [mem_filter, mem_range] at hj ⊢
      omega
    · intro j _ hne
      by_contra hjM
      exact hne (hiso j (by omega))
  have h0 : a (k + 1) * a 0 ≤ a (k + 1) := by
    have := ha 0; nlinarith [Nat.zero_le (a (k + 1))]
  have hsum := sum_le_sum hpt
  rw [sum_add_distrib, sum_add_distrib] at hsum
  unfold conv at hsplit ⊢
  rw [hsplit]
  unfold ones
  rw [show k + 2 = k + 1 + 1 from rfl, Finset.sum_range_succ (fun i => a i) (k + 1)]
  omega

/-- The convolution column is the carry defect: `conv n = 2·carry n − carry (n+1)`. -/
theorem conv_eq_carry (a : ℕ → ℕ) (n : ℕ) :
    (conv a n : ℤ) = 2 * carry a n - carry a (n + 1) := by
  simp only [carry]; ring

/-- **Two-column bound in carry coordinates.** -/
def TwoColCarryBound (M : ℕ) (a : ℕ → ℕ) : Prop :=
  ∀ k, 2 * carry a k + carry a (k + 1) - carry a (k + 2) ≤
    (ones a (k + 2) : ℤ) + prefixDefect a M

@[blueprint (title := "Two-column carry bound under eventual isolation")]
theorem two_col_carry_bound (a : ℕ → ℕ) (M : ℕ) (ha : IsBits a)
    (hiso : IsolatedBeyond M a) : TwoColCarryBound M a := by
  intro k
  have h := conv_add_conv_succ_le a M ha hiso k
  have e1 := conv_eq_carry a k
  have e2 := conv_eq_carry a (k + 1)
  have h' : ((conv a k + conv a (k + 1) : ℕ) : ℤ) ≤
      ((ones a (k + 2) + prefixDefect a M : ℕ) : ℤ) := by exact_mod_cast h
  push_cast at h'
  linarith

/-- **Vacuity.**  The two-column carry bound holds for the unconstrained forward carry of every
bit sequence isolated beyond `M`; it separates nothing within that family, so it cannot by
itself conflict with `y² = 2`. -/
@[blueprint (title := "The two-column carry bound is vacuous against the square identity")]
theorem twoColCarryBound_vacuous (M : ℕ) :
    Maze.VacuousFor (TwoColCarryBound M) (fun a => IsBits a ∧ IsolatedBeyond M a) :=
  fun a h => two_col_carry_bound a M h.1 h.2

/-! ## Controls -/

/-- The fake `y = 4/3 = 1.010101…₂`: ones at the even places. -/
def fake (i : ℕ) : ℕ := if i % 2 = 0 then 1 else 0

theorem fake_bits : IsBits fake := fun i => by unfold fake; split <;> omega

theorem fake_isolated : IsolatedBeyond 0 fake := by
  intro i _
  unfold fake
  split <;> split <;> omega

/-- The fake satisfies the two-column bound (by vacuity) yet its carry leaves `[0, n+2]`:
`(4/3)² = 16/9 < 2`, so the carry grows like `2ⁿ·(2/9)`. -/
theorem fake_carry_escapes : carry fake 12 > 12 + 2 := by native_decide

/-- The true binary digits of `√2`: `a i = ⌊2ⁱ√2⌋ mod 2`. -/
def sqrtTwoBit (i : ℕ) : ℕ := Nat.sqrt (2 * 4 ^ i) % 2

/-- Positive control: the true digits keep the carry inside `[0, n+2]` on a finite range. -/
theorem sqrtTwo_carry_bounded_200 :
    ∀ n < 200, 0 ≤ carry sqrtTwoBit n ∧ carry sqrtTwoBit n ≤ n + 2 := by native_decide

/-- Arrangement control at equal bit count: on `[0, 128)` the isolated `1010…` and the
paired `1100…` both have 64 ones, but the paired sequence reaches two-column mass 96 at
`k = 124`, beyond the isolated ceiling `#ones + D = 64 + 1`.  Counting alone cannot tell the
two apart. -/
def paired (i : ℕ) : ℕ := if i < 128 ∧ i % 4 < 2 then 1 else 0

def isoTrunc (i : ℕ) : ℕ := if i < 128 ∧ i % 2 = 0 then 1 else 0

theorem arrangement_control :
    ones paired 128 = 64 ∧ ones isoTrunc 128 = 64 ∧
    conv isoTrunc 124 + conv isoTrunc 125 ≤ 64 ∧
    conv paired 124 + conv paired 125 > 64 + prefixDefect paired 0 := by native_decide

/-! ## The growth bound is the whole identity -/

/-- **Admitted.**  For a bit sequence, `y² = 2` iff the forward carry stays in `[0, n+2]`.
English proof: `carry n = 2ⁿ⁻¹ (2 − ∑_{j<n} conv j 2⁻ʲ)`, and `∑_j conv j 2⁻ʲ = y²` by the Cauchy
product of nonnegative summable series.  (⇒) the carry is the tail `∑_{j≥n} conv j 2^(n−1−j)`,
which is `≥ 0` and, with `conv j ≤ j+1`, at most `∑_m (n+m+1) 2^(−1−m) = n+2`.
(⇐) `|2 − partial sum| ≤ (n+2) 2^(1−n) → 0`.  Evidence: `sqrtTwo_carry_bounded_200` (positive),
`fake_carry_escapes` (negative). -/
@[blueprint (title := "The carry growth bound is equivalent to y² = 2")]
theorem sq_eq_two_iff_carry_bounded (a : ℕ → ℕ) (ha : IsBits a) :
    (∑' i, (a i : ℝ) / 2 ^ i) ^ 2 = 2 ↔ ∀ n, 0 ≤ carry a n ∧ carry a n ≤ n + 2 := by
  sorry

/-- **Axiom C in convolution-carry coordinates (open).**  No bit sequence whose ones are
eventually isolated keeps the forward carry of `y² = 2` inside `[0, n+2]`.  Via
`sq_eq_two_iff_carry_bounded` and uniqueness of binary expansions of irrationals this is
"`11` occurs infinitely often in binary `√2`", open for every algebraic irrational
(H. Kaneko, RIMS Kôkyûroku 1725 (2011) 106–117, introduction). -/
def AxiomCCarry : Prop :=
  ∀ (a : ℕ → ℕ) (M : ℕ), IsBits a → IsolatedBeyond M a →
    ¬ ∀ n, 0 ≤ carry a n ∧ carry a n ≤ n + 2

/-- **Pattern classes alone have no squaring rigidity** (proved:
`SqrtTwoRoutes.SiblingBranch.isolatedSquareSibling`, 2026-11-23; was an open node).  Some
irrational x has eventually isolated binary ones while x^2 has eventually isolated zeros.
Under `T = √2 − 1` with isolated ones, `T^2 = 1 − 2T` has isolated zeros, so this is the
weakening of the square identity that keeps only the two pattern classes and drops the bitwise
link.  If true, an argument for Axiom C must use the exact link, not the classes.
Evidence: the dimension heuristic `2·log₂ φ − 1 ≈ 0.388 > 0` for the graph of squaring through
a product of two golden-mean Cantor sets; and `experiments/isolated_square_sibling.py`, a greedy
depth-first search that reaches depth 1500 after 7419 nodes (no `11` in x, no `00` in x^2 on
[6, 1494]).  Control: the same search with the linear link imposed is the true digit sequence
of √2 − 1, which contains `11` (`sqrtTwoBit`).  Finite evidence only. -/
def IsolatedSquareSibling : Prop :=
  ∃ x : ℝ, Irrational x ∧ (∃ M, ∀ n, M ≤ n → ¬ OccursAt 2 x [1, 1] n) ∧
    (∃ M, ∀ n, M ≤ n → ¬ OccursAt 2 (x ^ 2) [0, 0] n)

end NormalNumbers.SqrtTwoRoutes.ConvCarry
