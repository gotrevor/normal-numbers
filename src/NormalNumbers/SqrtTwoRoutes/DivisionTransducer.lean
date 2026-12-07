/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Ring.Parity

/-!
# Recovering `x` from `m x`: the division transducer does not synchronize

Read `../../../MAZE.md`.  This tests the
claim "a word of length `L` in `m x` gives every word of length `L - O(log m)` in `x`".

Binary long division of `y = m x` by `m` carries a remainder `r < m`: reading the bit `b` of `y`
emits the bit `(2 r + b) / m` of `x` and moves to `(2 r + b) % m` (`step_spec`).  The remainder at
position `t` is `⌊2^t y⌋ % m`, a function of every earlier digit, so a window of `y` does not see
it.  A window therefore forces a word `u` in `x` only if it does so from every remainder.

* **`next_inj`**: for odd `m` each input bit permutes the remainders, so no window ever merges
  two of them and there is no synchronizing word.
* **`three_needs_fifteen`**, **`three_fifteen`**: for `m = 3` and `u = 01000`, no window of
  length `14` forces `u` from all three remainders, and one of length `15 = 3 |u|` does.

**Weight.**  The claimed loss `O(log m)` is false already at `m = 3`.  Paper argument, not in
Lean: the output `0^l` from a remainder `r` needs `r = 0` and then at least `l - ⌈log2 m⌉` input
zeros read at remainder `0`; by `next_inj` two starting remainders are never at `0` together, so a
window forcing `0^l` from all of them has length at least `m (l - ⌈log2 m⌉)`.  The script
`experiments/division_transducer/universal_word_probe.py` computes the exact minimum (`3 l` for
`m = 3`, `5 ≤ l ≤ 9`).  Not shown: a real `x` for which `m x` contains every word of length `L`
while `x` omits a word of length about `L / m`.
-/

namespace NormalNumbers.SqrtTwoRoutes.DivisionTransducer

/-- Remainder after one long-division step by `m` from remainder `r` on input bit `b`. -/
def next (m r b : ℕ) : ℕ := (2 * r + b) % m

/-- Quotient bit emitted by that step. -/
def out (m r b : ℕ) : ℕ := (2 * r + b) / m

/-- The step is exact division, and from a remainder below `m` it emits a bit. -/
theorem step_spec {m r b : ℕ} (hr : r < m) (hb : b < 2) :
    m * out m r b + next m r b = 2 * r + b ∧ out m r b < 2 := by
  refine ⟨Nat.div_add_mod _ _, ?_⟩
  unfold out
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  omega

/-- **No synchronizing word.**  For odd `m`, a fixed input bit is injective on remainders. -/
theorem next_inj {m : ℕ} (hm : Odd m) (b : ℕ) {r s : ℕ} (hr : r < m) (hs : s < m)
    (h : next m r b = next m s b) : r = s := by
  have h1 : 2 * r + b ≡ 2 * s + b [MOD m] := h
  have h2 : 2 * r ≡ 2 * s [MOD m] := Nat.ModEq.add_right_cancel' b h1
  have hc : Nat.gcd m 2 = 1 := by
    obtain ⟨k, rfl⟩ := hm
    rw [Nat.gcd_comm, Nat.gcd_rec]
    have h3 : (2 * k + 1) % 2 = 1 := by omega
    rw [h3]; exact Nat.gcd_one_left 2
  exact Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.cancel_left_of_coprime hc h2) hr hs

/-- Quotient bits emitted from remainder `r` on the input word. -/
def outputs (m : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | r, b :: w => out m r b :: outputs m (next m r b) w

/-- The word `u` occurs contiguously in the list. -/
def hasInfix (u : List ℕ) : List ℕ → Bool
  | [] => u.isEmpty
  | a :: t => u.isPrefixOf (a :: t) || hasInfix u t

/-- The input window `w` yields `u` in the quotient from every starting remainder. -/
def forces (m : ℕ) (u w : List ℕ) : Bool :=
  (List.range m).all fun r => hasInfix u (outputs m r w)

/-- All binary words of the given length. -/
def allWords : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 => (allWords n).flatMap fun w => [0 :: w, 1 :: w]

/-- No window of length `14` in `3 x` forces `01000` in `x` from all three remainders. -/
theorem three_needs_fifteen :
    (allWords 14).all (fun w => !forces 3 [0, 1, 0, 0, 0] w) = true := by
  decide +kernel

/-- A window of length `15` does. -/
theorem three_fifteen :
    forces 3 [0, 1, 0, 0, 0] [1, 1, 0, 0, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 0] = true := by
  decide +kernel

end NormalNumbers.SqrtTwoRoutes.DivisionTransducer
