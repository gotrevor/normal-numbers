/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Architect
import Mathlib.Data.Nat.Digits.Defs

/-!
# The carry identity of doubling in base 3 (word-decay lane, the mechanism of lap 7)

`noRunLimit_iff_oneDigitDensity` (`ConjecturePoolOneDigit`) rests on the carry of doubling: an
alternation `0 ↔ 2` among the non-`1` digits of `m` becomes a digit `1` of `2m`.  Lap 7 stated the
exact identity in prose only; this file proves it.

* `alternations l`: the number of adjacent unequal pairs of `l`.
* `skeleton m`: the ternary digits of `m` (least significant first) with every `1` deleted.
* **`count_one_digits_two_mul`**: the number of digits `1` of `2m` in base 3 equals the number of
  alternations of the word `0 · skeleton m · 0`.
* `count_one_digits_two_pow_succ`: for `m = 2^n`, the digits `1` of `2^(n+1)` are exactly the
  `0 ↔ 2` switches of the `1`-deleted ternary word of `2^n`, padded by `0` at both ends.

The proof is the doubling transducer: reading `m` from the bottom with carry `c ∈ {0, 1}`, a digit
`1` leaves the carry unchanged and outputs `2 + c ≢ 1`; a digit `0` outputs `c` and resets the carry
to `0`; a digit `2` outputs `1 + c` (mod 3) and sets it to `1`.  So the carry entering a position is
`1` exactly when the nearest non-`1` digit below is a `2`, and the output is `1` exactly at an
alternation.

**Reading for the lane.**  Few digits `1` in row `n + 1` is the same as few `0 ↔ 2` switches in
row `n`: a row with `o(n)` digits `1` is a concatenation of `o(n)` blocks, each avoiding `0` or
avoiding `2`.  This is why the run statements (`NoRunLimit`) and the digit-1 statements
(`OneDigitDensity`) are the same rung.  It gives no mechanism for either.
-/

namespace NormalNumbers.ConjecturePoolDigits

/-- The number of adjacent unequal pairs of a list. -/
def alternations : List ℕ → ℕ
  | a :: b :: l => (if a = b then 0 else 1) + alternations (b :: l)
  | _ => 0

/-- The ternary digits of `m`, least significant first, with every digit `1` deleted. -/
def skeleton (m : ℕ) : List ℕ := (Nat.digits 3 m).filter (· ≠ 1)

theorem skeleton_zero : skeleton 0 = [] := by simp [skeleton]

theorem skeleton_of_pos {m : ℕ} (hm : 0 < m) :
    skeleton m = if m % 3 = 1 then skeleton (m / 3) else m % 3 :: skeleton (m / 3) := by
  unfold skeleton
  rw [Nat.digits_def' (by norm_num) hm]
  by_cases h : m % 3 = 1 <;> simp [h]

theorem count_one_digits_of_pos {n : ℕ} (hn : 0 < n) :
    (Nat.digits 3 n).count 1 = (if n % 3 = 1 then 1 else 0) + (Nat.digits 3 (n / 3)).count 1 := by
  rw [Nat.digits_def' (by norm_num) hn, List.count_cons]
  by_cases h : n % 3 = 1 <;> simp [h] <;> omega

/-- **Carry identity, general form.**  With incoming carry `1` exactly when the pad letter `p` is
`2` (and `0` when `p = 0`): the digits `1` of `2m + carry` are the alternations of
`p · skeleton m · 0`. -/
theorem count_one_digits_two_mul_add (m : ℕ) :
    ∀ p : ℕ, (p = 0 ∨ p = 2) →
      (Nat.digits 3 (2 * m + if p = 2 then 1 else 0)).count 1 =
        alternations (p :: (skeleton m ++ [0])) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro p hp
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rcases hp with rfl | rfl <;> simp [skeleton_zero, alternations]
    · set c : ℕ := if p = 2 then 1 else 0 with hc
      have hc1 : c ≤ 1 := by rw [hc]; split_ifs <;> norm_num
      have hn : 0 < 2 * m + c := by omega
      have hq : m / 3 < m := Nat.div_lt_self hm (by norm_num)
      rw [count_one_digits_of_pos hn, skeleton_of_pos hm]
      have hd : m % 3 < 3 := Nat.mod_lt _ (by norm_num)
      have hmod : (2 * m + c) % 3 = (2 * (m % 3) + c) % 3 := by omega
      have hdiv : (2 * m + c) / 3 = 2 * (m / 3) + (2 * (m % 3) + c) / 3 := by omega
      rw [hmod, hdiv]
      generalize hdm : m % 3 = d at hd ⊢
      rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2) with rfl | rfl | rfl
      · -- digit 0: output `c`, carry reset to 0, pad letter becomes 0
        have := ih (m / 3) hq 0 (Or.inl rfl)
        simp only [if_neg (show (0:ℕ) ≠ 2 by norm_num), add_zero] at this
        have hc0 : (2 * 0 + c) / 3 = 0 := by omega
        rw [hc0, add_zero, this]
        rcases hp with rfl | rfl <;> simp [hc, alternations]
      · -- digit 1: carry unchanged, output `2 + c`, which is never 1
        have := ih (m / 3) hq p hp
        have hc0 : (2 * 1 + c) / 3 = c := by omega
        have hout : ¬ (2 * 1 + c) % 3 = 1 := by omega
        rw [← hc] at this
        rw [hc0, if_neg hout, zero_add, this]
        simp
      · -- digit 2: carry set to 1, output `1 + c`, pad letter becomes 2
        have := ih (m / 3) hq 2 (Or.inr rfl)
        rw [if_pos rfl] at this
        have hc0 : (2 * 2 + c) / 3 = 1 := by omega
        rw [hc0, this]
        rcases hp with rfl | rfl <;> simp [hc, alternations]

/-- **Carry identity.**  The number of ternary digits `1` of `2m` equals the number of
alternations of the word `0 · skeleton m · 0` (the `1`-deleted ternary word of `m`, padded by `0`
at both ends). -/
@[blueprint (title := "Carry identity: the ternary digits 1 of 2m are the 0-2 alternations of m")]
theorem count_one_digits_two_mul (m : ℕ) :
    (Nat.digits 3 (2 * m)).count 1 = alternations (0 :: (skeleton m ++ [0])) := by
  simpa using count_one_digits_two_mul_add m 0 (Or.inl rfl)

/-- The digits `1` of `2^(n+1)` are the `0 ↔ 2` switches of the `1`-deleted ternary word of
`2^n`, padded by `0` at both ends. -/
theorem count_one_digits_two_pow_succ (n : ℕ) :
    (Nat.digits 3 (2^(n+1))).count 1 = alternations (0 :: (skeleton (2^n) ++ [0])) := by
  rw [pow_succ, mul_comm]
  exact count_one_digits_two_mul _

/-- Known-answer control: the identity checked directly for `m < 3^7`. -/
theorem count_one_digits_two_mul_small :
    ∀ m < 3^7, (Nat.digits 3 (2 * m)).count 1 = alternations (0 :: (skeleton m ++ [0])) := by
  native_decide

end NormalNumbers.ConjecturePoolDigits
