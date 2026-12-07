/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.PlusOneGrid

/-!
# The large-order family `h = 2^K - 3`: legal width `2K` (direction H)

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", fibbinary cover).

This family has `ord_h(2) ≥ K (log₃ h - 1)`
while the frequency-one orbit has bounded `∑ ‖2^i/h‖²` over `cK` positions, so it is not a
small-order modulus and a high-order criterion cannot cover it.  A coarser argument
gives an `O(K)` cover through a positive-density seed and `CompressedGrid.sq_card`; this file is
a sharper, independent arithmetic cover, using the multiplier `2^(K+1) ≡ 6`.

* `rep3`: every `n` is `a + 3b` with `a`, `b` legal (strong induction on `n mod 4`:
  `2m`, `4m + 1 = (4a+1) + 3·4b`, `4m + 3 = 4a + 3(4b+1)`).
* `chain`: `x 0 = 3`, `x (j+1) = 4 x j + 7`, i.e. `x j = 16 G j + 3`.
* `rep6`: every `n` is `a + 6b` with `a`, `b` legal, or is some `x j` (even `n` from `rep3`;
  `4m + 1` from `rep3`; `4m + 3` recurses on `(n - 7)/4`).  One direction only: the chain
  contains every exception; that each chain member IS an exception is not proved here.
* `cover`: for `K ≥ 4`, every residue mod `2^K - 3` is a legal `F < 2^(2K)`:
  `F = a + 2^(K+1) b ≡ a + 6b` (bit `K` is a guard since `a ≤ v < 2^K`); a chain residue
  `x j` takes `F = 2^K + 16 G j ≡ 3 + 16 G j` when `2j + 4 ≤ K`, and `F = 2^(2K-1) + 16 G (j-1)`
  in the one colliding case `K = 2j + 3` (`2^(K-1) + 3 ≡ 2^(2K-1)`).

**POSITIVE (kernel), elementary.**  One-block width `2K` for a family of unbounded order
(numerically exact width `2K - 1`, `experiments/allphase/km3_audit.log`).  Scope: this family.
It shows a high-order modulus can have a linear-width arithmetic cover; it says nothing about
every odd `h`, which stays OPEN.  Whether `rep6`'s analogue holds for other small multipliers
(`h ∣ 2^K - m`) is a census question, not proved here.
-/

namespace NormalNumbers.SqrtTwoRoutes.MinusThreeGrid

open FibCover NafTriple SwitchGrid PlusOneGrid

/-- **Every `n` is `a + 3b`** with `a`, `b` legal. -/
theorem rep3 (n : ℕ) : ∃ a b : ℕ, Fib a ∧ Fib b ∧ a + 3 * b = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · exact ⟨0, 0, fib_zero, fib_zero, by omega⟩
    rcases (by omega : n % 2 = 0 ∨ n % 4 = 1 ∨ n % 4 = 3) with h2 | h1 | h3
    · obtain ⟨a, b, ha, hb, he⟩ := ih (n / 2) (by omega)
      exact ⟨2 * a, 2 * b, fib_two_mul' ha, fib_two_mul' hb, by omega⟩
    · obtain ⟨a, b, ha, hb, he⟩ := ih (n / 4) (by omega)
      exact ⟨4 * a + 1, 4 * b, fib_four_mul_one ha, fib_four_mul hb, by omega⟩
    · obtain ⟨a, b, ha, hb, he⟩ := ih (n / 4) (by omega)
      exact ⟨4 * a, 4 * b + 1, fib_four_mul ha, fib_four_mul_one hb, by omega⟩

/-- The exceptional chain `3, 19, 83, 339, …`. -/
def chain : ℕ → ℕ
  | 0 => 3
  | j + 1 => 4 * chain j + 7

theorem chain_eq (j : ℕ) : chain j = 16 * G j + 3 := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [chain, G, ih]; ring

/-- **`a + 6b`, or the chain.** -/
theorem rep6 (n : ℕ) : (∃ a b : ℕ, Fib a ∧ Fib b ∧ a + 6 * b = n) ∨ ∃ j, n = chain j := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases (by omega : n % 2 = 0 ∨ n % 4 = 1 ∨ n = 3 ∨ (n % 4 = 3 ∧ 7 ≤ n)) with
      h2 | h1 | h3 | ⟨h3, h7⟩
    · obtain ⟨a, b, ha, hb, he⟩ := rep3 (n / 2)
      exact Or.inl ⟨2 * a, b, fib_two_mul' ha, hb, by omega⟩
    · obtain ⟨a, b, ha, hb, he⟩ := rep3 (n / 4)
      exact Or.inl ⟨4 * a + 1, 2 * b, fib_four_mul_one ha, fib_two_mul' hb, by omega⟩
    · exact Or.inr ⟨0, h3⟩
    · rcases ih ((n - 7) / 4) (by omega) with ⟨a, b, ha, hb, he⟩ | ⟨j, hj⟩
      · exact Or.inl ⟨4 * a + 1, 4 * b + 1, fib_four_mul_one ha, fib_four_mul_one hb, by omega⟩
      · exact Or.inr ⟨j + 1, by simp only [chain]; omega⟩

theorem fib_sixteen_G (j : ℕ) : Fib (16 * G j) := by
  have := fib_four_mul (fib_four_mul (q4_G j).fib)
  rwa [← mul_assoc] at this

/-- **Cover.**  For `K ≥ 4`, every residue mod `2^K - 3` is a legal `F < 2^(2K)`. -/
theorem cover (K : ℕ) (hK : 4 ≤ K) (r : ℤ) :
    ∃ F : ℕ, Fib F ∧ F < 2 ^ (2 * K) ∧ ((2 ^ K - 3 : ℕ) : ℤ) ∣ (F : ℤ) - r := by
  have h16 : 16 ≤ 2 ^ K := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hK
  have hK1 : 2 ^ K = 2 * 2 ^ (K - 1) := by rw [← pow_succ']; congr 1; omega
  have h2K : 2 ^ (2 * K) = 2 ^ K * 2 ^ K := by rw [← pow_add]; ring_nf
  set h := 2 ^ K - 3 with hh
  have hcast : ((h : ℕ) : ℤ) = 2 ^ K - 3 := by
    rw [hh]; push_cast [Nat.cast_sub (by omega : 3 ≤ 2 ^ K)]; ring
  have hpos : (0 : ℤ) < h := by
    rw [hcast]
    have : (16 : ℤ) ≤ 2 ^ K := by exact_mod_cast h16
    linarith
  obtain ⟨v, hv⟩ : ∃ v : ℕ, (v : ℤ) = r % h :=
    ⟨(r % h).toNat, Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')⟩
  have hvh : v < h := by
    have : (v : ℤ) < h := by rw [hv]; exact Int.emod_lt_of_pos _ hpos
    exact_mod_cast this
  -- `r ≡ v`: it suffices to hit `v`.
  have hred : ∀ F : ℕ, (h : ℤ) ∣ (F : ℤ) - v → (h : ℤ) ∣ (F : ℤ) - r := by
    intro F hF
    have hdef := Int.emod_def r h
    have : (F : ℤ) - r = ((F : ℤ) - v) - h * (r / h) := by rw [hv, hdef]; ring
    rw [this]; exact dvd_sub hF (dvd_mul_right _ _)
  rcases rep6 v with ⟨a, b, ha, hb, he⟩ | ⟨j, hj⟩
  · -- `F = a + 2^(K+1) b ≡ a + 6b`.
    refine ⟨2 ^ (K + 1) * b + a, concat ha hb (by omega), ?_, hred _ ?_⟩
    · have hb1 : b + 1 ≤ 2 ^ (K - 1) := by omega
      have : 2 ^ (K + 1) * b + a < 2 ^ (K + 1) * (b + 1) := by
        have : a < 2 ^ (K + 1) := by rw [pow_succ]; omega
        nlinarith
      calc 2 ^ (K + 1) * b + a < 2 ^ (K + 1) * (b + 1) := this
        _ ≤ 2 ^ (K + 1) * 2 ^ (K - 1) := Nat.mul_le_mul_left _ hb1
        _ = 2 ^ (2 * K) := by rw [← pow_add]; congr 1; omega
    · refine ⟨2 * b, ?_⟩
      rw [hcast]
      have he' : (a : ℤ) + 6 * b = v := by exact_mod_cast he
      push_cast; rw [pow_succ]; linear_combination he'
  · -- a chain residue `v = 16 G j + 3`
    rw [chain_eq] at hj
    have e4 := G_eq j
    have hjK : 2 * j + 3 ≤ K := by
      by_contra hc
      have : 2 ^ (2 * j + 4) ≤ 16 * 4 ^ j := by
        rw [show 2 * j + 4 = 4 + 2 * j by ring, pow_add, pow_mul]; norm_num
      have : 2 ^ (K + 2) ≤ 2 ^ (2 * j + 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 2 ^ (K + 2) = 4 * 2 ^ K := by ring
      omega
    rcases (by omega : 2 * j + 4 ≤ K ∨ 2 * j + 3 = K) with hlt | heq
    · -- `F = 2^K + 16 G j`
      have hGl : 16 * G j < 2 ^ (K - 1) := by
        have : 2 ^ (2 * j + 4) ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hlt
        have : 2 ^ (2 * j + 4) = 16 * 4 ^ j := by
          rw [show 2 * j + 4 = 4 + 2 * j by ring, pow_add, pow_mul]; norm_num
        omega
      have hKe : K - 1 + 1 = K := by omega
      refine ⟨2 ^ (K - 1 + 1) * 1 + 16 * G j, concat (fib_sixteen_G j) (by decide) hGl, ?_,
        hred _ ?_⟩
      · rw [hKe, mul_one]
        have : 2 ^ K * 2 ≤ 2 ^ K * 2 ^ K := Nat.mul_le_mul_left _ (by omega)
        omega
      · refine ⟨1, ?_⟩
        rw [hcast, hj, hKe]; push_cast; ring
    · -- the colliding case `K = 2j + 3`: `F = 2^(2K-1) + 16 G (j-1)`
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have hGl : 16 * G i < 2 ^ (2 * K - 2) := by
        have := G_lt i
        have : 16 * 4 ^ i ≤ 2 ^ (2 * K - 2) := by
          rw [show 2 * K - 2 = 4 + 2 * i + (2 * K - 6 - 2 * i) by omega, pow_add, pow_add,
            pow_mul]
          have : 1 ≤ 2 ^ (2 * K - 6 - 2 * i) := Nat.one_le_two_pow
          norm_num; nlinarith
        omega
      have hKe : 2 * K - 2 + 1 = 2 * K - 1 := by omega
      refine ⟨2 ^ (2 * K - 2 + 1) * 1 + 16 * G i, concat (fib_sixteen_G i) (by decide) hGl,
        ?_, hred _ ?_⟩
      · rw [hKe, mul_one]
        have : 2 ^ (2 * K) = 2 * 2 ^ (2 * K - 1) := by rw [← pow_succ']; congr 1; omega
        have : 2 ^ (2 * K - 1) = 2 * 2 ^ (2 * K - 2) := by rw [← pow_succ']; congr 1; omega
        omega
      · -- `F - v = h (2^(K-1) + 1)`
        refine ⟨2 ^ (K - 1) + 1, ?_⟩
        have e1 : (2 : ℤ) ^ (2 * K - 1) = 2 ^ K * 2 ^ (K - 1) := by
          rw [← pow_add]; congr 1; omega
        have e2 : (2 : ℤ) ^ K = 2 * 2 ^ (K - 1) := by
          rw [← pow_succ']; congr 1; omega
        have e3 : (2 : ℤ) ^ (K - 1) = 16 * 4 ^ i := by
          rw [show K - 1 = 4 + 2 * i by omega, pow_add, pow_mul]; norm_num
        have eG : (3 : ℤ) * G i + 1 = 4 ^ i := by exact_mod_cast G_eq i
        rw [hcast, hj, hKe]
        simp only [G]; push_cast
        rw [e1, e2, e3]
        linear_combination (-(16 : ℤ)) * eG

end NormalNumbers.SqrtTwoRoutes.MinusThreeGrid
