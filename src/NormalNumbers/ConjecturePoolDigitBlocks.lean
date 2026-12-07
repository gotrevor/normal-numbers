/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace NormalNumbers.ConjecturePoolDigitBlocks

/-- Above a known prefix u of length l, multiplication by d sends the next block
a to these r output digits. -/
def outputBlock (d u l r : ℕ) (a : Fin (3^r)) : Fin (3^r) :=
  ⟨(d*u / 3^l + d*a.val) % 3^r, Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 3))⟩

/-- Extracting the actual output digits gives the affine block map including its carry. -/
theorem outputBlock_eq_digits (d u l r : ℕ) (a : Fin (3^r)) :
    (outputBlock d u l r a).val = (d*(u + 3^l*a.val)) % 3^(l+r) / 3^l := by
  unfold outputBlock
  rw [pow_add, Nat.mod_mul_right_div_self, Nat.mul_add, Nat.mul_left_comm d (3^l),
    Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 3))]

/-- Each target block has exactly one possible input block once the lower digits
are fixed.  The multiplier can be any unit modulo the block modulus. -/
theorem outputBlock_bijective {d : ℕ} (u l r : ℕ) (hd : Nat.Coprime (3^r) d) :
    Function.Bijective (outputBlock d u l r) := by
  apply (Finite.injective_iff_bijective).mp
  intro a b hab
  have hsum : d*u / 3^l + d*a.val ≡ d*u / 3^l + d*b.val [MOD 3^r] :=
    congrArg Fin.val hab
  have h := Nat.ModEq.cancel_left_of_coprime hd (Nat.ModEq.add_left_cancel' _ hsum)
  exact Fin.ext (by simpa only [Nat.ModEq, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] using h)

/-- In a conditional block law, any bound on individual input probabilities also
bounds the probability of each observed word. -/
theorem word_weight_le {d : ℕ} (u l r : ℕ) (hd : Nat.Coprime (3^r) d)
    (mass : Fin (3^r) → ℝ) {B : ℝ} (hm : ∀ a, mass a ≤ B) (w : Fin (3^r)) :
    ∑ a ∈ Finset.univ.filter (fun a => outputBlock d u l r a = w), mass a ≤ B := by
  obtain ⟨a,ha⟩ := (outputBlock_bijective u l r hd).surjective w
  rw [← ha]
  simpa only [Function.Injective.eq_iff (outputBlock_bijective u l r hd).injective,
    Finset.filter_eq', Finset.mem_univ, if_true, Finset.sum_singleton] using hm a

/-- On a fixed lower-prefix cylinder, the integral of the column count is at most
the number of eligible rows times the largest continuation mass.  The same random
digits drive every row in the column. -/
theorem column_word_weight_le (A : Finset ℕ) (u l r : ℕ)
    (mass : Fin (3^r) → ℝ) {B : ℝ} (hm : ∀ a, mass a ≤ B) (w : Fin (3^r)) :
    ∑ a, mass a * ((A.filter (fun n => outputBlock (2^n) u l r a = w)).card : ℝ)
      ≤ (A.card : ℝ)*B := by
  classical
  have hrewrite (a : Fin (3^r)) :
      mass a * ((A.filter (fun n => outputBlock (2^n) u l r a = w)).card : ℝ) =
        ∑ n ∈ A, if outputBlock (2^n) u l r a = w then mass a else 0 := by
    rw [← Finset.sum_filter]
    simp [mul_comm]
  simp_rw [hrewrite]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _n ∈ A, B := by
      apply Finset.sum_le_sum
      intro n _
      rw [← Finset.sum_filter]
      exact word_weight_le u l r (((by decide : Nat.Coprime 3 2).pow_left _).pow_right _) mass hm w
    _ = _ := by simp

end NormalNumbers.ConjecturePoolDigitBlocks
