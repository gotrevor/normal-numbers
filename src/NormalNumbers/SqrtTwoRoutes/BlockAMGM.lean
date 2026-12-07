/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.EscapeBlocks

/-!
# Block AM-GM for Cantor means

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", entry "WEIGHTED BLOCK
AM-GM").

* `prod_le_blocks`: for factors `0 ≤ g j ≤ 1` and `B` disjoint length-`ℓ` blocks `[a, a + ℓ)`,
  `a ∈ N`, inside `[0, L)`, `Π_(j<L) g j ≤ (1/B) Σ_(a ∈ N) (Π_(i<ℓ) g (a + i))^B`: drop the factors
  outside the blocks (each `≤ 1`), then weighted AM-GM on the block products.
* `cantor_le_blocks`: with `g j = ‖1 + e(β 4^j)‖/2`, the normalized Cantor sum
  `2^-L ‖Σ_(S ⊆ range L) e(β Σ_(j ∈ S) 4^j)‖` is at most the block mean of the `B`-th powers of
  the length-`ℓ` block products at the chosen starts.

**POSITIVE (kernel), elementary; a reduction lemma.**  It is the inequality behind the weighted
numerics (`experiments/allphase/weighted_good_starts.py`).  No bound on the block products is
proved; certifying good starts is the `P = 1` digit statistic recorded in the Maze.
-/

namespace NormalNumbers.SqrtTwoRoutes.BlockAMGM

open Finset EscapeBlocks

/-- **Block AM-GM.** -/
theorem prod_le_blocks (g : ℕ → ℝ) (hg0 : ∀ j, 0 ≤ g j) (hg1 : ∀ j, g j ≤ 1) (L ℓ : ℕ)
    (N : Finset ℕ) (hN : N.Nonempty) (hL : ∀ a ∈ N, a + ℓ ≤ L)
    (hsp : ∀ a ∈ N, ∀ b ∈ N, a ≠ b → a + ℓ ≤ b ∨ b + ℓ ≤ a) :
    ∏ j ∈ range L, g j ≤
      (1 / (N.card : ℝ)) * ∑ a ∈ N, (∏ i ∈ range ℓ, g (a + i)) ^ N.card := by
  set U := N.biUnion fun a => Ico a (a + ℓ) with hU
  have hdisj : (N : Set ℕ).PairwiseDisjoint fun a => Ico a (a + ℓ) := by
    intro a ha b hb hab
    rw [Function.onFun, Finset.disjoint_left]
    intro j hja hjb
    have h1 := mem_Ico.1 hja
    have h2 := mem_Ico.1 hjb
    rcases hsp a ha b hb hab with h | h <;> omega
  have hsub : U ⊆ range L := by
    intro j hj
    obtain ⟨a, ha, hja⟩ := mem_biUnion.1 hj
    have := mem_Ico.1 hja
    have := hL a ha
    exact mem_range.2 (by omega)
  have hdrop : ∏ j ∈ range L, g j ≤ ∏ j ∈ U, g j := by
    rw [← prod_sdiff hsub]
    exact mul_le_of_le_one_left (prod_nonneg fun j _ => hg0 j)
      (prod_le_one₀ (fun j _ => hg0 j) fun j _ => hg1 j)
  have hblk : ∏ j ∈ U, g j = ∏ a ∈ N, ∏ i ∈ range ℓ, g (a + i) := by
    rw [hU, prod_biUnion hdisj]
    refine prod_congr rfl fun a _ => ?_
    rw [← Nat.Ico_zero_eq_range, prod_Ico_eq_prod_range]
    simp
  set x : ℕ → ℝ := fun a => ∏ i ∈ range ℓ, g (a + i) with hx
  have hx0 : ∀ a, 0 ≤ x a := fun a => prod_nonneg fun i _ => hg0 _
  set B := N.card with hB
  have hBpos : 0 < B := card_pos.2 hN
  have hBR : (0 : ℝ) < B := by exact_mod_cast hBpos
  have hamgm := Real.geom_mean_le_arith_mean_weighted N (fun _ => 1 / (B : ℝ))
    (fun a => x a ^ B) (fun _ _ => by positivity)
    (by rw [sum_const, nsmul_eq_mul, ← hB]; field_simp) (fun a _ => pow_nonneg (hx0 a) _)
  have hroot : ∀ a ∈ N, (x a ^ B) ^ (1 / (B : ℝ)) = x a := fun a _ => by
    rw [one_div, Real.pow_rpow_inv_natCast (hx0 a) hBpos.ne']
  rw [prod_congr rfl hroot, ← mul_sum] at hamgm
  calc ∏ j ∈ range L, g j ≤ ∏ j ∈ U, g j := hdrop
    _ = ∏ a ∈ N, x a := hblk
    _ ≤ 1 / (B : ℝ) * ∑ a ∈ N, x a ^ B := hamgm

/-- **Block AM-GM for the Cantor sum** at any real frequency `β`. -/
theorem cantor_le_blocks (β : ℝ) (L ℓ : ℕ) (N : Finset ℕ) (hN : N.Nonempty)
    (hL : ∀ a ∈ N, a + ℓ ≤ L) (hsp : ∀ a ∈ N, ∀ b ∈ N, a ≠ b → a + ℓ ≤ b ∨ b + ℓ ≤ a) :
    ‖∑ S ∈ (range L).powerset, ee (β * ∑ j ∈ S, (4 : ℝ) ^ j)‖ ≤
      2 ^ L * ((1 / (N.card : ℝ)) *
        ∑ a ∈ N, (∏ i ∈ range ℓ, ‖1 + ee (β * 4 ^ (a + i))‖ / 2) ^ N.card) := by
  have e0 : ∀ S : Finset ℕ, β * ∑ j ∈ S, (4 : ℝ) ^ j = ∑ j ∈ S, β * 4 ^ j := fun S => by
    rw [mul_sum]
  simp only [e0]
  rw [prod_formula, norm_prod]
  set g : ℕ → ℝ := fun j => ‖1 + ee (β * 4 ^ j)‖ / 2 with hg
  have hg0 : ∀ j, 0 ≤ g j := fun j => by positivity
  have hg1 : ∀ j, g j ≤ 1 := fun j => by
    have := norm_one_add_le_two (β * 4 ^ j); simp only [hg]; linarith
  have h := prod_le_blocks g hg0 hg1 L ℓ N hN hL hsp
  have e1 : ∏ j ∈ range L, ‖1 + ee (β * 4 ^ j)‖ = 2 ^ L * ∏ j ∈ range L, g j := by
    simp only [hg, prod_div_distrib, prod_const, card_range]
    field_simp
  rw [e1]
  exact mul_le_mul_of_nonneg_left h (by positivity)

end NormalNumbers.SqrtTwoRoutes.BlockAMGM
