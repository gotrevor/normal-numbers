/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RidoutEscape

/-!
# Escape-count Fourier bound for arbitrary block endpoints

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts").  Used by
`RidoutLines`, where each frequency `h` gets its OWN adaptive block schedule.

* `Esc P h a i`: block `[a i, a (i+1))` holds an escape `‖h 4^j/(P√2)‖ ≥ 1/8`.
* `block_trivial`: any block has product at most `2^(length)`.
* `coef_bound_count`: for ANY nondecreasing endpoints `a` and any `h`,
  `Π_{j ∈ [a 0, a t)} |1 + e(h 4^j/(P√2))| ≤ 2^(a t - a 0) (15/16)^E`, `E` = number of blocks
  `i < t` holding an escape.  A block without an escape only loses its `15/16`.
-/

namespace NormalNumbers.SqrtTwoRoutes.RidoutCount

open Finset EscapeBlocks RidoutEscape

/-- Block `i` of the endpoints `a` holds an escape for `h`. -/
def Esc (P h : ℕ) (a : ℕ → ℕ) (i : ℕ) : Prop :=
  ∃ j, a i ≤ j ∧ j < a (i + 1) ∧ 1 / 8 ≤ dn ((h * 4 ^ j : ℕ) / (P * √2))

/-- A block without an escape still has product at most `2^(length)`. -/
theorem block_trivial (P h a b : ℕ) :
    ∏ j ∈ Ico a b, ‖1 + ee ((h * 4 ^ j : ℕ) / (P * √2))‖ ≤ 2 ^ (b - a) := by
  refine (prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => norm_one_add_le_two _).trans
    (le_of_eq ?_)
  rw [prod_const, Nat.card_Ico]

open Classical in
/-- **Escape-count product bound**, any nondecreasing block endpoints. -/
theorem coef_bound_count (P h : ℕ) (a : ℕ → ℕ) (ha : Monotone a) (t : ℕ) :
    ∏ j ∈ Ico (a 0) (a t), ‖1 + ee ((h * 4 ^ j : ℕ) / (P * √2))‖ ≤
      2 ^ (a t - a 0) * (15 / 16) ^ ((range t).filter (Esc P h a)).card := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h0t : a 0 ≤ a t := ha (Nat.zero_le t)
    have htt : a t ≤ a (t + 1) := ha (Nat.le_succ t)
    rw [← prod_Ico_consecutive _ h0t htt, range_add_one, filter_insert]
    have hsplit : a (t + 1) - a 0 = (a t - a 0) + (a (t + 1) - a t) := by omega
    have hnot : t ∉ (range t).filter (Esc P h a) := by simp
    have hpos : (0 : ℝ) ≤ 2 ^ (a t - a 0) * (15 / 16) ^ ((range t).filter (Esc P h a)).card := by
      positivity
    by_cases hE : Esc P h a t
    · rw [if_pos hE, card_insert_of_notMem hnot, hsplit, pow_add, pow_succ]
      have hb := block_of_escape P h (a t) (a (t + 1)) hE
      calc (∏ j ∈ Ico (a 0) (a t), ‖1 + ee ((h * 4 ^ j : ℕ) / (P * √2))‖) *
            ∏ j ∈ Ico (a t) (a (t + 1)), ‖1 + ee ((h * 4 ^ j : ℕ) / (P * √2))‖
          ≤ (2 ^ (a t - a 0) * (15 / 16) ^ ((range t).filter (Esc P h a)).card) *
              (2 ^ (a (t + 1) - a t) * (15 / 16)) :=
            mul_le_mul ih hb (prod_nonneg fun _ _ => norm_nonneg _) hpos
        _ = _ := by ring
    · rw [if_neg hE, hsplit, pow_add]
      have hb := block_trivial P h (a t) (a (t + 1))
      calc (∏ j ∈ Ico (a 0) (a t), ‖1 + ee ((h * 4 ^ j : ℕ) / (P * √2))‖) *
            ∏ j ∈ Ico (a t) (a (t + 1)), ‖1 + ee ((h * 4 ^ j : ℕ) / (P * √2))‖
          ≤ (2 ^ (a t - a 0) * (15 / 16) ^ ((range t).filter (Esc P h a)).card) *
              2 ^ (a (t + 1) - a t) :=
            mul_le_mul ih hb (prod_nonneg fun _ _ => norm_nonneg _) hpos
        _ = _ := by ring

end NormalNumbers.SqrtTwoRoutes.RidoutCount
