/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.SieveBudget
import NormalNumbers.SqrtTwoRoutes.SieveBridge

namespace NormalNumbers.SqrtTwoRoutes.CantorGrowingBudget
open Finset SieveBudget

/-- The small-prime survivors outweigh the large-prime loss for the shrinking
tent of width 2^(-⌊log₂(L)/512⌋). All counts use the same raw scale N. -/
theorem survivors_exceed_loss :
  ∀ L : ℕ, 2^5 ≤ L → ∀ (X P : Finset ℕ) (w : ℕ → ℝ) (N ε loss : ℝ) (rb : ℕ),
    (∀ x ∈ X, 0 ≤ w x) → (∀ p ∈ P, 2 ≤ p) → 0 < N → N * (1 / (16 * 2 ^ (ell L / 512))) ≤ SieveBridge.A X w ∅ → 0 ≤ ε →
    ε ≤ N * (1 / 2) ^ (400 * ell L ^ 2) →
    (∀ T ∈ P.powerset.filter (fun T => T.card ≤ tOf L),
      |SieveBridge.A X w T - SieveBridge.A X w ∅ / ∏ p ∈ T, (p : ℝ)| ≤ ε) →
    P.card ≤ 4 * L + 8 → rb ≤ 4 * L + 8 → loss ≤ N * rb / 2 ^ aOf L →
    loss < ∑ x ∈ X, if ∀ p ∈ P, ¬ p ∣ x then w x else 0 := by
  intro L hL X P w N ε loss rb hw hP hN hA hε0 hε hAT hr hrb hloss
  have hl : 5 ≤ ell L := Nat.le_log_of_pow_le (by norm_num) hL
  let E : ℝ := 2 ^ (ell L / 512)
  have hp : 0 < E := by positivity
  have hwid : 544 * (16 * E) < ((2:ℝ) ^ ell L) ^ 4 := by
    rw [← pow_mul]
    calc
      _ < (2:ℝ) ^ (14 + ell L / 512) := by rw [pow_add]; change 544 * (16*E) < 2^14 * E; linarith
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have hscale : 544 < 1 / (16 * E) * ((2:ℝ) ^ ell L) ^ 4 := by
    rw [one_div_mul_eq_div]
    exact (lt_div_iff₀ (by positivity)).mpr hwid
  have hnS := card_small_le (by omega : 1 ≤ ell L) P (succ_le_pow hr)
  have hpos := budget_pos_at (by positivity) (by omega : 1 ≤ ell L) hscale
    N _ ε loss P.card rb _ hN hA hε0 hε hnS hr hrb hloss
  have hbr := SieveBridge.sieve_bridge X P w hw hP (tOf L) (tOf_odd L) ε hAT
  linarith

#print axioms survivors_exceed_loss
end NormalNumbers.SqrtTwoRoutes.CantorGrowingBudget
