/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.AffineCoefficients

/-!
# A freely chosen correlation window for the full quadratic family

Finite van der Corput is applied before taking any norm over roots or times.
The lag window is independent of the observation horizon. Its diagonal and
boundary errors are explicit; cancellation is still an open analytic input.
-/

namespace NormalNumbers.BorelClass.AffineWindow

open NormalNumbers AffineFourier AffineSecondMoment AffineCoefficients
  RadicalDerivative DecayAeNormal
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- Finite shift error. The interval proof follows `CastingOut.norm_sum_shift_sub`;
we keep this elementary input local to avoid importing the unrelated prime campaign. -/
theorem norm_sum_shift_sub (u : ℕ → ℂ) (hu : ∀ n, ‖u n‖ ≤ 1) (Q j : ℕ) :
    ‖(∑ n ∈ Finset.range Q, u n) - ∑ n ∈ Finset.range Q, u (n + j)‖ ≤ 2 * j := by
  have hshift : ∑ n ∈ Finset.range Q, u (n + j) =
      ∑ n ∈ Finset.Ico j (Q + j), u n := by
    rw [Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel]
    exact Finset.sum_congr rfl fun n _ => by rw [Nat.add_comm]
  have e1 := Finset.sum_Ico_consecutive u (Nat.zero_le j) (show j ≤ Q + j by omega)
  have e2 := Finset.sum_Ico_consecutive u (Nat.zero_le Q) (show Q ≤ Q + j by omega)
  have hid : (∑ n ∈ Finset.range Q, u n) - ∑ n ∈ Finset.range Q, u (n + j) =
      (∑ n ∈ Finset.Ico 0 j, u n) - ∑ n ∈ Finset.Ico Q (Q + j), u n := by
    rw [hshift, Finset.range_eq_Ico]
    linear_combination e2 - e1
  have hb (a c : ℕ) : ‖∑ n ∈ Finset.Ico a c, u n‖ ≤ ((c - a : ℕ) : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _n ∈ Finset.Ico a c, (1 : ℝ) := Finset.sum_le_sum fun n _ => hu n
      _ = _ := by simp
  rw [hid]
  have h1 := hb 0 j
  have h2 := hb Q (Q + j)
  simp only [Nat.sub_zero, Nat.add_sub_cancel_left] at h1 h2
  exact (norm_sub_le _ _).trans (by linarith)

set_option maxHeartbeats 800000 in
/-- Squared finite van der Corput, before any rootwise triangle inequality. -/
theorem sum_sq_le_window {α : Type*} (S : Finset α) (u : α → ℕ → ℂ)
    (hu : ∀ x ∈ S, ∀ n, ‖u x n‖ ≤ 1) (Q K : ℕ) :
    (K : ℝ) ^ 2 * (∑ x ∈ S, ‖∑ n ∈ Finset.range Q, u x n‖ ^ 2) ≤
      2 * Q * (∑ x ∈ S, ∑ n ∈ Finset.range Q,
        ‖∑ j ∈ Finset.range K, u x (n + j)‖ ^ 2) +
      8 * S.card * (K : ℝ) ^ 4 := by
  classical
  have hpoint (x : α) (hx : x ∈ S) :
      (K : ℝ) ^ 2 * ‖∑ n ∈ Finset.range Q, u x n‖ ^ 2 ≤
        2 * Q * (∑ n ∈ Finset.range Q,
          ‖∑ j ∈ Finset.range K, u x (n + j)‖ ^ 2) + 8 * (K : ℝ) ^ 4 := by
    let X : ℂ := ∑ n ∈ Finset.range Q, u x n
    let V : ℕ → ℂ := fun n => ∑ j ∈ Finset.range K, u x (n + j)
    have herr : ‖(K : ℂ) * X - ∑ n ∈ Finset.range Q, V n‖ ≤ 2 * (K : ℝ) ^ 2 := by
      have hconst : (K : ℂ) * X = ∑ _j ∈ Finset.range K, X := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [hconst, show (∑ n ∈ Finset.range Q, V n) =
          ∑ j ∈ Finset.range K, ∑ n ∈ Finset.range Q, u x (n + j) from Finset.sum_comm,
        ← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _j ∈ Finset.range K, 2 * (K : ℝ) := by
          apply Finset.sum_le_sum
          intro j hj
          have hjK : (j : ℝ) ≤ K := by exact_mod_cast (Finset.mem_range.mp hj).le
          exact (norm_sum_shift_sub (u x) (hu x hx) Q j).trans (by linarith)
        _ = _ := by simp; ring
    have htri : ‖(K : ℂ) * X‖ ≤
        2 * (K : ℝ) ^ 2 + ‖∑ n ∈ Finset.range Q, V n‖ := by
      calc
        _ ≤ ‖(K : ℂ) * X - ∑ n ∈ Finset.range Q, V n‖ +
            ‖∑ n ∈ Finset.range Q, V n‖ := by
          simpa only [sub_add_cancel] using norm_add_le ((K : ℂ) * X - ∑ n ∈ Finset.range Q, V n)
            (∑ n ∈ Finset.range Q, V n)
        _ ≤ _ := add_le_add herr le_rfl
    have hcs : ‖∑ n ∈ Finset.range Q, V n‖ ^ 2 ≤
        (Q : ℝ) * ∑ n ∈ Finset.range Q, ‖V n‖ ^ 2 := by
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
        (by simpa only [Finset.card_range] using
          (sq_sum_le_card_mul_sum_sq (s := Finset.range Q) (f := fun n => ‖V n‖)))
    have hs := pow_le_pow_left₀ (norm_nonneg _) htri 2
    rw [norm_mul, Complex.norm_natCast, mul_pow] at hs
    dsimp [X] at hs
    dsimp [V] at hcs
    nlinarith [sq_nonneg (2 * (K : ℝ) ^ 2 - ‖∑ n ∈ Finset.range Q, V n‖)]
  have hs := Finset.sum_le_sum hpoint
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    nsmul_eq_mul] at hs
  nlinarith [hs]

/-- A correlation averaged over the full time interval and full root family.
Only the two offsets, each below the chosen window, remain outside the norm. -/
noncomputable def windowCorr (S : Finset ℝ) (b Q T : ℕ) (h : ℤ) (j k : ℕ) : ℂ :=
  ∑ n ∈ Finset.range Q,
    rootSum S ((h : ℝ) * ((b : ℝ) ^ (T + n + j) - (b : ℝ) ^ (T + n + k)))

noncomputable def windowOffDiag (S : Finset ℝ) (b Q T K : ℕ) (h : ℤ) : ℝ :=
  ∑ j ∈ Finset.range K, ∑ k ∈ Finset.range K,
    if j = k then 0 else ‖windowCorr S b Q T h j k‖

theorem windowOffDiag_nonneg (S : Finset ℝ) (b Q T K : ℕ) (h : ℤ) :
    0 ≤ windowOffDiag S b Q T K h := by
  unfold windowOffDiag
  exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => by split <;> positivity

/-- All primitive coefficients and root branches remain inside the time sum's norm. -/
theorem windowCorr_eq_coefficients (H b Q T : ℕ) (h : ℤ) (j k : ℕ) :
    windowCorr (roots H) b Q T h j k =
      ∑ q ∈ primitiveBox H, ∑ x ∈ coefficientRoots q,
        ∑ n ∈ Finset.range Q,
          ee ((h : ℝ) * (b : ℝ) ^ (T + n) *
            ((b : ℝ) ^ j - (b : ℝ) ^ k) * x) := by
  unfold windowCorr
  simp_rw [rootSum_eq_coefficients]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q hq
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro n hn
  congr 1
  simp only [pow_add]
  ring

/-- An ordered window correlation is exactly the existing full primitive
coefficient lag sum, but on a shifted observation block.  Thus the bounded
window introduces no new coefficient statistic: its extra uniformity is in
the starting point of the short positive lag. -/
@[blueprint (title := "Window correlations are shifted primitive coefficient lag sums")]
theorem windowCorr_eq_shiftedCoefficientLag_of_le (H b Q T : ℕ) (h : ℤ)
    {j k : ℕ} (hjk : j ≤ k) :
    windowCorr (roots H) b Q T h j k =
      coefficientLag H b (T + k + Q) (T + j) (-h) (k - j) := by
  rw [windowCorr_eq_coefficients]
  unfold coefficientLag
  have hrange : T + k + Q - (T + j) - (k - j) = Q := by omega
  rw [hrange]
  apply Finset.sum_congr rfl
  intro q hq
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro n hn
  congr 1
  have hstart : (b : ℝ) ^ (T + j + n) = (b : ℝ) ^ (T + n) * (b : ℝ) ^ j := by
    rw [show T + j + n = T + n + j by omega, pow_add]
  have hpow : (b : ℝ) ^ k = (b : ℝ) ^ j * (b : ℝ) ^ (k - j) := by
    rw [← pow_add, Nat.add_sub_of_le hjk]
  rw [hstart, hpow]
  push_cast
  ring

/-- The reverse ordering gives the same shifted lag with the original mode. -/
theorem windowCorr_eq_shiftedCoefficientLag_of_ge (H b Q T : ℕ) (h : ℤ)
    {j k : ℕ} (hkj : k ≤ j) :
    windowCorr (roots H) b Q T h j k =
      coefficientLag H b (T + j + Q) (T + k) h (j - k) := by
  rw [windowCorr_eq_coefficients]
  unfold coefficientLag
  have hrange : T + j + Q - (T + k) - (j - k) = Q := by omega
  rw [hrange]
  apply Finset.sum_congr rfl
  intro q hq
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro n hn
  congr 1
  have hstart : (b : ℝ) ^ (T + k + n) = (b : ℝ) ^ (T + n) * (b : ℝ) ^ k := by
    rw [show T + k + n = T + n + k by omega, pow_add]
  have hpow : (b : ℝ) ^ j = (b : ℝ) ^ k * (b : ℝ) ^ (j - k) := by
    rw [← pow_add, Nat.add_sub_of_le hkj]
  rw [hstart, hpow]
  ring

/-- The window energy expands before any absolute values are taken. -/
theorem window_energy_eq (S : Finset ℝ) (b Q T K : ℕ) (h : ℤ) :
    (∑ x ∈ S, ∑ n ∈ Finset.range Q,
      ‖∑ j ∈ Finset.range K, ee ((h : ℝ) * (b : ℝ) ^ (T + (n + j)) * x)‖ ^ 2) =
      ∑ j ∈ Finset.range K, ∑ k ∈ Finset.range K,
        (windowCorr S b Q T h j k).re := by
  have hex (x : ℝ) (n : ℕ) := congrArg Complex.re
    (sq_norm_sum_ee (fun j => (h : ℝ) * (b : ℝ) ^ (T + (n + j)) * x) K)
  simp only [Complex.ofReal_re, Complex.re_sum] at hex
  simp_rw [hex]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext n; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  conv_lhs => arg 2; ext n; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  unfold windowCorr rootSum
  simp only [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro n hn
  apply Finset.sum_congr rfl
  intro x hx
  congr 2
  simp only [Nat.add_assoc]
  ring

/-- The diagonal is exactly the window length times the time/root mass. -/
theorem window_energy_le (S : Finset ℝ) (b Q T K : ℕ) (h : ℤ) :
    (∑ j ∈ Finset.range K, ∑ k ∈ Finset.range K,
      (windowCorr S b Q T h j k).re) ≤
      (K : ℝ) * Q * S.card + windowOffDiag S b Q T K h := by
  have hdiag (j : ℕ) : (windowCorr S b Q T h j j).re = (Q : ℝ) * S.card := by
    simp [windowCorr, rootSum, ee]
  calc
    _ ≤ ∑ j ∈ Finset.range K, ∑ k ∈ Finset.range K,
        ((if j = k then (Q : ℝ) * S.card else 0) +
          (if j = k then 0 else ‖windowCorr S b Q T h j k‖)) := by
      apply Finset.sum_le_sum
      intro j hj
      apply Finset.sum_le_sum
      intro k hk
      by_cases he : j = k
      · subst k; simp [hdiag]
      · simp only [he, if_false, zero_add]
        exact Complex.re_le_norm _
    _ = _ := by
      simp only [Finset.sum_add_distrib, windowOffDiag]
      congr 1
      have he : (∑ j ∈ Finset.range K, ∑ k ∈ Finset.range K,
          if j = k then (Q : ℝ) * S.card else 0) =
          ∑ _j ∈ Finset.range K, (Q : ℝ) * S.card := by
        apply Finset.sum_congr rfl
        intro j hj
        simp only [Finset.sum_ite_eq, if_pos hj]
      rw [he]
      simp [mul_assoc]


/-- The exact squared window majorant, with normalization by the original horizon. -/
noncomputable def windowCost (S : Finset ℝ) (b N T K : ℕ) (h : ℤ) : ℝ :=
  (2 * (N - T : ℕ) * ((K : ℝ) * (N - T : ℕ) * S.card +
      windowOffDiag S b (N - T) T K h) + 8 * S.card * (K : ℝ) ^ 4) /
    ((K : ℝ) ^ 2 * (N : ℝ) ^ 2)

/-- Short offset correlations control the full tail moment, unconditionally. -/
@[blueprint (title := "A freely chosen lag window bounds the full quadratic tail moment")]
theorem tailMoment_le_windowCost (S : Finset ℝ) (b N T K : ℕ) (h : ℤ)
    (hK : 0 < K) : tailMoment S b N T h ≤ windowCost S b N T K h := by
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have hs := sum_sq_le_window S
    (fun x n => ee ((h : ℝ) * (b : ℝ) ^ (T + n) * x))
    (fun x hx n => (norm_ee _).le) (N - T) K
  rw [window_energy_eq] at hs
  have he := window_energy_le S b (N - T) T K h
  have hb := hs.trans (add_le_add
    (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2 * ((N - T : ℕ) : ℝ))) le_rfl)
  have ht : tailMoment S b N T h =
      (∑ x ∈ S, ‖∑ n ∈ Finset.range (N - T),
        ee ((h : ℝ) * (b : ℝ) ^ (T + n) * x)‖ ^ 2) / (N : ℝ) ^ 2 := by
    unfold tailMoment tailMean
    simp only [Finset.sum_Ico_eq_sum_range]
    simp only [norm_div, Complex.norm_natCast, div_pow]
    rw [← Finset.sum_div]
  rw [ht, windowCost, ← div_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact (le_div_iff₀ (sq_pos_of_pos hKR)).mpr (by nlinarith [hb])

/-- A convenient upper form: diagonal, signed correlations, and shifting boundary. -/
theorem windowCost_le (S : Finset ℝ) (b N T K : ℕ) (h : ℤ)
    (hTN : T ≤ N) (hN : 0 < N) (hK : 0 < K) :
    windowCost S b N T K h ≤
      2 * S.card / K + 2 * windowOffDiag S b (N - T) T K h / ((K : ℝ) ^ 2 * N) +
        8 * S.card * ((K : ℝ) / N) ^ 2 := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have hQ : ((N - T : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N T
  have hD := windowOffDiag_nonneg S b (N - T) T K h
  unfold windowCost
  calc
    _ ≤ (2 * (N : ℝ) * ((K : ℝ) * N * S.card +
        windowOffDiag S b (N - T) T K h) + 8 * S.card * (K : ℝ) ^ 4) /
          ((K : ℝ) ^ 2 * (N : ℝ) ^ 2) := by gcongr
    _ = _ := by field_simp <;> ring

/-- Full signed-mode union; each correlation includes every primitive coefficient. -/
noncomputable def windowTotal (H b N T K R : ℕ) : ℝ :=
  ∑ h ∈ modes R, windowOffDiag (roots H) b (N - T) T K h

/-- Explicit deterministic and analytic costs for the genuine exception count. -/
noncomputable def windowBudget (H b N T K R : ℕ) : ℝ :=
  8 * R * (2 * (H : ℝ) + 1) ^ 3 * ((T : ℝ) / N) ^ 2 +
    16 * R * (2 * (H : ℝ) + 1) ^ 3 / K +
    64 * R * (2 * (H : ℝ) + 1) ^ 3 * ((K : ℝ) / N) ^ 2 +
    4 * windowTotal H b N T K R / ((K : ℝ) ^ 2 * N)

@[blueprint (title := "Short-window coefficient cancellation bounds the actual Fourier exceptions")]
theorem fourierBadPoints_lt_of_window_budget {b N T K R H M : ℕ}
    (hTN : T ≤ N) (hN : 0 < N) (hK : 0 < K) {delta : ℝ} (hd : 0 < delta)
    (hbudget : windowBudget H b N T K R < (M : ℝ) ^ 2 * delta ^ 2) :
    (fourierBadPoints b N R delta H).ncard < M ^ 2 := by
  apply fourierBadPoints_lt_of_tail_budget hTN hd
  apply lt_of_le_of_lt _ hbudget
  have hc : ((roots H).card : ℝ) ≤ 2 * (2 * (H : ℝ) + 1) ^ 3 := by
    exact_mod_cast card_roots_le H
  have hw (h : ℤ) : tailMoment (roots H) b N T h ≤
      4 * (2 * (H : ℝ) + 1) ^ 3 / K +
      2 * windowOffDiag (roots H) b (N - T) T K h / ((K : ℝ) ^ 2 * N) +
      16 * (2 * (H : ℝ) + 1) ^ 3 * ((K : ℝ) / N) ^ 2 := by
    refine (tailMoment_le_windowCost _ _ _ _ _ _ hK).trans
      ((windowCost_le _ _ _ _ _ _ hTN hN hK).trans ?_)
    calc
      _ ≤ 2 * (2 * (2 * (H : ℝ) + 1) ^ 3) / K +
          2 * windowOffDiag (roots H) b (N - T) T K h / ((K : ℝ) ^ 2 * N) +
          8 * (2 * (2 * (H : ℝ) + 1) ^ 3) * ((K : ℝ) / N) ^ 2 := by gcongr
      _ = _ := by ring
  have hh := add_le_add (prefix_cost_le H R N T)
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := modes R) (fun h _ => hw h)) (by norm_num : (0 : ℝ) ≤ 2))
  refine hh.trans_eq ?_
  unfold windowBudget windowTotal
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, card_modes,
    Nat.cast_mul, Nat.cast_ofNat, ← Finset.sum_div, ← Finset.mul_sum]
  ring

/-- The diagonal forces the window to grow with the actual height and mode mass.
A fixed short window is therefore not a certificate at growing affine height. -/
theorem window_budget_forces_window {H b N T K R M : ℕ} (hK : 0 < K)
    {delta : ℝ} (hb : windowBudget H b N T K R < (M : ℝ) ^ 2 * delta ^ 2) :
    16 * R * (2 * (H : ℝ) + 1) ^ 3 < (M : ℝ) ^ 2 * delta ^ 2 * K := by
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have htotal : 0 ≤ windowTotal H b N T K R :=
    Finset.sum_nonneg fun h _ => windowOffDiag_nonneg _ _ _ _ _ _
  have hdiag : 16 * R * (2 * (H : ℝ) + 1) ^ 3 / K ≤
      windowBudget H b N T K R := by
    unfold windowBudget
    have h1 : 0 ≤ 8 * (R : ℝ) * (2 * (H : ℝ) + 1) ^ 3 * ((T : ℝ) / N) ^ 2 := by positivity
    have h2 : 0 ≤ 64 * (R : ℝ) * (2 * (H : ℝ) + 1) ^ 3 * ((K : ℝ) / N) ^ 2 := by positivity
    have h3 : 0 ≤ 4 * windowTotal H b N T K R / ((K : ℝ) ^ 2 * N) := by positivity
    linarith
  exact (div_lt_iff₀ hKR).mp (hdiag.trans_lt hb)

/-- Known-false control: an arbitrary root set can be fully coherent at all offsets. -/
theorem windowCorr_singleton_zero (b Q T : ℕ) (h : ℤ) (j k : ℕ) :
    windowCorr {0} b Q T h j k = (Q : ℂ) := by
  simp [windowCorr, rootSum, ee]


/-- Even perfect off-diagonal cancellation leaves a quantitative horizon cost.
This is a limitation of this explicit window certificate, not of normality. -/
@[blueprint (title := "The short-window certificate has a cubic height-mode horizon floor")]
theorem window_budget_forces_horizon {H b N T K R M : ℕ}
    (hN : 0 < N) (hK : 0 < K) (hM : 0 < M) {delta : ℝ} (hd : 0 < delta)
    (hb : windowBudget H b N T K R < (M : ℝ) ^ 2 * delta ^ 2) :
    16384 * ((R : ℝ) * (2 * (H : ℝ) + 1) ^ 3) ^ 3 <
      (N : ℝ) ^ 2 * ((M : ℝ) ^ 2 * delta ^ 2) ^ 3 := by
  let A : ℝ := R * (2 * (H : ℝ) + 1) ^ 3
  let B : ℝ := (M : ℝ) ^ 2 * delta ^ 2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : 16 * A < B * K := by
    simpa [A, B, mul_assoc] using window_budget_forces_window hK hb
  have htotal : 0 ≤ windowTotal H b N T K R :=
    Finset.sum_nonneg fun h _ => windowOffDiag_nonneg _ _ _ _ _ _
  have hbound : 64 * A * ((K : ℝ) / N) ^ 2 ≤ windowBudget H b N T K R := by
    unfold windowBudget
    dsimp [A]
    have hp : 0 ≤ 8 * (R : ℝ) * (2 * (H : ℝ) + 1) ^ 3 * ((T : ℝ) / N) ^ 2 := by positivity
    have hk : 0 ≤ 16 * (R : ℝ) * (2 * (H : ℝ) + 1) ^ 3 / K := by positivity
    have ht : 0 ≤ 4 * windowTotal H b N T K R / ((K : ℝ) ^ 2 * N) := by positivity
    nlinarith
  have h2 : 64 * A * (K : ℝ) ^ 2 < B * (N : ℝ) ^ 2 := by
    have hh := hbound.trans_lt hb
    change 64 * A * ((K : ℝ) / N) ^ 2 < B at hh
    rw [div_pow, ← mul_div_assoc] at hh
    exact (div_lt_iff₀ (sq_pos_of_pos hNR)).mp hh
  have hs : (16 * A) ^ 2 ≤ (B * K) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1.le 2
  have hlo := mul_le_mul_of_nonneg_left hs (show 0 ≤ 64 * A by positivity)
  have hhi := mul_lt_mul_of_pos_right h2 (sq_pos_of_pos hB)
  change 16384 * A ^ 3 < (N : ℝ) ^ 2 * B ^ 3
  nlinarith [hlo, hhi]

/-- Exact coherent off-diagonal mass for the singleton control. -/
theorem windowOffDiag_singleton_zero (b Q T K : ℕ) (h : ℤ) :
    windowOffDiag {0} b Q T K h = (K : ℝ) * ((K : ℝ) - 1) * Q := by
  unfold windowOffDiag
  simp only [windowCorr_singleton_zero, Complex.norm_natCast]
  have he (j k : ℕ) : (if j = k then (0 : ℝ) else Q) =
      (Q : ℝ) - (if j = k then (Q : ℝ) else 0) := by split <;> simp_all
  simp_rw [he, Finset.sum_sub_distrib]
  have hrow (j : ℕ) (hj : j ∈ Finset.range K) :
      (∑ k ∈ Finset.range K, if j = k then (Q : ℝ) else 0) = Q := by
    rw [Finset.sum_ite_eq, if_pos hj]
  rw [Finset.sum_congr rfl hrow]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- Window enlargement cannot supply cancellation for a coherent family. -/
theorem windowCost_singleton_zero (b N T K : ℕ) (h : ℤ) (hK : 0 < K) :
    windowCost {0} b N T K h =
      2 * (((N - T : ℕ) : ℝ) / N) ^ 2 + 8 * ((K : ℝ) / N) ^ 2 := by
  have hKR : (K : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hK)
  unfold windowCost
  rw [windowOffDiag_singleton_zero]
  simp only [Finset.card_singleton, Nat.cast_one]
  by_cases hN : N = 0
  · simp [hN]
  · have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast hN
    field_simp
    <;> ring

end NormalNumbers.BorelClass.AffineWindow
