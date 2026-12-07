/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.EffectiveWitness

/-!
# The averaged Fejér transfer, and linear height from averaged attenuation

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts").  What a hit
needs is enough TOTAL attenuation of the coefficients on average over
the frequencies, not a uniform bound at each frequency.

* `fejerTransferL1`: if `Σ_{1 ≤ d < H} |2^(-|I|) Σ_{S ⊆ I} e(d x_S)| ≤ η` and
  `2η + 1/(4Hδ²) < 1`, some subset sum `x_S` lies within `δ` of `z` mod `1`.  Same averaging as
  `EscapeBlocks.fejerTransfer`; each off-diagonal pair `(h, h')` is charged to `d = |h - h'|`, at
  most `2H` pairs per `d` (`off_sum`).
* `AvgDecay K` (named, OPEN): for every `m` and `P` there is a start `B ≤ T = K (m + L)`,
  `L = log₂ P + 1`, such that the coefficients of the subset sums of `4^j/(P√2)`, `j ∈ [B, B + T)`,
  have average `Σ_{1 ≤ d < H} |c(d)| ≤ 1/4` at `H = 128·4^m P²`.
* `linear_height_of_avgDecay`: `AvgDecay K` gives the conclusion of
  `CantorSubsetRotation.sqrtTwo_witness` with `log₄ F < 2K(m + L)`: height LINEAR in `m`.

**CONDITIONAL (kernel edge).**  `fejerTransferL1` and the implication are proved; `AvgDecay` is
not.  Heuristically `|c(d)| ≈ (2/π)^T` on average, so some `K ≈ 4` should hold for large `m`;
nothing here proves it, and the uniform bound `EscapeBlocks.coef_bound` only reaches doubly
exponential height.  This is an interface for averaged or cumulative Fourier routes, not progress
on `AvgDecay` itself.
-/

namespace NormalNumbers.SqrtTwoRoutes.FejerAverage

open Finset EscapeBlocks EffectiveWitness

/-- Coefficients at `±d` have the same size. -/
theorem coef_norm_neg (I : Finset ℕ) (θ : ℕ → ℝ) (d : ℝ) :
    ‖∑ S ∈ I.powerset, ee (-d * ∑ j ∈ S, θ j)‖ = ‖∑ S ∈ I.powerset, ee (d * ∑ j ∈ S, θ j)‖ := by
  have e : ∀ S : Finset ℕ, ee (-d * ∑ j ∈ S, θ j) =
      (starRingEnd ℂ) (ee (d * ∑ j ∈ S, θ j)) := fun S => by rw [← ee_neg]; ring_nf
  simp only [e]
  rw [← map_sum, Complex.norm_conj]

/-- Each row of off-diagonal pairs is charged at most twice to each `d`. -/
theorem off_sum (G : ℕ → ℝ) (hG : ∀ k, 0 ≤ G k) (hG0 : G 0 = 0) (H h : ℕ) (hh : h < H) :
    ∑ h' ∈ range H, (G (h - h') + G (h' - h)) ≤ 2 * ∑ k ∈ range H, G k := by
  rw [sum_add_distrib, two_mul]
  refine add_le_add ?_ ?_
  · -- `h' ↦ h - h'`
    rw [← sum_range_add_sum_Ico _ (show h + 1 ≤ H by omega)]
    have h0 : ∑ h' ∈ Ico (h + 1) H, G (h - h') = 0 :=
      sum_eq_zero fun h' hh' => by
        rw [show h - h' = 0 by have := (mem_Ico.1 hh').1; omega, hG0]
    rw [h0, add_zero]
    have hr : ∑ h' ∈ range (h + 1), G (h - h') = ∑ k ∈ range (h + 1), G k := by
      rw [← sum_range_reflect]
      refine sum_congr rfl fun k hk => ?_
      rw [show h - (h + 1 - 1 - k) = k by have := mem_range.1 hk; omega]
    rw [hr]
    exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun _ _ _ => hG _
  · -- `h' ↦ h' - h`
    rw [← sum_range_add_sum_Ico _ (show h ≤ H by omega)]
    have h0 : ∑ h' ∈ range h, G (h' - h) = 0 :=
      sum_eq_zero fun h' hh' => by
        rw [show h' - h = 0 by have := mem_range.1 hh'; omega, hG0]
    rw [h0, zero_add, sum_Ico_eq_sum_range]
    have hr : ∑ k ∈ range (H - h), G (h + k - h) = ∑ k ∈ range (H - h), G k :=
      sum_congr rfl fun k _ => by rw [Nat.add_sub_cancel_left]
    rw [hr]
    exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun _ _ _ => hG _

/-- **The averaged finite Fejér transfer.** -/
theorem fejerTransferL1 (I : Finset ℕ) (θ : ℕ → ℝ) (H : ℕ) (η δ z : ℝ) (hH : 0 < H)
    (hδ : 0 < δ)
    (havg : ∑ d ∈ Ico 1 H, ‖∑ S ∈ I.powerset, ee (d * ∑ j ∈ S, θ j)‖ ≤ 2 ^ I.card * η)
    (hbal : 2 * η + 1 / (4 * H * δ ^ 2) < 1) :
    ∃ S ∈ I.powerset, dn (∑ j ∈ S, θ j - z) < δ := by
  by_contra hcon
  push Not at hcon
  set n := I.card
  set x : Finset ℕ → ℝ := fun S => ∑ j ∈ S, θ j with hx
  set c : ℝ → ℝ := fun d => ‖∑ S ∈ I.powerset, ee (d * x S)‖ with hc
  set G : ℕ → ℝ := fun k => if k = 0 then 0 else c k with hGdef
  have hG : ∀ k, 0 ≤ G k := fun k => by
    simp only [hGdef]; split_ifs
    · exact le_rfl
    · exact norm_nonneg _
  have hG0 : G 0 = 0 := by simp [hGdef]
  have hH' : (0 : ℝ) < H := by exact_mod_cast hH
  have hup : ∑ S ∈ I.powerset, ‖∑ h ∈ range H, ee (h * (x S - z))‖ ^ 2 ≤
      2 ^ n * (1 / (2 * δ)) ^ 2 := by
    calc _ ≤ ∑ S ∈ I.powerset, (1 / (2 * δ)) ^ 2 :=
          sum_le_sum fun S hS => pow_le_pow_left₀ (norm_nonneg _)
            (dirichlet_bound H _ δ hδ (hcon S hS)) 2
      _ = _ := by rw [sum_const, card_powerset, nsmul_eq_mul]; push_cast; ring
  -- each pair: diagonal `2^n`, off-diagonal at least `-c (h - h')`
  have hpair : ∀ h ∈ range H, ∀ h' ∈ range H,
      (2 ^ n : ℝ) * (if h = h' then 1 else 0) - (G (h - h') + G (h' - h)) ≤
        ∑ S ∈ I.powerset, Real.cos (2 * Real.pi * (((h : ℝ) - h') * (x S - z))) := by
    intro h _ h' _
    by_cases he : h = h'
    · subst he
      simp only [sub_self, zero_mul, mul_zero, Real.cos_zero, sum_const, card_powerset,
        if_true, nsmul_eq_mul, mul_one, Nat.sub_self, hG0, add_zero, sub_zero]
      simp [n]
    · simp only [he, if_false, mul_zero, zero_sub]
      set d : ℝ := (h : ℝ) - h'
      have hre : ∑ S ∈ I.powerset, Real.cos (2 * Real.pi * (d * (x S - z))) =
          (ee (-(d * z)) * ∑ S ∈ I.powerset, ee (d * x S)).re := by
        rw [mul_sum, Complex.re_sum]
        refine sum_congr rfl fun S _ => ?_
        rw [← ee_add, re_ee]; congr 1; ring
      have hcd : c d = G (h - h') + G (h' - h) := by
        rcases lt_or_gt_of_ne he with hlt | hgt
        · have h1 : h - h' = 0 := by omega
          have h2 : h' - h ≠ 0 := by omega
          simp only [hGdef, h1, h2, if_true, if_false, zero_add]
          have : d = -(((h' - h : ℕ) : ℝ)) := by
            rw [Nat.cast_sub hlt.le]; ring
          rw [this]
          exact coef_norm_neg I θ _
        · have h1 : h' - h = 0 := by omega
          have h2 : h - h' ≠ 0 := by omega
          simp only [hGdef, h1, h2, if_true, if_false, add_zero]
          rw [Nat.cast_sub hgt.le]
      rw [hre, ← hcd]
      have hb := Complex.abs_re_le_norm (ee (-(d * z)) * ∑ S ∈ I.powerset, ee (d * x S))
      rw [norm_mul, norm_ee, one_mul] at hb
      have := neg_abs_le (ee (-(d * z)) * ∑ S ∈ I.powerset, ee (d * x S)).re
      simp only [hc]
      linarith
  have hGsum : ∑ k ∈ range H, G k ≤ 2 ^ n * η := by
    rw [range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le 1) (show 1 ≤ H by omega)]
    simp only [Nat.Ico_zero_eq_range, range_one, sum_singleton, hG0, zero_add]
    calc ∑ k ∈ Ico 1 H, G k = ∑ k ∈ Ico 1 H, c k := sum_congr rfl fun k hk => by
          simp only [hGdef, show k ≠ 0 by have := (mem_Ico.1 hk).1; omega, if_false]
      _ ≤ 2 ^ n * η := havg
  have hlow : (2 ^ n : ℝ) * H - H * (2 * (2 ^ n * η)) ≤
      ∑ S ∈ I.powerset, ‖∑ h ∈ range H, ee (h * (x S - z))‖ ^ 2 := by
    simp only [norm_sq_sum]
    rw [sum_comm]
    have hrow : ∀ h ∈ range H, (2 ^ n : ℝ) - 2 * (2 ^ n * η) ≤ ∑ h' ∈ range H,
        ((2 ^ n : ℝ) * (if h = h' then 1 else 0) - (G (h - h') + G (h' - h))) := by
      intro h hh
      rw [sum_sub_distrib, ← mul_sum, sum_ite_eq (range H) h (fun _ => (1 : ℝ)), if_pos hh,
        mul_one]
      have := off_sum G hG hG0 H h (mem_range.1 hh)
      linarith
    calc (2 ^ n : ℝ) * H - H * (2 * (2 ^ n * η)) =
          ∑ h ∈ range H, ((2 ^ n : ℝ) - 2 * (2 ^ n * η)) := by
          rw [sum_const, card_range, nsmul_eq_mul]; ring
      _ ≤ ∑ h ∈ range H, ∑ h' ∈ range H,
            ((2 ^ n : ℝ) * (if h = h' then 1 else 0) - (G (h - h') + G (h' - h))) :=
          sum_le_sum hrow
      _ ≤ ∑ h ∈ range H, ∑ h' ∈ range H, ∑ S ∈ I.powerset,
            Real.cos (2 * Real.pi * (((h : ℝ) - h') * (x S - z))) :=
          sum_le_sum fun h hh => sum_le_sum fun h' hh' => hpair h hh h' hh'
      _ = _ := by
          refine sum_congr rfl fun h _ => ?_
          rw [sum_comm]
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have key : (1 : ℝ) - 2 * η ≤ (1 / (2 * δ)) ^ 2 / H := by
    have := hlow.trans hup
    rw [le_div_iff₀ hH']
    nlinarith
  have hb2 : 1 / (4 * H * δ ^ 2) = (1 / (2 * δ)) ^ 2 / H := by field_simp; ring
  rw [hb2] at hbal
  linarith

/-- **Averaged attenuation (named, OPEN).**  With `L = log₂ P + 1`, `T = K (m + L)` and
`H = 128·4^m P²`, some start `B ≤ T` has `Σ_{1 ≤ d < H} |c(d)| ≤ 1/4`, where `c(d)` is the
normalized coefficient of the subset sums of `4^j/(P√2)`, `j ∈ [B, B + T)`. -/
def AvgDecay (K : ℕ) : Prop :=
  ∀ m P : ℕ, 0 < P → ∃ B, B ≤ K * (m + (Nat.log 2 P + 1)) ∧
    ∑ d ∈ Ico 1 (128 * 4 ^ m * P ^ 2 : ℕ),
        ‖∑ S ∈ (Ico B (B + K * (m + (Nat.log 2 P + 1)))).powerset,
          ee ((d : ℝ) * ∑ j ∈ S, ((4 ^ j : ℕ) : ℝ) / (P * √2))‖ ≤
      2 ^ (K * (m + (Nat.log 2 P + 1))) * (1 / 4)

/-- **Linear height from averaged attenuation.** -/
theorem linear_height_of_avgDecay {K : ℕ} (hK : AvgDecay K) (m P : ℕ) (hP : 0 < P) :
    ∃ F y : ℕ, F &&& (F >>> 1) = 0 ∧ F < 4 ^ (2 * K * (m + (Nat.log 2 P + 1))) ∧ 0 < y ∧
      (∃ k : ℕ, y = 1 + P * k) ∧ (F : ℝ) < y * √2 ∧ (2 : ℝ) ^ m * (y * √2 - F) < 1 / 4 := by
  set T := K * (m + (Nat.log 2 P + 1)) with hT
  obtain ⟨B, hB, havg⟩ := hK m P hP
  set H := 128 * 4 ^ m * P ^ 2 with hHdef
  have hH : 0 < H := by positivity
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have hcard : (Ico B (B + T)).card = T := by rw [Nat.card_Ico]; omega
  have hHR : (H : ℝ) = 128 * 4 ^ m * P ^ 2 := by rw [hHdef]; push_cast; ring
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hq : 1 / (4 * H * (1 / (8 * √2 * 2 ^ m * P)) ^ 2) = (1 : ℝ) / 4 := by
    rw [hHR]
    have h4 : (4 : ℝ) ^ m = (2 ^ m) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h4]
    field_simp
    rw [h2]; ring
  obtain ⟨S, hS, hdn⟩ := fejerTransferL1 (Ico B (B + T)) (fun j => ((4 ^ j : ℕ) : ℝ) / (P * √2))
    H (1 / 4) (1 / (8 * √2 * 2 ^ m * P)) ((1 - 1 / (4 * 2 ^ m * √2) / 2) / P) hH
    (by positivity) (by rw [hcard]; exact havg) (by rw [hq]; norm_num)
  obtain ⟨F, y, hfib, -, hFt, hy, hk, hlo, hhi⟩ := witness_of_hit P m B (B + T) hP S hS hdn
  refine ⟨F, y, hfib, hFt.trans_le (Nat.pow_le_pow_right (by norm_num) ?_), hy, hk, hlo, hhi⟩
  rw [mul_assoc, two_mul]; omega

end NormalNumbers.SqrtTwoRoutes.FejerAverage
