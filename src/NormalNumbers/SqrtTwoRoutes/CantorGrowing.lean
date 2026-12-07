/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.CantorAssembly
import NormalNumbers.SqrtTwoRoutes.CantorMass

/-!
# A logarithmically growing gap at every late cut (off-resonance sieve)

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", off-resonance sieve).

The fixed-gap sieve (`CantorAssembly.cantorSieve_of`) with the gap allowed to depend on the scale:
`gapOf L = log₂ L / 512 - 3`.

* `CantorSieveAt μ` and `slow_all_late_growing`: the cut transfer of `FibSieve.slow_all_late` with
  `m = μ (ℓ/4)`; every late cut gets `SlowUnit (q N) (ℓ + μ (ℓ/4) + 1)`.
* `mass_growing`: the rated mass `CantorMass.mass_budget` at `E = 2^(log₂ L/512)`,
  `D = 2^(10 + 4 log₂ L/512)` from `DOneDecay` (the `d = 1` Cantor means decay like
  `2^-(log₂ L/24)` at `0 < |k| ≤ 2^(log₂ L/64)`), giving mass `2^L/(16 E)`.
* `cantorSieveAt_of`: `sieve_core` at each scale with the variable-density budget `BudgetVar`
  (`c = 1/(16 · 2^(log₂ L/512))`) and `MeanUniform`.
* `growing_gap`: `BudgetVar`, `MeanUniform`, `DOneDecay` give, at every late cut,
  `SlowUnit (q N) (ℓ + gapOf (ℓ/4) + 1)`, a gap growing like `log₂ ℓ/512`.

**POSITIVE (kernel), conditional here on three named Props**: `BudgetVar`
(`CantorGrowingBudget.survivors_exceed_loss`), `MeanUniform` (
`mean_uniform`) and `DOneDecay` (a Liouville-run bound).  Scope:
an explicit gap growing like `log ℓ`; it does NOT reach `δ ℓ`, nothing about `11` recurring.
-/

namespace NormalNumbers.SqrtTwoRoutes.CantorGrowing

open Finset CantorSmoothing CantorTent CantorJackson CantorAssembly CantorMass
open NormalNumbers.SqrtTwoRoutes.Newton NormalNumbers.SqrtTwoRoutes.AllPhase
  NormalNumbers.SqrtTwoRoutes.AllPhasePell

/-! ## The transfer with a scale-dependent gap -/

/-- **The Cantor sieve with a scale-dependent gap** `μ L`. -/
def CantorSieveAt (μ : ℕ → ℕ) : Prop :=
  ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ Q : ℕ, Q % 2 = 1 → Q < 2 ^ (4 * L + 8) →
    ∃ p : ℕ × ℕ, Good (μ L) p ∧ p.2 < 4 ^ L ∧ Nat.Coprime p.2 Q

/-- **Transfer: every late cut, growing gap.** -/
theorem slow_all_late_growing (μ : ℕ → ℕ) (hμ : ∀ L, 3 ≤ L → μ L + 3 ≤ L)
    (h : CantorSieveAt μ) :
    ∃ N₀, ∀ N, N₀ ≤ N → SlowUnit (q N) (N - e N + μ ((N - e N) / 4) + 1) := by
  obtain ⟨L₀, hL⟩ := h
  refine ⟨max 24 (8 * L₀ + 8), fun N hN => ?_⟩
  have h24 : 24 ≤ N := le_trans (le_max_left _ _) hN
  have hNL : 8 * L₀ + 8 ≤ N := le_trans (le_max_right _ _) hN
  have hl := ell_half N (by omega)
  set ℓ := N - e N with hℓ
  obtain ⟨mlo, mhi⟩ := mantissa N (by omega)
  rw [← hℓ] at mlo mhi
  have hhi : q N < 2 ^ (ℓ + 1) := by
    have hs2 : √2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hP : (0 : ℝ) < 2 ^ ℓ := by positivity
    have : (q N : ℝ) < 2 ^ (ℓ + 1) := by rw [pow_succ]; nlinarith
    exact_mod_cast this
  set L := ℓ / 4 with hLdef
  have hL3 : 3 ≤ L := by omega
  have hm := hμ L hL3
  set m := μ L with hmdef
  have hodd : q N % 2 = 1 := Nat.odd_iff.1 (q_odd N)
  have hQ : q N < 2 ^ (4 * L + 8) :=
    lt_of_lt_of_le hhi (Nat.pow_le_pow_right (by norm_num) (by omega))
  obtain ⟨⟨F, y⟩, ⟨hy, hfib, hlo', hgap⟩, hyL, hco⟩ := hL L (by omega) (q N) hodd hQ
  simp only at hy hfib hlo' hgap hyL hco
  have h2 : 2 ^ (m + 2) * y ≤ q N := by
    have h4 : (4 : ℕ) ^ L = 2 ^ (2 * L) := by rw [pow_mul]; norm_num
    have : 2 ^ (m + 2) * y < 2 ^ (m + 2) * 2 ^ (2 * L) :=
      Nat.mul_lt_mul_of_pos_left (h4 ▸ hyL) (by positivity)
    have : 2 ^ (m + 2) * 2 ^ (2 * L) ≤ 2 ^ ℓ := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hco2 : Nat.Coprime (2 * y) (q N) :=
    Nat.Coprime.mul_left (Nat.coprime_two_left.2 (q_odd N)) hco
  exact approx_slow N m F y hy hlo' hgap hfib h2 hco2

/-! ## The inputs -/

/-- The gap `log₂ L / 512 - 3`. -/
def gapOf (L : ℕ) : ℕ := ell L / 512 - 3

/-- **The variable-density budget** (`CantorGrowingBudget.survivors_exceed_loss`;
open here). -/
def BudgetVar : Prop :=
  ∀ L : ℕ, 2 ^ 5 ≤ L → BudgetAt L (1 / (16 * 2 ^ (ell L / 512)))

/-- **Decay of the `d = 1` Cantor means** at `0 < |k| ≤ 2^(log₂ L/64)` (open here). -/
def DOneDecay : Prop :=
  ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ k : ℤ, k ≠ 0 → k.natAbs ≤ 2 ^ (Nat.log 2 L / 64) →
    ‖CantorAssembly.cMean L ((k : ℝ) / Real.sqrt 2)‖ ≤ (1 / 2) ^ (Nat.log 2 L / 24)

/-! ## The rated mass at the growing width -/

set_option exponentiation.threshold 5000 in
theorem mass_growing (hD : DOneDecay) :
    ∃ L₀, ∀ L ≥ L₀, (1 / (16 * 2 ^ (ell L / 512)) : ℝ) * 2 ^ L ≤
      ∑ S ∈ (range L).powerset,
        wT ((1 / 2) ^ (gapOf L + 3)) (((∑ i ∈ S, (4 : ℕ) ^ i : ℕ) : ℝ) / √2) := by
  obtain ⟨L1, h1⟩ := hD
  refine ⟨max L1 (2 ^ 4096), fun L hL => ?_⟩
  have hL1 : L1 ≤ L := le_of_max_le_left hL
  have hℓ : 4096 ≤ ell L := Nat.le_log_of_pow_le (by norm_num) (le_of_max_le_right hL)
  set ℓ := ell L with hℓdef
  set K := ℓ / 512 with hK
  have hK8 : 8 ≤ K := by omega
  have hgap : gapOf L + 3 = K := by unfold gapOf; rw [← hℓdef, ← hK]; omega
  rw [hgap]
  set E : ℕ := 2 ^ K with hE
  set D : ℕ := 2 ^ (10 + 4 * K) with hDdef
  have hEpos : 0 < E := by positivity
  have hwidth : ((1 : ℝ) / 2) ^ K = 1 / (E : ℝ) := by rw [hE]; push_cast; rw [one_div_pow]
  rw [hwidth]
  have hDsq : 32 * (E : ℝ) ^ 2 ≤ Real.sqrt (D + 1) := by
    have e : ((D : ℕ) : ℝ) = (32 * (E : ℝ) ^ 2) ^ 2 := by
      rw [hDdef, hE]; push_cast
      rw [show 10 + 4 * K = 5 * 2 + 2 * K * 2 by ring, pow_add, pow_mul, pow_mul]
      norm_num; ring
    calc 32 * (E : ℝ) ^ 2 = Real.sqrt ((32 * (E : ℝ) ^ 2) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (D + 1) := Real.sqrt_le_sqrt (by rw [e]; linarith)
  have hdec : ∀ k ∈ Icc (-(D : ℤ)) D, k ≠ 0 →
      ‖∑ S ∈ (range L).powerset, eC (k * (((∑ i ∈ S, (4 : ℕ) ^ i : ℕ) : ℝ) / √2))‖ ≤
        ((range L).powerset.card : ℝ) / (16 * E * (2 * D + 1)) := by
    intro k hk hk0
    have hkD : k.natAbs ≤ D := by
      have h1 : (k.natAbs : ℤ) ≤ D := by
        rw [Int.natCast_natAbs]; exact abs_le.2 (mem_Icc.1 hk)
      exact_mod_cast h1
    have hDl : D ≤ 2 ^ (Nat.log 2 L / 64) :=
      Nat.pow_le_pow_right (by norm_num) (by rw [show Nat.log 2 L = ℓ from rfl]; omega)
    have hmean := h1 L hL1 k hk0 (hkD.trans hDl)
    rw [show Nat.log 2 L = ℓ from rfl] at hmean
    have hs := sum_eq_mean L 1 k
    simp only [Nat.cast_one, one_mul] at hs
    rw [hs, norm_mul, card_powerset, card_range]
    push_cast
    rw [norm_pow, Complex.norm_ofNat]
    have hDpos : (0 : ℝ) < 16 * E * (2 * D + 1) := by positivity
    rw [le_div_iff₀ hDpos, mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (mul_one _).le
    have hbig : (16 * (E : ℝ) * (2 * D + 1)) ≤ 2 ^ (ℓ / 24) := by
      have hn : 16 * E * (2 * D + 1) ≤ 2 ^ (ℓ / 24) := by
        have h2D : 2 * D + 1 ≤ 2 ^ (12 + 4 * K) := by
          have e : 2 ^ (12 + 4 * K) = 4 * D := by
            rw [hDdef, show 12 + 4 * K = 2 + (10 + 4 * K) by ring, pow_add]; norm_num
          have : 1 ≤ D := Nat.one_le_two_pow
          omega
        calc 16 * E * (2 * D + 1) ≤ 2 ^ 4 * 2 ^ K * 2 ^ (12 + 4 * K) := by
              rw [hE]; gcongr; norm_num
          _ = 2 ^ (16 + 5 * K) := by rw [← pow_add, ← pow_add]; ring_nf
          _ ≤ 2 ^ (ℓ / 24) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast hn
    calc ‖CantorAssembly.cMean L ((k : ℝ) / √2)‖ * (16 * E * (2 * D + 1))
        ≤ (1 / 2 : ℝ) ^ (ℓ / 24) * 2 ^ (ℓ / 24) :=
          mul_le_mul hmean hbig hDpos.le (by positivity)
      _ = 1 := by rw [← mul_pow]; norm_num
  have h := mass_budget (range L).powerset (fun S => ∑ i ∈ S, (4 : ℕ) ^ i) E hEpos D hDsq hdec
  rw [card_powerset, card_range] at h
  simp only [Nat.cast_pow, Nat.cast_ofNat] at h
  have e : (1 / (16 * 2 ^ K) : ℝ) * 2 ^ L = 2 ^ L / (16 * E) := by rw [hE]; push_cast; ring
  rw [e]
  exact h

/-! ## The assembly -/

theorem gapOf_le (L : ℕ) (hL : 3 ≤ L) : gapOf L + 3 ≤ L := by
  unfold gapOf ell
  have : Nat.log 2 L ≤ L := (Nat.log_lt_self 2 (by omega)).le
  omega

set_option exponentiation.threshold 5000 in
/-- **The sieve with the growing gap.** -/
theorem cantorSieveAt_of (hB : BudgetVar) (hM : MeanUniform) (hD : DOneDecay) :
    CantorSieveAt gapOf := by
  obtain ⟨L1, hm⟩ := mass_growing hD
  obtain ⟨L3, hL3⟩ := dec_of_mean' hM
  refine ⟨max (max L1 L3) (2 ^ 4096), fun L hL Q hQodd hQlt => ?_⟩
  have hL1 : L1 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hL3' : L3 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hLb : 2 ^ 4096 ≤ L := le_trans (le_max_right _ _) hL
  have hℓ : 4096 ≤ ell L := Nat.le_log_of_pow_le (by norm_num) hLb
  have h32 : 2 ^ 5 ≤ L := le_trans (Nat.pow_le_pow_right (by norm_num) (by norm_num)) hLb
  exact sieve_core L (gapOf L) Q hQodd hQlt (by omega) _ (hm L hL1) (hB L h32)
    (hL3 L hL3' (gapOf L) (by unfold gapOf; omega))

/-- **A logarithmically growing gap at every late cut** (conditional on the three named Props). -/
theorem growing_gap (hB : BudgetVar) (hM : MeanUniform) (hD : DOneDecay) :
    ∃ N₀, ∀ N, N₀ ≤ N → SlowUnit (q N) (N - e N + gapOf ((N - e N) / 4) + 1) :=
  slow_all_late_growing gapOf gapOf_le (cantorSieveAt_of hB hM hD)

end NormalNumbers.SqrtTwoRoutes.CantorGrowing
