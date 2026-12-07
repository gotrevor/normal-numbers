/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.CantorGrowing
import NormalNumbers.SqrtTwoRoutes.CantorGrowingBudget
import NormalNumbers.SqrtTwoRoutes.CantorOffResonant
import NormalNumbers.SqrtTwoRoutes.DOneDecay

namespace NormalNumbers.SqrtTwoRoutes.CantorLogGap

/-- Exact threshold for the first positive additive allowance. -/
theorem gap_pos_iff (L : ℕ) : 0 < CantorGrowing.gapOf L ↔ 2048 ≤ Nat.log 2 L := by
  unfold CantorGrowing.gapOf CantorAssembly.ell
  omega

theorem gap_tendsto : Filter.Tendsto CantorGrowing.gapOf Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  refine ⟨2 ^ (512 * (b+3)), fun L hL => ?_⟩
  have h := Nat.le_log_of_pow_le (by decide : 1 < 2) hL
  unfold CantorGrowing.gapOf CantorAssembly.ell
  omega

/-- Compose the sieve with an estimate for the unscaled nonzero frequencies. -/
theorem growing_gap_of_decay (hD : CantorGrowing.DOneDecay) :
    ∃ N₀, ∀ N ≥ N₀, AllPhase.SlowUnit (AllPhase.q N)
      (N - AllPhase.e N + CantorGrowing.gapOf ((N - AllPhase.e N) / 4) + 1) :=
  CantorGrowing.growing_gap CantorGrowingBudget.survivors_exceed_loss
    CantorOffResonant.mean_uniform hD

/-- Every sufficiently late cut has a unit whose first ℓ + gapOf(ℓ/4)
digits avoid 11. Here ℓ = N - e N. -/
theorem growing_gap_every_late_cut :
    ∃ N₀, ∀ N ≥ N₀, AllPhase.SlowUnit (AllPhase.q N)
      (N - AllPhase.e N + CantorGrowing.gapOf ((N - AllPhase.e N) / 4) + 1) :=
  growing_gap_of_decay DOneDecay.d_one_decay

/-- The additive allowance tends to infinity on the actual cut sequence. -/
theorem cut_gap_tendsto :
    Filter.Tendsto (fun N => CantorGrowing.gapOf ((N - AllPhase.e N) / 4))
      Filter.atTop Filter.atTop := by
  apply gap_tendsto.comp
  rw [Filter.tendsto_atTop_atTop]
  intro b
  refine ⟨8*b+4, fun N hN => ?_⟩
  have := AllPhasePell.ell_half N (by omega)
  omega

/-- All-numerator certificates eventually fail throughout the logarithmic allowance. -/
theorem no_all_phase_cert_log_gap :
    ∃ N₀, ∀ N ≥ N₀, ∀ C ≤ N - AllPhase.e N + CantorGrowing.gapOf ((N - AllPhase.e N) / 4),
      ¬ AllPhase.AllPhaseCert (AllPhase.q N) C [1, 1] := by
  obtain ⟨N₀,h⟩ := growing_gap_every_late_cut
  refine ⟨N₀, fun N hN C hC hcert => ?_⟩
  obtain ⟨s,hs,hq,hcop,hslow⟩ := h N hN
  obtain ⟨v,hv,hocc⟩ := hcert s hs hq hcop
  change v + 2 ≤ C at hv
  exact hslow v (by omega) hocc

#print axioms growing_gap_every_late_cut
#print axioms cut_gap_tendsto
#print axioms no_all_phase_cert_log_gap
end NormalNumbers.SqrtTwoRoutes.CantorLogGap
