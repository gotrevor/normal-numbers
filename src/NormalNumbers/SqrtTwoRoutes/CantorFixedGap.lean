/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.CantorAssembly
import NormalNumbers.SqrtTwoRoutes.CantorOffResonant
import NormalNumbers.SqrtTwoRoutes.CantorTentMass
import NormalNumbers.SqrtTwoRoutes.SieveBudget

namespace NormalNumbers.SqrtTwoRoutes.CantorFixedGap

private theorem budget_ok : CantorAssembly.BudgetComposed := by
  intro c hc
  obtain ⟨L0, hL0⟩ := SieveBudget.budget_pos hc
  refine ⟨max L0 2, fun L hL X P w N ε loss rb hw hP hN hA hε0 hε hAT hr hrb hloss => ?_⟩
  have h1 : 1 ≤ SieveBudget.ell L := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hnS := SieveBudget.card_small_le h1 P (SieveBudget.succ_le_pow hr)
  have hpos := hL0 L (le_of_max_le_left hL) N _ ε loss P.card rb _ hN hA hε0 hε hnS hr hrb hloss
  have hbr := SieveBridge.sieve_bridge X P w hw hP (SieveBudget.tOf L) (SieveBudget.tOf_odd L) ε hAT
  linarith

/-- For each fixed delay, the Cantor sieve supplies a witness for every
sufficiently large length and every admissible odd denominator. -/
theorem cantorSieve (m : ℕ) : FibSieve.CantorSieve m :=
  CantorAssembly.cantorSieve_of m budget_ok CantorOffResonant.mean_uniform
    (CantorTentMass.tent_mass m)

/-- At every sufficiently late Newton cut there is a reduced fraction with the
cut denominator whose first ℓ + m binary digits avoid 11, where ℓ = N - e N. -/
theorem fixed_gap_every_late_cut (m : ℕ) :
    ∃ N₀, ∀ N, N₀ ≤ N → AllPhase.SlowUnit (AllPhase.q N) (N - AllPhase.e N + m + 1) :=
  FibSieve.slow_all_late m (cantorSieve m)

/-- Every fixed additive allowance eventually fails to certify all numerators
at the cut denominator, for every tested length up through that allowance. -/
theorem no_all_phase_cert_fixed_gap (m : ℕ) :
    ∃ N₀, ∀ N ≥ N₀, ∀ C ≤ N - AllPhase.e N + m,
      ¬ AllPhase.AllPhaseCert (AllPhase.q N) C [1, 1] := by
  obtain ⟨N₀, hN₀⟩ := fixed_gap_every_late_cut m
  refine ⟨N₀, fun N hN C hC hcert => ?_⟩
  obtain ⟨s, hs, hq, hcop, hslow⟩ := hN₀ N hN
  obtain ⟨v, hv, hocc⟩ := hcert s hs hq hcop
  change v + 2 ≤ C at hv
  exact hslow v (by omega) hocc

#print axioms cantorSieve
#print axioms fixed_gap_every_late_cut
#print axioms no_all_phase_cert_fixed_gap

end NormalNumbers.SqrtTwoRoutes.CantorFixedGap
