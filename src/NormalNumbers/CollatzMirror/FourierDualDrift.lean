/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.FourierDualAsymp
import NormalNumbers.CollatzMirror.FourierTelescope

/-!
# The drift law of the two-map measure with one citation

Lane G, lap 4.  `summable_nuHat_two_pow` (`FourierDualAsymp.lean`) removes the summability
hypothesis from the lap-1 drift law (`tendsto_sqrt_mul_nuHat_drift_of_summable_two`).  The only
remaining input is the cited `LiSahlstenTwoMap` (Li–Sahlsten, JEMS 2022, Theorem 1.2), a hypothesis
`Prop`.

* `tendsto_sqrt_mul_nuHat_drift_LS`: `√(πa) ν̂(12^a) → ½ Σ_x ν̂(2^x) - ½ ν̂(1/2)`;
* `exists_lower_bound_nuHat_drift_LS`: if moreover `Σ_x ν̂(2^x) ≠ ν̂(1/2)` (open; numerically the
  two sides differ by `1.65`), then `‖ν̂(12^a)‖ ≥ c/√a` eventually.
-/

namespace NormalNumbers.CollatzMirror

open MeasureTheory Filter Topology

/-- **The drift law, given only the cited Li–Sahlsten theorem.** -/
@[blueprint (title := "Collatz mirror: the drift law of the two-map measure, citing only Li–Sahlsten")]
theorem tendsto_sqrt_mul_nuHat_drift_LS (hLS : LiSahlstenTwoMap) {ν : Measure ℝ}
    (hν : IsTwoMapMeasure ν) :
    Tendsto (fun a : ℕ => (Real.sqrt (Real.pi * a) : ℂ) * nuHat ν ((2 : ℝ) ^ (2 * a) * 3 ^ a))
      atTop (𝓝 ((1 / 2 : ℂ) * ∑' x : ℕ, nuHat ν ((2 : ℝ) ^ x)
        - (1 / 2 : ℂ) * nuHat ν (1 / 2))) :=
  tendsto_sqrt_mul_nuHat_drift_of_summable_two hν (tendsto_nuHat_three_pow_half hLS hν)
    (NormalNumbers.ConjecturePoolCollatzFourier.summable_nuHat_two_pow hν)

/-- **The `a^{-1/2}` lower bound on the drift ray**, given Li–Sahlsten and `K ≠ 0`. -/
theorem exists_lower_bound_nuHat_drift_LS (hLS : LiSahlstenTwoMap) {ν : Measure ℝ}
    (hν : IsTwoMapMeasure ν) (hK : ∑' x : ℕ, nuHat ν ((2 : ℝ) ^ x) ≠ nuHat ν (1 / 2)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ a : ℕ in atTop,
      c / Real.sqrt a ≤ ‖nuHat ν ((2 : ℝ) ^ (2 * a) * 3 ^ a)‖ :=
  exists_lower_bound_nuHat_drift_of_summable_two hν (tendsto_nuHat_three_pow_half hLS hν)
    (NormalNumbers.ConjecturePoolCollatzFourier.summable_nuHat_two_pow hν) hK

end NormalNumbers.CollatzMirror
