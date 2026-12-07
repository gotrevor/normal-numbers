/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.AffineSynchronization

/-!
# Review of the polynomial coefficient-lag route

The aggregate `PolynomialUnitLagBound` premise has a stronger quantitative
consequence than quadratic normality alone: it forces one positive power rate
for every quadratic Weyl mean.  This file specializes that consequence to the
classical binary `sqrt 2` test, so the difficulty of the premise is visible in
a concrete theorem statement rather than only in campaign prose.

No instance of either proposition below is asserted.  In particular, this is
a necessary-consequence audit of the coefficient-lag route, not a proof of
normality or a refutation of the open premise.
-/

namespace NormalNumbers.BorelClass.AffineRouteReview

open NormalNumbers AffineFourier AffinePowerSaving AffineSynchronization
  DecayAeNormal
open scoped BigOperators

/-- A quantitative version of binary normality for `sqrt 2`: one positive
power works for every nonzero Fourier mode, while the constant may depend on
the mode.  This proposition is retained as a concrete difficulty marker; it
is not known here. -/
def BinarySqrtTwoPowerRate : Prop :=
  ∃ p : ℕ, 0 < p ∧ ∀ h : ℤ, h ≠ 0 →
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
      (N : ℝ) * ‖rawMean 2 (Real.sqrt 2) h N‖ ^ p ≤ C

/-- Subtracting one does not change an integral Fourier mode of an
integer-base orbit, at any finite horizon. -/
theorem rawMean_sub_one (b : ℕ) (x : ℝ) (h : ℤ) (N : ℕ) :
    rawMean b (x - 1) h N = rawMean b x h N := by
  unfold rawMean
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  have he : (h : ℝ) * (b : ℝ) ^ n * (x - 1) =
      (h : ℝ) * (b : ℝ) ^ n * x + ((-(h * (b : ℤ) ^ n) : ℤ) : ℝ) := by
    push_cast
    ring
  rw [he, ee_add, AffineFourier.ee_intCast, mul_one]

/-- The full-family unit-lag premise would already prove a uniform positive
power rate for all binary Fourier modes of `sqrt 2`.  The exponent is common
to the modes; this is strictly more quantitative than the qualitative
normality endpoint advertised by the affine amplification. -/
@[blueprint (title := "Polynomial quadratic lag bounds force a positive-power Weyl rate for binary sqrt two")]
theorem binarySqrtTwoPowerRate_of_unitLagBound
    (hbound : PolynomialUnitLagBound 2) : BinarySqrtTwoPowerRate := by
  obtain ⟨p, hp, hall⟩ :=
    individual_power_bound_of_unitLagBound (b := 2) (by decide) hbound
  refine ⟨p, hp, ?_⟩
  intro h hh
  obtain ⟨C, hC, hrate⟩ :=
    hall 2 (Real.sqrt 2 - 1) sqrt_two_sub_one_mem_roots h hh
  refine ⟨C, hC, ?_⟩
  intro N
  rw [← rawMean_sub_one 2 (Real.sqrt 2) h N]
  exact hrate N

end NormalNumbers.BorelClass.AffineRouteReview
