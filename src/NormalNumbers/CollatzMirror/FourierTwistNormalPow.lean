/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.FourierTwistNormal
import NormalNumbers.PowerBaseReal

/-!
# Almost every Collatz mirror is normal in every base `2^K`, with no cited input

Lane G lap 10.  `ae_isNormal_two_mirror_uncond` (base 2, no `HochmanShmerkinTwoMap`) plus
`PowerBase.isNormal_pow` (normal in base `b` implies normal in base `b^K`).  The base-2 case of the
FROZEN `MirrorNormal.ae_absolutelyNormal_mirrorMeasure`, restricted to the bases the lane's own
Fourier decay reaches.
-/

namespace NormalNumbers.CollatzMirror

open MeasureTheory

/-- **Almost every Collatz mirror is normal in every base `2^K`**, with no cited input. -/
@[blueprint (title := "Collatz mirror: almost every mirror is normal in every base 2^K, with no cited input")]
theorem ae_isNormal_two_pow_mirror_uncond {μ : Measure ℝ} (hμ : IsMirrorMeasure μ) :
    ∀ᵐ x ∂μ, ∀ K : ℕ, 0 < K → IsNormal (2 ^ K) x := by
  filter_upwards [ae_isNormal_two_mirror_uncond hμ] with x hx K hK
  exact NormalNumbers.PowerBase.isNormal_pow (by norm_num) hK hx

end NormalNumbers.CollatzMirror
