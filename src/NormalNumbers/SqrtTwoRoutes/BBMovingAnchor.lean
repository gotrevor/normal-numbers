/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib

/-!
# Bauer–Bennett's inequality (8.3) with a failure's own anchor is vacuous

Read `../../../MAZE.md` and `docs/sqrt-two-routes/pair-checker.md` (design and status).

The two-point idea: take a failure's own approximation as the hypergeometric anchor
(`x₀ = b`, `Δ = D_e`, `m₀ = 2u + 1`, `y = 2`, `a = 1`) and test the forced `s = 3` target, with
denominator `3 · 2^(2u-e)`, in Bauer–Bennett (8.3), `1 < Ξ Λ₁ + Λ₂`.  In the
printed symbols: `Ω = Ω₁ = 2^(2u+3)`, `C = s a y^(m₀/2) (Ω/Δ₀)^n₁ Ω₁^(n₂-n₁) / Π(n₁,n₂)`,
`Λ₁ = C |P(ξ)|`, and (8.1) forces `t = n₂ - n₁ = 1`.  With `|P(ξ)| ≥ 1` (`ξ ≈ 2^(e-2u)` is tiny),
`Δ₀ ≤ 2^e`, `Π ≤ 2^(n₁+n₂)` (it divides `C(n₁+n₂, n₂)`), and only the trivial Liouville bound
`Ξ ≫ (3 · 2^(2u-e))^(-2)`, `log₂ (Ξ Λ₁)` exceeds
`u + (2u+3-e) n₁ + (2u+3)(n₂-n₁) - (n₁+n₂) - 2 (2u - e)` up to bounded constants.
`exponent_gap` proves that this is positive for every `e < u` and every `1 ≤ n₁ < n₂`, so (8.3)
holds and yields no contradiction at any degree (not only the three that `t = 1` admits).
Numerics with exact `P` and `Π` (`experiments/bb_moving_anchor.py`, band `e/u ∈ [0.535, 0.635]`,
`u ≤ 600`, Liouville `Ξ`): the minimum of `log₂ (Ξ Λ₁)` is 43.0.

Weight: a screen.  The hypergeometric escape from the Siegel tie needs an anchor independent of
the failure (Bauer–Bennett's fixed `181² + 7 = 2^15`), which is exactly the regime of their
exponent 1.465; with the failure's own anchor the target is only `q₁^(2-θ)`, far below the scale
the method needs.  The direction reduces to improving that exponent.
-/

namespace NormalNumbers.SqrtTwoRoutes.BBMovingAnchor

/-- The size gap in bits, with the Liouville lower bound for `Ξ`: positive for every failure
shape and degree. -/
theorem exponent_gap (u e n₁ n₂ : ℕ) (he : e < u) (h₁ : 1 ≤ n₁) (h₁₂ : n₁ < n₂) :
    2 * (2*u - e) + (n₁ + n₂) <
      u + (2*u + 3 - e) * n₁ + (2*u + 3) * (n₂ - n₁) := by
  obtain ⟨k, rfl⟩ : ∃ k, n₂ = n₁ + 1 + k := ⟨n₂ - n₁ - 1, by omega⟩
  have hsub : n₁ + 1 + k - n₁ = k + 1 := by omega
  have h2 : 2*u + 3 - e = (2*u - e) + 3 := by omega
  rw [hsub, h2]
  have hue : e ≤ 2*u := by omega
  nlinarith [Nat.mul_le_mul_left (2*u - e + 3) h₁, Nat.zero_le k, Nat.zero_le (u*k),
    Nat.sub_add_cancel hue]

end NormalNumbers.SqrtTwoRoutes.BBMovingAnchor
