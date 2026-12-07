/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.SharpGeneric
import NormalNumbers.SqrtTwoRoutes.SpliceWalk13133

/-!
# Exponent 5 is attained on the {1, 31, 33} four-cycle walk series

Read `SharpGeneric.lean` and `FFCertificate13133.lean`.  The aligned four-cycle
walk of the menu `{1, 31, 33}` (chain of cycle lengths `2, 5, 5, 1`, shape `(4, 4)`) is,
by the exact fit of `experiments/rigid_height/exact_splice.py`, the series `y = Y(X₀) / (N X₀^12)`
with `Y = 1 + 192 X₀^4 + 24576 X₀^8` (`Cert.c13133_Y`).  Its `h = 4` anchor
(`experiments/menu_upper/sharp_anchor.py ../menu_1_31_33/es_4,4.log`) is

  `F = −961 Z² + (2976 − 380928 Q) Z + 3072`,  `Q = X₀^4`,

with contact `20` and discriminant `P² + R`, `P = 380928 Q − 2976`, `R = 11808768 > 0` (so the
discriminant lies strictly between `P²` and `(P + 1)²`).  `check13133` is `decide +kernel`, and
`sharp13133` gives, at every large integer `X₀`, a quadratic irrational of height `H ≥ X₀^4` with
`|y − α|^4 ≤ K / H^20`: exponent `5`, the same as `(8,8,8)` on `{43, 55, 67}`.

**Scope.**  `sharp_walk` transfers this to the binary splice word through
`SpliceWalk13133.walk_eq`, and `SpliceAutomaton13133.no11` shows the word's menu multiples avoid
`11` over its length.  The `{1, 31, 33}` height coefficient is known to lie in `[5, 7]`; a lower
bound of `5` is not new.  What is new is the calibration: the family exponent is `5` on every
Padé-normal four-cycle shape, and `FFCertificate13133` shows the same function-field minima
profile as `(8,8,8)`, whose walk exponent is exactly `5`.  **Control**: contact `21` fails.
-/

namespace NormalNumbers.SqrtTwoRoutes.Sharp13133

open NormalNumbers.SqrtTwoRoutes.FFCertificate NormalNumbers.SqrtTwoRoutes.SharpGeneric

/-- The `h = 4` anchor of the `{1, 31, 33}` aligned walk, shape `(4, 4)` (contact `20`). -/
def d13133 : Data where
  A := [-961, 0, 0, 0, 0]
  B := [2976, 0, 0, 0, -380928]
  C := [3072, 0, 0, 0, 0]
  P := [-2976, 0, 0, 0, 380928]
  R := [11808768]
  dR := 0
  Y := Cert.c13133_Y
  N := Cert.c13133_N
  J := 12
  M := 20

theorem check13133 : d13133.check = true := by decide +kernel

theorem yval_eq (x : ℝ) : d13133.yv x = Cert.c13133_1.yval x := rfl

/-- **Exponent 5 is attained** on the `{1, 31, 33}` walk series at every large integer scale. -/
theorem sharp13133 : ∃ K > 0, ∃ z₀ : ℝ, ∀ z : ℤ, z₀ < z →
    ∃ a b c : ℤ, ¬ IsSquare (b ^ 2 - 4 * a * c) ∧ ∃ α : ℝ, (a : ℝ) * α ^ 2 + b * α + c = 0 ∧
      (z : ℝ) ^ 4 ≤ max (max |(a : ℝ)| |(b : ℝ)|) |(c : ℝ)| ∧
      |Cert.c13133_1.yval z - α| ^ 4 ≤ K / (max (max |(a : ℝ)| |(b : ℝ)|) |(c : ℝ)|) ^ 20 := by
  obtain ⟨K, hK, z₀, h⟩ := Data.sharp check13133
  refine ⟨K, hK, z₀, fun z hz => ?_⟩
  have := h z hz
  rw [yval_eq, show d13133.M = 20 from rfl] at this
  exact this

/-- **Exponent 5 is attained at the walk** (`SpliceWalk13133.walk`, scale `I = 20 p`): heights
`H ≥ 2^I`. -/
theorem sharp_walk : ∃ K > 0, ∃ p₀ : ℕ, ∀ p ≥ p₀, ∃ a b c : ℤ, ¬ IsSquare (b ^ 2 - 4 * a * c) ∧
    ∃ α : ℝ, (a : ℝ) * α ^ 2 + b * α + c = 0 ∧
      (2 : ℝ) ^ (4 * 5 * p) ≤ max (max |(a : ℝ)| |(b : ℝ)|) |(c : ℝ)| ∧
      |SpliceWalk13133.walk p - α| ^ 4 ≤
        K / (max (max |(a : ℝ)| |(b : ℝ)|) |(c : ℝ)|) ^ 20 := by
  obtain ⟨K, hK, p₀, h⟩ := Data.sharp_walk_at check13133 5 (by norm_num) SpliceWalk13133.walk
    (fun p => by rw [SpliceWalk13133.walk_eq, yval_eq])
  exact ⟨K, hK, p₀, h⟩

/-- **Control**: the anchor does not have contact `21`. -/
theorem contact21_fails : ({ d13133 with M := 21 } : Data).check = false := by decide +kernel

end NormalNumbers.SqrtTwoRoutes.Sharp13133
