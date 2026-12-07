/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FourStageShells

/-!
# The four-stage agreement is a one-variable Diophantine distance

Read `FourStageShells.lean` (`norm_shells`) and `FourStageAsymmetric.lean` (its `A`).

With `m = 192U`, `p = m(4T + 1) + 1`, `q = 768STU` (so `p/q = fullQ S T U`), put
`x = S(m + 1)/p`, `ν(b, c) = x(b + 2cS − c x)` and `A = a + bS + cS²` (`P(1, S)`).

* **`value_eq`**: `value a b c p q = p² (A − ν(b, c))` exactly: the full-splice value is linear in
  `A` once `b, c` are fixed.
* `q_le`: `q ≤ S p`.
* **`agreement_nu`**: under the hypotheses of `norm_shells`, `|A − ν(b, c)| · E ≤ K S²` with the
  same `K = (3 + (M + 2)) H (M + 2)` (linear in `H`).
* **`five_of_nu`**: hence exponent `5` for the agreement length follows from the single distance
  bound `S² ≤ L H⁴ |A − ν(b, c)|`: then `E ≤ K L H⁴`.

**Weight.**  Every scale `S, T, U` and every height: the four-stage upper bound reduces to how
close the integer `A` can be to the explicit rational `ν(b, c)`.  In the Siegel band `H ≤ K₁ S`
the pair `(c, b + cS)` is bounded, so the band question is `‖ν‖ ≳ 1/S²` over finitely many
explicit rationals (`experiments/menu_1_31_33/band_nu.py`: exact scan, every tested ray rising,
both sharp rays flat).  The distance bound itself is OPEN.
-/

namespace NormalNumbers.SqrtTwoRoutes.NuReduction13133
open JointHeightNorm

/-- The rational point `x = S(192U + 1)/p`. -/
noncomputable def xpt (S T U : ℝ) : ℝ := S * (192 * U + 1) / (192 * U * (4 * T + 1) + 1)

/-- The target `ν(b, c) = x(b + 2cS − c x)`. -/
noncomputable def nu (b c : ℤ) (S T U : ℝ) : ℝ :=
  xpt S T U * ((b : ℝ) + 2 * c * S - c * xpt S T U)

/-- The full-splice value is `p² (A − ν)`. -/
theorem value_eq (a b c S T U : ℤ) (hT : 0 ≤ T) (hU : 0 ≤ U) :
    ((value a b c (192 * U * (4 * T + 1) + 1) (768 * S * T * U) : ℤ) : ℝ) =
      ((192 * U * (4 * T + 1) + 1 : ℤ) : ℝ) ^ 2 *
        (((a + b * S + c * S ^ 2 : ℤ) : ℝ) - nu b c S T U) := by
  have hT' : (0 : ℝ) ≤ T := by exact_mod_cast hT
  have hU' : (0 : ℝ) ≤ U := by exact_mod_cast hU
  have hp : (192 * (U : ℝ) * (4 * T + 1) + 1) ≠ 0 := by positivity
  unfold value nu xpt
  push_cast
  field_simp
  ring

/-- `q ≤ S p`. -/
theorem q_le (S T U : ℝ) (hS : 0 ≤ S) (hU : 0 ≤ U) :
    768 * S * T * U ≤ S * (192 * U * (4 * T + 1) + 1) := by
  nlinarith [mul_nonneg hS hU]

/-- **The agreement length is controlled by `|A − ν(b, c)|`.** -/
theorem agreement_nu {z H M E : ℝ} {S T U a b c : ℤ}
    (s : 1 ≤ S) (t : 1 ≤ T) (u : 1 ≤ U) (ep : 1 ≤ E)
    (root : (a : ℝ) * z ^ 2 + b * z + c = 0) (ha : |(a : ℝ)| ≤ H) (hb : |(b : ℝ)| ≤ H)
    (hc : |(c : ℝ)| ≤ H)
    (near : |z - FourStageShells.fullQ S T U| * ((S : ℝ) * T * U) ≤ M)
    (endNear : |z - FourStageShells.fullQ S T U| * E ≤ M) :
    |((a + b * S + c * S ^ 2 : ℤ) : ℝ) - nu b c S T U| * E ≤
      (3 + (M + 2)) * H * (M + 2) * (S : ℝ) ^ 2 := by
  obtain ⟨-, -, -, h3⟩ := FourStageShells.norm_shells s t u ep root ha hb hc near endNear
  rw [value_eq a b c S T U (by omega) (by omega)] at h3
  set K := (3 + (M + 2)) * H * (M + 2)
  set P : ℝ := ((192 * U * (4 * T + 1) + 1 : ℤ) : ℝ)
  set D := |((a + b * S + c * S ^ 2 : ℤ) : ℝ) - nu b c S T U|
  have sr : (1 : ℝ) ≤ S := by exact_mod_cast s
  have tr : (1 : ℝ) ≤ T := by exact_mod_cast t
  have ur : (1 : ℝ) ≤ U := by exact_mod_cast u
  have hP : P = 192 * (U : ℝ) * (4 * T + 1) + 1 := by simp [P]
  have P0 : 0 < P := by rw [hP]; positivity
  have K0 : 0 ≤ K := by
    have := (abs_nonneg _).trans ha
    have hM : 0 ≤ M := (mul_nonneg (abs_nonneg _) (by linarith)).trans endNear
    positivity
  have hq := q_le (S : ℝ) T U (by linarith) (by linarith)
  have q0 : 0 ≤ 768 * (S : ℝ) * T * U := by positivity
  have hq2 : (768 * (S : ℝ) * T * U) ^ 2 ≤ ((S : ℝ) * P) ^ 2 := by
    rw [hP]; exact pow_le_pow_left₀ q0 hq 2
  rw [abs_mul, abs_of_nonneg (sq_nonneg P)] at h3
  have key : P ^ 2 * (D * E) ≤ P ^ 2 * (K * (S : ℝ) ^ 2) := by
    calc P ^ 2 * (D * E) = P ^ 2 * D * E := by ring
      _ ≤ K * (768 * (S : ℝ) * T * U) ^ 2 := h3
      _ ≤ K * ((S : ℝ) * P) ^ 2 := mul_le_mul_of_nonneg_left hq2 K0
      _ = P ^ 2 * (K * (S : ℝ) ^ 2) := by ring
  exact le_of_mul_le_mul_left key (by positivity)

/-- **Exponent `5` from one distance bound**: `S² ≤ L H⁴ |A − ν|` gives `E ≤ K L H⁴`. -/
theorem five_of_nu {z H M E L : ℝ} {S T U a b c : ℤ}
    (s : 1 ≤ S) (t : 1 ≤ T) (u : 1 ≤ U) (ep : 1 ≤ E)
    (root : (a : ℝ) * z ^ 2 + b * z + c = 0) (ha : |(a : ℝ)| ≤ H) (hb : |(b : ℝ)| ≤ H)
    (hc : |(c : ℝ)| ≤ H)
    (near : |z - FourStageShells.fullQ S T U| * ((S : ℝ) * T * U) ≤ M)
    (endNear : |z - FourStageShells.fullQ S T U| * E ≤ M)
    (hL : 0 ≤ L)
    (dist : (S : ℝ) ^ 2 ≤ L * H ^ 4 * |((a + b * S + c * S ^ 2 : ℤ) : ℝ) - nu b c S T U|) :
    E ≤ (3 + (M + 2)) * H * (M + 2) * L * H ^ 4 := by
  have h := agreement_nu s t u ep root ha hb hc near endNear
  set K := (3 + (M + 2)) * H * (M + 2)
  set D := |((a + b * S + c * S ^ 2 : ℤ) : ℝ) - nu b c S T U|
  have sr : (1 : ℝ) ≤ S := by exact_mod_cast s
  have S2 : 0 < (S : ℝ) ^ 2 := by positivity
  have E0 : 0 ≤ E := by linarith
  have H0 : 0 ≤ H := (abs_nonneg _).trans ha
  have K0 : 0 ≤ K := by
    have hM : 0 ≤ M := (mul_nonneg (abs_nonneg _) (by linarith)).trans endNear
    positivity
  have step : E * (S : ℝ) ^ 2 ≤ K * L * H ^ 4 * (S : ℝ) ^ 2 := by
    calc E * (S : ℝ) ^ 2 ≤ E * (L * H ^ 4 * D) := mul_le_mul_of_nonneg_left dist E0
      _ = L * H ^ 4 * (D * E) := by ring
      _ ≤ L * H ^ 4 * (K * (S : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = K * L * H ^ 4 * (S : ℝ) ^ 2 := by ring
  exact le_of_mul_le_mul_right step S2

end NormalNumbers.SqrtTwoRoutes.NuReduction13133
