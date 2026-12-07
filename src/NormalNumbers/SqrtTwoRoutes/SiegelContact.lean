/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib

/-!
# Siegel's count: contact 5 is automatic, so exponent 5 is generic

Numerics `experiments/menu_1_31_33/siegel_count.py`.

On every walk shape with support in multiples of `4`, the walk series is a polynomial `y = P(t)`
in `t = 1/Q = 2^(−I)`.  A quadratic family `F = A Z² + B Z + C` with `A, B, C` of degree `≤ 1`
in `Q` has `t F(P(t)) = G(t)` with `G = (a₁ + a₀ t) P² + (b₁ + b₀ t) P + (c₁ + c₀ t)`, a polynomial
in `t` that is linear in the six coefficients.

* **`siegel`**: for every polynomial `P` over any field there is a nonzero coefficient vector with
  `t^5 ∣ G`: five linear conditions in six unknowns.  So `F(y) = O(Q^-4)` at height `≍ Q` with
  `F'(y) ≍ Q` (when nondegenerate): contact `5` in `Q`-units, `20` in `X₀ = Q^(1/4)` units,
  exponent `5`.  So the lower bound `5` at degree one needs only nondegeneracy, whatever the
  number of cycles: on every measured nondegenerate shape (`{3,5}`, `{1,7,9}`, `{1,31,33}`,
  `{43,55,67}` alike) the anchor is this kernel and the exponent is `5`.
* **`no_contact_six`** (sharpness of the count, control): on the model series `P = t + t²` no
  nonzero family has contact `6`, so degree one cannot beat `5` without a special series.
* **`moebius_relation`** (the degenerate case): if `P = g₀ + g₁ t` (two stages, `{1,3}`, `{1,11}`)
  then `(Q y − g₀ Q − g₁) = 0` exactly: the family contains a rational relation, the kernel is
  two-dimensional, and no irreducible member has contact `5` (measured exponent `3`).

Numerics (`siegel_count.py`): on every exponent-5 shape the kernel is one-dimensional and equals
the `h = 4` anchor of `exact_splice.best_forms` up to scale (positive control); on the long-dwell
shapes (`{1,31,33}` at `(12,12)`, `{3,5}` at `12`) the kernel member has square discriminant over
`ℚ[Q]` (it factors), which is exactly where the measured exponent drops to `3`.  Nondegeneracy
(irreducible, `F'(y) ≍ Q`) is the per-shape condition `SharpGeneric.Data.check` verifies.
-/

namespace NormalNumbers.SqrtTwoRoutes.SiegelContact

open Polynomial

variable {K : Type*} [Field K]

/-- The six basis polynomials of the family: `P², t P², P, t P, 1, t`. -/
noncomputable def basis (P : K[X]) : Fin 6 → K[X] := ![P ^ 2, X * P ^ 2, P, X * P, 1, X]

/-- The family polynomial `G = (a₁ + a₀ t) P² + (b₁ + b₀ t) P + (c₁ + c₀ t)`. -/
noncomputable def fam (P : K[X]) (v : Fin 6 → K) : K[X] := ∑ i, C (v i) * basis P i

theorem fam_eq (P : K[X]) (v : Fin 6 → K) : fam P v =
    (C (v 0) + C (v 1) * X) * P ^ 2 + (C (v 2) + C (v 3) * X) * P + (C (v 4) + C (v 5) * X) := by
  simp [fam, basis, Fin.sum_univ_six]
  ring

/-- The five low coefficients of the family, as a linear map in the six unknowns. -/
noncomputable def low (P : K[X]) : (Fin 6 → K) →ₗ[K] (Fin 5 → K) where
  toFun v j := (fam P v).coeff j
  map_add' v w := by
    funext j; simp [fam, add_mul, Finset.sum_add_distrib, coeff_add]
  map_smul' c v := by
    funext j
    simp [fam, Finset.mul_sum, coeff_C_mul, mul_assoc, smul_eq_mul]

/-- **Siegel's count.**  For every polynomial `P` there is a nonzero family with `t^5 ∣ G`. -/
theorem siegel (P : K[X]) : ∃ v : Fin 6 → K, v ≠ 0 ∧ X ^ 5 ∣ fam P v := by
  have hlt : Module.finrank K (Fin 5 → K) < Module.finrank K (Fin 6 → K) := by simp
  obtain ⟨v, hv, hv0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f := low P) hlt)
  refine ⟨v, hv0, X_pow_dvd_iff.mpr fun d hd => ?_⟩
  have h0 : low P v = 0 := LinearMap.mem_ker.mp hv
  exact congrFun h0 ⟨d, hd⟩

/-- **The degenerate case.**  If `P = g₀ + g₁ t`, the family `(B, C) = (1, −g₀ − g₁ t)` (that is
`Q Z − g₀ Q − g₁`, a rational relation) vanishes identically, and so does `P` times any linear
form: the kernel contains a rational line. -/
theorem moebius_relation (g₀ g₁ : K) :
    fam (C g₀ + C g₁ * X) ![0, 0, 1, 0, -g₀, -g₁] = 0 := by
  rw [fam_eq]
  simp
  ring

/-- Control (the count is sharp): on the model series `P = t + t²` the six conditions
`t^0 … t^5` force `v = 0`, so no nonzero family has contact `6`. -/
theorem no_contact_six : ∀ v : Fin 6 → ℚ, X ^ 6 ∣ fam (X + X ^ 2) v → v = 0 := by
  intro v hv
  rw [X_pow_dvd_iff] at hv
  have hG : fam (X + X ^ 2) v = C (v 4) * X ^ 0 + C (v 2 + v 5) * X ^ 1 +
      C (v 0 + v 2 + v 3) * X ^ 2 + C (2 * v 0 + v 1 + v 3) * X ^ 3 +
      C (v 0 + 2 * v 1) * X ^ 4 + C (v 1) * X ^ 5 := by
    rw [fam_eq]; simp only [C_add, C_mul, C_ofNat]; ring
  rw [hG] at hv
  have c : ∀ d < 6, _ := hv
  have c0 := c 0 (by norm_num); have c1 := c 1 (by norm_num); have c2 := c 2 (by norm_num)
  have c3 := c 3 (by norm_num); have c4 := c 4 (by norm_num); have c5 := c 5 (by norm_num)
  simp only [coeff_add, coeff_C_mul_X_pow] at c0 c1 c2 c3 c4 c5
  norm_num at c0 c1 c2 c3 c4 c5
  funext i
  fin_cases i <;> simp <;> linarith

end NormalNumbers.SqrtTwoRoutes.SiegelContact
