/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.PairCertReal

/-!
# Resonant band cells: the size of a face on a `ρ`-band

Read `../../../MAZE.md` and `docs/sqrt-two-routes/pair-checker.md` ("Resonant band cells").

At a resonant ray `s* = p/q` the top terms of a form are a **face**: terms
`c_k X^(a₀ + kq) U^(b₀ - kp)`, all of the same weight at `s*`.  The face equals
`X^a₀ U^b₀ · f(X^q / U^p)` with `f(ρ) = Σ c_k ρ^k` (`face_eq`).  On a band `ρ₁ ≤ X^q/U^p ≤ ρ₂` this
gives the two size bounds a band cell needs in place of the leader checks: an upper bound
`|face| ≤ (Σ |c_k| ρ₂^k) X^a₀ U^b₀` (`face_upper`) and, from a lower bound `m ≤ |f|` on the band,
`|face| ≥ m X^a₀ U^b₀` (`face_lower`, the input to `PairCertCell.cell_sound_loc`).

Weight: the real-side face layer only.  The covering of instances by `s`-cells and bands, and the
positivity certificate for `f` on `[ρ₁, ρ₂]`, are not here.
-/

namespace NormalNumbers.SqrtTwoRoutes.PairCert

/-- The face with coefficient list `(c_k, k)`, base monomial `(a₀, b₀)` and ray `p/q`. -/
def faceTerms (FL : List (ℤ × ℕ)) (a0 b0 p q : ℕ) : Terms :=
  FL.map fun ck => (ck.1, a0 + ck.2 * q, b0 - ck.2 * p)

/-- The face polynomial `f(ρ) = Σ c_k ρ^k`. -/
noncomputable def facePoly (FL : List (ℤ × ℕ)) (ρ : ℝ) : ℝ :=
  (FL.map fun ck => (ck.1 : ℝ) * ρ^ck.2).sum

/-- `Σ |c_k| ρ^k`. -/
noncomputable def faceAbs (FL : List (ℤ × ℕ)) (ρ : ℝ) : ℝ :=
  (FL.map fun ck => |(ck.1 : ℝ)| * ρ^ck.2).sum

/-- **The face factors through `ρ = X^q / U^p`.** -/
theorem face_eq (FL : List (ℤ × ℕ)) (a0 b0 p q : ℕ) (hb : ∀ ck ∈ FL, ck.2 * p ≤ b0)
    (X U : ℝ) (hU : U ≠ 0) :
    sval (faceTerms FL a0 b0 p q) X U = X^a0 * U^b0 * facePoly FL (X^q / U^p) := by
  induction FL with
  | nil => simp [faceTerms, facePoly, sval]
  | cons ck FL ih =>
    have hck := hb ck (by simp)
    have ih' := ih fun c hc => hb c (List.mem_cons_of_mem _ hc)
    simp only [faceTerms, facePoly, List.map_cons, List.sum_cons] at ih' ⊢
    rw [sval_cons, ih', mul_add]
    congr 1
    simp only [tval]
    have hsplit : U^b0 = U^(b0 - ck.2 * p) * U^(ck.2 * p) := by
      rw [← pow_add, Nat.sub_add_cancel hck]
    rw [hsplit, div_pow, ← pow_mul, ← pow_mul, pow_add]
    field_simp
    ring

/-- **Upper size on the band**: `X^q ≤ ρ₂ U^p` bounds the face by `faceAbs FL ρ₂ · X^a₀ U^b₀`. -/
theorem face_upper (FL : List (ℤ × ℕ)) (a0 b0 p q : ℕ) (hb : ∀ ck ∈ FL, ck.2 * p ≤ b0)
    (X U ρ₂ : ℝ) (hX : 0 < X) (hU : 0 < U) (hρ : X^q / U^p ≤ ρ₂) :
    |sval (faceTerms FL a0 b0 p q) X U| ≤ faceAbs FL ρ₂ * (X^a0 * U^b0) := by
  rw [face_eq FL a0 b0 p q hb X U hU.ne', abs_mul, abs_of_pos (by positivity), mul_comm]
  gcongr
  have h0 : 0 ≤ X^q / U^p := by positivity
  clear hb
  induction FL with
  | nil => simp [facePoly, faceAbs]
  | cons ck FL ih =>
    simp only [facePoly, faceAbs, List.map_cons, List.sum_cons] at ih ⊢
    refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    rw [abs_mul, abs_pow, abs_of_nonneg h0]
    gcongr

/-- **Lower size on the band**: a lower bound `m ≤ |f(ρ)|` at the instance's `ρ = X^q / U^p`
gives `|face| ≥ m X^a₀ U^b₀`. -/
theorem face_lower (FL : List (ℤ × ℕ)) (a0 b0 p q : ℕ) (hb : ∀ ck ∈ FL, ck.2 * p ≤ b0)
    (X U m : ℝ) (hX : 0 < X) (hU : 0 < U) (hm : m ≤ |facePoly FL (X^q / U^p)|) :
    m * (X^a0 * U^b0) ≤ |sval (faceTerms FL a0 b0 p q) X U| := by
  rw [face_eq FL a0 b0 p q hb X U hU.ne', abs_mul, abs_of_pos (by positivity), mul_comm]
  gcongr

end NormalNumbers.SqrtTwoRoutes.PairCert
