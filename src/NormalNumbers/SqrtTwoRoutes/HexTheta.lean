/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.HexCount

/-!
# The all-multiples obstruction number is a theta combination

With `θ q = Σ_{j ≥ 0} q^(j²)` and `A q = 1 + 2 Σ_{j ≥ 1} q^(j²)` (so `A = 2θ - 1`), the
`HexCount` number `X` (square-root selector) satisfies

* `five_X_series`: `5X = 2 + θ(1/16) - Ψ`, with `Ψ = Σ_{t ≥ 0} 16^-(t(t+1))`.  The `F` digits of
  `fract (5X)` sit on `[j², j(j+1))`, so each stage is a finite geometric sum (`stage_sum`) and the
  partial sums at stage ends converge to both sides (`sel_series`);
* `theta_half`: `θ(1/2) = θ(1/16) + Ψ/2` (even and odd squares);
* `five_X_theta`: `5X = 2 + 3θ(1/16) - 2θ(1/2)`;  `ten_X`: `10X = 5 + 3A(1/16) - 2A(1/2)`.

`ThetaPairIndependent` is a **literature hypothesis**, not an axiom: `θ(1/16)` and `θ(1/2)` are
algebraically independent over `ℚ`.  Source: Elsner, Kaneko, Tachiya, J. Ramanujan Math. Soc.
35 (2020), no. 1, Example 1.1 (any two of its listed sums `Σ_{j ≥ 1} q^(m j²)`, ... are
algebraically independent for algebraic `0 < |q| < 1` and distinct `m, n ≥ 1`); `q = 1/2`,
`m = 1`, `n = 4` gives `θ(1/2) - 1`, `θ(1/16) - 1`.
`X_transcendental`: under the hypothesis, `X` is
transcendental (a polynomial relation for `X` would be one for the pair).
This separates this one control from algebraic numbers; it excludes no other survivor.  Nothing
about `√2`.
-/

namespace NormalNumbers.SqrtTwoRoutes.HexSixNine

open NormalNumbers Filter

/-- Jacobi's `θ₃` at real nome `q`, `Σ_{j ≥ 0} q^(j²)` (one-sided). -/
noncomputable def θ (q : ℝ) : ℝ := ∑' j : ℕ, q ^ (j ^ 2)

/-- The normalization `A q = 1 + 2 Σ_{j ≥ 1} q^(j²)`. -/
noncomputable def A (q : ℝ) : ℝ := 1 + 2 * ∑' j : ℕ, q ^ ((j + 1) ^ 2)

/-- `Σ_{t ≥ 0} 16^-(t(t+1))`. -/
noncomputable def Ψ : ℝ := ∑' t : ℕ, (1 / 16 : ℝ) ^ (t * (t + 1))

theorem summable_pow_of_le {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) {φ : ℕ → ℕ} (hφ : ∀ n, n ≤ φ n) :
    Summable fun n => q ^ (φ n) :=
  Summable.of_nonneg_of_le (fun n => by positivity)
    (fun n => pow_le_pow_of_le_one h0 h1.le (hφ n)) (summable_geometric_of_lt_one h0 h1)

theorem sq_ge (n : ℕ) : n ≤ n ^ 2 := by nlinarith

theorem A_eq {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) : A q = 2 * θ q - 1 := by
  unfold A θ
  rw [(summable_pow_of_le h0 h1 sq_ge).tsum_eq_zero_add]
  simp; ring

/-! ## The series for `5X` -/

theorem stage_sum (j : ℕ) :
    ∑ i ∈ Finset.range (j + 1), ((sel (j * (j + 1) + (j + 1) + i) : ℕ) : ℝ) /
        16 ^ (j * (j + 1) + (j + 1) + i + 1) =
      ((1 / 16 : ℝ) ^ ((j + 1) ^ 2) - (1 / 16 : ℝ) ^ ((j + 1) * (j + 2))) / 15 := by
  have e : ∀ i ∈ Finset.range (j + 1), ((sel (j * (j + 1) + (j + 1) + i) : ℕ) : ℝ) /
      16 ^ (j * (j + 1) + (j + 1) + i + 1) = (1 / 16 : ℝ) ^ ((j + 1) ^ 2) * (1 / 16 ^ (i + 1)) :=
    fun i hi => by
      rw [sel_nine (by have := Finset.mem_range.1 hi; omega)]
      rw [show j * (j + 1) + (j + 1) + i + 1 = (j + 1) ^ 2 + (i + 1) by ring, pow_add]
      simp only [one_div_pow, Nat.cast_one]
      field_simp
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum, geo16_fin,
    show (j + 1) * (j + 2) = (j + 1) ^ 2 + (j + 1) by ring, pow_add]
  simp only [one_div_pow]
  ring

theorem partial_stages (j : ℕ) :
    ∑ k ∈ Finset.range (j * (j + 1)), ((sel k : ℕ) : ℝ) / 16 ^ (k + 1) =
      ∑ t ∈ Finset.range j,
        ((1 / 16 : ℝ) ^ ((t + 1) ^ 2) - (1 / 16 : ℝ) ^ ((t + 1) * (t + 2))) / 15 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show (j + 1) * (j + 1 + 1) = j * (j + 1) + ((j + 1) + (j + 1)) by ring,
      Finset.sum_range_add, ih, Finset.sum_range_add]
    have h6 : ∑ i ∈ Finset.range (j + 1), ((sel (j * (j + 1) + i) : ℕ) : ℝ) /
        16 ^ (j * (j + 1) + i + 1) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        rw [sel_six (by have := Finset.mem_range.1 hi; omega)]; simp
    have h9 := stage_sum j
    rw [h6, zero_add]
    simp only [← add_assoc] at h9 ⊢
    rw [h9, Finset.sum_range_succ]

/-- `15 Σ sel k / 16^(k+1) = θ(1/16) - Ψ`. -/
theorem sel_series : 15 * realOfDigits 16 sel = θ (1 / 16) - Ψ := by
  have h0 : (0 : ℝ) ≤ 1 / 16 := by norm_num
  have h1 : (1 / 16 : ℝ) < 1 := by norm_num
  have hf := summable16 (s := sel) fun i => by have := sel_lt i; omega
  have hu := summable_pow_of_le h0 h1 (φ := fun t => (t + 1) ^ 2) fun n => by nlinarith
  have hw := summable_pow_of_le h0 h1 (φ := fun t => (t + 1) * (t + 2)) fun n => by nlinarith
  have hg := (hu.sub hw).div_const 15
  have hmono : Tendsto (fun j : ℕ => j * (j + 1)) atTop atTop :=
    tendsto_atTop_mono (fun j => by simp only [id]; nlinarith) tendsto_id
  have lim1 := hf.hasSum.tendsto_sum_nat.comp hmono
  have lim2 := hg.hasSum.tendsto_sum_nat
  have heq : (fun j : ℕ => ∑ k ∈ Finset.range (j * (j + 1)), ((sel k : ℕ) : ℝ) / 16 ^ (k + 1)) =
      fun j => ∑ t ∈ Finset.range j,
        ((1 / 16 : ℝ) ^ ((t + 1) ^ 2) - (1 / 16 : ℝ) ^ ((t + 1) * (t + 2))) / 15 :=
    funext partial_stages
  have hcomp : (fun j : ℕ => ∑ k ∈ Finset.range (j * (j + 1)), ((sel k : ℕ) : ℝ) /
      16 ^ (k + 1)) = (fun K => ∑ i ∈ Finset.range K, ((sel i : ℕ) : ℝ) / 16 ^ (i + 1)) ∘
      (fun j : ℕ => j * (j + 1)) := rfl
  rw [← hcomp, heq] at lim1
  have huniq := tendsto_nhds_unique lim1 lim2
  have hθ : θ (1 / 16) = 1 + ∑' t : ℕ, (1 / 16 : ℝ) ^ ((t + 1) ^ 2) := by
    unfold θ; rw [(summable_pow_of_le h0 h1 sq_ge).tsum_eq_zero_add]; simp
  have hΨ : Ψ = 1 + ∑' t : ℕ, (1 / 16 : ℝ) ^ ((t + 1) * (t + 2)) := by
    unfold Ψ
    rw [(summable_pow_of_le h0 h1 (φ := fun t => t * (t + 1))
      fun n => by nlinarith).tsum_eq_zero_add]
    simp
  unfold realOfDigits
  push_cast
  rw [huniq, tsum_div_const, hu.tsum_sub hw, hθ, hΨ]
  ring

theorem five_X_series : 5 * X = 2 + θ (1 / 16) - Ψ := by
  unfold X
  rw [five_x sel_lt, rod_affine 0 15 sel_lt]
  have := sel_series
  push_cast
  linarith

/-! ## Even and odd squares -/

theorem theta_half : θ (1 / 2) = θ (1 / 16) + Ψ / 2 := by
  have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h1 : (1 / 2 : ℝ) < 1 := by norm_num
  have he : ∀ k : ℕ, (1 / 2 : ℝ) ^ ((2 * k) ^ 2) = (1 / 16 : ℝ) ^ (k ^ 2) := fun k => by
    rw [show (2 * k) ^ 2 = 4 * k ^ 2 by ring, pow_mul]; norm_num
  have ho : ∀ k : ℕ, (1 / 2 : ℝ) ^ ((2 * k + 1) ^ 2) = (1 / 16 : ℝ) ^ (k * (k + 1)) * (1 / 2) :=
    fun k => by
      rw [show (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 by ring, pow_succ, pow_mul]; norm_num
  have s16 := summable_pow_of_le (q := 1 / 16) (by norm_num) (by norm_num) sq_ge
  have sΨ := summable_pow_of_le (q := 1 / 16) (by norm_num) (by norm_num)
    (φ := fun t => t * (t + 1)) fun n => by nlinarith
  unfold θ Ψ
  rw [← tsum_even_add_odd (f := fun j : ℕ => (1 / 2 : ℝ) ^ (j ^ 2))
    (by simpa only [he] using s16) (by simpa only [ho] using sΨ.mul_right (1 / 2))]
  simp only [he, ho, tsum_mul_right]
  ring

theorem five_X_theta : 5 * X = 2 + 3 * θ (1 / 16) - 2 * θ (1 / 2) := by
  rw [five_X_series, theta_half]; ring

/-- **The theta identity.** -/
theorem ten_X : 10 * X = 5 + 3 * A (1 / 16) - 2 * A (1 / 2) := by
  rw [A_eq (by norm_num) (by norm_num), A_eq (by norm_num) (by norm_num)]
  linarith [five_X_theta]

/-! ## Transcendence from a literature hypothesis -/

/-- **Literature hypothesis** (Elsner-Kaneko-Tachiya 2020, Example 1.1 at `q = 1/2`, `m = 1`,
`n = 4`): `θ(1/16)` and `θ(1/2)` are algebraically independent over `ℚ`. -/
def ThetaPairIndependent : Prop := AlgebraicIndependent ℚ ![θ (1 / 16), θ (1 / 2)]

/-- Under `ThetaPairIndependent`, `X` is transcendental. -/
theorem X_transcendental (h : ThetaPairIndependent) : Transcendental ℚ X := by
  rintro ⟨p, hp0, hpX⟩
  let L : MvPolynomial (Fin 2) ℚ :=
    MvPolynomial.C (2 / 5) + MvPolynomial.C (3 / 5) * MvPolynomial.X 0 -
      MvPolynomial.C (2 / 5) * MvPolynomial.X 1
  have hL : MvPolynomial.aeval (R := ℚ) ![θ (1 / 16), θ (1 / 2)] L = X := by
    simp only [L, map_add, map_sub, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
    simp
    linarith [five_X_theta]
  have hP : MvPolynomial.aeval (R := ℚ) ![θ (1 / 16), θ (1 / 2)] (Polynomial.aeval L p) =
      MvPolynomial.aeval (R := ℚ) ![θ (1 / 16), θ (1 / 2)] 0 := by
    rw [← Polynomial.aeval_algHom_apply, hL, hpX, map_zero]
  have hP0 : Polynomial.aeval L p = 0 := h hP
  let φ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] Polynomial ℚ :=
    MvPolynomial.aeval ![Polynomial.C (5 / 3) * Polynomial.X - Polynomial.C (2 / 3), 0]
  have hφ : φ L = Polynomial.X := by
    simp only [φ, L, map_add, map_sub, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, sub_zero,
      Polynomial.algebraMap_eq]
    rw [mul_sub, ← mul_assoc, ← Polynomial.C_mul, ← Polynomial.C_mul]
    norm_num
  apply hp0
  have := congrArg φ hP0
  rw [← Polynomial.aeval_algHom_apply, hφ, Polynomial.aeval_X_left, map_zero] at this
  simpa using this

end NormalNumbers.SqrtTwoRoutes.HexSixNine
