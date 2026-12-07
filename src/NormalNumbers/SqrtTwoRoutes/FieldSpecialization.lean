/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib

open Polynomial Finset

/-!
# No cancellation after specialization: function-field minima bound the integer lattice

Read `TwoAnchorDet.lean`.  Numerics:
`experiments/menu_upper/ff_lattice.py`, `ff_defect.py`, `ff_cert.py`.

The walk's integer lattice at scale `I` is the specialization at `X₀ = 2^(I/4)` of one
`ℚ[X]`-lattice.  A Mahler-reduced basis `B₁, B₂, B₃` of that lattice has row degrees `δᵢ`
(the function-field minima) and linearly independent leading vectors `Lᵢ`.  Specialized,
`Bᵢ(X₀) = X₀^δᵢ (Lᵢ + Eᵢ(X₀))` with `‖Eᵢ(X₀)‖ ≤ C/X₀`.  Every integer vector is
`Σ rᵢ Bᵢ(X₀)` with `rᵢ` of bounded denominator, so its weighted norm is at least
`(κ/2) maxᵢ |rᵢ| X₀^δᵢ` once `X₀` is large: no cancellation.

* **`no_cancellation`**: an injective linear map `L` on a finite-dimensional space has `κ > 0`
  with `κ/2 ‖c‖ ≤ ‖L c + P c‖` for every linear `P` with `‖P c‖ ≤ C ‖c‖`, `C ≤ κ/2`.
* **`leading_lower`**: for linearly independent leading vectors `Lᵢ` (finite family) there is
  `κ > 0` such that perturbations `‖Eᵢ‖ ≤ ε` with `card · ε ≤ κ/2` keep
  `κ/2 ‖c‖ ≤ ‖Σ cᵢ (Lᵢ + Eᵢ)‖` (sup norm on `c`).  With `cᵢ = rᵢ X₀^δᵢ` this is the
  full-rank specialization lower bound: `λ₁(ℤ) ≥ (κ/2)(1/D) X₀^δ_min`.

* **`eval_le`, `eval_sub_lead`, `spec_le`**: the elementary upper half.  For
  `X₀ ≥ 1` a row of degree `≤ δ` specializes to sup norm `≤ S X₀^δ`, and each entry is
  `c_δ X₀^δ` up to `S X₀^(δ−1)`.
* **`specialization_lower`**: the full-rank specialization lemma, both halves joined.  Rows
  `Bᵢ` of degree `≤ δᵢ` with independent leading vectors: there are `κ > 0`, `X₁` with
  `(κ/2) maxᵢ |rᵢ| X₀^δᵢ ≤ ‖Σ rᵢ Bᵢ(X₀)‖` for all `X₀ ≥ X₁` and all real `r`.  `X₁` is explicit:
  `max 1 (2 · #rows · S / κ)`.

**Weight.**  With `spec_le` (each `Bᵢ(X₀)`, cleared of a fixed denominator, is an integer vector
of norm `≤ S X₀^δᵢ`), the integer minima are `X₀^δᵢ` up to constants, which is what
`ff_defect.py` measures (constant bits across `I`).  The first-minimum certificate then
reads: every nonzero integer form of height `H < κ' X₀^μ₁(T)` has `|F(y)| ≥ κ' X₀^(μ₁(T) − T)`.
The constants depend on `T` and are not computed here (OPEN: explicit `κ` per `T`).
-/

namespace NormalNumbers.SqrtTwoRoutes.FieldSpecialization

theorem no_cancellation {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →ₗ[ℝ] F) (hL : LinearMap.ker L = ⊥) :
    ∃ κ > 0, ∀ (P : E →ₗ[ℝ] F) (C : ℝ), (∀ c, ‖P c‖ ≤ C * ‖c‖) → C ≤ κ / 2 →
      ∀ c, κ / 2 * ‖c‖ ≤ ‖L c + P c‖ := by
  obtain ⟨K, K0, hK⟩ := L.exists_antilipschitzWith hL
  have hK' : ∀ c, ‖c‖ ≤ (K : ℝ) * ‖L c‖ := by
    intro c
    have := hK.le_mul_dist c 0
    simpa [dist_eq_norm] using this
  have Kpos : (0 : ℝ) < K := by exact_mod_cast K0
  refine ⟨1 / K, by positivity, fun P C hP hC c => ?_⟩
  have h1 : 1 / (K : ℝ) * ‖c‖ ≤ ‖L c‖ := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ Kpos]
    linarith [hK' c]
  have h2 : ‖L c‖ - ‖P c‖ ≤ ‖L c + P c‖ := by
    have := norm_sub_le (L c + P c) (P c)
    simp only [add_sub_cancel_right] at this
    linarith
  have h3 : ‖P c‖ ≤ 1 / (K : ℝ) / 2 * ‖c‖ :=
    (hP c).trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _))
  nlinarith [norm_nonneg c]

/-- The combination map `c ↦ Σ cᵢ • vᵢ`. -/
def comb {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F] (v : ι → F) :
    (ι → ℝ) →ₗ[ℝ] F where
  toFun c := ∑ i, c i • v i
  map_add' a b := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' r a := by simp [Finset.smul_sum, smul_smul]

theorem leading_lower {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Lv : ι → F) (hind : LinearIndependent ℝ Lv) :
    ∃ κ > 0, ∀ (Ev : ι → F) (ε : ℝ), (∀ i, ‖Ev i‖ ≤ ε) → (Fintype.card ι : ℝ) * ε ≤ κ / 2 →
      ∀ c : ι → ℝ, κ / 2 * ‖c‖ ≤ ‖∑ i, c i • (Lv i + Ev i)‖ := by
  have hker : LinearMap.ker (comb Lv) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    have := (Fintype.linearIndependent_iff.mp hind) c hc
    funext i; exact this i
  obtain ⟨κ, κ0, hκ⟩ := no_cancellation (comb Lv) hker
  refine ⟨κ, κ0, fun Ev ε hE hε c => ?_⟩
  have hP : ∀ c : ι → ℝ, ‖comb Ev c‖ ≤ (Fintype.card ι : ℝ) * ε * ‖c‖ := by
    intro c
    calc ‖comb Ev c‖ = ‖∑ i, c i • Ev i‖ := rfl
      _ ≤ ∑ i, ‖c i • Ev i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : ι, ‖c‖ * ε := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [norm_smul]
          exact mul_le_mul (norm_le_pi_norm c i) (hE i) (norm_nonneg _) (norm_nonneg _)
      _ = (Fintype.card ι : ℝ) * ε * ‖c‖ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have := hκ (comb Ev) _ hP hε c
  have hsum : comb Lv c + comb Ev c = ∑ i, c i • (Lv i + Ev i) := by
    simp [comb, smul_add, Finset.sum_add_distrib]
  rw [hsum] at this
  exact this

/-- Sum of the absolute values of the coefficients below degree `d`. -/
noncomputable def lowSum (p : ℝ[X]) (d : ℕ) : ℝ := ∑ j ∈ range d, |p.coeff j|

theorem lowSum_nonneg (p : ℝ[X]) (d : ℕ) : 0 ≤ lowSum p d :=
  sum_nonneg fun _ _ => abs_nonneg _

/-- **Upper half, one entry.**  For `X₀ ≥ 1`, `|P(X₀)| ≤ (Σ |coeffs|) X₀^d`. -/
theorem eval_le (p : ℝ[X]) {d : ℕ} (hd : p.natDegree ≤ d) {x : ℝ} (hx : 1 ≤ x) :
    |p.eval x| ≤ lowSum p (d + 1) * x ^ d := by
  rw [eval_eq_sum_range' (by omega : p.natDegree < d + 1), lowSum, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [abs_mul, abs_pow, abs_of_pos (by linarith : (0 : ℝ) < x)]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hx (by simpa [Nat.lt_succ_iff] using hi)) (abs_nonneg _)

/-- **Leading term plus a small error.**  `|P(X₀) − c_d X₀^d| · X₀ ≤ (Σ_{j<d} |c_j|) X₀^d`. -/
theorem eval_sub_lead (p : ℝ[X]) {d : ℕ} (hd : p.natDegree ≤ d) {x : ℝ} (hx : 1 ≤ x) :
    |p.eval x - p.coeff d * x ^ d| * x ≤ lowSum p d * x ^ d := by
  have x0 : (0 : ℝ) < x := by linarith
  rw [eval_eq_sum_range' (by omega : p.natDegree < d + 1), sum_range_succ, add_sub_cancel_right,
    lowSum, sum_mul]
  calc |∑ j ∈ range d, p.coeff j * x ^ j| * x
      ≤ (∑ j ∈ range d, |p.coeff j * x ^ j|) * x :=
        mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) x0.le
    _ = ∑ j ∈ range d, |p.coeff j| * x ^ (j + 1) := by
        rw [sum_mul]; refine sum_congr rfl fun j _ => ?_
        rw [abs_mul, abs_pow, abs_of_pos x0, pow_succ]; ring
    _ ≤ ∑ j ∈ range d, |p.coeff j| * x ^ d := sum_le_sum fun j hj =>
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (mem_range.mp hj)) (abs_nonneg _)

/-- The specialization of a polynomial row at `X₀`. -/
noncomputable def spec {K : Type*} (v : K → ℝ[X]) (x : ℝ) : K → ℝ := fun k => (v k).eval x

/-- **Upper half of the specialization lemma.**  A row of degree `≤ δ` specializes to a vector of
sup norm `≤ S X₀^δ`, `S` the total coefficient mass. -/
theorem spec_le {K : Type*} [Fintype K] (v : K → ℝ[X]) {δ : ℕ}
    (hd : ∀ k, (v k).natDegree ≤ δ) {x : ℝ} (hx : 1 ≤ x) :
    ‖spec v x‖ ≤ (∑ k, lowSum (v k) (δ + 1)) * x ^ δ := by
  have x0 : (0 : ℝ) ≤ x ^ δ := pow_nonneg (by linarith) _
  refine (pi_norm_le_iff_of_nonneg
    (mul_nonneg (sum_nonneg fun k _ => lowSum_nonneg _ _) x0)).mpr fun k => ?_
  rw [Real.norm_eq_abs]
  refine (eval_le (v k) (hd k) hx).trans (mul_le_mul_of_nonneg_right ?_ x0)
  exact single_le_sum (f := fun k => lowSum (v k) (δ + 1)) (fun k _ => lowSum_nonneg _ _)
    (mem_univ k)

/-- **Full-rank specialization lemma.**  Rows `Bᵢ` of degree `≤ δᵢ` whose leading vectors (the
`δᵢ`-coefficients) are linearly independent: for all large `X₀`, every real combination satisfies
`‖Σ rᵢ Bᵢ(X₀)‖ ≥ (κ/2) maxᵢ |rᵢ| X₀^δᵢ`. -/
theorem specialization_lower {ι K : Type*} [Fintype ι] [Fintype K]
    (B : ι → K → ℝ[X]) (δ : ι → ℕ) (hd : ∀ i k, (B i k).natDegree ≤ δ i)
    (hind : LinearIndependent ℝ (fun i k => (B i k).coeff (δ i))) :
    ∃ κ > 0, ∃ X₁ ≥ (1 : ℝ), ∀ x ≥ X₁, ∀ r : ι → ℝ,
      κ / 2 * ‖fun i => r i * x ^ δ i‖ ≤ ‖∑ i, r i • spec (B i) x‖ := by
  obtain ⟨κ, κ0, hκ⟩ := leading_lower _ hind
  set S : ℝ := ∑ i, ∑ k, lowSum (B i k) (δ i)
  have S0 : 0 ≤ S := sum_nonneg fun i _ => sum_nonneg fun k _ => lowSum_nonneg _ _
  refine ⟨κ, κ0, max 1 (2 * Fintype.card ι * S / κ), le_max_left _ _, fun x hx r => ?_⟩
  have x1 : 1 ≤ x := (le_max_left _ _).trans hx
  have x0 : 0 < x := by linarith
  set E : ι → K → ℝ := fun i k => (B i k).eval x / x ^ δ i - (B i k).coeff (δ i)
  have hE : ∀ i, ‖E i‖ ≤ S / x := by
    intro i
    refine (pi_norm_le_iff_of_nonneg (div_nonneg S0 x0.le)).mpr fun k => ?_
    have xd : 0 < x ^ δ i := pow_pos x0 _
    have h := eval_sub_lead (B i k) (hd i k) x1
    have hk : lowSum (B i k) (δ i) ≤ S :=
      (single_le_sum (f := fun k => lowSum (B i k) (δ i)) (fun k _ => lowSum_nonneg _ _)
        (mem_univ k)).trans
      (single_le_sum (f := fun i => ∑ k, lowSum (B i k) (δ i))
        (fun i _ => sum_nonneg fun k _ => lowSum_nonneg _ _) (mem_univ i))
    rw [Real.norm_eq_abs, le_div_iff₀ x0]
    have : E i k = ((B i k).eval x - (B i k).coeff (δ i) * x ^ δ i) / x ^ δ i := by
      simp only [E]; field_simp
    rw [this, abs_div, abs_of_pos xd, div_mul_eq_mul_div, div_le_iff₀ xd]
    nlinarith [mul_le_mul_of_nonneg_right hk xd.le]
  have hε : (Fintype.card ι : ℝ) * (S / x) ≤ κ / 2 := by
    have h2 : 2 * Fintype.card ι * S / κ ≤ x := (le_max_right _ _).trans hx
    rw [div_le_iff₀ κ0] at h2
    rw [mul_div_assoc', div_le_iff₀ x0]
    nlinarith
  have hsum : ∑ i, r i • spec (B i) x =
      ∑ i, (r i * x ^ δ i) • ((fun k => (B i k).coeff (δ i)) + E i) := by
    refine sum_congr rfl fun i _ => ?_
    funext k
    have xd : x ^ δ i ≠ 0 := (pow_pos x0 _).ne'
    simp only [spec, Pi.smul_apply, smul_eq_mul, Pi.add_apply, E]
    field_simp
    ring
  rw [hsum]
  exact hκ E (S / x) hE hε (fun i => r i * x ^ δ i)

end NormalNumbers.SqrtTwoRoutes.FieldSpecialization
