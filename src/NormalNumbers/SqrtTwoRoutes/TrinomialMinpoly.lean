/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib

/-!
# `X^d - 4X + 2` is irreducible; its roots have exact degree `d`

Read `../../../MAZE.md` (row "Trinomial family: every word in the small root").

Contents: `trinomial_irreducible`
(Eisenstein at `2`), `minpoly_root`, `root_degree`, `root_irrational`, and `unique_unit_root`
(at most one root in `[0, 1]`).
-/
namespace NormalNumbers.SqrtTwoRoutes.TrinomialMinpoly
open Polynomial

noncomputable def trinomial (d : ℕ) : ℤ[X] := X^d+(C (-4)*X+C 2)

private theorem degree_linear : (C (-4)*X+C 2 : ℤ[X]).degree=1 := by compute_degree <;> norm_num
theorem trinomial_monic {d : ℕ} (hd : 2≤d) : (trinomial d).Monic := by
  apply monic_X_pow_add
  rw [degree_linear]
  exact_mod_cast (by omega : 1<d)

theorem trinomial_degree {d : ℕ} (hd : 2≤d) : (trinomial d).degree=d := by
  unfold trinomial
  rw [degree_add_eq_left_of_degree_lt, degree_X_pow]
  rw [degree_linear,degree_X_pow]
  exact_mod_cast (by omega : 1<d)

theorem trinomial_irreducible {d : ℕ} (hd : 2≤d) : Irreducible (trinomial d) := by
  let P := Ideal.span ({2}:Set ℤ)
  apply irreducible_of_eisenstein_criterion (P := P)
  · exact (Ideal.span_singleton_prime (by norm_num : (2:ℤ)≠0)).mpr (by norm_num)
  · rw [(trinomial_monic hd).leadingCoeff]
    change (1:ℤ) ∉ Ideal.span ({2}:Set ℤ)
    rw [Ideal.mem_span_singleton]; norm_num
  · intro n hn
    rw [trinomial_degree hd] at hn
    have hne : d≠n := by
      have : n<d := by exact_mod_cast hn
      omega
    change _ ∈ Ideal.span ({2}:Set ℤ)
    rw [Ideal.mem_span_singleton]
    simp only [trinomial,coeff_add,coeff_X_pow,coeff_C_mul,coeff_X,coeff_C]
    split_ifs <;> simp_all
  · rw [trinomial_degree hd]
    exact_mod_cast (by omega : 0<d)
  · change _ ∉ (Ideal.span ({2}:Set ℤ))^2
    rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    have hne : d≠0 := by omega
    norm_num [trinomial,coeff_X_pow,coeff_C_mul,eq_comm,hne]
  · exact (trinomial_monic hd).isPrimitive

/-- Every real root has the named polynomial as its minimal polynomial over the rationals. -/
theorem minpoly_root {d : ℕ} (hd : 2≤d) {x : ℝ} (h : x^d-4*x+2=0) :
    minpoly ℚ x = (trinomial d).map (Int.castRingHom ℚ) := by
  symm
  apply minpoly.eq_of_irreducible_of_monic
  · exact (IsPrimitive.Int.irreducible_iff_irreducible_map_cast (trinomial_monic hd).isPrimitive).mp
      (trinomial_irreducible hd)
  · simp only [trinomial,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_mul,
      Polynomial.map_X, Polynomial.map_C, map_add, map_mul, map_pow, aeval_X, aeval_C]
    norm_num
    linarith
  · exact (trinomial_monic hd).map _

theorem root_degree {d : ℕ} (hd : 2≤d) {x : ℝ} (h : x^d-4*x+2=0) :
    (minpoly ℚ x).natDegree=d := by
  rw [minpoly_root hd h,(trinomial_monic hd).natDegree_map]
  exact (degree_eq_iff_natDegree_eq (trinomial_monic hd).ne_zero).mp (trinomial_degree hd)

theorem root_irrational {d : ℕ} (hd : 2≤d) {x : ℝ} (h : x^d-4*x+2=0) : Irrational x := by
  rintro ⟨q,rfl⟩
  have ht := root_degree hd h
  change (minpoly ℚ (algebraMap ℚ ℝ q)).natDegree = d at ht
  rw [minpoly.eq_X_sub_C, natDegree_X_sub_C] at ht
  omega

/-- There is at most one root in the unit interval. Convexity puts any point
strictly between a root and 1 below the line through their function values. -/
theorem unique_unit_root (d : ℕ) {x y : ℝ} (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1)
    (fx : x^d-4*x+2=0) (fy : y^d-4*y+2=0) : x=y := by
  wlog hxy : x≤y generalizing x y
  · exact (this hy hx fy fx (by linarith)).symm
  by_contra h
  have hlt := lt_of_le_of_ne hxy h
  have h1 : x<1 := hlt.trans_le hy.2
  let t := (y-x)/(1-x)
  have ht : 0<t := div_pos (sub_pos.mpr hlt) (by linarith)
  have ht1 : t≤1 := (div_le_one (by linarith : 0<1-x)).mpr (by linarith [hy.2])
  have ht' : t*(1-x)=y-x := div_mul_cancel₀ _ (by linarith)
  have he : (1-t)*x+t=y := by linarith
  have hc := (convexOn_pow (𝕜 := ℝ) d).2 hx.1 (show (1:ℝ)∈Set.Ici 0 by norm_num)
    (sub_nonneg.mpr ht1) ht.le (show 1-t+t=1 by ring)
  simp only [smul_eq_mul,mul_one,one_pow,he] at hc
  nlinarith only [ht,he,hc,fy,fx,congrArg (t*·) fx]

end NormalNumbers.SqrtTwoRoutes.TrinomialMinpoly
