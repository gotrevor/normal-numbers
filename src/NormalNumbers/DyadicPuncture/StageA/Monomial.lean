/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.DyadicPuncture.StageA.Siegel
import TauCeti.FieldTheory.FunctionField.Place.Degree
import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula
import TauCeti.FieldTheory.FunctionField.Consequences.HighDegree

/-!
# Stage A, steps 6–7: the monomial form `t = c u^k`

Genus zero, exact constants, and zeros and poles of `t` of total degree at most two: then `t` has
one zero `P₀` and one pole `P₁`, both rational.  Riemann–Roch in genus zero gives `z` with pole
divisor `P₁`; `u = z - z(P₀)` has divisor `P₀ - P₁`, so `K(u) = F`, and `t / u^k` has trivial
divisor, hence is a constant.
-/

namespace DyadicPuncture

open TauCeti TauCeti.AlgebraicGeometry

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem ord_sub_algebraMap_of_ord_neg (P : Place K F) {z : F} (hz : P.ord z < 0) (c : K) :
    P.ord (z - algebraMap K F c) = P.ord z := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have hc0 : algebraMap K F c ≠ 0 := (_root_.map_ne_zero _).mpr hc
  rw [sub_eq_add_neg, P.ord_add_eq_min_of_ord_ne hz0 (neg_ne_zero.mpr hc0), Place.ord_neg,
    P.ord_algebraMap]
  · omega
  · rw [Place.ord_neg, P.ord_algebraMap]; omega

/-- Two places carry all zeros and poles of `t`, each of degree one. -/
theorem exists_zero_pole_of_sum_le_two (hF : IsFunctionField K F) {t : F}
    (ht : Transcendental K t) (hT : ∑ Q ∈ tSupport hF t, Q.degree ≤ 2) :
    ∃ P₀ P₁ : Place K F, P₀ ≠ P₁ ∧ 0 < P₀.ord t ∧ P₁.ord t < 0 ∧ P₀.degree = 1 ∧
      P₁.degree = 1 ∧ ∀ Q : Place K F, Q.ord t ≠ 0 → Q = P₀ ∨ Q = P₁ := by
  classical
  obtain ⟨P₀, hP₀⟩ := Place.exists_ord_pos hF ht
  obtain ⟨P₁, hP₁⟩ := Place.exists_ord_neg hF ht
  have hne : P₀ ≠ P₁ := by rintro rfl; omega
  have hdeg : ∀ Q : Place K F, 1 ≤ Q.degree := fun Q ↦ Q.one_le_degree_of_isFunctionField hF
  have hm0 : P₀ ∈ tSupport hF t := (mem_tSupport hF).mpr hP₀.ne'
  have hm1 : P₁ ∈ tSupport hF t := (mem_tSupport hF).mpr hP₁.ne
  have hpair : P₀.degree + P₁.degree ≤ 2 := by
    have hsub : ({P₀, P₁} : Finset (Place K F)) ⊆ tSupport hF t := by
      intro Q hQ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
      rcases hQ with rfl | rfl <;> assumption
    have := Finset.sum_le_sum_of_subset (f := fun Q : Place K F ↦ Q.degree) hsub
    rw [Finset.sum_pair hne] at this
    omega
  have h0 := hdeg P₀
  have h1 := hdeg P₁
  refine ⟨P₀, P₁, hne, hP₀, hP₁, by omega, by omega, fun Q hQ ↦ ?_⟩
  by_contra hQne
  rw [not_or] at hQne
  have hsub : ({Q, P₀, P₁} : Finset (Place K F)) ⊆ tSupport hF t := by
    intro R hR
    simp only [Finset.mem_insert, Finset.mem_singleton] at hR
    rcases hR with rfl | rfl | rfl
    · exact (mem_tSupport hF).mpr hQ
    · exact hm0
    · exact hm1
  have := Finset.sum_le_sum_of_subset (f := fun Q : Place K F ↦ Q.degree) hsub
  rw [Finset.sum_insert (by simp [hQne.1, hQne.2]), Finset.sum_pair hne] at this
  have := hdeg Q
  omega

open Classical in
/-- **Genus zero**: a function with divisor `P₀ - P₁` that generates `F`. -/
theorem exists_divisor_eq_sub (hF : IsFunctionField K F) (hex : IsIntegrallyClosedIn K F)
    (hg : genus K F = 0) {P₀ P₁ : Place K F} (hne : P₀ ≠ P₁) (hd0 : P₀.degree = 1)
    (hd1 : P₁.degree = 1) :
    ∃ u : F, u ≠ 0 ∧ (∀ Q : Place K F,
      Q.ord u = (if Q = P₀ then 1 else 0) - (if Q = P₁ then 1 else 0)) ∧
      IntermediateField.adjoin K {u} = ⊤ := by
  classical
  obtain ⟨z, hz⟩ := Place.exists_poles_eq_natCast_zsmul_ofPoint hF hex P₁ (n := 1)
    (by simp [hg])
  have hzc : ∀ Q, -Q.ord (z : F) ⊔ 0 = if Q = P₁ then 1 else 0 := by
    intro Q
    have := congrArg (fun D : Divisor K F ↦ D.coeff Q) hz
    simp only [Divisor.coeff_poles, Nat.cast_one, one_smul] at this
    rw [this]
    split_ifs with h
    · rw [h, WeilDivisor.coeff_ofPoint_self]
    · exact WeilDivisor.coeff_ofPoint_of_ne h
  have hzQ : ∀ Q, Q ≠ P₁ → 0 ≤ Q.ord (z : F) := by
    intro Q hQ
    have := hzc Q
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hQ)] at this
    omega
  have hz1 : P₁.ord (z : F) = -1 := by
    have := hzc P₁
    simp only [↓reduceIte] at this
    omega
  obtain ⟨c₀, hc₀⟩ := (P₀.degree_eq_one_iff_forall_exists_valuation_sub_lt_one.mp hd0) z
    ((P₀.mem_integers_iff_ord_nonneg).mpr (hzQ P₀ hne))
  set u := (z : F) - algebraMap K F c₀ with hudef
  have hu1 : P₁.ord u = -1 := by
    rw [hudef, ord_sub_algebraMap_of_ord_neg P₁ (by omega), hz1]
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, Place.ord_zero] at hu1
    omega
  have huQ : ∀ Q, Q ≠ P₁ → 0 ≤ Q.ord u := by
    intro Q hQ
    rw [← Place.mem_integers_iff_ord_nonneg]
    exact sub_mem ((Q.mem_integers_iff_ord_nonneg).mpr (hzQ Q hQ)) (Q.algebraMap_mem_integers c₀)
  have hu00 : 0 < P₀.ord u := (P₀.valuation_lt_one_iff_ord_pos hu0).mp hc₀
  set uU := Units.mk0 u hu0
  have hpoles : Divisor.poles hF uU = WeilDivisor.ofPoint P₁ := by
    refine WeilDivisor.ext fun Q ↦ ?_
    rw [Divisor.coeff_poles, Units.val_mk0]
    by_cases hQ : Q = P₁
    · subst hQ; rw [hu1, WeilDivisor.coeff_ofPoint_self]; rfl
    · rw [WeilDivisor.coeff_ofPoint_of_ne hQ]
      have := huQ Q hQ
      omega
  have hzeros : Divisor.zeros hF uU = WeilDivisor.ofPoint P₀ := by
    refine (Divisor.eq_of_le_of_degree_eq hF ?_ ?_).symm
    · intro Q
      change WeilDivisor.coeff _ Q ≤ WeilDivisor.coeff _ Q
      rw [Divisor.coeff_zeros, Units.val_mk0]
      by_cases hQ : Q = P₀
      · subst hQ; rw [WeilDivisor.coeff_ofPoint_self]; omega
      · rw [WeilDivisor.coeff_ofPoint_of_ne hQ]; omega
    · rw [Divisor.degree_zeros_eq_degree_poles, hpoles, Divisor.degree_ofPoint,
        Divisor.degree_ofPoint, hd0, hd1]
  have hord : ∀ Q : Place K F,
      Q.ord u = (if Q = P₀ then 1 else 0) - (if Q = P₁ then 1 else 0) := by
    intro Q
    have := Divisor.coeff_principal hF uU Q
    rw [← Divisor.zeros_sub_poles, WeilDivisor.coeff_sub, hzeros, hpoles, Units.val_mk0] at this
    rw [← this]
    congr 1
    · split_ifs with h
      · rw [h, WeilDivisor.coeff_ofPoint_self]
      · exact WeilDivisor.coeff_ofPoint_of_ne h
    · split_ifs with h
      · rw [h, WeilDivisor.coeff_ofPoint_self]
      · exact WeilDivisor.coeff_ofPoint_of_ne h
  refine ⟨u, hu0, hord, ?_⟩
  have hutr : ¬IsAlgebraic K u := fun h ↦ by
    rw [P₁.ord_eq_zero_of_isAlgebraic h] at hu1; omega
  have hdeg := Divisor.degree_poles hF uU hutr
  rw [hpoles, Divisor.degree_ofPoint, hd1, Units.val_mk0] at hdeg
  exact IntermediateField.finrank_eq_one_iff_eq_top.mp (by exact_mod_cast hdeg.symm)

open Classical in
/-- **A6: the monomial form.** -/
theorem exists_eq_mul_pow (hF : IsFunctionField K F) (hex : IsIntegrallyClosedIn K F)
    (hg : genus K F = 0) {t : F} (ht : Transcendental K t)
    (hT : ∑ Q ∈ tSupport hF t, Q.degree ≤ 2) :
    ∃ (u : F) (c : K) (k : ℕ), c ≠ 0 ∧ 0 < k ∧ t = algebraMap K F c * u ^ k ∧
      IntermediateField.adjoin K {u} = ⊤ := by
  have ht0 : t ≠ 0 := fun h0 ↦ ht (h0 ▸ isAlgebraic_zero)
  obtain ⟨P₀, P₁, hne, hP₀, hP₁, hd0, hd1, honly⟩ := exists_zero_pole_of_sum_le_two hF ht hT
  obtain ⟨u, hu0, hord, hutop⟩ := exists_divisor_eq_sub hF hex hg hne hd0 hd1
  set a := P₀.ord t
  set b := P₁.ord t
  set tU := Units.mk0 t ht0
  set uU := Units.mk0 u hu0
  have hcoef : ∀ Q : Place K F, (if Q = P₀ then (1 : ℤ) else 0) =
      WeilDivisor.coeff (WeilDivisor.ofPoint P₀) Q := by
    intro Q; split_ifs with h
    · rw [h, WeilDivisor.coeff_ofPoint_self]
    · exact (WeilDivisor.coeff_ofPoint_of_ne h).symm
  have hcoef' : ∀ Q : Place K F, (if Q = P₁ then (1 : ℤ) else 0) =
      WeilDivisor.coeff (WeilDivisor.ofPoint P₁) Q := by
    intro Q; split_ifs with h
    · rw [h, WeilDivisor.coeff_ofPoint_self]
    · exact (WeilDivisor.coeff_ofPoint_of_ne h).symm
  have hprt : Divisor.principal hF tU =
      a • WeilDivisor.ofPoint P₀ + b • WeilDivisor.ofPoint P₁ := by
    refine WeilDivisor.ext fun Q ↦ ?_
    rw [Divisor.coeff_principal, WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul,
      WeilDivisor.coeff_zsmul, ← hcoef, ← hcoef', Units.val_mk0]
    by_cases h0 : Q = P₀
    · subst h0; simp [hne, a]
    by_cases h1 : Q = P₁
    · subst h1; simp [Ne.symm hne, b]
    have : Q.ord t = 0 := by
      by_contra hQ
      rcases honly Q hQ with h | h
      · exact h0 h
      · exact h1 h
    simp [h0, h1, this]
  have hab : b = -a := by
    have := Divisor.degree_principal hF tU
    rw [hprt, Divisor.degree_add, Divisor.degree_zsmul, Divisor.degree_zsmul,
      Divisor.degree_ofPoint, Divisor.degree_ofPoint, hd0, hd1] at this
    simp only [Nat.cast_one, mul_one] at this
    omega
  have hpru : Divisor.principal hF uU = WeilDivisor.ofPoint P₀ - WeilDivisor.ofPoint P₁ := by
    refine WeilDivisor.ext fun Q ↦ ?_
    rw [Divisor.coeff_principal, WeilDivisor.coeff_sub, ← hcoef, ← hcoef', Units.val_mk0]
    exact hord Q
  set k := a.toNat
  have hk : (k : ℤ) = a := Int.toNat_of_nonneg hP₀.le
  have heq : Divisor.principal hF tU = Divisor.principal hF (uU ^ (k : ℤ)) := by
    rw [Divisor.principal_zpow, hpru, hprt, hab, hk, smul_sub, neg_smul, sub_eq_add_neg]
  obtain ⟨c, hc⟩ := Divisor.exists_units_algebraMap_mul_of_principal_eq hF hex heq
  refine ⟨u, c, k, c.ne_zero, by omega, ?_, hutop⟩
  rw [Units.val_mk0] at hc
  rw [hc, Units.val_zpow_eq_zpow_val, zpow_natCast, Units.val_mk0]

end DyadicPuncture
