/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.DyadicPuncture.Defs

/-!
# Stage A: evaluation at a rational place

A place `Q` of degree one evaluates every function regular at `Q` to a constant; restricted to a
subalgebra `H ⊆ 𝒪_Q` this is a `K`-algebra map `H → K`.
-/

namespace DyadicPuncture

open TauCeti

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- Evaluation `𝒪_Q → K` at a rational place. -/
noncomputable def evalAt (Q : Place K F) (hQ : Q.degree = 1) : Q.integers →ₐ[K] K :=
  (Q.residueFieldEquivOfDegreeEqOne hQ).symm.toAlgHom.comp
    (IsScalarTower.toAlgHom K Q.integers Q.ResidueField)

theorem valuation_sub_evalAt_lt_one (Q : Place K F) (hQ : Q.degree = 1) (a : Q.integers) :
    Q.valuation ((a : F) - algebraMap K F (evalAt Q hQ a)) < 1 := by
  set c := evalAt Q hQ a
  have hc : algebraMap K Q.ResidueField c = IsLocalRing.residue Q.integers a := by
    rw [← Place.residueFieldEquivOfDegreeEqOne_apply Q hQ]
    simp only [c, evalAt, AlgHom.coe_comp, Function.comp_apply, AlgEquiv.coe_toAlgHom,
      AlgEquiv.apply_symm_apply, IsScalarTower.coe_toAlgHom']
    rfl
  have hsub : ((a - algebraMap K Q.integers c : Q.integers) : F) = (a : F) - algebraMap K F c := by
    rw [← ValuationSubring.algebraMap_apply Q.integers (a - algebraMap K Q.integers c),
      _root_.map_sub, ← IsScalarTower.algebraMap_apply K Q.integers F,
      ValuationSubring.algebraMap_apply]
  rw [← hsub, ← Q.residue_eq_zero_iff_valuation_lt_one, _root_.map_sub, sub_eq_zero, ← hc,
    IsScalarTower.algebraMap_apply K Q.integers Q.ResidueField,
    IsLocalRing.ResidueField.algebraMap_eq]

theorem evalAt_eq_of_valuation_sub_lt_one (Q : Place K F) (hQ : Q.degree = 1) (a : Q.integers)
    {c : K} (hc : Q.valuation ((a : F) - algebraMap K F c) < 1) : evalAt Q hQ a = c := by
  have h := valuation_sub_evalAt_lt_one Q hQ a
  by_contra hne
  have hdiff : (a : F) - algebraMap K F c - ((a : F) - algebraMap K F (evalAt Q hQ a)) =
      algebraMap K F (evalAt Q hQ a - c) := by
    rw [map_sub]; ring
  have hlt : Q.valuation (algebraMap K F (evalAt Q hQ a - c)) < 1 := by
    rw [← hdiff]
    exact lt_of_le_of_lt (Q.valuation.map_sub _ _) (max_lt hc h)
  have hne0 : evalAt Q hQ a - c ≠ 0 := sub_ne_zero.mpr hne
  rw [Q.valuation_eq_one_of_isAlgebraic (isAlgebraic_algebraMap _)
    ((map_ne_zero _).mpr hne0)] at hlt
  exact lt_irrefl _ hlt

/-- Evaluation at a rational place, on a subalgebra of functions regular there. -/
noncomputable def evalOn (Q : Place K F) (hQ : Q.degree = 1) (H : Subalgebra K F)
    (hH : ∀ a ∈ H, a ∈ Q.integers) : H →ₐ[K] K :=
  (evalAt Q hQ).comp
    { toFun := fun a ↦ ⟨a, hH a a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }

theorem evalOn_eq_of_valuation_sub_lt_one (Q : Place K F) (hQ : Q.degree = 1) (H : Subalgebra K F)
    (hH : ∀ a ∈ H, a ∈ Q.integers) (a : H) {c : K}
    (hc : Q.valuation ((a : F) - algebraMap K F c) < 1) : evalOn Q hQ H hH a = c :=
  evalAt_eq_of_valuation_sub_lt_one Q hQ ⟨a, hH a a.2⟩ hc

end DyadicPuncture
