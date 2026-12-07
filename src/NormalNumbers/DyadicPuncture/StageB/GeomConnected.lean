/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib
import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Genus
import TauCeti.FieldTheory.Separable.Regular
import TauCeti.RingTheory.TensorProduct.Reduced

/-!
# Geometric connectedness of the two-chart model

For a field `L` over `K`, the base change `C_L` is covered by the base changes of the two charts,
`Spec (𝒪 ⊗[K] L)`.  When `K` is perfect and exactly the constants of `F`, these are spectra of
domains (`TauCeti.isDomain_tensorProduct_of_isGeometricallyReduced`), hence connected; the two
pieces meet over the overlap of the charts, so `C_L` is connected.
-/

namespace DyadicPuncture.GeomConnected

open CategoryTheory Limits AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
open scoped TensorProduct

universe u

variable {K : Type u} [Field K]

/-- A `K`-subalgebra of a field `F` with exact constants stays a domain after any field base
change, when `K` is perfect. -/
theorem isDomain_tensorProduct_subalgebra [PerfectField K] {F : Type u} [Field F] [Algebra K F]
    (hk : IsIntegrallyClosedIn K F) (A : Subalgebra K F) (L : Type u) [Field L] [Algebra K L] :
    IsDomain (A ⊗[K] L) := by
  have := isDomain_tensorProduct_of_isGeometricallyReduced hk L
  let φ : A ⊗[K] L →ₐ[K] F ⊗[K] L :=
    Algebra.TensorProduct.map A.val (AlgHom.id K L)
  have hφ : Function.Injective φ := by
    rw [← AlgHom.coe_toLinearMap, Algebra.TensorProduct.toLinearMap_map,
      TensorProduct.AlgebraTensorModule.map_eq]
    exact Module.Flat.rTensor_preserves_injective_linearMap A.val.toLinearMap
      Subtype.val_injective
  exact hφ.isDomain φ

/-- The base change of an open affine chart `Spec A ⟶ X` over `K` along `Spec L ⟶ Spec K` has
preconnected image when `A ⊗[K] L` is a domain. -/
theorem isPreconnected_preimage_range {X : Scheme.{u}} (f : X ⟶ Spec (.of K))
    {A : Type u} [CommRing A] [Algebra K A] (ι : Spec (.of A) ⟶ X) [IsOpenImmersion ι]
    (hι : ι ≫ f = Spec.map (CommRingCat.ofHom (algebraMap K A)))
    {L : Type u} [Field L] (y : Spec (.of L) ⟶ Spec (.of K))
    (hdom : ∀ [Algebra K L], IsDomain (A ⊗[K] L))
    {Z : Scheme.{u}} (fst : Z ⟶ X) (snd : Z ⟶ Spec (.of L)) (h : IsPullback fst snd f y) :
    _root_.IsPreconnected (fst ⁻¹' Set.range ι) := by
  let _ : Algebra K L := (Spec.preimage y).hom.toAlgebra
  have hy : y = Spec.map (CommRingCat.ofHom (algebraMap K L)) := by
    rw [← Spec.map_preimage y]; rfl
  have hP : IsPullback (pullback.fst ι fst) (pullback.snd ι fst ≫ snd) (ι ≫ f) y :=
    (IsPullback.of_hasPullback ι fst).paste_vert h
  rw [hι, hy] at hP
  let e : pullback ι fst ≅ Spec (.of (A ⊗[K] L)) :=
    hP.isoPullback ≪≫ pullbackSpecIso K A L
  have := hdom
  have : IrreducibleSpace (pullback ι fst : Scheme.{u}) :=
    (e.inv.homeomorph).irreducibleSpace_iff.mp inferInstance
  have hrange : fst ⁻¹' Set.range ι = Set.range (pullback.snd ι fst) := by
    rw [IsOpenImmersion.range_pullbackSnd]; rfl
  rw [hrange]
  exact isPreconnected_range (pullback.snd ι fst).continuous

/-- **The two-chart model is geometrically connected** over a perfect field of exact
constants. -/
theorem geometricallyConnected_twoChartModel [PerfectField K] {F : Type u} [Field F]
    [Algebra K F] {hF : IsFunctionField K F} {x : F} {hx : x ≠ 0}
    (hk : IsIntegrallyClosedIn K F) :
    GeometricallyConnected (twoChartModel hF hx ↘ Spec (.of K)) := by
  refine ⟨fun L _ y Z fst snd h ↦ ?_⟩
  have h1 := isPreconnected_preimage_range _ (twoChartModel.ιFinite hF hx)
    (twoChartModel.ιFinite_over hF hx) y
    (isDomain_tensorProduct_subalgebra hk _ L) fst snd h
  have h2 := isPreconnected_preimage_range _ (twoChartModel.ιInfinity hF hx)
    (twoChartModel.ιInfinity_over hF hx) y
    (isDomain_tensorProduct_subalgebra hk _ L) fst snd h
  have hcov : fst ⁻¹' Set.range (twoChartModel.ιFinite hF hx) ∪
      fst ⁻¹' Set.range (twoChartModel.ιInfinity hF hx) = Set.univ := by
    rw [← Set.preimage_union, twoChartModel.range_ιFinite_union_range_ιInfinity,
      Set.preimage_univ]
  obtain ⟨c, hc2, hc1⟩ := twoChartModel.range_ιInfinity_inter_range_ιFinite_nonempty hF hx
  have : Surjective y := ⟨fun t ↦ ⟨Classical.arbitrary _, Subsingleton.elim _ _⟩⟩
  have : Surjective fst := MorphismProperty.of_isPullback h.flip ‹_›
  obtain ⟨z, rfl⟩ := fst.surjective c
  have : Nonempty Z := ⟨z⟩
  refine connectedSpace_iff_univ.mpr ⟨Set.univ_nonempty, ?_⟩
  rw [← hcov]
  exact IsPreconnected.union z hc1 hc2 h1 h2

end DyadicPuncture.GeomConnected
