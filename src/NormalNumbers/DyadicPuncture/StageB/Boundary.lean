/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib

/-!
# Counting geometric points over a closed point

A finite separable extension `L / k` of degree `d` splits into `d` points over an algebraically
closed field: `Spec (L ⊗[k] M)` has exactly `d` points.
-/

namespace DyadicPuncture.Boundary

open scoped TensorProduct

universe u

/-- `Spec (M ⊗[k] L)` has `[L : k]` points for `L / k` finite separable and `M` algebraically
closed. -/
theorem card_primeSpectrum_tensorProduct (k L M : Type u) [Field k] [Field L] [Field M]
    [Algebra k L] [Algebra k M] [FiniteDimensional k L] [Algebra.IsSeparable k L]
    [IsAlgClosed M] :
    Nat.card (PrimeSpectrum (M ⊗[k] L)) = Module.finrank k L := by
  have : Algebra.FormallyEtale k L := Algebra.FormallyEtale.of_isSeparable k L
  have : Algebra.FormallyEtale M (M ⊗[k] L) := inferInstance
  have : Algebra.EssFiniteType M (M ⊗[k] L) := inferInstance
  let e := Algebra.FormallyEtale.equivPiOfIsSepClosed M (M ⊗[k] L)
  have : Module.Finite M (M ⊗[k] L) := inferInstance
  have : Finite (PrimeSpectrum (M ⊗[k] L)) := by
    have : IsArtinianRing (M ⊗[k] L) := isArtinian_of_tower M inferInstance
    infer_instance
  have := Fintype.ofFinite (PrimeSpectrum (M ⊗[k] L))
  rw [← Module.finrank_baseChange (R := M) (S := k) (M' := L), e.toLinearEquiv.finrank_eq,
    Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]

open CategoryTheory Limits AlgebraicGeometry Scheme.Pullback in
/-- Over a one-point `Y`, the points of `X ×_S Y` above `x` are the primes of
`κ(x) ⊗[κ(s)] κ(y)`. -/
theorem card_preimage_fst {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) [Subsingleton Y]
    (x : X) (y : Y) (h : f x = g y) :
    Nat.card (pullback.fst f g ⁻¹' {x}) =
      Nat.card (Spec (⟨x, y, f x, rfl, h.symm⟩ : Triplet f g).tensor) := by
  set T₀ : Triplet f g := ⟨x, y, f x, rfl, h.symm⟩
  have e₁ : (pullback.fst f g ⁻¹' {x}) ≃ {σ : Σ T : Triplet f g, Spec T.tensor // σ.1 = T₀} :=
    carrierEquiv.subtypeEquiv fun t ↦ by
      change pullback.fst f g t = x ↔ Triplet.ofPoint t = T₀
      constructor
      · intro ht
        exact Triplet.ext ht (Subsingleton.elim _ _)
      · intro ht
        exact congrArg Triplet.x ht
  exact Nat.card_congr (e₁.trans (Equiv.sigmaSubtype T₀))

open CategoryTheory Limits in
/-- The pushout `L ⊗[k] M` in `CommRingCat` has `[L : k]` primes for `L / k` finite separable and
`M` algebraically closed. -/
theorem card_primeSpectrum_pushout (k L M : Type u) [Field k] [Field L] [Field M]
    [Algebra k L] [Algebra k M] [FiniteDimensional k L] [Algebra.IsSeparable k L]
    [IsAlgClosed M] :
    Nat.card (PrimeSpectrum (pushout (CommRingCat.ofHom (algebraMap k L))
      (CommRingCat.ofHom (algebraMap k M)) : CommRingCat.{u})) = Module.finrank k L := by
  let e : (pushout (CommRingCat.ofHom (algebraMap k L))
      (CommRingCat.ofHom (algebraMap k M)) : CommRingCat.{u}) ≅ CommRingCat.of (L ⊗[k] M) :=
    IsColimit.coconePointUniqueUpToIso (colimit.isColimit _)
      (CommRingCat.pushoutCoconeIsColimit k L M)
  let e' := e.commRingCatIsoToRingEquiv.trans
    (Algebra.TensorProduct.comm k L M).toRingEquiv
  rw [← card_primeSpectrum_tensorProduct k L M]
  exact Nat.card_congr (PrimeSpectrum.comapEquiv e').toEquiv

open CategoryTheory Limits AlgebraicGeometry in
/-- Over a field `K` of characteristic zero, a point `c` of finite residue degree `d` has `d`
points above it after base change to an algebraically closed `M`. -/
theorem card_preimage_fst_baseChange {K : Type u} [Field K] [CharZero K] (M : Type u) [Field M]
    [Algebra K M] [IsAlgClosed M] {X : Scheme.{u}} (f : X ⟶ Spec (.of K)) (c : X)
    (hc : 0 < f.residueDegree c) :
    Nat.card (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap K M))) ⁻¹' {c}) =
      f.residueDegree c := by
  set g := Spec.map (CommRingCat.ofHom (algebraMap K M))
  obtain ⟨y⟩ : Nonempty (Spec (.of M)) := inferInstance
  have h : f c = g y := Subsingleton.elim _ _
  rw [card_preimage_fst f g c y h]
  let := (f.residueFieldMap c).hom.toAlgebra
  let := ((Spec (.of K)).residueFieldCongr h.symm).inv ≫ g.residueFieldMap y |>.hom.toAlgebra
  have : IsAlgClosed ((Spec (.of M)).residueField y) :=
    IsAlgClosed.of_ringEquiv M _
      (Scheme.Spec.residueFieldIsoOfField y).symm.commRingCatIsoToRingEquiv
  have : CharZero ((Spec (.of K)).residueField (f c)) :=
    (RingHom.charZero_iff (Scheme.Spec.residueFieldIsoOfField (f c)).inv.hom.injective).mp
      inferInstance
  have : FiniteDimensional ((Spec (.of K)).residueField (f c)) (X.residueField c) :=
    Module.finite_of_finrank_pos hc
  have hsep : Algebra.IsSeparable ((Spec (.of K)).residueField (f c)) (X.residueField c) :=
    inferInstance
  rw [Scheme.Hom.residueDegree, ← card_primeSpectrum_pushout _ _ ((Spec (.of M)).residueField y)]
  rfl
open CategoryTheory Limits AlgebraicGeometry in
/-- The base change to `M` of a finite set `B` of points of finite positive residue degree has
`∑_{c ∈ B} deg c` points. -/
theorem ncard_preimage_fst_baseChange {K : Type u} [Field K] [CharZero K] (M : Type u)
    [Field M] [Algebra K M] [IsAlgClosed M] {X : Scheme.{u}} (f : X ⟶ Spec (.of K))
    (B : Finset X) (hB : ∀ c ∈ B, 0 < f.residueDegree c) :
    (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap K M))) ⁻¹' (B : Set X)).ncard =
      ∑ c ∈ B, f.residueDegree c := by
  set p := pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap K M)))
  have e : (p ⁻¹' (B : Set X)) ≃ Σ c : B, (p ⁻¹' {(c : X)}) :=
    { toFun := fun z ↦ ⟨⟨p z.1, z.2⟩, ⟨z.1, rfl⟩⟩
      invFun := fun z ↦ ⟨z.2.1, by
        have := z.2.2; simp only [Set.mem_preimage, Set.mem_singleton_iff] at this
        simp [this]⟩
      left_inv := fun z ↦ rfl
      right_inv := by
        rintro ⟨⟨c, hc⟩, ⟨z, hz⟩⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hz
        subst hz
        rfl }
  have hfin (c : B) : Finite (p ⁻¹' {(c : X)}) := Nat.finite_of_card_ne_zero (by
    rw [card_preimage_fst_baseChange M f c (hB c c.2)]; exact (hB c c.2).ne')
  rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_sigma,
    ← Finset.sum_coe_sort B]
  exact Finset.sum_congr rfl fun c _ ↦ card_preimage_fst_baseChange M f c (hB c c.2)
open CategoryTheory Limits AlgebraicGeometry in
/-- The range of a base-changed morphism over `S` is the preimage of the range. -/
theorem range_pullback_map_left {S Y : Scheme.{u}} (g : Y ⟶ S) {U X : Over S} (j : U ⟶ X) :
    Set.range ((Over.pullback g).map j).left =
      pullback.fst X.hom g ⁻¹' Set.range j.left := by
  have : ((Over.pullback g).map j).left =
      pullback.map U.hom g X.hom g j.left (𝟙 Y) (𝟙 S) (by simp) (by simp) := by
    apply pullback.hom_ext <;> simp
  rw [this, Scheme.Pullback.range_map]
  simp

end DyadicPuncture.Boundary
