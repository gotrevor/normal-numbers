/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.DyadicPuncture.Defs
import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Genus
import TauCeti.AlgebraicGeometry.Curves.Genus.Zero
import TauCeti.FieldTheory.FunctionField.AffineModel.IntegralClosure
import NormalNumbers.DyadicPuncture.StageB.RegularSmooth
import NormalNumbers.DyadicPuncture.StageB.GeomConnected
import NormalNumbers.DyadicPuncture.StageB.Boundary
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint

/-!
# Stage B: Siegel in place language from the roadmap's scheme-theoretic `siegel_finite`

Pure Tau Ceti plumbing through `twoChartModel`.

Given `T`, choose `f` regular exactly off `T` (`TauCeti.exists_setOf_mem_integers_eq_compl`) and
put `x = f`.  The finite chart `Spec 𝒪_x = Spec 𝒪_{Tᶜ}` of `C = twoChartModel hF hx` is the
affine open fed to `siegel_finite`.

The geometric boundary count is `ncard_compl_range_baseChange_ιFinite`.
-/

namespace DyadicPuncture

open CategoryTheory AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F]

/-- **Smoothness of the two-chart model in characteristic zero.**  The model is regular of
dimension one and of finite type; over a field of characteristic zero this forces smoothness. -/
theorem smooth_twoChartModel [CharZero K] {hF : IsFunctionField K F} {x : F} {hx : x ≠ 0}
    (hxt : Transcendental K x) :
    Smooth (twoChartModel hF hx ↘ Spec (.of K)) := by
  have hxt' : Transcendental K x⁻¹ := fun h ↦ hxt (IsAlgebraic.inv_iff.mp h)
  let 𝒰 : (twoChartModel hF hx).OpenCover :=
    Scheme.Cover.mkOfCovers Bool
      (fun b ↦ bif b then Spec (.of (holomorphyRing {P : Place K F | x ∈ P.integers}))
        else Spec (.of (holomorphyRing {P : Place K F | x⁻¹ ∈ P.integers})))
      (fun b ↦ match b with
        | true => twoChartModel.ιFinite hF hx
        | false => twoChartModel.ιInfinity hF hx)
      (fun p ↦ by
        rcases (Set.ext_iff.mp (twoChartModel.range_ιFinite_union_range_ιInfinity hF hx) p).mpr
          trivial with ⟨q, rfl⟩ | ⟨q, rfl⟩
        · exact ⟨true, q, rfl⟩
        · exact ⟨false, q, rfl⟩)
      (fun b ↦ by cases b <;> dsimp <;> infer_instance)
  have := HasRingHomProperty.instIsZariskiLocalAtSource (P := @Smooth)
  refine IsZariskiLocalAtSource.of_openCover 𝒰 fun b ↦ ?_
  cases b
  · -- v4.36 port: these TauCeti lemmas now take the element, not its transcendence.
    have := isDedekindDomain_holomorphyRing_setOf_mem hF x⁻¹
    have := finiteType_holomorphyRing_setOf_mem hF x⁻¹
    have := RegularSmooth.smooth_of_isRegularRing (K := K)
      (holomorphyRing {P : Place K F | x⁻¹ ∈ P.integers})
    change Smooth (twoChartModel.ιInfinity hF hx ≫ _)
    rw [twoChartModel.ιInfinity_over]
    exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr (RingHom.smooth_algebraMap.mpr this)
  · -- v4.36 port: these TauCeti lemmas now take the element, not its transcendence.
    have := isDedekindDomain_holomorphyRing_setOf_mem hF x
    have := finiteType_holomorphyRing_setOf_mem hF x
    have := RegularSmooth.smooth_of_isRegularRing (K := K)
      (holomorphyRing {P : Place K F | x ∈ P.integers})
    change Smooth (twoChartModel.ιFinite hF hx ≫ _)
    rw [twoChartModel.ιFinite_over]
    exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr (RingHom.smooth_algebraMap.mpr this)

/-- **Geometric connectedness of the two-chart model** when `K` is the exact constant field. -/
theorem geometricallyConnected_twoChartModel [CharZero K] {hF : IsFunctionField K F} {x : F}
    {hx : x ≠ 0} (hk : IsIntegrallyClosedIn K F) :
    GeometricallyConnected (twoChartModel hF hx ↘ Spec (.of K)) :=
  GeomConnected.geometricallyConnected_twoChartModel hk

/-- The finite chart as a morphism over `Spec K`. -/
noncomputable def ιFiniteOver (hF : IsFunctionField K F) {x : F} (hx : x ≠ 0) :
    Over.mk (Spec.map (CommRingCat.ofHom
      (algebraMap K (holomorphyRing {P : Place K F | x ∈ P.integers})))) ⟶
      Over.mk (twoChartModel hF hx ↘ Spec (.of K)) :=
  Over.homMk (twoChartModel.ιFinite hF hx) (twoChartModel.ιFinite_over hF hx)

instance (hF : IsFunctionField K F) {x : F} (hx : x ≠ 0) :
    IsOpenImmersion (ιFiniteOver hF hx).left :=
  inferInstanceAs (IsOpenImmersion (twoChartModel.ιFinite hF hx))

/-- **The points off the finite chart** are the centres of the poles of `x`. -/
theorem compl_range_ιFinite (hF : IsFunctionField K F) {x : F} (hx : x ≠ 0)
    (hxt : Transcendental K x) (T : Finset (Place K F))
    (hT : {P : Place K F | x ∈ P.integers} = (T : Set (Place K F))ᶜ)
    [DecidableEq (twoChartModel hF hx)] :
    (Set.range (twoChartModel.ιFinite hF hx))ᶜ =
      (T.image fun P ↦ (((twoChartModel.equivPlace hxt).symm P : _) : twoChartModel hF hx)) := by
  ext p
  simp only [Set.mem_compl_iff, Finset.coe_image, Set.mem_image, Finset.mem_coe]
  constructor
  · intro hp
    have hne : p ≠ genericPoint (twoChartModel hF hx) := by
      rintro rfl
      obtain ⟨q⟩ : Nonempty (Spec (.of (holomorphyRing {P : Place K F | x ∈ P.integers}))) :=
        inferInstance
      exact hp ((genericPoint_specializes _).mem_open
        (twoChartModel.ιFinite hF hx).isOpenEmbedding.isOpen_range ⟨q, rfl⟩)
    have h1 : Order.coheight p = 1 :=
      (Scheme.coheight_eq_one_iff_ne_genericPoint
        (twoChartModel.topologicalKrullDim_eq_one hxt).le).mpr hne
    let p' : CodimensionOnePoint (twoChartModel hF hx) := ⟨p, h1⟩
    refine ⟨twoChartModel.equivPlace hxt p', ?_, by simp [p']⟩
    have := (twoChartModel.mem_range_ιFinite_iff hxt p').not.mp hp
    have h2 : twoChartModel.equivPlace hxt p' ∉ (T : Set (Place K F))ᶜ := by
      rw [← hT]; exact this
    simpa using h2
  · rintro ⟨P, hP, rfl⟩ hr
    rw [twoChartModel.mem_range_ιFinite_iff hxt, Equiv.apply_symm_apply] at hr
    have : P ∈ (T : Set (Place K F))ᶜ := by rw [← hT]; exact hr
    exact this hP
/-- **The geometric boundary count.**  The complement of the finite chart, after base change
to `K̄`, has `∑_{P ∈ T} deg P` points, where `T` is the set of poles of `x`. -/
theorem ncard_compl_range_baseChange_ιFinite [CharZero K] (hF : IsFunctionField K F) {x : F}
    (hx : x ≠ 0) (hxt : Transcendental K x) (T : Finset (Place K F))
    (hT : {P : Place K F | x ∈ P.integers} = (T : Set (Place K F))ᶜ) :
    (Set.range (((Over.pullback (Spec.map (CommRingCat.ofHom
        (algebraMap K (AlgebraicClosure K))))).map (ιFiniteOver hF hx)).left))ᶜ.ncard =
      ∑ P ∈ T, P.degree := by
  classical
  rw [Boundary.range_pullback_map_left, ← Set.preimage_compl]
  change (Limits.pullback.fst (twoChartModel hF hx ↘ Spec (.of K)) _ ⁻¹'
    (Set.range (twoChartModel.ιFinite hF hx))ᶜ).ncard = _
  rw [compl_range_ιFinite hF hx hxt T hT, Boundary.ncard_preimage_fst_baseChange, Finset.sum_image]
  · refine Finset.sum_congr rfl fun P _ ↦ ?_
    rw [← twoChartModel.degree_equivPlace hxt, Equiv.apply_symm_apply]
  · intro P _ Q _ h
    exact (twoChartModel.equivPlace hxt).symm.injective (Subtype.ext h)
  · intro c hc
    obtain ⟨P, -, rfl⟩ := Finset.mem_image.mp hc
    have := twoChartModel.degree_equivPlace (hF := hF) (hx := hx) hxt
      ((twoChartModel.equivPlace hxt).symm P)
    rw [Equiv.apply_symm_apply] at this
    rw [← this]
    exact P.one_le_degree_of_isFunctionField hF

/-- **Stage B, chart form.**  `siegel_finite` applied to `twoChartModel hF hx` and its chart at
infinity. -/
theorem siegel_chart (h : SiegelFinite) (K : Type) [Field K] [NumberField K] (F : Type) [Field F]
    [Algebra K F] (hF : IsFunctionField K F) (hk : IsIntegrallyClosedIn K F)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)))
    {x : F} (hx : x ≠ 0) (hxt : Transcendental K x) (T : Finset (Place K F))
    (hT : {P : Place K F | x ∈ P.integers} = (T : Set (Place K F))ᶜ)
    (hhyp : 1 ≤ genus K F ∨ 3 ≤ ∑ P ∈ T, P.degree) :
    let R := (S : Set (IsDedekindDomain.HeightOneSpectrum
      (NumberField.RingOfIntegers K))).integer K
    ∀ (A₀ : Subalgebra R (holomorphyRing {P : Place K F | x ∈ P.integers})),
      Algebra.FiniteType R A₀ →
      Algebra.adjoin K (A₀ : Set (holomorphyRing {P : Place K F | x ∈ P.integers})) = ⊤ →
      Finite (A₀ →ₐ[R] R) := by
  -- v4.36 port: `finiteType_holomorphyRing_setOf_mem` takes the element; `isProper` lost `hxt`.
  have := finiteType_holomorphyRing_setOf_mem hF x
  have := smooth_twoChartModel (hF := hF) (hx := hx) hxt
  have := twoChartModel.isProper (hF := hF) (hx := hx)
  have := geometricallyConnected_twoChartModel (hF := hF) (hx := hx) hk
  -- v4.36 port: the DVR stalks now come by instance search (`twoChartModel.isRegularLocalRing_stalk`).
  have := finiteDimensional_cohomology_one_trivial_of_isProper K (X := twoChartModel hF hx)
    (twoChartModel.topologicalKrullDim_eq_one hxt)
  refine h K S _ (twoChartModel hF hx) (twoChartModel.topologicalKrullDim_eq_one hxt)
    (ιFiniteOver hF hx) ?_
  rw [ncard_compl_range_baseChange_ιFinite hF hx hxt T hT, twoChartModel.genus_eq_genus hxt hk]
  exact hhyp

/-- **Stage B.** -/
theorem siegelPlaces_of_siegelFinite (h : SiegelFinite) : SiegelPlaces := by
  intro K _ _ F _ _ hF hk S T hTne hhyp
  obtain ⟨f, hf⟩ := exists_setOf_mem_integers_eq_compl hF T.finite_toSet
  have hf0 : f ≠ 0 := by
    rintro rfl
    obtain ⟨P, hP⟩ := hTne
    have : P ∈ {P : Place K F | (0 : F) ∈ P.integers} := (P.integers).zero_mem
    rw [hf] at this
    exact this hP
  have hft : Transcendental K f := by
    obtain ⟨P, hP⟩ := hTne
    have hfP : f ∉ P.integers := fun h ↦ (Set.ext_iff.mp hf P).mp h hP
    exact P.transcendental_of_ord_ne_zero fun h ↦ hfP (P.mem_integers_iff_ord_nonneg.mpr h.ge)
  have key := siegel_chart h K F hF hk S hf0 hft T hf hhyp
  have hset : {P : Place K F | f ∈ P.integers} = {P : Place K F | P ∉ T} := hf
  rw [hset] at key
  exact key

end DyadicPuncture
