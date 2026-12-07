/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.DyadicPuncture.StageA.Point

/-!
# Stage A, step 1: the function field of the plane curve

`F = Frac(K[T][Y] / P)` with coordinates `t`, `y`.  Every element of `F` is a quotient
`G(t, y) / H(t, y)`, `t` is transcendental, `K(t, y) = F`, and `F / K` is a function field.
-/

namespace DyadicPuncture

open Polynomial TauCeti

section Curve

variable {K : Type} [Field K] (P : K[X][X]) [hP : Fact (Irreducible P)]

instance : IsDomain (AdjoinRoot P) :=
  AdjoinRoot.isDomain_of_prime hP.out.prime

/-- The function field of the plane curve `P = 0`. -/
abbrev CurveField : Type := FractionRing (AdjoinRoot P)

/-- The coordinate `t`. -/
noncomputable def ct : CurveField P :=
  algebraMap (AdjoinRoot P) (CurveField P) (AdjoinRoot.of P X)

/-- The coordinate `y`. -/
noncomputable def cy : CurveField P :=
  algebraMap (AdjoinRoot P) (CurveField P) (AdjoinRoot.root P)

omit hP in
theorem algebraMap_comp_of :
    (algebraMap (AdjoinRoot P) (CurveField P)).comp (AdjoinRoot.of P) =
      eval₂RingHom (algebraMap K (CurveField P)) (ct P) := by
  refine Polynomial.ringHom_ext (fun c ↦ ?_) ?_
  · simp only [RingHom.coe_comp, Function.comp_apply, coe_eval₂RingHom, eval₂_C]
    rw [IsScalarTower.algebraMap_apply K (AdjoinRoot P) (CurveField P),
      AdjoinRoot.algebraMap_eq', RingHom.comp_apply, Polynomial.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply]
  · simp [ct]

theorem algebraMap_mk (G : K[X][X]) :
    algebraMap (AdjoinRoot P) (CurveField P) (AdjoinRoot.mk P G) = planeEval G (ct P) (cy P) := by
  rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_def, Polynomial.hom_eval₂, planeEval,
    AdjoinRoot.algebraMap_eq, algebraMap_comp_of]
  rfl

theorem planeEval_ct_cy : planeEval P (ct P) (cy P) = 0 := by
  rw [← algebraMap_mk, AdjoinRoot.mk_self, map_zero]

theorem planeEval_eq_zero_iff (G : K[X][X]) : planeEval G (ct P) (cy P) = 0 ↔ P ∣ G := by
  rw [← algebraMap_mk, ← AdjoinRoot.mk_eq_zero,
    IsFractionRing.to_map_eq_zero_iff (K := CurveField P)]

theorem exists_eq_div (f : CurveField P) : ∃ G H : K[X][X], planeEval H (ct P) (cy P) ≠ 0 ∧
    f = planeEval G (ct P) (cy P) / planeEval H (ct P) (cy P) := by
  obtain ⟨g, h, hh, rfl⟩ := IsFractionRing.div_surjective (A := AdjoinRoot P) f
  obtain ⟨G, rfl⟩ := AdjoinRoot.mk_surjective g
  obtain ⟨H, rfl⟩ := AdjoinRoot.mk_surjective h
  refine ⟨G, H, ?_, by rw [algebraMap_mk, algebraMap_mk]⟩
  rw [← algebraMap_mk]
  exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hh

theorem transcendental_ct (hd : 0 < P.natDegree) : Transcendental K (ct P) := by
  intro ⟨g, hg0, hg⟩
  have h1 : planeEval (C g) (ct P) (cy P) = 0 := by rw [planeEval_C]; exact hg
  rw [planeEval_eq_zero_iff] at h1
  have := Polynomial.natDegree_le_of_dvd h1 (C_ne_zero.mpr hg0)
  rw [natDegree_C] at this
  omega

theorem planeEval_mem_adjoin (G : K[X][X]) :
    planeEval G (ct P) (cy P) ∈ IntermediateField.adjoin K {ct P, cy P} := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq => rw [planeEval_add]; exact add_mem hp hq
  | monomial n g =>
    rw [← C_mul_X_pow_eq_monomial, planeEval_mul, planeEval_pow, planeEval_C, planeEval_X]
    refine mul_mem ?_ (pow_mem (IntermediateField.subset_adjoin K _ (by simp)) n)
    have hx : ct P ∈ IntermediateField.adjoin K {ct P, cy P} :=
      IntermediateField.subset_adjoin K _ (by simp)
    have := Polynomial.aeval_algebraMap_apply (CurveField P)
      (⟨ct P, hx⟩ : IntermediateField.adjoin K {ct P, cy P}) g
    rw [show algebraMap (IntermediateField.adjoin K {ct P, cy P}) (CurveField P) ⟨ct P, hx⟩ = ct P
      from rfl] at this
    rw [this]
    exact SetLike.coe_mem _

theorem adjoin_ct_cy : IntermediateField.adjoin K {ct P, cy P} = ⊤ := by
  refine eq_top_iff.mpr fun f _ ↦ ?_
  obtain ⟨G, H, -, rfl⟩ := exists_eq_div P f
  exact div_mem (planeEval_mem_adjoin P G) (planeEval_mem_adjoin P H)

theorem isFunctionField_curveField (hd : 0 < P.natDegree) :
    IsFunctionField K (CurveField P) := by
  have ht := transcendental_ct P hd
  refine ⟨ct P, ht, ?_⟩
  set L := IntermediateField.adjoin K {ct P}
  let φ : K[X] →+* L := (aeval (IntermediateField.AdjoinSimple.gen K (ct P))).toRingHom
  have hgen : Transcendental K (IntermediateField.AdjoinSimple.gen K (ct P)) := by
    rwa [← transcendental_algebraMap_iff (algebraMap L (CurveField P)).injective,
      IntermediateField.AdjoinSimple.algebraMap_gen]
  have hφ : Function.Injective φ := (transcendental_iff_injective.mp hgen)
  have hcomp : (algebraMap L (CurveField P)).comp φ =
      eval₂RingHom (algebraMap K (CurveField P)) (ct P) := by
    refine Polynomial.ringHom_ext (fun c ↦ ?_) ?_
    · simp [φ]
    · simp [φ]
  have halg : IsAlgebraic L (cy P) := by
    refine ⟨P.map φ, (Polynomial.map_ne_zero_iff hφ).mpr hP.out.ne_zero, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]
    exact planeEval_ct_cy P
  have hfd : FiniteDimensional L (IntermediateField.adjoin L {cy P}) :=
    IntermediateField.adjoin.finiteDimensional halg.isIntegral
  have htop : IntermediateField.adjoin L {cy P} = ⊤ := by
    apply IntermediateField.restrictScalars_injective K
    rw [IntermediateField.adjoin_adjoin_left, IntermediateField.restrictScalars_top,
      Set.singleton_union, adjoin_ct_cy]
  rw [htop] at hfd
  exact (IntermediateField.topEquiv (F := L) (E := CurveField P)).toLinearEquiv.finiteDimensional

theorem planeEval_self_eq_eval₂ (G : K[X][X]) (t₀ y₀ : K) :
    planeEval G t₀ y₀ = G.eval₂ (evalRingHom t₀) y₀ := by
  simp only [planeEval, Algebra.algebraMap_self]
  rfl

/-- **A place over a `K`-point**: some place has every `G(t, y)` regular and every `G` vanishing
at the point small. -/
theorem exists_place_of_point (hd : 0 < P.natDegree) {t₀ y₀ : K} (h₀ : planeEval P t₀ y₀ = 0) :
    ∃ Q : Place K (CurveField P), (∀ G : K[X][X], planeEval G (ct P) (cy P) ∈ Q.integers) ∧
      ∀ G : K[X][X], planeEval G t₀ y₀ = 0 → Q.valuation (planeEval G (ct P) (cy P)) < 1 := by
  have hF := isFunctionField_curveField P hd
  set F := CurveField P
  let f := algebraMap (AdjoinRoot P) F
  let R : Subring F := f.range
  have hkR : ∀ c : K, algebraMap K F c ∈ R := fun c ↦
    ⟨algebraMap K (AdjoinRoot P) c, (IsScalarTower.algebraMap_apply K (AdjoinRoot P) F c).symm⟩
  let χ : AdjoinRoot P →+* K := AdjoinRoot.lift (evalRingHom t₀) y₀
    (by rw [← planeEval_self_eq_eval₂]; exact h₀)
  have hχ : ∀ G, χ (AdjoinRoot.mk P G) = planeEval G t₀ y₀ := fun G ↦ by
    rw [AdjoinRoot.lift_mk, planeEval_self_eq_eval₂]
  let e : AdjoinRoot P ≃+* R :=
    RingEquiv.ofBijective f.rangeRestrict ⟨fun a b h ↦ IsFractionRing.injective (AdjoinRoot P) F
      (congrArg Subtype.val h), f.rangeRestrict_surjective⟩
  let I : Ideal R := RingHom.ker (χ.comp e.symm.toRingHom)
  have hmemI : ∀ G, planeEval G t₀ y₀ = 0 → e (AdjoinRoot.mk P G) ∈ I := fun G hG ↦ by
    simp only [I, RingHom.mem_ker, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe, RingEquiv.symm_apply_apply, hχ, hG]
  have hcoe : ∀ G, ((e (AdjoinRoot.mk P G) : R) : F) = planeEval G (ct P) (cy P) := fun G ↦
    algebraMap_mk P G
  have hI : I ≠ ⊤ := RingHom.ker_ne_top _
  have hπ : ct P - algebraMap K F t₀ ≠ 0 := by
    intro h0
    exact transcendental_ct P hd
      (by rw [sub_eq_zero] at h0; rw [h0]; exact isAlgebraic_algebraMap _)
  have hGt : planeEval (C X - C (C t₀) : K[X][X]) t₀ y₀ = 0 := by simp
  have hGt' : planeEval (C X - C (C t₀) : K[X][X]) (ct P) (cy P) = ct P - algebraMap K F t₀ := by
    simp; rfl
  have hI0 : I ≠ ⊥ := by
    intro hbot
    have := hmemI _ hGt
    rw [hbot, Ideal.mem_bot] at this
    have h2 := congrArg Subtype.val this
    rw [hcoe, hGt'] at h2
    exact hπ h2
  obtain ⟨Q, hQR, hQI⟩ := Place.exists_forall_mem_integers_and_valuation_lt_one hF hkR hI hI0
  exact ⟨Q, fun G ↦ by rw [← hcoe]; exact hQR _,
    fun G hG ↦ by rw [← hcoe]; exact hQI _ (hmemI G hG)⟩

theorem valuation_ct_sub_lt_one {Q : Place K (CurveField P)} {t₀ y₀ : K}
    (hQ : ∀ G : K[X][X], planeEval G t₀ y₀ = 0 → Q.valuation (planeEval G (ct P) (cy P)) < 1) :
    Q.valuation (ct P - algebraMap K (CurveField P) t₀) < 1 := by
  have := hQ (C X - C (C t₀)) (by simp)
  simpa using this

theorem valuation_cy_sub_lt_one {Q : Place K (CurveField P)} {t₀ y₀ : K}
    (hQ : ∀ G : K[X][X], planeEval G t₀ y₀ = 0 → Q.valuation (planeEval G (ct P) (cy P)) < 1) :
    Q.valuation (cy P - algebraMap K (CurveField P) y₀) < 1 := by
  have := hQ (X - C (C y₀)) (by simp)
  simpa using this

/-- **A3: a simple `K`-point of the curve gives a rational place.** -/
theorem exists_place_degree_eq_one_of_simple (hd : 0 < P.natDegree) {t₀ y₀ : K}
    (h₀ : planeEval P t₀ y₀ = 0) (h₁ : planeEval (derivative P) t₀ y₀ ≠ 0) :
    ∃ Q : Place K (CurveField P), Q.degree = 1 ∧
      Q.valuation (ct P - algebraMap K (CurveField P) t₀) < 1 := by
  obtain ⟨Q, hmem, hval⟩ := exists_place_of_point P hd h₀
  have hπ : ct P - algebraMap K (CurveField P) t₀ ≠ 0 := by
    intro h0
    exact transcendental_ct P hd
      (by rw [sub_eq_zero] at h0; rw [h0]; exact isAlgebraic_algebraMap _)
  have ht : ct P ∈ Q.integers := by simpa using hmem (C X)
  have hy : cy P ∈ Q.integers := by simpa using hmem X
  have htv := valuation_ct_sub_lt_one P hval
  have hyv := valuation_cy_sub_lt_one P hval
  exact ⟨Q, degree_eq_one_of_simple Q ht hy htv hyv hπ (planeEval_ct_cy P) h₀ h₁
    (exists_eq_div P), htv⟩

theorem derivative_ne_zero_of_natDegree_pos [CharZero K] (hd : 0 < P.natDegree) :
    derivative P ≠ 0 := by
  intro h
  have := congrArg (fun G : K[X][X] ↦ G.coeff (P.natDegree - 1)) h
  simp only [coeff_derivative, coeff_zero] at this
  rw [Nat.sub_add_cancel hd] at this
  have hlc : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP.out.ne_zero
  have hn : ((P.natDegree - 1 : ℕ) : K[X]) + 1 ≠ 0 := by
    rw [← Nat.cast_succ]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  exact mul_ne_zero hlc hn this

/-- **A2: finitely many singular fibres.** -/
theorem finite_singular_fibres [CharZero K] (hd : 0 < P.natDegree) :
    {t₀ : K | ∃ y₀ : K, planeEval P t₀ y₀ = 0 ∧ planeEval (derivative P) t₀ y₀ = 0}.Finite := by
  have hF := isFunctionField_curveField P hd
  set S := {t₀ : K | ∃ y₀ : K, planeEval P t₀ y₀ = 0 ∧ planeEval (derivative P) t₀ y₀ = 0}
  have hD0 : planeEval (derivative P) (ct P) (cy P) ≠ 0 := by
    rw [Ne, planeEval_eq_zero_iff]
    intro hdvd
    have h1 := Polynomial.natDegree_le_of_dvd hdvd (derivative_ne_zero_of_natDegree_pos P hd)
    have h2 := Polynomial.natDegree_derivative_lt (p := P) hd.ne'
    omega
  have hQ : ∀ t₀ ∈ S, ∃ Q : Place K (CurveField P),
      0 < Q.ord (planeEval (derivative P) (ct P) (cy P)) ∧
      Q.valuation (ct P - algebraMap K (CurveField P) t₀) < 1 := by
    rintro t₀ ⟨y₀, h₀, h₁⟩
    obtain ⟨Q, -, hval⟩ := exists_place_of_point P hd h₀
    exact ⟨Q, (Q.valuation_lt_one_iff_ord_pos hD0).mp (hval _ h₁),
      valuation_ct_sub_lt_one P hval⟩
  have : Nonempty (Place K (CurveField P)) := Place.nonempty hF
  choose! q hq using hQ
  refine Set.Finite.of_finite_image (f := q)
    ((Place.finite_setOf_ord_pos hF (planeEval (derivative P) (ct P) (cy P))).subset ?_) ?_
  · rintro _ ⟨t₀, ht₀, rfl⟩
    exact (hq t₀ ht₀).1
  · intro a ha b hb hab
    have h1 := (hq a ha).2
    have h2 := (hq b hb).2
    rw [hab] at h1
    exact Place.eq_of_valuation_sub_lt_one _ h1 h2

end Curve

end DyadicPuncture
