/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.DyadicPuncture.Defs
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Polynomial.Subring
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing

/-!
# Stage A, step 4: values of integral elements at `K`-points are almost everywhere integral

If every element of a `K`-algebra `H` is integral over `K[w]`, then for each `a ∈ H` there is a
finite set of primes of `𝒪_K` outside which every `K`-point `φ : H → K` with `φ w` integral has
`φ a` integral.  This is the uniformity that turns infinitely many `K`-points of the
normalization into infinitely many `R`-points of one finite-type `R`-model.
-/

namespace DyadicPuncture

open Polynomial IsDedekindDomain

/-- A root of a monic polynomial whose coefficients are `v`-integral is `v`-integral. -/
theorem valuation_le_one_of_aeval_eq_zero {K Γ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) {p : K[X]} (hp : p.Monic)
    (hc : ∀ i, v (p.coeff i) ≤ 1) {x : K} (hx : aeval x p = 0) : v x ≤ 1 := by
  have hT : (↑p.coeffs : Set K) ⊆ v.integer := by
    intro c hc'
    obtain ⟨i, -, rfl⟩ := Polynomial.mem_coeffs_iff.mp hc'
    exact hc i
  have hint : IsIntegral v.integer x := by
    refine ⟨p.toSubring v.integer hT, (Polynomial.monic_toSubring _ _ _).mpr hp, ?_⟩
    rw [Polynomial.eval₂_eq_eval_map]
    have : (algebraMap v.integer K) = v.integer.subtype := rfl
    rw [this, Polynomial.map_toSubring]
    simpa [Polynomial.aeval_def] using hx
  exact (Valuation.integer.integers v).mem_of_integral hint

/-- A polynomial with `v`-integral coefficients takes `v`-integral values at `v`-integral
points. -/
theorem valuation_aeval_le_one {K Γ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) {q : K[X]}
    (hc : ∀ i, v (q.coeff i) ≤ 1) {x : K} (hx : v x ≤ 1) : v (aeval x q) ≤ 1 := by
  rw [Polynomial.aeval_eq_sum_range]
  refine v.map_sum_le fun i _ ↦ ?_
  rw [smul_eq_mul, map_mul, map_pow]
  exact mul_le_one' (hc i) (pow_le_one' hx i)

variable {K : Type*} [Field K] [NumberField K]

/-- **Uniform integrality.** -/
theorem exists_finite_forall_valuation_le_one {H : Type*} [CommRing H] [Algebra K H] (w : H)
    {a : H} (ha : IsIntegral (Algebra.adjoin K {w}) a) :
    ∃ S : Set (HeightOneSpectrum (NumberField.RingOfIntegers K)), S.Finite ∧
      ∀ v ∉ S, ∀ φ : H →ₐ[K] K, v.valuation K (φ w) ≤ 1 → v.valuation K (φ a) ≤ 1 := by
  classical
  obtain ⟨p, hpm, hpa⟩ := ha
  have hq : ∀ j, ∃ q : K[X], aeval w q = (p.coeff j : H) := by
    intro j
    have h : (p.coeff j : H) ∈ Algebra.adjoin K {w} := (p.coeff j).2
    generalize (p.coeff j : H) = c at h ⊢
    rw [Algebra.adjoin_singleton_eq_range_aeval] at h
    exact h
  choose q hq using hq
  refine ⟨⋃ j ∈ Finset.range (p.natDegree + 1), ⋃ i ∈ Finset.range ((q j).natDegree + 1),
    HeightOneSpectrum.Support (NumberField.RingOfIntegers K) ((q j).coeff i), ?_, ?_⟩
  · exact Set.Finite.biUnion (Finset.finite_toSet _) fun j _ ↦
      Set.Finite.biUnion (Finset.finite_toSet _) fun i _ ↦ HeightOneSpectrum.Support.finite _ _
  intro v hv φ hw
  have hval : ∀ j, v.valuation K (φ (p.coeff j : H)) ≤ 1 := by
    intro j
    by_cases hj : j ≤ p.natDegree
    · rw [← hq j, ← Polynomial.aeval_algHom_apply]
      refine valuation_aeval_le_one _ (fun i ↦ ?_) hw
      by_cases hi : i ≤ (q j).natDegree
      · by_contra hlt
        apply hv
        simp only [Set.mem_iUnion, Finset.mem_range]
        exact ⟨j, by omega, i, by omega, lt_of_not_ge hlt⟩
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
        exact zero_le
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  let ψ : Algebra.adjoin K {w} →+* K := (φ : H →+* K).comp (algebraMap _ H)
  refine valuation_le_one_of_aeval_eq_zero _ (hpm.map ψ) (fun j ↦ ?_) (x := φ a) ?_
  · rw [Polynomial.coeff_map]
    exact hval j
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map, Algebra.algebraMap_self, RingHom.id_comp]
    have := Polynomial.hom_eval₂ p (algebraMap (Algebra.adjoin K {w}) H) (φ : H →+* K) a
    rw [hpa, map_zero] at this
    exact this.symm

/-- **Uniform integrality**, for a subalgebra `H` of a field `F` and integrality computed in `F`. -/
theorem exists_finite_forall_valuation_le_one_of_subalgebra {F : Type*} [Field F] [Algebra K F]
    (H : Subalgebra K F) (w : H) {a : H} (ha : IsIntegral (Algebra.adjoin K {(w : F)}) (a : F)) :
    ∃ S : Set (HeightOneSpectrum (NumberField.RingOfIntegers K)), S.Finite ∧
      ∀ v ∉ S, ∀ φ : H →ₐ[K] K, v.valuation K (φ w) ≤ 1 → v.valuation K (φ a) ≤ 1 := by
  apply exists_finite_forall_valuation_le_one
  obtain ⟨p, hpm, hpa⟩ := ha
  have hle : Algebra.adjoin K {(w : F)} ≤ H := by
    rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    exact w.2
  -- the map `K[w] (in F) → K[w] (in H)`
  have hmap : (Algebra.adjoin K {w}).map H.val = Algebra.adjoin K {(w : F)} := by
    rw [AlgHom.map_adjoin, Set.image_singleton]
    rfl
  let e : Algebra.adjoin K {(w : F)} ≃ₐ[K] Algebra.adjoin K {w} :=
    ((Subalgebra.equivMapOfInjective _ H.val Subtype.val_injective).trans
      (Subalgebra.equivOfEq _ _ hmap)).symm
  have he : ∀ c : Algebra.adjoin K {(w : F)}, ((e c : H) : F) = c := by
    intro c
    have : (Subalgebra.equivOfEq _ _ hmap).symm c =
        (Subalgebra.equivMapOfInjective _ H.val Subtype.val_injective) (e c) := by
      simp [e]
    have h2 := congrArg Subtype.val this
    exact h2.symm
  refine ⟨p.map (e : Algebra.adjoin K {(w : F)} →+* Algebra.adjoin K {w}), hpm.map _, ?_⟩
  apply Subtype.val_injective
  rw [Polynomial.eval₂_map]
  have := Polynomial.hom_eval₂ p
    ((algebraMap (Algebra.adjoin K {w}) H).comp (e : Algebra.adjoin K {(w : F)} →+* _))
    (H.val : H →+* F) a
  refine (this.trans ?_)
  convert hpa using 2
  · ext c
    exact he c
  · rfl

end DyadicPuncture
