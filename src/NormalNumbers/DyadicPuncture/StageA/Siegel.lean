/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.DyadicPuncture.StageA.Eval
import NormalNumbers.DyadicPuncture.StageA.Values
import TauCeti.FieldTheory.FunctionField.Place.Zeros
import TauCeti.FieldTheory.FunctionField.Place.Existence
import TauCeti.FieldTheory.FunctionField.AffineModel.IntegralClosure

/-!
# Stage A, steps 4–5: the normalization model and Siegel

`T₀` is the set of zeros and poles of `t`; the functions regular off `T₀` are exactly the
functions integral over `K[w]`, `w = t + t⁻¹`.  Rational places with `t ↦ 2^(-n)` give
`K`-points of that ring, and uniform integrality (`Values.lean`) makes them `R`-points of one
finite-type model, for `R` the `S`-integers with `S` the primes over `2` and the denominators of
finitely many integral equations.
-/

namespace DyadicPuncture

open Polynomial TauCeti IsDedekindDomain

/-- Zeros and poles of `t`. -/
noncomputable def tSupport {K F : Type*} [Field K] [Field F] [Algebra K F]
    (hF : IsFunctionField K F) (t : F) : Finset (Place K F) :=
  (Place.finite_setOf_ord_ne_zero hF t).toFinset

theorem mem_tSupport {K F : Type*} [Field K] [Field F] [Algebra K F]
    (hF : IsFunctionField K F) {t : F} {P : Place K F} :
    P ∈ tSupport hF t ↔ P.ord t ≠ 0 := by
  simp [tSupport]

section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem ord_eq_zero_iff_add_inv_mem_integers (P : Place K F) {t : F} (ht : t ≠ 0) :
    P.ord t = 0 ↔ t + t⁻¹ ∈ P.integers := by
  constructor
  · intro h
    refine add_mem ?_ ?_
    · rw [Place.mem_integers_iff_ord_nonneg, h]
    · rw [Place.mem_integers_iff_ord_nonneg, Place.ord_inv, h, neg_zero]
  · intro hw
    by_contra h
    have hne : P.ord t ≠ P.ord t⁻¹ := by
      rw [Place.ord_inv]; omega
    have hmin := P.ord_add_eq_min_of_ord_ne ht (inv_ne_zero ht) hne
    rw [Place.mem_integers_iff_ord_nonneg, hmin, Place.ord_inv] at hw
    omega

theorem ord_eq_zero_of_valuation_sub_lt_one (P : Place K F) {t : F} {c : K} (hc : c ≠ 0)
    (h : P.valuation (t - algebraMap K F c) < 1) : P.ord t = 0 := by
  have hc1 : P.valuation (algebraMap K F c) = 1 :=
    P.valuation_eq_one_of_isAlgebraic (isAlgebraic_algebraMap c) ((_root_.map_ne_zero _).mpr hc)
  have ht : P.valuation t = 1 := by
    have : t = algebraMap K F c + (t - algebraMap K F c) := by ring
    rw [this, Valuation.map_add_eq_of_lt_left _ (by rw [hc1]; exact h), hc1]
  rw [Place.ord_def, ht, WithZero.log_one, neg_zero]

end

/-- The value `2^(-n) + 2^n` is integral away from the primes over `2`. -/
theorem valuation_two_le_one {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (NumberField.RingOfIntegers K))
    (hv : v ∉ HeightOneSpectrum.Support (NumberField.RingOfIntegers K) (2⁻¹ : K)) (n : ℕ) :
    v.valuation K (((2 : K) ^ n)⁻¹ + (((2 : K) ^ n)⁻¹)⁻¹) ≤ 1 := by
  have h2 : v.valuation K (2 : K) ≤ 1 := by
    rw [show (2 : K) = algebraMap (NumberField.RingOfIntegers K) K 2 from (map_ofNat _ 2).symm]
    exact v.valuation_le_one 2
  have h2i : v.valuation K (2⁻¹ : K) ≤ 1 := by
    simpa [HeightOneSpectrum.Support] using hv
  refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
  · rw [← inv_pow, map_pow]; exact pow_le_one' h2i n
  · rw [inv_inv, map_pow]; exact pow_le_one' h2 n

/-- **A5: Siegel forces genus zero and at most two geometric points over `t ∈ {0, ∞}`.** -/
theorem genus_eq_zero_and_sum_degree_le_two (h : SiegelPlaces) {K F : Type} [Field K]
    [NumberField K] [Field F] [Algebra K F] (hF : IsFunctionField K F)
    (hex : IsIntegrallyClosedIn K F) {t : F} (ht : Transcendental K t)
    (hinf : Set.Infinite {n : ℕ | ∃ Q : Place K F, Q.degree = 1 ∧
      Q.valuation (t - algebraMap K F ((2 : K) ^ n)⁻¹) < 1}) :
    genus K F = 0 ∧ ∑ Q ∈ tSupport hF t, Q.degree ≤ 2 := by
  classical
  by_contra hcon
  have hcase : 1 ≤ genus K F ∨ 3 ≤ ∑ Q ∈ tSupport hF t, Q.degree := by omega
  have ht0 : t ≠ 0 := fun h0 ↦ ht (h0 ▸ isAlgebraic_zero)
  set T := tSupport hF t with hTdef
  have hTne : T.Nonempty := by
    obtain ⟨P, hP⟩ := Place.exists_ord_pos hF ht
    exact ⟨P, (mem_tSupport hF).mpr hP.ne'⟩
  set H := holomorphyRing {P : Place K F | P ∉ T} with hHdef
  have hmemH : ∀ {z : F}, z ∈ H ↔ ∀ P : Place K F, P.ord t = 0 → z ∈ P.integers := by
    intro z
    rw [mem_holomorphyRing_iff]
    simp [T, mem_tSupport]
  have htH : t ∈ H := hmemH.mpr fun P hP ↦ by rw [Place.mem_integers_iff_ord_nonneg, hP]
  have htiH : t⁻¹ ∈ H := hmemH.mpr fun P hP ↦ by
    rw [Place.mem_integers_iff_ord_nonneg, Place.ord_inv, hP, neg_zero]
  let tH : H := ⟨t, htH⟩
  let tiH : H := ⟨t⁻¹, htiH⟩
  have htti : tH * tiH = 1 := Subtype.ext (mul_inv_cancel₀ ht0)
  let wH : H := tH + tiH
  have hint : ∀ a : H, IsIntegral (Algebra.adjoin K {(wH : F)}) (a : F) := by
    intro a
    have := (mem_integralClosure_adjoin_iff hF (x := (wH : F)) (z := (a : F))).mpr
      (fun P hP ↦ hmemH.mp a.2 P ((ord_eq_zero_iff_add_inv_mem_integers P ht0).mpr hP))
    exact this
  -- v4.36 port: TauCeti dropped the nonemptiness hypothesis of `finiteType_holomorphyRing_compl`.
  have hft : Algebra.FiniteType K H :=
    finiteType_holomorphyRing_compl hF (T := (T : Set (Place K F))) T.finite_toSet
  obtain ⟨s, hs⟩ := hft.out
  choose Sa hSa using fun a : H ↦ exists_finite_forall_valuation_le_one_of_subalgebra H wH (hint a)
  let gens : Finset H := insert tH s
  let S₀ : Set (HeightOneSpectrum (NumberField.RingOfIntegers K)) :=
    HeightOneSpectrum.Support (NumberField.RingOfIntegers K) (2⁻¹ : K) ∪ ⋃ a ∈ gens, Sa a
  have hS₀ : S₀.Finite := (HeightOneSpectrum.Support.finite _ _).union
    (gens.finite_toSet.biUnion fun a _ ↦ (hSa a).1)
  have hsieg := h K F hF hex hS₀.toFinset T hTne hcase
  simp only at hsieg
  set R := ((hS₀.toFinset : Set (HeightOneSpectrum (NumberField.RingOfIntegers K)))).integer K
  let A₀ : Subalgebra R H := Algebra.adjoin R (gens : Set H)
  have hA₀ft : Algebra.FiniteType R A₀ :=
    (Subalgebra.fg_iff_finiteType A₀).mp (Subalgebra.fg_adjoin_finset gens)
  have hA₀top : Algebra.adjoin K (A₀ : Set H) = ⊤ := by
    rw [eq_top_iff, ← hs]
    refine Algebra.adjoin_mono ?_
    intro x hx
    exact Algebra.subset_adjoin (Finset.mem_insert_of_mem hx)
  have hfin := hsieg A₀ hA₀ft hA₀top
  set N := {n : ℕ | ∃ Q : Place K F, Q.degree = 1 ∧
      Q.valuation (t - algebraMap K F ((2 : K) ^ n)⁻¹) < 1} with hN
  have hpt : ∀ n : N, ∃ φ : H →ₐ[K] K, φ tH = ((2 : K) ^ (n : ℕ))⁻¹ := by
    rintro ⟨n, Q, hQ1, hQv⟩
    have h2 : ((2 : K) ^ n)⁻¹ ≠ 0 := by simp
    have hQt : Q.ord t = 0 := ord_eq_zero_of_valuation_sub_lt_one Q h2 hQv
    exact ⟨evalOn Q hQ1 H (fun a ha ↦ hmemH.mp ha Q hQt),
      evalOn_eq_of_valuation_sub_lt_one Q hQ1 H _ tH hQv⟩
  choose φ hφ using hpt
  have hφw : ∀ n : N, ∀ v ∉ S₀, v.valuation K (φ n wH) ≤ 1 := by
    intro n v hv
    have hti : φ n tiH = (φ n tH)⁻¹ :=
      eq_inv_of_mul_eq_one_right (by rw [← map_mul, htti, map_one])
    have : φ n wH = ((2 : K) ^ (n : ℕ))⁻¹ + (((2 : K) ^ (n : ℕ))⁻¹)⁻¹ := by
      simp only [wH, map_add, hti, hφ]
    rw [this]
    exact valuation_two_le_one v (fun h ↦ hv (Or.inl h)) n
  have hφR : ∀ n : N, ∀ x ∈ A₀, φ n x ∈ R := by
    intro n x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      intro v hv
      rw [Set.Finite.coe_toFinset] at hv
      exact (hSa x).2 v (fun h ↦ hv (Or.inr (Set.mem_biUnion hx h))) (φ n)
        (hφw n v hv)
    | algebraMap r =>
      have : φ n (algebraMap R H r) = (r : K) := (φ n).commutes (r : K)
      rw [this]
      exact r.2
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  let ψ : N → (A₀ →ₐ[R] R) := fun n ↦
    { toFun := fun x ↦ ⟨φ n x, hφR n x x.2⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y ↦ Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun x y ↦ Subtype.ext (by simp)
      commutes' := fun r ↦ Subtype.ext ((φ n).commutes (r : K)) }
  have htA : tH ∈ A₀ := Algebra.subset_adjoin (Finset.mem_insert_self tH s)
  have hψ : Function.Injective ψ := by
    intro m n hmn
    have := congrArg (fun f : A₀ →ₐ[R] R ↦ ((f ⟨tH, htA⟩ : R) : K)) hmn
    simp only [ψ, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, hφ,
      inv_inj] at this
    exact Subtype.ext (Nat.pow_right_injective (le_refl 2) (by exact_mod_cast this))
  have : Infinite N := hinf.to_subtype
  have : Infinite (A₀ →ₐ[R] R) := Infinite.of_injective ψ hψ
  exact not_finite (A₀ →ₐ[R] R)

end DyadicPuncture
