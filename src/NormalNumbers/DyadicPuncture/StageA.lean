/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.DyadicPuncture.StageA.Curve
import NormalNumbers.DyadicPuncture.StageA.Monomial
import TauCeti.FieldTheory.FunctionField.Place.ConstantField

/-!
# Stage A: the dyadic puncture theorem from Siegel in place language

Function-field layer only.  This file assembles step 8 of the
route from the helper files:

* `StageA/Curve.lean`: the curve field (step 1), finitely many singular fibres, and a simple
  `K`-point giving a rational place (step 2, with the descent in `StageA/Point.lean`);
* `Place.isIntegrallyClosedIn_of_degree_eq_one` (Tau Ceti): exact constants (step 3);
* `StageA/Siegel.lean`: the normalization model and Siegel (steps 4–5, with uniform integrality
  in `StageA/Values.lean` and evaluation at rational places in `StageA/Eval.lean`);
* `StageA/Monomial.lean`: genus zero gives `t = c u^k` with `K(u) = F` (steps 6–7).
-/

namespace DyadicPuncture

open Polynomial TauCeti

theorem planeEval_map {K E E' : Type*} [Field K] [Field E] [Field E'] [Algebra K E]
    [Algebra K E'] (f : E →ₐ[K] E') (P : K[X][X]) (t y : E) :
    planeEval P (f t) (f y) = f (planeEval P t y) := by
  unfold planeEval
  have := Polynomial.hom_eval₂ P (eval₂RingHom (algebraMap K E) t) (f : E →+* E') y
  simp only [RingHom.coe_coe] at this
  rw [this]
  congr 1
  refine Polynomial.ringHom_ext (fun a ↦ ?_) ?_ <;> simp

/-- **Stage A.** -/
theorem dyadicPuncture_of_siegelPlaces (h : SiegelPlaces) : DyadicPunctureClassification := by
  intro K _ _ P hP hd hinf
  have : Fact (Irreducible P) := ⟨hP⟩
  set F := CurveField P
  have hF : IsFunctionField K F := isFunctionField_curveField P hd
  set t := ct P
  set y := cy P
  have ht : Transcendental K t := transcendental_ct P hd
  -- good dyadic fibres
  set B := {t₀ : K | ∃ y₀ : K, planeEval P t₀ y₀ = 0 ∧ planeEval (derivative P) t₀ y₀ = 0}
  have hB : B.Finite := finite_singular_fibres P hd
  have hinj : Function.Injective (fun n : ℕ ↦ ((2 : K) ^ n)⁻¹) := by
    intro m n hmn
    simp only [inv_inj] at hmn
    exact Nat.pow_right_injective (le_refl 2) (by exact_mod_cast hmn)
  have hgood : Set.Infinite ({n : ℕ | ∃ y : K, planeEval P ((2 : K) ^ n)⁻¹ y = 0} \
      ((fun n : ℕ ↦ ((2 : K) ^ n)⁻¹) ⁻¹' B)) :=
    hinf.sdiff (hB.preimage hinj.injOn)
  have hplaces : Set.Infinite {n : ℕ | ∃ Q : Place K F, Q.degree = 1 ∧
      Q.valuation (t - algebraMap K F ((2 : K) ^ n)⁻¹) < 1} := by
    refine hgood.mono ?_
    rintro n ⟨⟨y₀, hy₀⟩, hnB⟩
    refine exists_place_degree_eq_one_of_simple P hd hy₀ ?_
    intro h1
    exact hnB ⟨y₀, hy₀, h1⟩
  obtain ⟨n₀, hn₀⟩ := hplaces.nonempty
  obtain ⟨Q₀, hQ₀, -⟩ := hn₀
  have hex : IsIntegrallyClosedIn K F := Place.isIntegrallyClosedIn_of_degree_eq_one Q₀ hQ₀
  obtain ⟨hg, hT⟩ := genus_eq_zero_and_sum_degree_le_two h hF hex ht hplaces
  obtain ⟨u, c, k, hc, hk, htu, hu⟩ := exists_eq_mul_pow hF hex hg ht hT
  have hutr : Transcendental K u := by
    intro hua
    apply ht
    rw [htu]
    exact (isAlgebraic_algebraMap c).mul (hua.pow k)
  let e : RatFunc K ≃ₐ[K] F :=
    (RatFunc.algEquivOfTranscendental u hutr).trans
      ((IntermediateField.equivOfEq hu).trans IntermediateField.topEquiv)
  have heX : e RatFunc.X = u := by simp [e]
  have heu : e.symm u = RatFunc.X := by rw [e.symm_apply_eq, heX]
  have het : e.symm t = algebraMap K (RatFunc K) c * RatFunc.X ^ k := by
    rw [htu, map_mul, map_pow, heu, AlgEquiv.commutes]
  refine ⟨c, k, e.symm y, hc, hk, ?_⟩
  simp only
  rw [← het]
  refine ⟨?_, ?_⟩
  · have := planeEval_map (e.symm : F →ₐ[K] RatFunc K) P t y
    simp only [AlgEquiv.coe_toAlgHom] at this
    rw [this, planeEval_ct_cy P, map_zero]
  · have := IntermediateField.adjoin_map (F := K) ({t, y} : Set F) (e.symm : F →ₐ[K] RatFunc K)
    rw [adjoin_ct_cy P, Set.image_pair] at this
    simp only [AlgEquiv.coe_toAlgHom] at this
    rw [← this, ← heu]
    exact ⟨u, trivial, rfl⟩
end DyadicPuncture
