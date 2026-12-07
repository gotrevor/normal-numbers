/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import TauCetiRoadmap.HeightsRationalPointsAndObstructions.Suggested
import TauCeti.FieldTheory.FunctionField.Basic
import TauCeti.FieldTheory.FunctionField.Place.Basic
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus
import TauCeti.FieldTheory.FunctionField.HolomorphyRing.Basic

/-!
# The dyadic puncture theorem: definitions and frozen statements

An obstruction for disjunctive algebraic numbers, refined.  An
irreducible plane curve over a number field `K` with `K`-points over infinitely many dyadic
values `t = 2^(-n)` is birationally the curve `t = c U^k`: genus zero, one zero and one pole of
`t`, both `K`-rational.

Siegel's theorem enters as the hypothesis `SiegelFinite`, which is **the exact type of** the Tau
Ceti roadmap target `siegel_finite` (stated there with `sorry`).  Only its type is used, so no
`sorryAx` reaches `dyadicPuncture`.

`SiegelPlaces` is Siegel's theorem in Tau Ceti's function-field language (places, degrees,
holomorphy rings).  It is a stepping stone only: stage B (`StageB.lean`) derives it from
`SiegelFinite`, stage A (`StageA.lean`) derives the target from it, and `Main.lean` composes
them, so the final theorem depends on `SiegelFinite` alone.
-/

namespace DyadicPuncture

open Polynomial

/-- **Hypothesis: Siegel's theorem** (the Tau Ceti roadmap signature, referenced, not restated). -/
def SiegelFinite : Prop :=
  type_of% @TauCetiRoadmap.HeightsRationalPointsAndObstructions.siegel_finite.{0}

/-- **Siegel's theorem in place language** (stepping stone, discharged by stage B).  For a function
field `F / K` over a number field with exact constants and a finite nonempty set `T` of places,
if the genus is positive or `T` has total degree at least three (the number of geometric points
it covers), then every finite-type `R`-model of the holomorphy ring of the places outside `T`
has finitely many `R`-points, for every ring `R` of `S`-integers of `K`. -/
def SiegelPlaces : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (F : Type) [Field F] [Algebra K F],
    TauCeti.IsFunctionField K F → IsIntegrallyClosedIn K F →
    ∀ (S : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)))
      (T : Finset (TauCeti.Place K F)), T.Nonempty →
      (1 ≤ TauCeti.genus K F ∨ 3 ≤ ∑ P ∈ T, P.degree) →
      let R := (S : Set (IsDedekindDomain.HeightOneSpectrum
        (NumberField.RingOfIntegers K))).integer K
      ∀ (A₀ : Subalgebra R (TauCeti.holomorphyRing {P : TauCeti.Place K F | P ∉ T})),
        Algebra.FiniteType R A₀ →
        Algebra.adjoin K (A₀ : Set (TauCeti.holomorphyRing {P : TauCeti.Place K F | P ∉ T})) = ⊤ →
        Finite (A₀ →ₐ[R] R)

/-- Evaluate a plane polynomial `P(T, Y)` at `(t, y)`: the first argument specializes `T`. -/
noncomputable def planeEval {K E : Type*} [Field K] [Field E] [Algebra K E]
    (P : Polynomial (Polynomial K)) (t y : E) : E :=
  P.eval₂ (eval₂RingHom (algebraMap K E) t) y

/-- Number-field points on infinitely many dyadic fibres of an irreducible plane curve force a
birational monomial parametrization `t = c U^k` of its `T`-coordinate. -/
def DyadicPunctureClassification : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (P : Polynomial (Polynomial K)),
    Irreducible P → 0 < P.natDegree →
    Set.Infinite {n : ℕ | ∃ y : K, planeEval P ((2 : K) ^ n)⁻¹ y = 0} →
    ∃ (c : K) (k : ℕ) (y : RatFunc K), c ≠ 0 ∧ 0 < k ∧
      let t : RatFunc K := algebraMap K (RatFunc K) c * RatFunc.X ^ k
      planeEval P t y = 0 ∧
        RatFunc.X ∈ IntermediateField.adjoin K ({t, y} : Set (RatFunc K))

end DyadicPuncture
