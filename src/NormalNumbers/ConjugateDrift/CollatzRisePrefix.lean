/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjugateDrift.CollatzRiseCarrier

/-!
# The positive rise transform on prefixes of a fixed orbit

Prepending `L` odd steps multiplies the normalized original seed by `(2/q)^L`,
but multiplies its positive rise seed by `2^L`. These identities hold on actual
infinite itineraries. Prefixing preserves algebraicity and injectivity.

The two exponential scales have independent monomials. Consequently no fixed
nonzero bivariate polynomial, even with arbitrary 2-adic coefficients, relates
the original and rise seeds on this family. A square root of 17 supplies an
algebraic injective tail for every odd q. Thus restricting a proposed uniform
identity to algebraic injective orbits does not avoid the obstruction.

This does not refute `InjectiveRiseAlgebraicity`: pointwise algebraicity of the
rise seed is equivalent at every member of the prefix family. At q=1 the two
scales coincide and a nonzero linear relation supplies the known-answer control.
-/

namespace NormalNumbers.ConjugateDrift.CollatzRisePrefix

open Polynomial Finset
open NormalNumbers.ConjugateDrift.CollatzBorel
open NormalNumbers.ConjugateDrift.CollatzFiniteState
open NormalNumbers.ConjugateDrift.CollatzRiseCarrier
open NormalNumbers.ConjugateDrift.CollatzRunReset

private theorem coe_two : ((2 : ℤ_[2]) : ℚ_[2]) = 2 :=
  map_ofNat (PadicInt.Coe.ringHom (p := 2)) 2

noncomputable def orbit (q : ℕ) (hq : Odd q) (b : ℕ → Bool) : ℕ → ℤ_[2] :=
  (exists_orbit_of_itinerary_q q hq b).choose

theorem orbit_spec (q : ℕ) (hq : Odd q) (b : ℕ → Bool) :
    IsOrbit (q : ℤ_[2]) 1 (orbit q hq b) b :=
  (exists_orbit_of_itinerary_q q hq b).choose_spec

noncomputable def seed (q : ℕ) (hq : Odd q) (b : ℕ → Bool) : ℤ_[2] :=
  orbit q hq b 0

theorem seed_eq (q : ℕ) (hq : Odd q) (b : ℕ → Bool) (o : ℕ → ℤ_[2])
    (ho : IsOrbit (q : ℤ_[2]) 1 o b) : seed q hq b = o 0 := by
  exact itinerary_injective (q : ℤ) 1 (by exact_mod_cast hq)
    (by simpa using orbit_spec q hq b) (by simpa using ho)

def cons (c : Bool) (b : ℕ → Bool) : ℕ → Bool
  | 0 => c
  | n + 1 => b n

def onesPrefix : ℕ → (ℕ → Bool) → (ℕ → Bool)
  | 0, b => b
  | L + 1, b => cons true (onesPrefix L b)

theorem onesPrefix_tail (L : ℕ) (b : ℕ → Bool) (n : ℕ) :
    onesPrefix L b (L + n) = b n := by
  induction L with
  | zero => simp [onesPrefix]
  | succ L ih => simpa [onesPrefix, cons, Nat.add_right_comm] using ih

theorem seed_cons (q : ℕ) (hq : Odd q) (c : Bool) (b : ℕ → Bool) :
    2 * seed q hq b =
      if c then (q : ℤ_[2]) * seed q hq (cons c b) + 1 else seed q hq (cons c b) := by
  have ht : seed q hq b = orbit q hq (cons c b) 1 := by
    exact seed_eq q hq b (fun n => orbit q hq (cons c b) (1 + n))
      (by simpa [cons, Nat.add_comm] using isOrbit_tail (orbit_spec q hq (cons c b)) 1)
  rw [ht]
  exact orbit_spec q hq (cons c b) 0

theorem rise_cons_true (b : ℕ → Bool) : rise (cons true b) = cons false (rise b) := by
  funext n
  cases n with
  | zero => simp [rise, cons]
  | succ n => rfl

/-- An odd prefix introduces no `01`; it shifts every positive rise coefficient. -/
@[blueprint (title := "Odd prefixes multiply the positive rise seed by powers of two")]
theorem seed_rise_onesPrefix (q : ℕ) (hq : Odd q) (b : ℕ → Bool) (L : ℕ) :
    seed q hq (rise (onesPrefix L b)) = 2 ^ L * seed q hq (rise b) := by
  induction L with
  | zero => simp [onesPrefix]
  | succ L ih =>
    have hs := seed_cons q hq false (rise (onesPrefix L b))
    simp only [Bool.false_eq_true, if_false] at hs
    rw [onesPrefix, rise_cons_true, ← hs, ih, pow_succ]
    ring

/-- In the original coordinate the same prefix contracts by `2/q` at each step. -/
@[blueprint (title := "Odd prefixes scale the normalized original seed by powers of 2/q")]
theorem seed_onesPrefix_normalized (q : ℕ) (hq : Odd q) (b : ℕ → Bool) (L : ℕ) :
    (q - 2 : ℚ_[2]) * (seed q hq (onesPrefix L b) : ℚ_[2]) + 1 =
      (2 / q : ℚ_[2]) ^ L * ((q - 2 : ℚ_[2]) * (seed q hq b : ℚ_[2]) + 1) := by
  have hn : q ≠ 0 := by obtain ⟨k, hk⟩ := hq; omega
  have hq0 : (q : ℚ_[2]) ≠ 0 := by exact_mod_cast hn
  induction L with
  | zero => simp [onesPrefix]
  | succ L ih =>
    have hs := congrArg (fun z : ℤ_[2] => (z : ℚ_[2]))
      (seed_cons q hq true (onesPrefix L b))
    simp only [if_true] at hs
    push_cast at hs
    rw [coe_two] at hs
    rw [onesPrefix, pow_succ]
    calc
      _ = (2 / q : ℚ_[2]) *
          ((q - 2 : ℚ_[2]) * (seed q hq (onesPrefix L b) : ℚ_[2]) + 1) := by
            field_simp [hq0]
            linear_combination -(q - 2 : ℚ_[2]) * hs
      _ = _ := by rw [ih]; ring

theorem orbit_onesPrefix_tail (q : ℕ) (hq : Odd q) (b : ℕ → Bool) (L n : ℕ) :
    orbit q hq (onesPrefix L b) (L + n) = orbit q hq b n := by
  have ht : IsOrbit (q : ℤ_[2]) 1
      (fun k => orbit q hq (onesPrefix L b) (L + k)) b := by
    have hh := isOrbit_tail (orbit_spec q hq (onesPrefix L b)) L
    simpa only [onesPrefix_tail] using hh
  exact (orbit_unique 1 (by decide) ht (orbit_spec q hq b)
    (seed_eq q hq b _ ht).symm n).1

theorem injective_onesPrefix (q : ℕ) (hq : Odd q) (b : ℕ → Bool)
    (hinj : Function.Injective (orbit q hq b)) (L : ℕ) :
    Function.Injective (orbit q hq (onesPrefix L b)) := by
  intro i j hij
  have he := (orbit_unique 1 (by decide)
    (isOrbit_tail (orbit_spec q hq (onesPrefix L b)) i)
    (isOrbit_tail (orbit_spec q hq (onesPrefix L b)) j) hij L).1
  rw [Nat.add_comm i L, Nat.add_comm j L, orbit_onesPrefix_tail,
    orbit_onesPrefix_tail] at he
  exact hinj he

theorem isAlgebraic_onesPrefix (q : ℕ) (hq : Odd q) (b : ℕ → Bool)
    (ha : IsAlgebraic ℤ (seed q hq b)) (L : ℕ) :
    IsAlgebraic ℤ (seed q hq (onesPrefix L b)) := by
  induction L with
  | zero => exact ha
  | succ L ih =>
    have hs := seed_cons q hq true (onesPrefix L b)
    simp only [if_true] at hs
    have hm : IsAlgebraic ℤ ((q : ℤ_[2]) * seed q hq (cons true (onesPrefix L b))) := by
      have he : (q : ℤ_[2]) * seed q hq (cons true (onesPrefix L b)) =
          2 * seed q hq (onesPrefix L b) - 1 := by linear_combination -hs
      rw [he]
      exact ((isAlgebraic_algebraMap (R := ℤ) (A := ℤ_[2]) 2).mul ih).sub
        (isAlgebraic_algebraMap (R := ℤ) (A := ℤ_[2]) 1)
    exact IsAlgebraic.of_mul
      (mem_nonZeroDivisors_of_ne_zero (by
        exact_mod_cast (show q ≠ 0 by obtain ⟨k, hk⟩ := hq; omega) : (q : ℤ_[2]) ≠ 0))
      (isAlgebraic_algebraMap (R := ℤ) (A := ℤ_[2]) (q : ℤ)) hm

/-- Bivariate evaluation over a characteristic-zero field. -/
noncomputable def evalPairK {K : Type*} [Field K] (P : K[X][X]) (x y : K) : K :=
  P.eval₂ (Polynomial.evalRingHom x) y

/-- The exponential obstruction survives arbitrary nonzero seed-dependent scalings,
even over the entire 2-adic field rather than just the rational coefficients. -/
theorem eq_zero_of_scaled_powers {K : Type*} [Field K] [CharZero K]
    (q : ℕ) (hq : 2 ≤ q) (ho : Odd q) (a c : K) (ha : a ≠ 0) (hc : c ≠ 0)
    (P : K[X][X])
    (h : ∀ L : ℕ, evalPairK P (a * (2 / q : K) ^ L) (c * 2 ^ L) = 0) : P = 0 := by
  classical
  let f : (Σ _ : ℕ, ℕ) → (Multiplicative ℕ →* K) :=
    fun ij => powersHom K ((monomialWeight q ij : ℚ) : K)
  have hf : Function.Injective f := (powersHom K).injective.comp
    (Rat.cast_injective.comp (monomialWeight_injective q hq ho))
  have hi := (linearIndependent_monoidHom (Multiplicative ℕ) K).comp f hf
  let s := P.support.sigma (fun j => (P.coeff j).support)
  let d : (Σ _ : ℕ, ℕ) → K := fun ij => (P.coeff ij.1).coeff ij.2 * a ^ ij.2 * c ^ ij.1
  have hz : ∑ ij ∈ s, d ij • (f ij : Multiplicative ℕ → K) = 0 := by
    ext L
    have hh := h L.toAdd
    simp only [evalPairK, eval₂_eq_sum, coe_evalRingHom, eval_eq_sum, Polynomial.sum_def,
      Finset.sum_mul, Finset.sum_sigma'] at hh
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      f, powersHom_apply, monomialWeight, d, s, Rat.cast_div, Rat.cast_pow, Rat.cast_mul,
      Rat.cast_ofNat, Rat.cast_natCast, div_pow, pow_add, mul_pow, ← pow_mul,
      mul_div_assoc, div_mul_eq_mul_div, mul_assoc, mul_left_comm, mul_comm,
      Nat.mul_comm] using hh
  have hd := linearIndependent_iff'.mp hi s d hz
  ext j i
  by_cases hj : j ∈ P.support
  · by_cases hij : i ∈ (P.coeff j).support
    · simpa [d, ha, hc] using hd ⟨j,i⟩ (by simp [s, hj, hij])
    · simpa using (Polynomial.notMem_support_iff.mp hij)
  · simp [Polynomial.notMem_support_iff.mp hj]

theorem normalized_seed_ne_zero (q : ℕ) (hq : Odd q) (b : ℕ → Bool)
    (hinj : Function.Injective (orbit q hq b)) :
    (q - 2 : ℚ_[2]) * (seed q hq b : ℚ_[2]) + 1 ≠ 0 := by
  intro hz
  have hz' : ((q : ℤ_[2]) - 2) * seed q hq b + 1 = 0 := by
    apply Subtype.coe_injective
    simpa only [PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_sub,
      PadicInt.coe_natCast, PadicInt.coe_one, PadicInt.coe_zero, coe_two] using hz
  have ho : IsOrbit (q : ℤ_[2]) 1 (fun _ => seed q hq b) (fun _ => true) := by
    intro n
    simp only [if_true]
    linear_combination -hz'
  have he := (orbit_unique 1 (by decide) (orbit_spec q hq b) ho rfl 1).1
  exact (by decide : (1 : ℕ) ≠ 0) (hinj he)

theorem seed_rise_ne_zero (q : ℕ) (hq : Odd q) (b : ℕ → Bool)
    (hinj : Function.Injective (orbit q hq b)) : seed q hq (rise b) ≠ 0 := by
  intro hz
  have ho : IsOrbit (q : ℤ_[2]) 1 (fun _ => 0) (fun _ => false) := by
    intro n
    simp
  obtain ⟨i, -, hi⟩ := inf_rise_of_injective q hq (orbit q hq b) b
    (orbit_spec q hq b) hinj 0
  have he := (orbit_unique 1 (by decide) (orbit_spec q hq (rise b)) ho hz i).2
  simp [hi] at he

/-- Even on the prefix family of one fixed injective orbit, there is no nonzero
polynomial identity for the normalized original and positive rise seeds. -/
@[blueprint (title := "Positive rise seeds satisfy no fixed polynomial identity on any injective prefix family")]
theorem eq_zero_of_prefix_relation (q : ℕ) (hq2 : 2 ≤ q) (hq : Odd q)
    (b : ℕ → Bool) (hinj : Function.Injective (orbit q hq b)) (P : ℚ_[2][X][X])
    (h : ∀ L : ℕ, evalPairK P
      ((q - 2 : ℚ_[2]) * (seed q hq (onesPrefix L b) : ℚ_[2]) + 1)
      (seed q hq (rise (onesPrefix L b)) : ℚ_[2]) = 0) : P = 0 := by
  apply eq_zero_of_scaled_powers q hq2 hq
    ((q - 2 : ℚ_[2]) * (seed q hq b : ℚ_[2]) + 1)
    (seed q hq (rise b) : ℚ_[2]) (normalized_seed_ne_zero q hq b hinj)
    (by simpa using seed_rise_ne_zero q hq b hinj) P
  intro L
  have hh := h L
  rw [seed_onesPrefix_normalized, seed_rise_onesPrefix] at hh
  push_cast at hh
  rw [coe_two] at hh
  simpa only [mul_comm] using hh

/-- The same obstruction in the literal original coordinate; normalization does
not restrict the class of polynomial identities being excluded. -/
theorem eq_zero_of_prefix_relation_raw (q : ℕ) (hq2 : 2 ≤ q) (hq : Odd q)
    (b : ℕ → Bool) (hinj : Function.Injective (orbit q hq b)) (P : ℚ_[2][X][X])
    (h : ∀ L : ℕ, evalPairK P (seed q hq (onesPrefix L b) : ℚ_[2])
      (seed q hq (rise (onesPrefix L b)) : ℚ_[2]) = 0) : P = 0 := by
  have hq3 : 3 ≤ q := by obtain ⟨k, hk⟩ := hq; omega
  have hd : (q - 2 : ℚ_[2]) ≠ 0 := by
    exact_mod_cast (show (q : ℤ) - 2 ≠ 0 by omega)
  let a : ℚ_[2] := (q - 2 : ℚ_[2])⁻¹
  have ha : a ≠ 0 := inv_ne_zero hd
  letI : Invertible a := invertibleOfNonzero ha
  let φ := Polynomial.algEquivCMulXAddC a (-a)
  have hev (x y : ℚ_[2]) :
      evalPairK (P.map φ.toRingHom) x y = evalPairK P (a*x-a) y := by
    unfold evalPairK
    rw [eval₂_map]
    congr 1
    apply RingHom.ext
    intro p
    change (φ p).eval x = p.eval (a*x-a)
    simp [φ, algEquivCMulXAddC_apply, ← comp_eq_aeval, eval_comp, sub_eq_add_neg]
  have hP : P.map φ.toRingHom = 0 := by
    apply eq_zero_of_prefix_relation q hq2 hq b hinj
    intro L
    rw [hev]
    have he (x : ℚ_[2]) : a * ((q-2) * x + 1) - a = x := by
      dsimp [a]
      field_simp [hd] <;> ring
    rw [he]
    exact h L
  exact (Polynomial.map_injective φ.toRingHom φ.injective) (by simpa using hP)

/-- A uniform evaluation identity, restricted from the outset to algebraic injective
orbits. Coefficients may even be arbitrary 2-adic numbers. This is much stronger
than the pointwise algebraicity premise, which is not refuted here. -/
def AlgebraicRisePolynomialRelation (q : ℕ) (hq : Odd q) : Prop :=
  ∃ P : ℚ_[2][X][X], P ≠ 0 ∧ ∀ b : ℕ → Bool,
    IsAlgebraic ℤ (seed q hq b) → Function.Injective (orbit q hq b) →
    evalPairK P (seed q hq b : ℚ_[2])
      (seed q hq (rise b) : ℚ_[2]) = 0

theorem exists_algebraic_injective_itinerary (q : ℕ) (hq : Odd q) :
    ∃ b : ℕ → Bool, IsAlgebraic ℤ (seed q hq b) ∧
      Function.Injective (orbit q hq b) := by
  obtain ⟨s, hs⟩ := exists_sqrt_seventeen
  obtain ⟨o, b, h0, ho⟩ := exists_orbit (q : ℤ) 1 (by exact_mod_cast hq) (by decide) s
  have hseed : seed q hq b = s := (seed_eq q hq b o (by simpa using ho)).trans h0
  refine ⟨b, ?_, ?_⟩
  · rw [hseed]
    refine ⟨X ^ 2 - C 17, X_pow_sub_C_ne_zero (by norm_num) _, ?_⟩
    rw [map_sub, map_pow, aeval_X, aeval_C, hs]
    norm_num
  · by_contra hn
    have hr := rational_of_not_injective (R := ℤ_[2]) (q : ℤ) 1
      (by exact_mod_cast hq) (orbit q hq b) b (by simpa using orbit_spec q hq b) hn
    apply CollatzRational.not_isRat_of_sq_eq_seventeen hs
    simpa only [← hseed, seed, CollatzRational.IsRat] using hr

/-- No fixed polynomial identity survives restriction to algebraic injective seeds.
The witness family consists entirely of odd prefixes of a square root of 17. -/
@[blueprint (title := "No uniform polynomial formula for positive rise seeds even on algebraic injective orbits")]
theorem not_algebraicRisePolynomialRelation (q : ℕ) (hq2 : 2 ≤ q) (hq : Odd q) :
    ¬ AlgebraicRisePolynomialRelation q hq := by
  rintro ⟨P, hP, h⟩
  obtain ⟨b, ha, hi⟩ := exists_algebraic_injective_itinerary q hq
  apply hP
  apply eq_zero_of_prefix_relation_raw q hq2 hq b hi P
  intro L
  exact h (onesPrefix L b) (isAlgebraic_onesPrefix q hq b ha L)
    (injective_onesPrefix q hq b hi L)

/-- Pointwise algebraicity is unchanged along the prefix test family. Thus the
absence of a uniform polynomial formula is not a counterexample to the open node. -/
@[blueprint (title := "Odd prefixes preserve and reflect pointwise algebraicity of the positive rise seed")]
theorem isAlgebraic_rise_onesPrefix_iff (q : ℕ) (hq : Odd q) (b : ℕ → Bool) (L : ℕ) :
    IsAlgebraic ℤ (seed q hq (rise (onesPrefix L b))) ↔
      IsAlgebraic ℤ (seed q hq (rise b)) := by
  rw [seed_rise_onesPrefix]
  constructor
  · intro h
    exact IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero
      (pow_ne_zero L (by norm_num : (2 : ℤ_[2]) ≠ 0)))
      ((isAlgebraic_algebraMap (R := ℤ) (A := ℤ_[2]) 2).pow L) h
  · exact fun h => ((isAlgebraic_algebraMap (R := ℤ) (A := ℤ_[2]) 2).pow L).mul h

/-- Known-answer control: at q=1 the two exponential scales coincide, and a
nonzero linear polynomial relates them. -/
theorem scaled_relation_control_one {K : Type*} [Field K] (a c : K) (ha : a ≠ 0) :
    let P : K[X][X] := C (C c * X) - C (C a) * X
    P ≠ 0 ∧ ∀ L : ℕ, evalPairK P (a * (2 / 1 : K) ^ L) (c * 2 ^ L) = 0 := by
  dsimp only
  constructor
  · intro hz
    have he := congrArg (fun P : K[X][X] => (P.coeff 1).coeff 0) hz
    simp at he
    exact ha he
  · intro L
    simp [evalPairK]
    ring

end NormalNumbers.ConjugateDrift.CollatzRisePrefix
