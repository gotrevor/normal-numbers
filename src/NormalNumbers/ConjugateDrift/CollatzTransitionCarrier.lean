/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Architect
import NormalNumbers.ConjugateDrift.CollatzCarryFamily

/-!
# The first two-letter carry carrier, and its denominator obstruction

Let `B_q(X)` be the truncated Bernstein series of a `qx + 1` itinerary.  The
first finite-difference carrier

`(q - X) B_q(X)`

does exactly what one would want combinatorially: its interior coefficients
vanish on `00` and `11`, are positive on `01`, and are negative on `10`.
Evaluating at `X = 2` also preserves algebraicity, since the carrier is just
`(q - 2)` times the Bernstein value.

The denominator, however, remembers the total number of earlier odd steps,
not the number of transitions.  An initial run of `L` ones followed by a zero
has no `01` occurrence, while the boundary coefficient is exactly `-q^(-L)`.
Consequently no function of the `01` count can clear the denominators of this
carrier, even if that function is otherwise arbitrary.  This is the exact
obstruction required before trying to run the zero-carry argument on a first
two-letter word.
-/

namespace NormalNumbers.ConjugateDrift.CollatzTransitionCarrier

open Finset Polynomial
open NormalNumbers.ConjugateDrift.CollatzCarry
open NormalNumbers.ConjugateDrift.CollatzCarryFamily
open NormalNumbers.ConjugateDrift.CollatzStammer

/-- The canonical width-one filter that kills the interior of a run of odd steps. -/
noncomputable def transitionCarrierQ (q : ℕ) (b : ℕ → Bool) (R : ℕ) : ℚ[X] :=
  (C (q : ℚ) - X) * bernQ q b R

/-- The stable coefficient of the transition carrier. -/
noncomputable def transitionCoeffQ (q : ℕ) (b : ℕ → Bool) (e : ℕ) : ℚ :=
  (transitionCarrierQ q b (e + 1)).coeff e

/-- A general width-one linear filter of Bernstein's series. -/
noncomputable def widthOneCarrierQ (q : ℕ) (A B : ℚ) (b : ℕ → Bool) (R : ℕ) : ℚ[X] :=
  (C A + C B * X) * bernQ q b R

/-- Cancelling two consecutive geometric Bernstein coefficients forces the relation
`A + q B = 0`. -/
theorem widthOne_cancels_geometric_iff (q : ℕ) (hq : 1 ≤ q) (A B : ℚ) :
    A * ((q : ℚ) ^ 2)⁻¹ + B * (q : ℚ)⁻¹ = 0 ↔ A + q * B = 0 := by
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hq))
  field_simp
  ring

/-- Hence every width-one filter satisfying the `11` cancellation relation is a scalar
multiple of the transition carrier. -/
theorem widthOneCarrierQ_eq_transitionCarrier (q : ℕ) (A B : ℚ) (b : ℕ → Bool) (R : ℕ)
    (hcancel : A + q * B = 0) :
    widthOneCarrierQ q A B b R = C (-B) * transitionCarrierQ q b R := by
  have hA : A = -(q : ℚ) * B := by linarith
  rw [hA]
  simp only [widthOneCarrierQ, transitionCarrierQ]
  rw [map_neg, map_mul, map_neg]
  ring

/-- At `X = 2`, the transition carrier is the algebraic scalar `(q - 2)` times the
Bernstein truncation. -/
theorem transitionCarrierQ_eval_two (q : ℕ) (b : ℕ → Bool) (R : ℕ) :
    (transitionCarrierQ q b R).eval 2 = (q - 2 : ℚ) * (bernQ q b R).eval 2 := by
  simp [transitionCarrierQ]

/-- The initial coefficient records a leading odd step. -/
theorem transitionCoeffQ_zero (q : ℕ) (hq : 1 ≤ q) (b : ℕ → Bool) :
    transitionCoeffQ q b 0 = if b 0 then 1 else 0 := by
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hq))
  unfold transitionCoeffQ transitionCarrierQ
  rw [sub_mul, coeff_sub, coeff_C_mul, coeff_X_mul_zero,
    coeff_bernQ_lt q b 0 1 (by omega)]
  cases hb : b 0 <;> simp [hb, ones_self, hq0]

/-- Raw coefficient formula for the pair ending at `n + 1`. -/
theorem transitionCoeffQ_succ (q : ℕ) (b : ℕ → Bool) (n : ℕ) :
    transitionCoeffQ q b (n + 1) =
      (if b (n + 1) then
          q * ((q : ℚ) ^ (ones b 0 (n + 1) + 1))⁻¹
        else 0) -
      (if b n then ((q : ℚ) ^ (ones b 0 n + 1))⁻¹ else 0) := by
  unfold transitionCoeffQ transitionCarrierQ
  rw [sub_mul, coeff_sub, coeff_C_mul, coeff_X_mul,
    coeff_bernQ_lt q b (n + 1) (n + 1 + 1) (by omega),
    coeff_bernQ_lt q b n (n + 1 + 1) (by omega)]
  by_cases h : b (n + 1) = true <;> simp [h]

/-- A `00` pair contributes zero. -/
theorem transitionCoeffQ_zero_zero (q : ℕ) (b : ℕ → Bool) (n : ℕ)
    (h₀ : b n = false) (h₁ : b (n + 1) = false) :
    transitionCoeffQ q b (n + 1) = 0 := by
  rw [transitionCoeffQ_succ, h₀, h₁]
  simp

/-- A `01` pair contributes the reciprocal of `q` to the number of earlier odd steps. -/
theorem transitionCoeffQ_zero_one (q : ℕ) (hq : 1 ≤ q) (b : ℕ → Bool) (n : ℕ)
    (h₀ : b n = false) (h₁ : b (n + 1) = true) :
    transitionCoeffQ q b (n + 1) = ((q : ℚ) ^ ones b 0 n)⁻¹ := by
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hq))
  rw [transitionCoeffQ_succ, h₀, h₁]
  simp only [if_true, if_false, sub_zero]
  rw [ones_zero_succ, h₀]
  simp only [Bool.false_eq_true, if_false, add_zero, pow_succ]
  field_simp
  ring

/-- A `10` pair contributes the negative reciprocal at the end of its odd run. -/
theorem transitionCoeffQ_one_zero (q : ℕ) (b : ℕ → Bool) (n : ℕ)
    (h₀ : b n = true) (h₁ : b (n + 1) = false) :
    transitionCoeffQ q b (n + 1) = -((q : ℚ) ^ (ones b 0 n + 1))⁻¹ := by
  rw [transitionCoeffQ_succ, h₀, h₁]
  simp

/-- A `11` pair cancels exactly. -/
theorem transitionCoeffQ_one_one (q : ℕ) (hq : 1 ≤ q) (b : ℕ → Bool) (n : ℕ)
    (h₀ : b n = true) (h₁ : b (n + 1) = true) :
    transitionCoeffQ q b (n + 1) = 0 := by
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hq))
  rw [transitionCoeffQ_succ, h₀, h₁, ones_zero_succ, h₀]
  simp only [if_true, add_comm 1, pow_succ]
  field_simp
  ring

/-- Away from the initial coefficient, the carrier support is exactly the set of bit changes. -/
theorem transitionCoeffQ_succ_ne_zero_iff (q : ℕ) (hq : 1 ≤ q) (b : ℕ → Bool) (n : ℕ) :
    transitionCoeffQ q b (n + 1) ≠ 0 ↔ b n ≠ b (n + 1) := by
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hq))
  cases h₀ : b n <;> cases h₁ : b (n + 1)
  · rw [transitionCoeffQ_zero_zero q b n h₀ h₁]
    simp [h₀, h₁]
  · rw [transitionCoeffQ_zero_one q hq b n h₀ h₁]
    simp [h₀, h₁, hq0]
  · rw [transitionCoeffQ_one_zero q b n h₀ h₁]
    simp [h₀, h₁, hq0]
  · rw [transitionCoeffQ_one_one q hq b n h₀ h₁]
    simp [h₀, h₁]

/-- Number of `01` occurrences whose starting position is below `N`. -/
def zeroOneCount (b : ℕ → Bool) (N : ℕ) : ℕ :=
  ((range N).filter (fun i => b i = false ∧ b (i + 1) = true)).card

/-- A single initial run of `L` ones, followed forever by zeros. -/
def initialOnes (L : ℕ) (i : ℕ) : Bool := decide (i < L)

/-- The initial run contains no `01` occurrence. -/
theorem zeroOneCount_initialOnes (L : ℕ) : zeroOneCount (initialOnes L) L = 0 := by
  apply Finset.card_eq_zero.mpr
  rw [Finset.filter_eq_empty_iff]
  intro i hi
  simp only [Finset.mem_range] at hi
  simp [initialOnes, hi]

/-- Every position in a prefix contained in the initial run is an odd step. -/
theorem ones_initialOnes_of_le {L R : ℕ} (hLR : R ≤ L) :
    ones (initialOnes L) 0 R = R := by
  unfold ones
  rw [Finset.filter_eq_self.2]
  · simp
  · intro i hi
    simp only [Finset.mem_Ico] at hi
    simp [initialOnes, hi.2.trans_le hLR]

/-- Every position below the end of the initial run is an odd step. -/
theorem ones_initialOnes (L : ℕ) : ones (initialOnes L) 0 L = L :=
  ones_initialOnes_of_le le_rfl

/-- The ending `10` boundary of an initial run of length `L + 1` has the full denominator
`q^(L+1)`, despite the absence of `01`. -/
theorem transitionCoeffQ_initialOnes_boundary (q L : ℕ) :
    transitionCoeffQ q (initialOnes (L + 1)) (L + 1) = -((q : ℚ) ^ (L + 1))⁻¹ := by
  rw [transitionCoeffQ_one_zero q (initialOnes (L + 1)) L]
  · congr 2
    rw [ones_initialOnes_of_le (by omega : L ≤ L + 1)]
  · simp [initialOnes]
  · simp [initialOnes]

/-- The acceptance test for this carrier: some exponent budget depending only on the number of
`01` occurrences clears every coefficient denominator. -/
def TransitionDenominatorControlled (q : ℕ) : Prop :=
  ∃ budget : ℕ → ℕ, ∀ (b : ℕ → Bool) (R : ℕ), ∃ z : ℤ,
    transitionCoeffQ q b R * (q : ℚ) ^ budget (zeroOneCount b R) = z

/-- **The first two-letter carrier fails its acceptance test.**  For every `q ≥ 2`, no
function of the `01` count can clear the denominators of `(q-X)B_q`: choose an initial odd run
one step longer than the proposed budget at count zero. -/
@[blueprint (title := "The canonical 01-transition carrier has denominators controlled by total odd steps, not by 01 occurrences")]
theorem not_transitionDenominatorControlled (q : ℕ) (hq : 2 ≤ q) :
    ¬ TransitionDenominatorControlled q := by
  rintro ⟨budget, hbudget⟩
  let k := budget 0
  obtain ⟨z, hz⟩ := hbudget (initialOnes (k + 1)) (k + 1)
  rw [zeroOneCount_initialOnes, transitionCoeffQ_initialOnes_boundary] at hz
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hsimp : -((q : ℚ) ^ (k + 1))⁻¹ * (q : ℚ) ^ budget 0 = -(q : ℚ)⁻¹ := by
    change -((q : ℚ) ^ (k + 1))⁻¹ * (q : ℚ) ^ k = -(q : ℚ)⁻¹
    rw [pow_succ]
    field_simp
  rw [hsimp] at hz
  field_simp [hq0] at hz
  have hzInt : (-1 : ℤ) = (q : ℤ) * z := by exact_mod_cast hz
  have hz' : (q : ℤ) ∣ 1 := by
    refine ⟨-z, ?_⟩
    calc
      (1 : ℤ) = -(-1) := by ring
      _ = -((q : ℤ) * z) := by rw [hzInt]
      _ = (q : ℤ) * (-z) := by ring
  have hnat : q ∣ 1 := Int.ofNat_dvd.mp hz'
  exact (by omega : q ≠ 1) (Nat.dvd_one.mp hnat)

end NormalNumbers.ConjugateDrift.CollatzTransitionCarrier
