/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjugateDrift.CollatzRunReset
import NormalNumbers.ConjugateDrift.CollatzItinerary

/-!
# The positive run-start carrier and its exact algebraicity wall

The signed reset in `CollatzRunReset` has denominator exponent equal to the number of `01`
transitions, but its positive and negative coefficients do not enter the positivity-based carry
count.  The carrier that does enter that theorem is Bernstein's series for the `01`-indicator
sequence itself.

This module proves the missing route implication.  The positive carrier has support exactly at
`01`, its denominator is cleared by the literal `01` count, and algebraicity of its associated
2-adic seed gives a power-law lower bound for `01` occurrences.  Every itinerary is realized by a
`qx+1` orbit for odd `q`, so the sole unproved premise is algebraicity of that transformed seed,
recorded as `InjectiveRiseAlgebraicity`.

This corrects the acceptance test without claiming that the signed-reset algebraicity question
implies it.  It still gives only a power-law frequency rung, not normality.
-/

namespace NormalNumbers.ConjugateDrift.CollatzRiseCarrier

open Finset Polynomial
open NormalNumbers.ConjugateDrift.CollatzBorel
open NormalNumbers.ConjugateDrift.CollatzFiniteState
open NormalNumbers.ConjugateDrift.CollatzStammer
open NormalNumbers.ConjugateDrift.CollatzCarry
open NormalNumbers.ConjugateDrift.CollatzCarryFamily
open NormalNumbers.ConjugateDrift.CollatzTransitionCarrier

/-- The indicator of a `01` transition beginning at `n`. -/
def rise (b : ℕ → Bool) (n : ℕ) : Bool := decide (b n = false ∧ b (n + 1) = true)

theorem rise_eq_true_iff (b : ℕ → Bool) (n : ℕ) :
    rise b n = true ↔ b n = false ∧ b (n + 1) = true := by
  simp [rise]

theorem ones_rise (b : ℕ → Bool) (N : ℕ) :
    ones (rise b) 0 N = zeroOneCount b N := by
  simp only [ones, zeroOneCount, Nat.Ico_zero_eq_range]
  -- v4.36 port: the `simp only` above now closes the goal on its own
  all_goals first | (congr 1; done) | (congr 1; ext i; simp [rise])

theorem zeroOneCount_succ (b : ℕ → Bool) (n : ℕ) :
    zeroOneCount b (n + 1) = zeroOneCount b n + if rise b n then 1 else 0 := by
  rw [zeroOneCount, zeroOneCount, Finset.range_add_one, Finset.filter_insert]
  by_cases h : b n = false ∧ b (n + 1) = true <;> simp [h, rise]

/-- The positive carrier: Bernstein's series for the `01`-indicator sequence. -/
noncomputable def riseCarrierQ (q : ℕ) (b : ℕ → Bool) (R : ℕ) : ℚ[X] :=
  bernQ q (rise b) R

theorem coeff_riseCarrierQ_lt (q : ℕ) (b : ℕ → Bool) (n R : ℕ) (hn : n < R) :
    (riseCarrierQ q b R).coeff n =
      if rise b n then ((q : ℚ) ^ zeroOneCount b (n + 1))⁻¹ else 0 := by
  rw [riseCarrierQ, coeff_bernQ_lt q (rise b) n R hn, ones_rise]
  cases h : rise b n
  · simp [h]
  · simp [h, zeroOneCount_succ]

/-- Unlike the signed run reset, this carrier is positive and its denominator is cleared by
exactly the number of `01` occurrences seen through the coefficient. -/
@[blueprint (title := "The positive 01 carrier has denominators cleared by the 01 count")]
theorem riseCarrierQ_denominator (q : ℕ) (hq : 1 ≤ q) (b : ℕ → Bool) (n : ℕ) :
    (riseCarrierQ q b (n + 1)).coeff n * (q : ℚ) ^ zeroOneCount b (n + 1) =
      if rise b n then 1 else 0 := by
  rw [coeff_riseCarrierQ_lt q b n (n + 1) (by omega)]
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  cases h : rise b n <;> simp [h, hq0]

theorem coeff_riseCarrierQ_ne_zero_iff (q : ℕ) (hq : 1 ≤ q) (b : ℕ → Bool) (n : ℕ) :
    (riseCarrierQ q b (n + 1)).coeff n ≠ 0 ↔
      b n = false ∧ b (n + 1) = true := by
  rw [coeff_riseCarrierQ_lt q b n (n + 1) (by omega)]
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  rw [← rise_eq_true_iff]
  cases h : rise b n <;> simp [h, hq0]

theorem rise_const (c : Bool) : rise (fun _ => c) = fun _ => false := by
  funext n
  cases c <;> simp [rise]

theorem rise_initialOnes (L : ℕ) : rise (initialOnes L) = fun _ => false := by
  funext n
  simp only [rise, initialOnes, decide_eq_false_iff_not, decide_eq_true_eq]
  omega

theorem riseCarrierQ_initialOnes (q L R : ℕ) :
    riseCarrierQ q (initialOnes L) R = 0 := by
  rw [riseCarrierQ, rise_initialOnes]
  induction R with
  | zero => simp [bernQ]
  | succ R ih => simpa [bernQ] using ih

theorem exists_orbit_of_itinerary_q (q : ℕ) (hq : Odd q) (b : ℕ → Bool) :
    ∃ o : ℕ → ℤ_[2], IsOrbit (q : ℤ_[2]) 1 o b := by
  have hqZ : Odd (q : ℤ) := by exact_mod_cast hq
  obtain ⟨θ, hθ⟩ : ∃ θ : ℤ_[2], (q : ℤ_[2]) * θ = 1 := by
    obtain ⟨θ, h⟩ := (CollatzUnits.isUnit_intCast_of_odd (d := (q : ℤ)) hqZ).exists_right_inv
    exact ⟨θ, by simpa using h⟩
  let T : ℕ → ℕ → ℤ_[2] := fun k j =>
      if b (k + j) then 2 ^ j * θ ^ (ones b k (k + j) + 1) else 0
  have hsum : ∀ k, Summable (T k) := by
    intro k
    refine Summable.of_norm_bounded
      (summable_geometric_of_lt_one (by norm_num) (by norm_num) :
        Summable (fun j : ℕ => ((2 : ℝ)⁻¹) ^ j)) (fun j => ?_)
    simp only [T]
    split_ifs
    · rw [norm_mul, CollatzSubspace.norm_two_pow']
      exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)
    · rw [norm_zero]
      positivity
  have hstep : ∀ k j, T k (j + 1) =
      2 * θ ^ (if b k then 1 else 0) * T (k + 1) j := by
    intro k j
    have e : ones b k (k + 1 + j) =
        (if b k then 1 else 0) + ones b (k + 1) (k + 1 + j) := by
      rw [← ones_add b (Nat.le_succ k) (by omega : k + 1 ≤ k + 1 + j),
        ones_succ b (le_refl k), ones_self, zero_add]
    have e' : k + (j + 1) = k + 1 + j := by omega
    simp only [T]
    rw [e', e]
    by_cases hb : b (k + 1 + j)
    · simp only [hb, if_true]
      ring
    · simp only [hb, Bool.false_eq_true, if_false, mul_zero]
  refine ⟨fun k => -∑' j, T k j, fun k => ?_⟩
  have h1 : ∑' j, T k j = T k 0 + ∑' j, T k (j + 1) := (hsum k).tsum_eq_zero_add
  have h2 : ∑' j, T k (j + 1) =
      2 * θ ^ (if b k then 1 else 0) * ∑' j, T (k + 1) j := by
    simp_rw [hstep]
    exact (hsum (k + 1)).tsum_mul_left _
  have h0 : T k 0 = if b k then θ else 0 := by
    simp [T, ones_self]
  simp only
  rw [h1, h0, h2]
  cases hb : b k
  · simp
  · simp only [if_true, pow_one]
    linear_combination (1 + 2 * ∑' j, T (k + 1) j) * hθ

theorem not_injective_of_eventuallyConstant_itinerary (q : ℕ) (hq : Odd q)
    (o : ℕ → ℤ_[2]) (b : ℕ → Bool) (horb : IsOrbit (q : ℤ_[2]) 1 o b)
    (hconst : ∃ m c, ∀ k, b (m + k) = c) : ¬ Function.Injective o := by
  obtain ⟨m, c, hc⟩ := hconst
  intro hinj
  have hsame : (fun k => b (m + k)) = (fun k => b (m + 1 + k)) := by
    funext k
    rw [hc k]
    simpa [add_assoc] using (hc (1 + k)).symm
  have hqZ : Odd (q : ℤ) := by exact_mod_cast hq
  have heq : o m = o (m + 1) := by
    have htail := isOrbit_tail horb (m + 1)
    rw [← hsame] at htail
    simpa using itinerary_injective (q : ℤ) 1 hqZ (isOrbit_tail horb m) htail
  exact (by omega : m ≠ m + 1) (hinj heq)

theorem eventuallyConstant_of_eventually_no_rise (b : ℕ → Bool) (M : ℕ)
    (h : ∀ i ≥ M, rise b i = false) : ∃ m c, ∀ k, b (m + k) = c := by
  by_cases hM : b M = false
  · refine ⟨M, false, ?_⟩
    intro k
    induction k with
    | zero => simpa using hM
    | succ k ih =>
      have hn := h (M + k) (by omega)
      by_cases hnext : b (M + k + 1) = true
      · have hr : rise b (M + k) = true :=
          (rise_eq_true_iff b (M + k)).2 ⟨ih, hnext⟩
        rw [hn] at hr
        contradiction
      · simpa [add_assoc] using Bool.eq_false_of_not_eq_true hnext
  · have hMt : b M = true := by simpa using hM
    by_cases hall : ∀ i ≥ M, b i = true
    · exact ⟨M, true, fun k => hall (M + k) (by omega)⟩
    · push_neg at hall
      obtain ⟨j, hjM, hj⟩ := hall
      have hjf : b j = false := by simpa using hj
      refine ⟨j, false, ?_⟩
      intro k
      induction k with
      | zero => simpa using hjf
      | succ k ih =>
        have hn := h (j + k) (by omega)
        by_cases hnext : b (j + k + 1) = true
        · have hr : rise b (j + k) = true :=
            (rise_eq_true_iff b (j + k)).2 ⟨ih, hnext⟩
          rw [hn] at hr
          contradiction
        · simpa [add_assoc] using Bool.eq_false_of_not_eq_true hnext

theorem inf_rise_of_injective (q : ℕ) (hq : Odd q) (o : ℕ → ℤ_[2])
    (b : ℕ → Bool) (horb : IsOrbit (q : ℤ_[2]) 1 o b) (hinj : Function.Injective o) :
    ∀ M, ∃ i, M ≤ i ∧ rise b i = true := by
  intro M
  by_contra hnone
  push_neg at hnone
  have hfalse : ∀ i ≥ M, rise b i = false := by
    intro i hi
    exact Bool.eq_false_of_not_eq_true (hnone i hi)
  exact not_injective_of_eventuallyConstant_itinerary q hq o b horb
    (eventuallyConstant_of_eventually_no_rise b M hfalse) hinj

theorem count_zeroOne_of_algebraic_riseOrbit (q : ℕ) (hq2 : 2 ≤ q) (hq : Odd q)
    (o : ℕ → ℤ_[2]) (b : ℕ → Bool) (horb : IsOrbit (q : ℤ_[2]) 1 o b)
    (hinj : Function.Injective o) (r : ℕ → ℤ_[2])
    (hr : IsOrbit (q : ℤ_[2]) 1 r (rise b)) (P : ℤ[X]) (hdeg : 1 ≤ P.natDegree)
    (hroot : aeval (r 0) P = 0) :
    ∃ L c : ℕ, ∀ N,
      N ≤ L + c * (zeroOneCount b N + 1) ^ (P.natDegree + 1) := by
  obtain ⟨L, c, h⟩ := count_of_root_q q hq2 r (rise b) hr P hdeg hroot
    (inf_rise_of_injective q hq o b horb hinj)
  exact ⟨L, c, fun N => by simpa [ones_rise] using h N⟩

/-- Open acceptance node: the positive `01`-indicator itinerary of every injective algebraic
`qx+1` orbit is itself the itinerary of an algebraic 2-adic integer.

Existence of the transformed orbit is a theorem
(`exists_orbit_of_itinerary_q`), but no mechanism is known for its seed to remain algebraic.
The signed value in `InjectiveResetAlgebraicity` is different and does not discharge this node. -/
def InjectiveRiseAlgebraicity (q : ℕ) : Prop :=
  ∀ (o : ℕ → ℤ_[2]) (b : ℕ → Bool), IsOrbit (q : ℤ_[2]) 1 o b →
    Function.Injective o → IsAlgebraic ℤ (o 0) →
    ∃ r : ℕ → ℤ_[2], IsOrbit (q : ℤ_[2]) 1 r (rise b) ∧ IsAlgebraic ℤ (r 0)

/-- The exact payoff of the open algebraicity node: on the literal injective branch of the
Collatz-Borel dichotomy, `01` transitions occur power-law often. -/
@[blueprint (title := "Algebraicity of the positive run-start transform forces power-law many 01 transitions")]
theorem zeroOnePowerLaw_of_riseAlgebraicity (q : ℕ) (hq2 : 2 ≤ q) (hq : Odd q)
    (hA : InjectiveRiseAlgebraicity q) (o : ℕ → ℤ_[2]) (b : ℕ → Bool)
    (horb : IsOrbit (q : ℤ_[2]) 1 o b) (halg : IsAlgebraic ℤ (o 0)) :
    ¬ Function.Injective o ∨
      ∃ (θ c : ℝ) (N₀ : ℕ), 0 < θ ∧ 0 < c ∧
        ∀ N ≥ N₀, c * (N : ℝ) ^ θ ≤ (zeroOneCount b N : ℝ) := by
  by_cases hinj : Function.Injective o
  · right
    obtain ⟨r, hr, hralg⟩ := hA o b horb hinj halg
    obtain ⟨P, hP, hroot⟩ := hralg
    have hdeg : 1 ≤ P.natDegree := natDegree_pos_of_root P hP hroot
    obtain ⟨L, c, hcount⟩ := count_zeroOne_of_algebraic_riseOrbit q hq2 hq o b horb
      hinj r hr P hdeg hroot
    obtain ⟨c', N₀, hc', hpower⟩ := powerLaw_of_count (zeroOneCount b) L c
      (P.natDegree + 1) (by omega) hcount
    exact ⟨(1 : ℝ) / (P.natDegree + 1 : ℕ), c', N₀, by positivity, hc', hpower⟩
  · exact Or.inl hinj

end NormalNumbers.ConjugateDrift.CollatzRiseCarrier
