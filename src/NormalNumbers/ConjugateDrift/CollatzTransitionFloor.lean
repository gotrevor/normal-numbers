/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjugateDrift.CollatzRationalStammer
import NormalNumbers.ConjugateDrift.CollatzTransitionCarrier

/-!
# A direct logarithmic floor for both transition words

A linear bound on constant runs supplies both letters in every geometric interval.
Two consecutive such intervals supply a literal transition in either direction.
The existing rational and irrational repetition bounds therefore give an unconditional
transition floor on the injective algebraic branch of the original `3x+1` map.
-/

namespace NormalNumbers.ConjugateDrift.CollatzTransitionFloor

open Function Finset
open NormalNumbers.ConjugateDrift.CollatzBorel
open NormalNumbers.ConjugateDrift.CollatzRational
open NormalNumbers.ConjugateDrift.CollatzStammer
open NormalNumbers.ConjugateDrift.CollatzLiouville
open NormalNumbers.ConjugateDrift.CollatzRationalStammer
open NormalNumbers.ConjugateDrift.CollatzTransitionCarrier

/-- A constant run starting at `u` has length at most `A*u+C`. -/
def LinearRunBound (b : ℕ → Bool) (A C : ℕ) : Prop :=
  ∀ u L, (∀ k, u ≤ k → k < u + L → b k = b u) → L ≤ A * u + C

/-- Every positive-start geometric interval contains either prescribed bit. -/
theorem letter_in_window (b : ℕ → Bool) (A C : ℕ) (h : LinearRunBound b A C)
    (u : ℕ) (hu : 1 ≤ u) (c : Bool) :
    ∃ k, u ≤ k ∧ k < (A + C + 2) * u ∧ b k = c := by
  by_contra hno
  have hconst : ∀ k, u ≤ k → k < (A + C + 2) * u → b k = !c := by
    intro k hk hk'
    have hn : b k ≠ c := fun he => hno ⟨k, hk, hk', he⟩
    cases hb : b k <;> cases c <;> simp_all
  have hCu : C ≤ C * u := Nat.le_mul_of_pos_right C hu
  have hlen : u < (A + C + 2) * u := by nlinarith
  have hrun := h u ((A + C + 2) * u - u) (fun k hk hk' =>
    (hconst k hk (by omega)).trans (hconst u le_rfl hlen).symm)
  have hsub := Nat.sub_add_cancel hlen.le
  nlinarith

/-- Between opposite endpoint bits there is a transition in the prescribed direction. -/
theorem transition_between (b : ℕ → Bool) (c : Bool) (u v : ℕ)
    (hu : b u = c) (hv : b v = !c) (huv : u < v) :
    ∃ k, u ≤ k ∧ k < v ∧ b k = c ∧ b (k + 1) = !c := by
  induction v with
  | zero => omega
  | succ v ih =>
    by_cases hc : b v = c
    · exact ⟨v, by omega, by omega, hc, hv⟩
    · have hc' : b v = !c := by cases hb : b v <;> cases c <;> simp_all
      have hlt : u < v := by
        have hne : u ≠ v := fun he => hc (he ▸ hu)
        omega
      obtain ⟨k, hk, hk', hb, hb'⟩ := ih hc' hlt
      exact ⟨k, hk, by omega, hb, hb'⟩

/-- A transition lies wholly inside a geometric window of ratio `(A+C+2)^2`. -/
theorem transition_in_window (b : ℕ → Bool) (A C : ℕ) (h : LinearRunBound b A C)
    (u : ℕ) (hu : 1 ≤ u) (c : Bool) :
    ∃ k, u ≤ k ∧ k + 1 < (A + C + 2) ^ 2 * u ∧ b k = c ∧ b (k + 1) = !c := by
  obtain ⟨v, huv, hv, hb⟩ := letter_in_window b A C h u hu c
  have hpos : 1 ≤ (A + C + 2) * u := by nlinarith
  obtain ⟨w, hvw, hw, hb'⟩ := letter_in_window b A C h _ hpos (!c)
  obtain ⟨k, hvk, hkw, hk, hk'⟩ := transition_between b c v w hb hb' (by omega)
  refine ⟨k, by omega, ?_, hk, hk'⟩
  have he : (A + C + 2) * ((A + C + 2) * u) = (A + C + 2) ^ 2 * u := by ring
  omega

/-- Counting transition starts is the odd-step count of the transition indicator. -/
theorem zeroOneCount_eq_ones (b : ℕ → Bool) (N : ℕ) :
    zeroOneCount b N = ones (fun k => !b k && b (k + 1)) 0 N := by
  simp [zeroOneCount, ones, Nat.Ico_zero_eq_range]

/-- The geometric-window argument counts both `01` and `10`, without orbit assumptions. -/
theorem log_floor_of_run_bound (b : ℕ → Bool) (A C : ℕ) (h : LinearRunBound b A C) :
    ∀ n, n ≤ zeroOneCount b (((A + C + 2) ^ 2) ^ n) ∧
      n ≤ zeroOneCount (fun k => !b k) (((A + C + 2) ^ 2) ^ n) := by
  have hbase : 1 ≤ (A + C + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have htrans (c : Bool) (n : ℕ) := transition_in_window b A C h
    (((A + C + 2) ^ 2) ^ n) (Nat.one_le_pow _ _ hbase) c
  have hone : ∀ n, ∃ k, ((A + C + 2) ^ 2) ^ n ≤ k ∧
      k < ((A + C + 2) ^ 2) ^ (n + 1) ∧ (!b k && b (k + 1)) = true := by
    intro n
    obtain ⟨k, hk, hk', hb, hb'⟩ := htrans false n
    refine ⟨k, hk, ?_, by simp [hb, hb']⟩
    rw [pow_succ, mul_comm]
    omega
  have hzero : ∀ n, ∃ k, ((A + C + 2) ^ 2) ^ n ≤ k ∧
      k < ((A + C + 2) ^ 2) ^ (n + 1) ∧ (!(!b k) && !b (k + 1)) = true := by
    intro n
    obtain ⟨k, hk, hk', hb, hb'⟩ := htrans true n
    refine ⟨k, hk, ?_, by simp [hb, hb']⟩
    rw [pow_succ, mul_comm]
    omega
  intro n
  rw [zeroOneCount_eq_ones, zeroOneCount_eq_ones]
  exact ⟨le_ones_pow _ _ hone n, le_ones_pow _ _ hzero n⟩

/-- The rational and irrational repetition bounds give the same constant-run premise. -/
theorem run_bound_of_algebraic_injective (o : ℕ → ℤ_[2]) (b : ℕ → Bool)
    (horb : IsOrbit (3 : ℤ_[2]) 1 o b) (halg : IsAlgebraic ℤ (o 0)) (hinj : Injective o) :
    ∃ A C, LinearRunBound b A C := by
  have hwin : ∃ D K : ℕ, ∀ u v L : ℕ, 0 < v → v ≤ L →
      (∀ k, u ≤ k → k + v < u + L → b (k + v) = b k) →
      17 * (u + L) ≤ 27 * D * (u + v) + K := by
    by_cases hrat : IsRat (o 0)
    · obtain ⟨K, hK⟩ := window_exponent_of_rational o b horb hrat hinj
      exact ⟨1, K, by simpa using hK⟩
    · exact window_le_of_algebraic_irrational o b horb halg hrat
  obtain ⟨D, K, h⟩ := hwin
  refine ⟨27 * D, 27 * D + K, fun u L hrun => ?_⟩
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · omega
  have hw := h u 1 L one_pos hL (fun k hk hk' =>
    (hrun (k + 1) (by omega) hk').trans (hrun k hk (by omega)).symm)
  nlinarith

/-- **Direct transition floor.** Every injective algebraic `3x+1` orbit has at
least `n` occurrences of each transition direction before the cutoff `B^n`.
The count is by starting position, as in `zeroOneCount`. -/
@[blueprint (title := "Every injective algebraic 3x+1 orbit has logarithmically many 01 and 10 transitions")]
theorem log_floor_of_algebraic_injective (o : ℕ → ℤ_[2]) (b : ℕ → Bool)
    (horb : IsOrbit (3 : ℤ_[2]) 1 o b) (halg : IsAlgebraic ℤ (o 0)) (hinj : Injective o) :
    ∃ B : ℕ, 2 ≤ B ∧ ∀ n, n ≤ zeroOneCount b (B ^ n) ∧
      n ≤ zeroOneCount (fun k => !b k) (B ^ n) := by
  obtain ⟨A, C, h⟩ := run_bound_of_algebraic_injective o b horb halg hinj
  refine ⟨(A + C + 2) ^ 2, ?_, log_floor_of_run_bound b A C h⟩
  have := Nat.pow_le_pow_left (by omega : 2 ≤ A + C + 2) 2
  omega

/-- The unconditional repeat-or-transition-floor alternative on the headline's domain. -/
theorem algebraic_transition_dichotomy (o : ℕ → ℤ_[2]) (b : ℕ → Bool)
    (horb : IsOrbit (3 : ℤ_[2]) 1 o b) (halg : IsAlgebraic ℤ (o 0)) :
    ¬ Injective o ∨ ∃ B : ℕ, 2 ≤ B ∧ ∀ n, n ≤ zeroOneCount b (B ^ n) ∧
      n ≤ zeroOneCount (fun k => !b k) (B ^ n) := by
  by_cases hinj : Injective o
  · exact Or.inr (log_floor_of_algebraic_injective o b horb halg hinj)
  · exact Or.inl hinj

/-- An explicit cutoff for both actual square-root-of-17 itineraries. -/
@[blueprint (title := "Both sqrt17 itineraries have at least n transitions of each direction by 225^n")]
theorem sqrt_seventeen_transition_floor (o : ℕ → ℤ_[2]) (b : ℕ → Bool)
    (horb : IsOrbit (3 : ℤ_[2]) 1 o b) (h17 : o 0 ^ 2 = 17) :
    ∀ n, n ≤ zeroOneCount b (225 ^ n) ∧
      n ≤ zeroOneCount (fun k => !b k) (225 ^ n) := by
  simpa using log_floor_of_run_bound b 3 10 (sqrt17_run o b horb h17)

/-- The zero fixed point checks that injectivity cannot be dropped from the floor. -/
theorem not_transition_floor_without_injectivity :
    ¬ ∀ (o : ℕ → ℤ_[2]) (b : ℕ → Bool), IsOrbit (3 : ℤ_[2]) 1 o b →
      IsAlgebraic ℤ (o 0) → ∃ B : ℕ, 2 ≤ B ∧ ∀ n, n ≤ zeroOneCount b (B ^ n) := by
  intro h
  obtain ⟨B, hB, hf⟩ := h (fun _ => 0) (fun _ => false) (fun k => by simp)
    isAlgebraic_zero
  have := hf 1
  simp [zeroOneCount] at this

/-- Open stronger target, not a mechanism: a polynomial inverse transition count on
actual injective algebraic original orbits. Believed true; not provable with the
current direct constant-run argument, as the sparse control shows. A proof must
use additional information about the original algebraic seed. This node is distinct
from the parked reset-algebraicity and reset-carry premises. -/
def InjectiveTransitionPolynomialBound : Prop :=
  ∀ (o : ℕ → ℤ_[2]) (b : ℕ → Bool), IsOrbit (3 : ℤ_[2]) 1 o b →
    IsAlgebraic ℤ (o 0) → Injective o →
    ∃ D L c : ℕ, ∀ N, N ≤ L + c * (zeroOneCount b N + 1) ^ D

end NormalNumbers.ConjugateDrift.CollatzTransitionFloor
