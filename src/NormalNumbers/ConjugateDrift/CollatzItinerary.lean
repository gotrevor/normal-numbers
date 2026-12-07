/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjugateDrift.CollatzFiniteState
import NormalNumbers.ConjugateDrift.CollatzSubspace

/-!
# Every parity sequence is the `3x + 1` itinerary of exactly one 2-adic integer

Non-vacuity anchor for the statements about prescribed itineraries (`CollatzFibonacci`,
`CollatzFibonacciRational`, `CollatzSturmian`): the point they speak about exists.

* `exists_orbit_of_itinerary` : for every `b : ℕ → Bool` there is an orbit of `3x + 1` over `ℤ₂`
  with itinerary `b`.  The point is the 2-adically convergent series
  `x = -∑_j [b_j] 2^j / 3^(t_j + 1)`, `t_j` the number of ones of `b` before `j`.
* `existsUnique_point_of_itinerary` : the starting point is unique
  (`CollatzFiniteState.itinerary_injective`).

**Attribution.**  The series is Bernstein's formula for the inverse of the `3x + 1` conjugacy map
(D. J. Bernstein, *A non-iterative 2-adic statement of the 3N + 1 conjecture*, Proc. Amer. Math.
Soc. 121, 1994); recalled, not re-read this lap.  The statement here is only existence and
uniqueness, proved directly.
-/

namespace NormalNumbers.ConjugateDrift.CollatzItinerary

open NormalNumbers.ConjugateDrift.CollatzBorel NormalNumbers.ConjugateDrift.CollatzStammer

/-- **Every itinerary is realized.** -/
theorem exists_orbit_of_itinerary (b : ℕ → Bool) :
    ∃ o : ℕ → ℤ_[2], IsOrbit (3 : ℤ_[2]) 1 o b := by
  obtain ⟨θ, hθ⟩ : ∃ θ : ℤ_[2], 3 * θ = 1 := by
    obtain ⟨θ, h⟩ := (CollatzUnits.isUnit_intCast_of_odd (d := 3) (by decide)).exists_right_inv
    exact ⟨θ, by simpa using h⟩
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℕ → ℤ_[2], T = fun k j =>
      if b (k + j) then 2 ^ j * θ ^ (ones b k (k + j) + 1) else 0 := ⟨_, rfl⟩
  have hsum : ∀ k, Summable (T k) := by
    intro k
    refine Summable.of_norm_bounded (g := fun j => ((2 : ℝ)⁻¹) ^ j)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)) (fun j => ?_)
    rw [hT]
    simp only
    split_ifs
    · rw [norm_mul, CollatzSubspace.norm_two_pow']
      exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)
    · rw [norm_zero]; positivity
  have hstep : ∀ k j, T k (j + 1) = 2 * θ ^ (if b k then 1 else 0) * T (k + 1) j := by
    intro k j
    have e : ones b k (k + 1 + j) = (if b k then 1 else 0) + ones b (k + 1) (k + 1 + j) := by
      rw [← ones_add b (Nat.le_succ k) (by omega : k + 1 ≤ k + 1 + j), ones_succ b (le_refl k),
        ones_self, zero_add]
    have e' : k + (j + 1) = k + 1 + j := by omega
    rw [hT]
    simp only
    rw [e', e]
    by_cases hb : b (k + 1 + j)
    · simp only [hb, if_true]; ring
    · simp only [hb, Bool.false_eq_true, if_false, mul_zero]
  refine ⟨fun k => -∑' j, T k j, fun k => ?_⟩
  have h1 : ∑' j, T k j = T k 0 + ∑' j, T k (j + 1) := (hsum k).tsum_eq_zero_add
  have h2 : ∑' j, T k (j + 1) = 2 * θ ^ (if b k then 1 else 0) * ∑' j, T (k + 1) j := by
    simp_rw [hstep]
    exact (hsum (k + 1)).tsum_mul_left _
  have h0 : T k 0 = if b k then θ else 0 := by
    rw [hT]; simp [ones_self]
  simp only
  rw [h1, h0, h2]
  cases hb : b k
  · simp
  · simp only [if_true, pow_one]
    linear_combination (1 + 2 * ∑' j, T (k + 1) j) * hθ

/-- **Exactly one 2-adic integer has a given `3x + 1` itinerary.** -/
theorem existsUnique_point_of_itinerary (b : ℕ → Bool) :
    ∃! x : ℤ_[2], ∃ o : ℕ → ℤ_[2], o 0 = x ∧ IsOrbit (3 : ℤ_[2]) 1 o b := by
  obtain ⟨o, ho⟩ := exists_orbit_of_itinerary b
  refine ⟨o 0, ⟨o, rfl, ho⟩, ?_⟩
  rintro y ⟨o', rfl, ho'⟩
  exact CollatzFiniteState.itinerary_injective 3 1 (by decide) (by simpa using ho')
    (by simpa using ho)

end NormalNumbers.ConjugateDrift.CollatzItinerary
