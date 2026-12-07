/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Architect
import NormalNumbers.ConjugateDrift.CollatzHeight
import NormalNumbers.ConjugateDrift.CollatzItinerary

/-!
# The Thue-Morse word as a `3x + 1` itinerary

The first instance of the height-aware rung (`CollatzHeight.not_algebraic_of_blockCover_stammer`)
that the sharp rung of `CollatzSubspace` does not reach.  The Thue-Morse word
`t = 0110 1001 1001 0110 ⋯` (`tm (2n) = tm n`, `tm (2n + 1) = ¬ tm n`):

* is a concatenation of the blocks `01` and `10`, both contracting (`3 < 4`): `blockCover_tm`;
* has period `2ᵏ` on `[2ᵏ, 3 · 2ᵏ)` (`tm_period`): prefixes `U V V` with `|U| = |V| = 2ᵏ`,
  repetition exponent `3/2`;
* is not eventually periodic (`tm_not_eventually_periodic`).

Hence `not_rational_of_thueMorse_itinerary` (unconditional) and
`not_algebraic_of_thueMorse_itinerary` (under Subspace + Ridout): the 2-adic integer whose
`3x + 1` itinerary is the Thue-Morse word (it exists and is unique,
`CollatzItinerary.existsUnique_point_of_itinerary`) is transcendental.

The sharp rung needs exponent above `1 + (1/2) log₂ 3 ≈ 1.79` at ones-density `1/2`; these
stammers have exponent `1.5`.

**Weight.**  Conditional on the two literature hypotheses, except the rational half.
-/

namespace NormalNumbers.ConjugateDrift.CollatzThueMorse

open Function
open NormalNumbers.ConjugateDrift.CollatzBorel NormalNumbers.ConjugateDrift.CollatzStammer
  NormalNumbers.ConjugateDrift.CollatzRational NormalNumbers.ConjugateDrift.CollatzContracting

/-- The Thue-Morse word: parity of the binary digit sum. -/
def tm : ℕ → Bool
  | 0 => false
  | n + 1 => xor (tm ((n + 1) / 2)) (decide ((n + 1) % 2 = 1))
decreasing_by omega

theorem tm_zero : tm 0 = false := by rw [tm]

theorem tm_two_mul (n : ℕ) : tm (2 * n) = tm n := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · rfl
  · obtain ⟨m, hm⟩ : ∃ m, 2 * n = m + 1 := ⟨2 * n - 1, by omega⟩
    rw [hm, tm, ← hm]
    have h1 : 2 * n / 2 = n := by omega
    have h2 : ¬ (2 * n % 2 = 1) := by omega
    simp [h1]

theorem tm_two_mul_add_one (n : ℕ) : tm (2 * n + 1) = !tm n := by
  rw [tm]
  have h1 : (2 * n + 1) / 2 = n := by omega
  have h2 : (2 * n + 1) % 2 = 1 := by omega
  simp [h1, h2]

theorem tm_add_pow (K : ℕ) : ∀ i, i < 2 ^ K → tm (2 ^ K + i) = !tm i := by
  induction K with
  | zero =>
    intro i hi
    obtain rfl : i = 0 := by simpa using hi
    have := tm_two_mul_add_one 0
    simpa using this
  | succ K ih =>
    intro i hi
    rw [pow_succ] at hi ⊢
    rcases Nat.even_or_odd' i with ⟨j, rfl | rfl⟩
    · rw [show 2 ^ K * 2 + 2 * j = 2 * (2 ^ K + j) by ring, tm_two_mul, tm_two_mul,
        ih j (by omega)]
    · rw [show 2 ^ K * 2 + (2 * j + 1) = 2 * (2 ^ K + j) + 1 by ring, tm_two_mul_add_one,
        tm_two_mul_add_one, ih j (by omega)]

/-- **Period `2ᵏ` on `[2ᵏ, 3 · 2ᵏ)`.** -/
theorem tm_period (K k : ℕ) (h1 : 2 ^ K ≤ k) (h2 : k + 2 ^ K < 2 ^ K + 2 ^ (K + 1)) :
    tm (k + 2 ^ K) = tm k := by
  obtain ⟨i, rfl⟩ : ∃ i, k = 2 ^ K + i := ⟨k - 2 ^ K, by omega⟩
  have hi : i < 2 ^ K := by rw [pow_succ] at h2; omega
  rw [show 2 ^ K + i + 2 ^ K = 2 ^ (K + 1) + i by rw [pow_succ]; ring,
    tm_add_pow (K + 1) i (by rw [pow_succ]; omega), tm_add_pow K i hi]

/-- The Thue-Morse word is a concatenation of the contracting blocks `01` and `10`. -/
theorem blocky_tm (k : ℕ) : Blocky 2 ((List.range (2 * k)).map tm) := by
  induction k with
  | zero => exact Blocky.nil
  | succ k ih =>
    have e : (List.range (2 * (k + 1))).map tm =
        (List.range (2 * k)).map tm ++ [tm k, !tm k] := by
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, List.range_succ, List.range_succ]
      simp [tm_two_mul, tm_two_mul_add_one]
    rw [e]
    refine ih.append (Blocky.single _ (by simp) ?_)
    cases tm k <;> decide

theorem blockCover_tm : BlockCover tm 2 := fun k =>
  ⟨(List.range (2 * k)).map tm, blocky_tm k, by simp; omega, fun i hi => by
    rw [List.getD_eq_getElem _ _ hi]; simp⟩

/-- **The Thue-Morse word is not eventually periodic.** -/
theorem tm_not_eventually_periodic : ¬ ∃ m p : ℕ, 0 < p ∧ ∀ k ≥ m, tm (k + p) = tm k := by
  rintro ⟨m, p, hp, hper⟩
  induction p using Nat.strong_induction_on generalizing m with
  | _ p ih =>
    rcases Nat.even_or_odd' p with ⟨q, rfl | rfl⟩
    · -- even period: halve it
      refine ih q (by omega) m (by omega) (fun n hn => ?_)
      have := hper (2 * n) (by omega)
      rwa [show 2 * n + 2 * q = 2 * (n + q) by ring, tm_two_mul, tm_two_mul] at this
    · -- odd period: the word would be eventually constant
      have hA : ∀ n ≥ m, tm (n + q) = !tm n := by
        intro n hn
        have := hper (2 * n) (by omega)
        rw [show 2 * n + (2 * q + 1) = 2 * (n + q) + 1 by ring, tm_two_mul_add_one,
          tm_two_mul] at this
        rw [← this, Bool.not_not]
      have hB : ∀ n ≥ m, tm (n + q + 1) = !tm n := by
        intro n hn
        have := hper (2 * n + 1) (by omega)
        rwa [show 2 * n + 1 + (2 * q + 1) = 2 * (n + q + 1) by ring, tm_two_mul,
          tm_two_mul_add_one] at this
      have hconst : ∀ j ≥ m + q, tm (j + 1) = tm j := by
        intro j hj
        obtain ⟨n, rfl⟩ : ∃ n, j = n + q := ⟨j - q, by omega⟩
        rw [hB n (by omega), hA n (by omega)]
      have h := hconst (2 * (m + q)) (by omega)
      rw [tm_two_mul_add_one, tm_two_mul] at h
      cases hb : tm (m + q) <;> simp [hb] at h

/-- The Thue-Morse word stammers: for every `N` a prefix `U V V` with `|U| = |V| = 2^N`. -/
theorem tm_stammers (N : ℕ) : ∃ u v ℓ : ℕ, N ≤ u + v ∧ 0 < v ∧
    (∀ k, u ≤ k → k + v < u + ℓ → tm (k + v) = tm k) ∧ u + v ≤ 2 * (ℓ - v) := by
  refine ⟨2 ^ N, 2 ^ N, 2 ^ (N + 1), ?_, by positivity, fun k h1 h2 => tm_period N k h1 h2, ?_⟩
  · have := (Nat.lt_two_pow_self (n := N)).le; omega
  · rw [pow_succ]; omega

/-- **No rational 2-adic integer has the Thue-Morse word as its `3x + 1` itinerary.**
Unconditional. -/
theorem not_rational_of_thueMorse_itinerary (o : ℕ → ℤ_[2])
    (horb : IsOrbit (3 : ℤ_[2]) 1 o tm) : ¬ IsRat (o 0) :=
  not_isRat_of_blockCover o tm horb 2 blockCover_tm tm_not_eventually_periodic

/-- **The Thue-Morse `3x + 1` itinerary is transcendental**, given the Subspace and Ridout
hypotheses: no algebraic 2-adic integer has the Thue-Morse word as its `3x + 1` itinerary. -/
@[blueprint (title := "The Thue-Morse 3x+1 itinerary is transcendental (under Subspace + Ridout)")]
theorem not_algebraic_of_thueMorse_itinerary (hS : CollatzSubspace.SubspaceTwoThree)
    (hR : RidoutTwoThree) (o : ℕ → ℤ_[2]) (horb : IsOrbit (3 : ℤ_[2]) 1 o tm) :
    ¬ IsAlgebraic ℤ (o 0) :=
  CollatzHeight.not_algebraic_of_blockCover_stammer hS hR o tm horb 2 blockCover_tm 2
    (by norm_num) tm_stammers tm_not_eventually_periodic

/-- Non-vacuity: the Thue-Morse point exists, and under the two hypotheses it is transcendental. -/
theorem exists_transcendental_thueMorse_point (hS : CollatzSubspace.SubspaceTwoThree)
    (hR : RidoutTwoThree) :
    ∃ o : ℕ → ℤ_[2], IsOrbit (3 : ℤ_[2]) 1 o tm ∧ Transcendental ℤ (o 0) := by
  obtain ⟨o, ho⟩ := CollatzItinerary.exists_orbit_of_itinerary tm
  exact ⟨o, ho, not_algebraic_of_thueMorse_itinerary hS hR o ho⟩

end NormalNumbers.ConjugateDrift.CollatzThueMorse
