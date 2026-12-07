/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjugateDrift.CollatzTransitionSharpness

/-!
# Periodic-window and odd-step bounds still do not force transition growth

The complement of the powers-of-two itinerary has positive lower density of ones,
and every periodic window satisfies the same exponent-shaped estimate obtained from
the algebraic Liouville argument.  Nevertheless, its literal `01` count below `2^m`
is at most `m`.  Thus even the *combination* of the existing full periodic-window
estimate and the existing polynomial inverse odd-step bound does not imply a
polynomial inverse transition bound.

This is an implication control only.  It does not assert that the control itinerary
comes from an algebraic seed, so it does not refute `InjectiveTransitionPolynomialBound`.
It shows that a proof of that conjecture must use further orbit-specific coupling.
-/

namespace NormalNumbers.ConjugateDrift.CollatzTransitionCombination

open Finset
open NormalNumbers.ConjugateDrift.CollatzCarry
open NormalNumbers.ConjugateDrift.CollatzStammer
open NormalNumbers.ConjugateDrift.CollatzTransitionCarrier

/-- The itinerary which is even exactly at the positive powers of two. -/
noncomputable def coPow2 (n : ℕ) : Bool := !pow2 n

/-- Three powers of two cannot form a nonconstant arithmetic progression. -/
theorem no_three_powers {i j k v : ℕ} (hv : 0 < v)
    (hij : 2 ^ i + v = 2 ^ j) (hjk : 2 ^ j + v = 2 ^ k) : False := by
  have hijpow : 2 ^ i < 2 ^ j := by omega
  have hjkpow : 2 ^ j < 2 ^ k := by omega
  have hij' : i < j := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hijpow
  have hik' : i < k :=
    lt_trans hij' ((Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hjkpow)
  obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le hij'.le
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hik'.le
  simp only [pow_add] at hij hjk
  have hp : 0 < 2 ^ i := by positivity
  have hd : 2 ^ i ∣ v := by
    use 2 ^ j' - 1
    rw [Nat.mul_sub_left_distrib, mul_one]
    omega
  obtain ⟨d, rfl⟩ := hd
  have heq : 2 * (2 ^ i * 2 ^ j') = 2 ^ i + 2 ^ i * 2 ^ k' := by omega
  have hcancel : 2 * 2 ^ j' = 1 + 2 ^ k' := by
    apply Nat.eq_of_mul_eq_mul_left hp
    rw [← mul_assoc, mul_comm (2 ^ i) 2, mul_assoc]
    simpa [mul_add] using heq
  have hkpos : 0 < k' := by
    have : i < i + k' := by simpa using hik'
    omega
  have hevenLeft : Even (2 * 2 ^ j') := ⟨2 ^ j', by omega⟩
  have hevenPow : Even (2 ^ k') := Nat.even_pow.mpr ⟨even_two, by omega⟩
  have hoddRight : Odd (1 + 2 ^ k') := odd_one.add_even hevenPow
  exact (Nat.not_even_iff_odd.mpr hoddRight) (hcancel ▸ hevenLeft)

/-- Every periodic window of `coPow2` obeys the exact exponent-shaped bound supplied
by the algebraic Liouville rung (here with `D = 2` and `K = 34`). -/
@[blueprint (title := "The complement-of-powers control satisfies the full periodic-window exponent bound")]
theorem full_periodic_window_bound_coPow2 :
    ∃ D K : ℕ, ∀ u v ℓ : ℕ, 0 < v → v ≤ ℓ →
      (∀ k, u ≤ k → k + v < u + ℓ → coPow2 (k + v) = coPow2 k) →
      17 * (u + ℓ) ≤ 27 * D * (u + v) + K := by
  refine ⟨2, 34, fun u v ℓ hv _ hper => ?_⟩
  have hlength : ℓ ≤ u + 2 * v + 2 := by
    by_contra hnot
    have hlow := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (u + 1)
    have hhigh := Nat.pow_log_le_self 2 (by omega : u + 1 ≠ 0)
    let i := Nat.log 2 (u + 1) + 1
    let p := 2 ^ i
    have hpu : u ≤ p := by
      dsimp [p, i]
      omega
    have hpupper : p ≤ 2 * (u + 1) := by
      dsimp [p, i]
      rw [pow_succ]
      omega
    have hpend : p + 2 * v < u + ℓ := by omega
    have hptrue : pow2 p = true := (pow2_iff _).mpr ⟨i, rfl⟩
    have hb0 : coPow2 p = false := by simp [coPow2, hptrue]
    have hb1 : coPow2 (p + v) = false := by
      rw [hper p hpu (by omega)]
      exact hb0
    have hb2 : coPow2 (p + 2 * v) = false := by
      have he := hper (p + v) (by omega) (by omega)
      rw [show p + v + v = p + 2 * v by omega] at he
      rw [he]
      exact hb1
    have hpv : pow2 (p + v) = true := by simpa [coPow2] using hb1
    have hpvv : pow2 (p + 2 * v) = true := by simpa [coPow2] using hb2
    obtain ⟨j, hj⟩ := (pow2_iff _).mp hpv
    obtain ⟨k, hk⟩ := (pow2_iff _).mp hpvv
    exact no_three_powers hv (i := i) (j := j) (k := k) (by omega) (by omega)
  omega

/-- Two consecutive powers of two occur only at `1, 2`; in particular, they do not
occur at a pair beginning at an index at least two. -/
theorem pow2_not_consecutive {n : ℕ} (hn : 2 ≤ n)
    (h0 : pow2 n = true) (h1 : pow2 (n + 1) = true) : False := by
  obtain ⟨i, hi⟩ := (pow2_iff _).mp h0
  obtain ⟨j, hj⟩ := (pow2_iff _).mp h1
  have hp : 2 ^ i < 2 ^ j := by omega
  have hij : i < j := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hp
  have hi1 : i + 1 ≤ j := by omega
  have hpow : 2 ^ (i + 1) ≤ 2 ^ j :=
    (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mpr hi1
  rw [pow_succ] at hpow
  omega

theorem coPow2_pair {n : ℕ} (hn : 2 ≤ n) :
    coPow2 n = true ∨ coPow2 (n + 1) = true := by
  by_contra h
  push_neg at h
  have h0 : pow2 n = true := by simpa [coPow2] using h.1
  have h1 : pow2 (n + 1) = true := by simpa [coPow2] using h.2
  exact pow2_not_consecutive hn h0 h1

/-- The control has positive lower density of ones.  This is stronger than the
odd-step inverse-polynomial estimate available on algebraic injective orbits. -/
theorem coPow2_ones_linear (N : ℕ) : N ≤ 3 + 2 * ones coPow2 0 N := by
  induction N using Nat.twoStepInduction with
  | zero => omega
  | one => omega
  | more n ih0 _ =>
      by_cases hn : 2 ≤ n
      · have hp := coPow2_pair hn
        have hc : ones coPow2 0 (n + 2) =
            ones coPow2 0 n + (if coPow2 n then 1 else 0) +
              (if coPow2 (n + 1) then 1 else 0) := by
          rw [show n + 2 = (n + 1) + 1 by omega, ones_zero_succ, ones_zero_succ]
        have hinc : ones coPow2 0 n + 1 ≤ ones coPow2 0 (n + 2) := by
          rw [hc]
          rcases hp with hp | hp <;> rw [hp] <;> simp
        omega
      · omega

/-- The polynomial inverse odd-step premise, in exactly the discrete shape supplied
by the carry theorem, holds with exponent one. -/
theorem polynomial_ones_bound_coPow2 :
    ∃ D L c : ℕ, ∀ N, N ≤ L + c * (ones coPow2 0 N + 1) ^ D := by
  refine ⟨1, 3, 2, fun N => ?_⟩
  rw [pow_one]
  have := coPow2_ones_linear N
  omega

/-- Every `01` in `coPow2` starts at a power of two, so there are at most `m`
such transitions below `2^m`. -/
theorem zeroOneCount_coPow2_le (m : ℕ) : zeroOneCount coPow2 (2 ^ m) ≤ m := by
  unfold zeroOneCount
  have hsub : (range (2 ^ m)).filter
      (fun k => coPow2 k = false ∧ coPow2 (k + 1) = true) ⊆
      (range m).image (fun i => 2 ^ i) := by
    intro k hk
    obtain ⟨hk, hb, -⟩ := mem_filter.mp hk
    have hp : pow2 k = true := by simpa [coPow2] using hb
    obtain ⟨i, rfl⟩ := (pow2_iff _).mp hp
    apply mem_image.mpr
    refine ⟨i, ?_, rfl⟩
    exact mem_range.mpr
      ((Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp (mem_range.mp hk))
  exact (card_le_card hsub).trans (card_image_le.trans (by simp))

/-- No polynomial of the transition count controls the cutoff on this dense-one,
periodic-window-bounded sequence. -/
theorem no_polynomial_transition_bound_coPow2 :
    ∀ D L c : ℕ, ∃ N : ℕ, L + c * (zeroOneCount coPow2 N + 1) ^ D < N := by
  intro D L c
  obtain ⟨m, hm⟩ := exists_pow_lt D L c
  refine ⟨2 ^ m, lt_of_le_of_lt ?_ hm⟩
  have hcount := zeroOneCount_coPow2_le m
  have hp : (zeroOneCount coPow2 (2 ^ m) + 1) ^ D ≤ (m + 1) ^ D :=
    Nat.pow_le_pow_left (by omega) D
  have := Nat.mul_le_mul_left c hp
  omega

/-- The precise combination suggested by the preceding direct-transition lap is false:
the full periodic-window estimate and a polynomial inverse bound for ones do not, by
themselves, imply any polynomial inverse bound for literal `01` transitions. -/
@[blueprint (title := "Full periodic-window and polynomial odd-step bounds do not imply polynomial transition growth")]
theorem not_transition_polynomial_of_window_and_ones_polynomial :
    ¬ ∀ b : ℕ → Bool,
      (∃ D K : ℕ, ∀ u v ℓ : ℕ, 0 < v → v ≤ ℓ →
        (∀ k, u ≤ k → k + v < u + ℓ → b (k + v) = b k) →
        17 * (u + ℓ) ≤ 27 * D * (u + v) + K) →
      (∃ D L c : ℕ, ∀ N, N ≤ L + c * (ones b 0 N + 1) ^ D) →
      ∃ D L c : ℕ, ∀ N, N ≤ L + c * (zeroOneCount b N + 1) ^ D := by
  intro h
  obtain ⟨D, L, c, hc⟩ :=
    h coPow2 full_periodic_window_bound_coPow2 polynomial_ones_bound_coPow2
  obtain ⟨N, hN⟩ := no_polynomial_transition_bound_coPow2 D L c
  exact (not_le.mpr hN) (hc N)

end NormalNumbers.ConjugateDrift.CollatzTransitionCombination
