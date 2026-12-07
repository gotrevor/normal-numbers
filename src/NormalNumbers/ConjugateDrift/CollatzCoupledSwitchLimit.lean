/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjugateDrift.CollatzNewtonShadow
import NormalNumbers.ConjugateDrift.CollatzTransitionCombination

/-!
# The limit of the coupled switch bound

`CollatzNewtonShadow.coupled_switch` is one inequality per zero-to-one switch of a quadratic
`3x + 1` orbit:

`2^L · 2^(n+1) ≤ sc(q)² + |d| 9^{ones q} + sc(q) · 2^(n+1)`

for a zero-run `[q, n)` followed by a one-run `[n, n + L)`, `L + 1 ≤ n`.  Its right side is at
least `sc(q) · 2^(n+1)` and `sc(q) ≥ 2^j` for every odd step `j < q` (`pow_le_sc`).  So the
inequality holds as soon as the one-run is no longer than the position of the last odd step
before the zero-run: it allows one-runs that double.

Control (`coupled_switch_coPow2`): the itinerary `coPow2` (even exactly at the powers of two)
satisfies the inequality at every switch from time `4` on, for every radicand `d`.  It also
satisfies the full periodic-window estimate and the linear odd-step count, and has at most `m`
occurrences of `01` below `2^m`.  Hence (`not_transition_polynomial_of_coupled_switch`) the
coupled switch bound, the window estimate and the odd-step count together do not imply any
polynomial inverse bound on the `01` count.

This is a statement about what the inequality implies.  `coPow2` is not claimed to be the
itinerary of an algebraic point, and `CollatzTransitionFloor.InjectiveTransitionPolynomialBound`
is neither proved nor refuted.  The restriction `4 ≤ q` only removes three low switches whose
inequality depends on the size of `d`.
-/

namespace NormalNumbers.ConjugateDrift.CollatzCoupledSwitchLimit

open Function Finset
open NormalNumbers.ConjugateDrift.CollatzBorel
open NormalNumbers.ConjugateDrift.CollatzStammer
open NormalNumbers.ConjugateDrift.CollatzCarry
open NormalNumbers.ConjugateDrift.CollatzTransitionCarrier
open NormalNumbers.ConjugateDrift.CollatzTransitionCombination

theorem sc_le_succ (b : ℕ → Bool) (n : ℕ) : sc b n ≤ sc b (n + 1) := by
  simp only [sc]
  split_ifs
  · exact (Nat.le_mul_of_pos_left _ (by norm_num)).trans (Nat.le_add_right _ _)
  · exact le_rfl

theorem sc_mono (b : ℕ → Bool) : Monotone (sc b) := monotone_nat_of_le_succ (sc_le_succ b)

/-- Every odd step `j < q` contributes at least `2^j` to `sc b q`. -/
theorem pow_le_sc (b : ℕ → Bool) {j q : ℕ} (hj : j < q) (hb : b j = true) : 2 ^ j ≤ sc b q := by
  have h1 : 2 ^ j ≤ sc b (j + 1) := by
    simp only [sc, hb, if_true]
    exact Nat.le_add_left _ _
  exact h1.trans (sc_mono b hj)

/-- In `coPow2` a one-run starting just after `2^i` ends before `2^(i+1)`. -/
theorem run_le_of_pow (i L : ℕ)
    (hrun : ∀ k, 2 ^ i + 1 ≤ k → k < 2 ^ i + 1 + L → coPow2 k = true) : L + 1 ≤ 2 ^ i := by
  by_contra h
  rw [not_le] at h
  have hpos : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have hk := hrun (2 ^ (i + 1)) (by rw [pow_succ]; omega) (by rw [pow_succ]; omega)
  have hp : pow2 (2 ^ (i + 1)) = true := (pow2_iff _).mpr ⟨i + 1, rfl⟩
  simp [coPow2, hp] at hk

/-- On `coPow2`, a one-run after a zero-run starting at `q ≥ 4` is short enough for the coupled
switch inequality: `2^L ≤ sc(q)`. -/
theorem pow_le_sc_coPow2 (q n L : ℕ) (hq4 : 4 ≤ q) (hq : q ≤ n)
    (hz : ∀ i, q ≤ i → i < n → coPow2 i = false)
    (hrun : ∀ i, n ≤ i → i < n + L → coPow2 i = true) (hL : L + 1 ≤ n) :
    2 ^ L ≤ sc coPow2 q := by
  have hpair : coPow2 (q - 2) = true ∨ coPow2 (q - 1) = true := by
    have := coPow2_pair (n := q - 2) (by omega)
    rwa [show q - 2 + 1 = q - 1 by omega] at this
  rcases Nat.eq_or_lt_of_le hq with rfl | hqn
  · by_cases h1 : coPow2 (q - 1) = true
    · exact (Nat.pow_le_pow_right (by norm_num) (by omega)).trans
        (pow_le_sc coPow2 (by omega) h1)
    · have hp : pow2 (q - 1) = true := by simpa [coPow2] using h1
      obtain ⟨i, hi⟩ := (pow2_iff _).mp hp
      have h2 : coPow2 (q - 2) = true := hpair.resolve_right h1
      have hLle : L + 1 ≤ 2 ^ i :=
        run_le_of_pow i L (fun k hk1 hk2 => hrun k (by omega) (by omega))
      exact (Nat.pow_le_pow_right (by norm_num) (by omega)).trans
        (pow_le_sc coPow2 (by omega) h2)
  · have hbq := hz q le_rfl hqn
    have hp : pow2 q = true := by simpa [coPow2] using hbq
    obtain ⟨i, hi⟩ := (pow2_iff _).mp hp
    have hn : n = q + 1 := by
      by_contra hne
      have hb1 := hz (q + 1) (by omega) (by omega)
      have hp1 : pow2 (q + 1) = true := by simpa [coPow2] using hb1
      exact pow2_not_consecutive (by omega) hp hp1
    have h1 : coPow2 (q - 1) = true := by
      by_contra hc
      have hp0 : pow2 (q - 1) = true := by simpa [coPow2] using hc
      exact pow2_not_consecutive (n := q - 1) (by omega) hp0
        (by rwa [show q - 1 + 1 = q by omega])
    have hLle : L + 1 ≤ 2 ^ i :=
      run_le_of_pow i L (fun k hk1 hk2 => hrun k (by omega) (by omega))
    exact (Nat.pow_le_pow_right (by norm_num) (by omega)).trans
      (pow_le_sc coPow2 (by omega) h1)

/-- **Control.**  `coPow2` satisfies the conclusion of `CollatzNewtonShadow.coupled_switch` at
every switch from time `4` on, for every radicand. -/
@[blueprint (title := "The sparse-zero control coPow2 satisfies the coupled switch inequality at every switch from time 4")]
theorem coupled_switch_coPow2 (d : ℤ) (q n L : ℕ) (hq4 : 4 ≤ q) (hq : q ≤ n)
    (hz : ∀ i, q ≤ i → i < n → coPow2 i = false)
    (hrun : ∀ i, n ≤ i → i < n + L → coPow2 i = true) (hL : L + 1 ≤ n) :
    (2 : ℤ) ^ L * 2 ^ (n + 1) ≤
      (sc coPow2 q : ℤ) ^ 2 + |d| * 9 ^ ones coPow2 0 q + sc coPow2 q * 2 ^ (n + 1) := by
  have h := pow_le_sc_coPow2 q n L hq4 hq hz hrun hL
  have h' : (2 : ℤ) ^ L ≤ (sc coPow2 q : ℤ) := by exact_mod_cast h
  have h1 : (0 : ℤ) ≤ (sc coPow2 q : ℤ) ^ 2 := sq_nonneg _
  have h2 : (0 : ℤ) ≤ |d| * 9 ^ ones coPow2 0 q := by positivity
  have h3 : (2 : ℤ) ^ L * 2 ^ (n + 1) ≤ sc coPow2 q * 2 ^ (n + 1) :=
    mul_le_mul_of_nonneg_right h' (by positivity)
  linarith

/-- **The coupled switch bound does not give a polynomial transition count**, even together
with the full periodic-window estimate and a polynomial inverse bound for the odd steps. -/
@[blueprint (title := "Coupled switch bound plus window and odd-step estimates do not imply polynomial transition growth")]
theorem not_transition_polynomial_of_coupled_switch :
    ¬ ∀ b : ℕ → Bool,
      (∀ (d : ℤ) (q n L : ℕ), 4 ≤ q → q ≤ n →
        (∀ i, q ≤ i → i < n → b i = false) →
        (∀ i, n ≤ i → i < n + L → b i = true) → L + 1 ≤ n →
        (2 : ℤ) ^ L * 2 ^ (n + 1) ≤
          (sc b q : ℤ) ^ 2 + |d| * 9 ^ ones b 0 q + sc b q * 2 ^ (n + 1)) →
      (∃ D K : ℕ, ∀ u v ℓ : ℕ, 0 < v → v ≤ ℓ →
        (∀ k, u ≤ k → k + v < u + ℓ → b (k + v) = b k) →
        17 * (u + ℓ) ≤ 27 * D * (u + v) + K) →
      (∃ D L c : ℕ, ∀ N, N ≤ L + c * (ones b 0 N + 1) ^ D) →
      ∃ D L c : ℕ, ∀ N, N ≤ L + c * (zeroOneCount b N + 1) ^ D := by
  intro h
  obtain ⟨D, L, c, hc⟩ := h coPow2 (fun d q n L => coupled_switch_coPow2 d q n L)
    full_periodic_window_bound_coPow2 polynomial_ones_bound_coPow2
  obtain ⟨N, hN⟩ := no_polynomial_transition_bound_coPow2 D L c
  exact absurd (hc N) (not_le.mpr hN)

end NormalNumbers.ConjugateDrift.CollatzCoupledSwitchLimit
