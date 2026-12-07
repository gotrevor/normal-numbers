/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjugateDrift.CollatzTransitionFloor
import Mathlib.Data.Nat.Log

/-!
# Linear run bounds alone do not give a power-law transition count

The known powers-of-two itinerary has a linear bound on every constant run, yet
its literal `01` count at `2^m` is at most `m+1`. Thus the direct transition-floor
argument cannot yield any polynomial inverse bound on the cutoff. This controls
only the constant-run premise; it is not a counterexample to the algebraic-orbit
statement (the original point is already proved transcendental).
-/

namespace NormalNumbers.ConjugateDrift.CollatzTransitionSharpness

open Finset
open NormalNumbers.ConjugateDrift.CollatzCarry
open NormalNumbers.ConjugateDrift.CollatzTransitionCarrier
open NormalNumbers.ConjugateDrift.CollatzTransitionFloor

/-- A power of two at least two is followed by a nonpower. -/
theorem pow2_successor_power_false (n : ℕ) (hn : 1 ≤ n) : pow2 (2 ^ n + 1) = false := by
  rw [← Bool.not_eq_true, pow2_iff]
  rintro ⟨i, hi⟩
  have htwo : 2 ≤ 2 ^ n := by simpa using Nat.pow_le_pow_right (by omega : 0 < 2) hn
  have hlt : 2 ^ n < 2 ^ i := by omega
  have hgt : 2 ^ i < 2 ^ (n + 1) := by rw [pow_succ]; omega
  have := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt
  have := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hgt
  omega

/-- Both bits occur by distance at most `u+5` from any start `u` in the sparse control. -/
theorem run_bound_pow2 : LinearRunBound pow2 1 5 := by
  intro u L hrun
  by_contra hL
  have hlow := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (u + 2)
  have hhigh := Nat.pow_log_le_self 2 (by omega : u + 2 ≠ 0)
  have hexp : 1 ≤ Nat.log 2 (u + 2) + 1 := by omega
  have htrue : pow2 (2 ^ (Nat.log 2 (u + 2) + 1)) = true :=
    (pow2_iff _).mpr ⟨_, rfl⟩
  have hfalse := pow2_successor_power_false _ hexp
  have hw : 2 ^ (Nat.log 2 (u + 2) + 1) ≤ 2 * (u + 2) := by
    rw [pow_succ]
    omega
  have he := (hrun (2 ^ (Nat.log 2 (u + 2) + 1)) (by omega) (by omega)).trans
    (hrun (2 ^ (Nat.log 2 (u + 2) + 1) + 1) (by omega) (by omega)).symm
  rw [htrue, hfalse] at he
  cases he

/-- Every rise ends at a distinct power of two, including the possible endpoint `2^m`. -/
theorem zeroOneCount_pow2_le (m : ℕ) : zeroOneCount pow2 (2 ^ m) ≤ m + 1 := by
  let s := ((range (2 ^ m)).filter (fun i => pow2 i = false ∧ pow2 (i + 1) = true))
  have hsub : s.image (fun k => k + 1) ⊆ (range (m + 1)).image (fun i => 2 ^ i) := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
    obtain ⟨hj, -, hb⟩ := mem_filter.mp hj
    obtain ⟨i, hi⟩ := (pow2_iff _).mp hb
    apply mem_image.mpr
    refine ⟨i, ?_, hi.symm⟩
    have hle : 2 ^ i ≤ 2 ^ m := by have := mem_range.mp hj; omega
    have := (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hle
    exact mem_range.mpr (by omega)
  have hinj : Set.InjOn (fun k : ℕ => k + 1) s := by
    intro i hi j hj he
    change i + 1 = j + 1 at he
    omega
  calc zeroOneCount pow2 (2 ^ m) = s.card := rfl
    _ = (s.image (fun k => k + 1)).card := (card_image_of_injOn hinj).symm
    _ ≤ ((range (m + 1)).image (fun i => 2 ^ i)).card := card_le_card hsub
    _ ≤ m + 1 := card_image_le.trans (by simp)

/-- No polynomial of the transition count controls the cutoff on this run-bounded sequence. -/
@[blueprint (title := "Linear constant-run bounds do not imply polynomial inverse transition bounds")]
theorem no_polynomial_transition_bound_pow2 :
    ∀ D L c : ℕ, ∃ N : ℕ, L + c * (zeroOneCount pow2 N + 1) ^ D < N := by
  intro D L c
  obtain ⟨m, hm⟩ := exists_pow_lt D L (c * 2 ^ D)
  refine ⟨2 ^ m, lt_of_le_of_lt ?_ hm⟩
  have hcount := zeroOneCount_pow2_le m
  have hp : (zeroOneCount pow2 (2 ^ m) + 1) ^ D ≤ (2 * (m + 1)) ^ D :=
    Nat.pow_le_pow_left (by omega) D
  have hmul := Nat.mul_le_mul_left c hp
  rw [mul_pow] at hmul
  nlinarith

/-- The control refutes exactly the uniform implication from linear run bounds to
polynomial inverse transition counts; it makes no claim about algebraic orbits. -/
theorem not_polynomial_transition_bound_of_linear_runs :
    ¬ ∀ b : ℕ → Bool, (∃ A C, LinearRunBound b A C) →
      ∃ D L c : ℕ, ∀ N, N ≤ L + c * (zeroOneCount b N + 1) ^ D := by
  intro h
  obtain ⟨D, L, c, hc⟩ := h pow2 ⟨1, 5, run_bound_pow2⟩
  obtain ⟨N, hN⟩ := no_polynomial_transition_bound_pow2 D L c
  exact (not_le.mpr hN) (hc N)

end NormalNumbers.ConjugateDrift.CollatzTransitionSharpness
