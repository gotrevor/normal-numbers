/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FibCover

/-!
# Three legal labels in arithmetic progression, never four

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", fibbinary cover).

* `naf`: every `d > 0` is `P - M` with `P`, `M`, `P + M` all fibbinary and `P + M ≤ 2d - 1`
  (the non-adjacent signed binary form; strong induction on `d mod 4`).
* `triple`: for every `d > 0` some `x` has `x`, `x + d`, `x + 2d` all fibbinary and
  `x + 2d < 4d` (take `x = 2M`; then `x + d = P + M`, `x + 2d = 2P`).
* `no_four`: no `x`, `d > 0` have `x`, `x + d`, `x + 2d`, `x + 3d` all fibbinary.  After the
  common `v₂(d)` low bits, the high parts `h + i d'` (`d'` odd) meet every residue mod 4,
  including binary `11`.

**POSITIVE (kernel), elementary.**  Three is the exact universal AP length for one block of legal
labels.  Use: a block holding a three-term AP of difference `d` is a ternary switch (one base-3
digit) instead of a binary one.  Scope: one block; NOT an optimality claim for approximate grids
or for other methods.
-/

namespace NormalNumbers.SqrtTwoRoutes.NafTriple

open FibCover

/-- Fibbinary as a predicate. -/
def Fib (F : ℕ) : Prop := F &&& (F >>> 1) = 0

theorem fib_zero : Fib 0 := by unfold Fib; decide

theorem fib_two_mul' {F : ℕ} (h : Fib F) : Fib (2 * F) := fib_two_mul F h

theorem fib_four_mul {F : ℕ} (h : Fib F) : Fib (4 * F) := by
  have := fib_two_mul' (fib_two_mul' h)
  rwa [← mul_assoc] at this

theorem fib_four_mul_one {F : ℕ} (h : Fib F) : Fib (4 * F + 1) := fib_four_mul_add_one F h

/-- **Non-adjacent form.**  `d = P - M` with `P`, `M`, `P + M` fibbinary and
`P + M ≤ 2d - 1`. -/
theorem naf (d : ℕ) (hd : 0 < d) :
    ∃ P M : ℕ, P = M + d ∧ Fib P ∧ Fib M ∧ Fib (P + M) ∧ P + M + 1 ≤ 2 * d := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    rcases (by omega : d = 1 ∨ d % 2 = 0 ∨ d % 4 = 1 ∧ 1 < d ∨ d % 4 = 3) with
      h1 | h2 | ⟨h4, h1'⟩ | h3
    · subst h1
      exact ⟨1, 0, rfl, by unfold Fib; decide, fib_zero, by unfold Fib; decide, by norm_num⟩
    · obtain ⟨P, M, hPM, hP, hM, hS, hb⟩ := ih (d / 2) (by omega) (by omega)
      refine ⟨2 * P, 2 * M, by omega, fib_two_mul' hP, fib_two_mul' hM, ?_, by omega⟩
      rw [← mul_add]; exact fib_two_mul' hS
    · obtain ⟨P, M, hPM, hP, hM, hS, hb⟩ := ih (d / 4) (by omega) (by omega)
      refine ⟨4 * P + 1, 4 * M, by omega, fib_four_mul_one hP, fib_four_mul hM, ?_, by omega⟩
      rw [show 4 * P + 1 + 4 * M = 4 * (P + M) + 1 by ring]; exact fib_four_mul_one hS
    · obtain ⟨P, M, hPM, hP, hM, hS, hb⟩ := ih (d / 4 + 1) (by omega) (by omega)
      refine ⟨4 * P, 4 * M + 1, by omega, fib_four_mul hP, fib_four_mul_one hM, ?_, by omega⟩
      rw [show 4 * P + (4 * M + 1) = 4 * (P + M) + 1 by ring]; exact fib_four_mul_one hS

/-- **Three legal labels in arithmetic progression** with any positive difference, all
below `4d`. -/
theorem triple (d : ℕ) (hd : 0 < d) :
    ∃ x : ℕ, Fib x ∧ Fib (x + d) ∧ Fib (x + 2 * d) ∧ x + 2 * d < 4 * d := by
  obtain ⟨P, M, hPM, hP, hM, hS, hb⟩ := naf d hd
  refine ⟨2 * M, fib_two_mul' hM, ?_, ?_, by omega⟩
  · rw [show 2 * M + d = P + M by omega]; exact hS
  · rw [show 2 * M + 2 * d = 2 * P by omega]; exact fib_two_mul' hP

/-- A fibbinary number never ends in binary `11`. -/
theorem fib_mod_four {z : ℕ} (h : Fib z) : z % 4 ≠ 3 := by
  intro h3
  have h0 : z.testBit 0 = true := by
    rw [Nat.testBit_zero]; simp; omega
  have h1 : z.testBit 1 = true := by
    rw [Nat.testBit_succ, Nat.testBit_zero]; simp; omega
  have := (fib_iff z).mp h 0 h0
  rw [h1] at this; exact absurd this (by simp)

/-- Shifting right keeps a number fibbinary. -/
theorem fib_div_two_pow {y : ℕ} (h : Fib y) (v : ℕ) : Fib (y / 2 ^ v) := by
  unfold Fib at h ⊢
  rw [fib_iff] at h ⊢
  intro i hi
  rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight] at hi ⊢
  have := h (v + i) hi
  rwa [show v + (i + 1) = v + i + 1 by omega]

/-- **No four legal labels in a nonconstant arithmetic progression.** -/
theorem no_four (x d : ℕ) (hd : 0 < d) :
    ¬ (Fib x ∧ Fib (x + d) ∧ Fib (x + 2 * d) ∧ Fib (x + 3 * d)) := by
  rintro ⟨h0, h1, h2, h3⟩
  obtain ⟨v, e, he, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hd.ne'
  have hv : 0 < 2 ^ v := by positivity
  have key (i : ℕ) (hi : Fib (x + i * (2 ^ v * e))) : (x / 2 ^ v + i * e) % 4 ≠ 3 := by
    have := fib_mod_four (fib_div_two_pow hi v)
    rwa [show x + i * (2 ^ v * e) = x + (i * e) * 2 ^ v by ring,
      Nat.add_mul_div_right _ _ hv] at this
  have k0 := key 0 (by simpa using h0)
  have k1 := key 1 (by simpa using h1)
  have k2 := key 2 h2
  have k3 := key 3 h3
  obtain ⟨e', rfl⟩ := he
  generalize x / 2 ^ v = c at k0 k1 k2 k3
  -- `omega` lacks dark shadows: split the residues by hand.
  rcases (by omega : e' % 2 = 0 ∨ e' % 2 = 1) with h | h <;>
  rcases (by omega : c % 4 = 0 ∨ c % 4 = 1 ∨ c % 4 = 2 ∨ c % 4 = 3) with h' | h' | h' | h' <;>
  omega

end NormalNumbers.SqrtTwoRoutes.NafTriple
