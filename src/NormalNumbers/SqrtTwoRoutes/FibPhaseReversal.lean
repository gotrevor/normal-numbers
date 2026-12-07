/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FibIntegerSum

/-!
# Phase reversal and adaptive suffix tables for the fibbinary sum

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", off-resonance sieve).

* `reverse_free`: reversing an arbitrary phase list preserves the free-boundary weighted count
  (independent sets of a path are closed under reversal).
* `table_bound`: any suffix table whose every entry is certified by its own split (or a directly
  bounded terminal mass) bounds the true suffix mass; split lengths may vary by suffix and state.
* `integer_both`: the minimum of a forward and a reverse table bound applies to
  `FibIntegerSum.coeff`.

**POSITIVE (kernel), exact.**  It proves the comparison rule behind the adaptive batch numerics;
the floating-point tables themselves are NOT certified.  OPEN: whether the adapted bound meets a
coverage budget at all scales.
-/

namespace NormalNumbers.SqrtTwoRoutes.FibPhaseReversal
open FibBlockBound Matrix

private def c : CM := !![1,1;1,0]
private theorem dual (u : ℝ) : step u * c = c * (step u).transpose := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,c,step]

/-- Reversing all phase weights preserves the weighted count of strings with free ends. -/
theorem reverse_free (l : List ℝ) :
    (l.map step).prod 0 0 + (l.map step).prod 0 1 =
    (l.reverse.map step).prod 0 0 + (l.reverse.map step).prod 0 1 := by
  have swap : (l.map step).prod * c = c * (l.reverse.map step).prod.transpose := by
    induction l with
    | nil => simp
    | cons u l ih =>
      simp only [List.map_cons,List.prod_cons,List.reverse_cons,List.map_append,List.map_nil,
        List.prod_append,List.prod_nil,mul_one,Matrix.transpose_mul]
      rw [Matrix.mul_assoc,ih,← Matrix.mul_assoc,dual,Matrix.mul_assoc]
  simpa [Matrix.mul_apply,Fin.sum_univ_two,c,Matrix.transpose_apply] using
    congrArg (fun (m : CM) => m 0 0) swap

noncomputable def mass (l : List ℝ) (i : Fin 2) : ℂ :=
  (l.map step).prod i 0 + (l.map step).prod i 1

private theorem prefix_bound (p t : List ℝ) (i : Fin 2) (u : Fin 2 → ℝ)
    (hu : ∀ j, ‖mass t j‖ ≤ u j) :
    ‖mass (p++t) i‖ ≤ ∑ j : Fin 2, ‖(p.map step).prod i j‖ * u j := by
  have eq : mass (p++t) i = ∑ j : Fin 2, (p.map step).prod i j * mass t j := by
    simp [mass,List.map_append,List.prod_append,Matrix.mul_apply,Fin.sum_univ_two]; ring
  rw [eq]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hu j) (norm_nonneg _)

/-- A table of upper bounds for both states. Each state may use its own split and hence
the minimum of candidate bounds. A terminal batch keeps the complex sum of its end states. -/
theorem table_bound (U : List ℝ → Fin 2 → ℝ) (l : List ℝ) (i : Fin 2)
    (table : ∀ t : List ℝ, t <:+ l → ∀ j : Fin 2,
      ‖mass t j‖ ≤ U t j ∨ ∃ p s : List ℝ, p ≠ [] ∧ t = p++s ∧
        ∑ a : Fin 2, ‖(p.map step).prod j a‖ * U s a ≤ U t j) :
    ‖mass l i‖ ≤ U l i := by
  suffices ∀ n (t : List ℝ), t.length = n → t <:+ l → ∀ j, ‖mass t j‖ ≤ U t j by
    exact this l.length l rfl ⟨[],rfl⟩ i
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t ht htl j
    rcases table t htl j with h | ⟨p,s,hp,rfl,hs⟩
    · exact h
    · have hlen : 0 < p.length := List.length_pos_iff.mpr hp
      have hlt : s.length < n := by rw [List.length_append] at ht; omega
      have hsl : s <:+ l := (show s <:+ p++s from ⟨p,rfl⟩).trans htl
      exact (prefix_bound p s j (U s) (ih s.length hlt s rfl hsl)).trans hs

/-- Either direction gives a valid bound for the same integer-indexed sum. -/
theorem integer_both (n : ℕ) (x f r : ℝ)
    (hf : ‖mass (FibIntegerSum.phases n x) 0‖ ≤ f)
    (hr : ‖mass (FibIntegerSum.phases n x).reverse 0‖ ≤ r) :
    ‖FibIntegerSum.coeff n 0 x‖ ≤ min f r := by
  rw [FibIntegerSum.coeff_eq]
  exact le_min hf (by rwa [reverse_free])

end NormalNumbers.SqrtTwoRoutes.FibPhaseReversal
