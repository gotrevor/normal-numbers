/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.MultiPellHead

/-!
# Pell subset sums are separated (why the low remainder needs an arithmetic input)

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", multi-Pell family).

`sum_sep`: if the largest index on which `J` and `J'` differ is `d ≥ 1`, then
`|Σ_J px - Σ_{J'} px| ≥ px d - py d = py (d - 1)`: the larger side has `px d`, the other side
has at most `Σ_{i<d} px i = py d`.  So two numerators that differ at an index above `n + 1`
differ, as INTEGERS, by at least `py (n + 1)`, the scale of the cover's remainder `D ≍ py (n + 1)`:
no small archimedean repair exists.  This says nothing modulo `D`: the Pell recurrence is
invertible mod `D`, so arbitrarily late coins are `≡ 1` (and other residues) mod `D`, and adding one
shifts the residue by exactly that amount.  Such modular switches need not preserve
the legal head and may exceed a size budget, but they are not excluded here.

**POSITIVE (kernel), elementary.**
-/

namespace NormalNumbers.SqrtTwoRoutes.MultiPellSep

open Finset MultiPell MultiPellHead

theorem px_sub_py (d : ℕ) : px (d + 1) = py (d + 1) + py d := by
  rw [px_succ, py_succ]; ring

/-- One side has the top index `d`; the other only indices below `d`. -/
theorem sep_core (A B : Finset ℕ) (d : ℕ) (hd : d ∈ A) (hB : ∀ i ∈ B, i < d) :
    ∑ i ∈ B, px i + (px d - py d) ≤ ∑ i ∈ A, px i := by
  have h1 : ∑ i ∈ B, px i ≤ py d := by
    rw [← sum_range_px]
    exact sum_le_sum_of_subset fun i hi => mem_range.2 (hB i hi)
  have h2 : px d ≤ ∑ i ∈ A, px i := single_le_sum (fun _ _ => Nat.zero_le _) hd
  have h3 := MultiPellHead.py_le_px d
  omega

/-- **Separation of Pell subset sums.** -/
theorem sum_sep (J J' : Finset ℕ) (d : ℕ) (hd : d ∈ symmDiff J J')
    (hmax : ∀ i ∈ symmDiff J J', i ≤ d) :
    ((px d - py d : ℕ) : ℤ) ≤ |(∑ i ∈ J, (px i : ℤ)) - ∑ i ∈ J', (px i : ℤ)| := by
  classical
  have key : ∀ A B : Finset ℕ, d ∈ A \ B → (∀ i ∈ B \ A, i < d) →
      ((px d - py d : ℕ) : ℤ) ≤ (∑ i ∈ A, (px i : ℤ)) - ∑ i ∈ B, (px i : ℤ) := by
    intro A B hdA hBA
    have hc := sep_core (A \ B) (B \ A) d hdA hBA
    have eA := sum_sdiff (f := fun i => (px i : ℤ)) (inter_subset_left : A ∩ B ⊆ A)
    have eB := sum_sdiff (f := fun i => (px i : ℤ)) (inter_subset_right : A ∩ B ⊆ B)
    rw [sdiff_inter_self_left] at eA
    rw [sdiff_inter_self_right] at eB
    have hc' : ((∑ i ∈ B \ A, px i : ℕ) : ℤ) + ((px d - py d : ℕ) : ℤ) ≤
        ((∑ i ∈ A \ B, px i : ℕ) : ℤ) := by exact_mod_cast hc
    push_cast at hc'
    linarith
  rcases mem_symmDiff.1 hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := key J J' (mem_sdiff.2 ⟨h1, h2⟩) fun i hi => by
      have hle := hmax i (mem_symmDiff.2 (Or.inr (mem_sdiff.1 hi)))
      rcases lt_or_eq_of_le hle with h | rfl
      · exact h
      · exact absurd (mem_sdiff.1 hi).1 h2
    exact this.trans (le_abs_self _)
  · have := key J' J (mem_sdiff.2 ⟨h1, h2⟩) fun i hi => by
      have hle := hmax i (mem_symmDiff.2 (Or.inl (mem_sdiff.1 hi)))
      rcases lt_or_eq_of_le hle with h | rfl
      · exact h
      · exact absurd (mem_sdiff.1 hi).1 h2
    rw [abs_sub_comm]
    exact this.trans (le_abs_self _)

end NormalNumbers.SqrtTwoRoutes.MultiPellSep
