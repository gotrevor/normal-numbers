/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.BinRefine

/-!
# Exact doubling of sliding-interval counts

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", off-resonance sieve).
`slide r t w`: the number of `S ⊆ range r` whose phase `F_S/√2` lies in `[t, t + w)` mod `1`
(integer lifts).  `P_(r+1) = P_r ⊔ (P_r + 4^r/√2)` gives, for EVERY real `t, w`,

* `slide_double`: `N_(r+1)(t, w) = N_r(t, w) + N_r(t - 4^r/√2, w)`, the actual irrational shift,
  with no grid alignment (`BinRefine` handles the fixed-bin refinement; this is the doubling half
  that has no fixed-bin analogue).

**POSITIVE (kernel), exact, unconditional.**  With `g = N - 2^r w`, integrating `g^4` over the
period gives the exact shift expansion `2∫g⁴ + 4∫g³(g(·-a) + g(·+a)) + 6∫g²g(·-a)²` (paper; the
integral step is not formalized here).  The `√2`-specific correlation input stays open.
-/

namespace NormalNumbers.SqrtTwoRoutes.SlidingDouble

open Finset

/-- Phase of `S` lies in `[t, t + w)` modulo `1`. -/
def InWin (S : Finset ℕ) (t w : ℝ) : Prop :=
  ∃ n : ℤ, t ≤ (PrimeAvgDecay.Fv S : ℝ) / √2 + n ∧ (PrimeAvgDecay.Fv S : ℝ) / √2 + n < t + w

open Classical in
/-- Sliding-interval count of the Cantor phases. -/
noncomputable def slide (r : ℕ) (t w : ℝ) : ℕ :=
  ((range r).powerset.filter fun S => InWin S t w).card

theorem inWin_insert (r : ℕ) (S : Finset ℕ) (hS : r ∉ S) (t w : ℝ) :
    InWin (insert r S) t w ↔ InWin S (t - ((4 ^ r : ℕ) : ℝ) / √2) w := by
  have hF : (PrimeAvgDecay.Fv (insert r S) : ℝ) = (4 ^ r : ℕ) + PrimeAvgDecay.Fv S := by
    simp [PrimeAvgDecay.Fv, sum_insert hS]
  unfold InWin
  rw [hF]
  constructor
  · rintro ⟨n, h1, h2⟩
    refine ⟨n, ?_, ?_⟩ <;> [rw [add_div] at h1; rw [add_div] at h2] <;> linarith
  · rintro ⟨n, h1, h2⟩
    refine ⟨n, ?_, ?_⟩ <;> rw [add_div] <;> linarith

open Classical in
/-- **Exact doubling** of sliding counts, at the real shift `4^r/√2`. -/
theorem slide_double (r : ℕ) (t w : ℝ) :
    slide (r + 1) t w = slide r t w + slide r (t - ((4 ^ r : ℕ) : ℝ) / √2) w := by
  unfold slide
  rw [range_add_one, powerset_insert, filter_union]
  have hnot : r ∉ range r := by simp
  have hdisj : Disjoint ((range r).powerset.filter fun S => InWin S t w)
      (((range r).powerset.image (insert r)).filter fun S => InWin S t w) := by
    rw [disjoint_left]
    intro S h1 h2
    have hs1 := mem_powerset.mp (mem_filter.mp h1).1
    obtain ⟨T, _, hT⟩ := mem_image.mp (mem_filter.mp h2).1
    have : r ∈ S := hT ▸ mem_insert_self r T
    exact hnot (hs1 this)
  rw [card_union_of_disjoint hdisj, filter_image]
  congr 1
  have hinj : Set.InjOn (insert r)
      (((range r).powerset.filter fun S => InWin (insert r S) t w) : Set (Finset ℕ)) := by
    intro A hA B hB hAB
    have hA' : r ∉ A := fun h => hnot (mem_powerset.mp (mem_filter.mp hA).1 h)
    have hB' : r ∉ B := fun h => hnot (mem_powerset.mp (mem_filter.mp hB).1 h)
    simpa [hA', hB'] using congrArg (fun X => X.erase r) hAB
  rw [card_image_of_injOn hinj]
  congr 1
  refine filter_congr fun S hS => ?_
  have hS' : r ∉ S := fun h => hnot (mem_powerset.mp hS h)
  exact inWin_insert r S hS' t w

end NormalNumbers.SqrtTwoRoutes.SlidingDouble
