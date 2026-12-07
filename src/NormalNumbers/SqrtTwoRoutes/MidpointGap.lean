/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Midpoint bracket criterion for contracting one gap

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", off-resonance sieve).

`iff_bracket`: for a finite real support `X` containing `a ≤ b` with `b - a ≤ 2L`, every closed
length-`L` window inside `[a, b]` meets `X` (`Covered`) iff some `u, v ∈ X ∩ [a, b]` bracket the
midpoint `z = (a + b)/2` (`u ≤ z ≤ v`) with `v - u ≤ L` (one point in `[b - L, a + L]` suffices).

**POSITIVE (kernel), exact, local.**  It is the per-gap test behind fib_midpoint_menu, where one
high-bit translate fixes every long gap in nearly every tested row.  OPEN: supplying the brackets
uniformly in `n` (SelfTranslateContraction in FibSST).
-/

namespace NormalNumbers.SqrtTwoRoutes.MidpointGap
open Finset

/-- Every closed length-L interval contained in the old gap meets the refined support. -/
def Covered (X : Finset ℝ) (a b L : ℝ) : Prop :=
  ∀ t, a ≤ t → t+L ≤ b → ∃ x ∈ X, t ≤ x ∧ x ≤ t+L

/-- For a gap no longer than twice the target, a pair of witnesses at the midpoint
is an exact test. On the circle the wraparound gap is lifted to the real line first. -/
theorem iff_bracket (X : Finset ℝ) {a b L : ℝ} (ha : a ∈ X) (hb : b ∈ X)
    (hab : a ≤ b) (hlen : b-a ≤ 2*L) :
    Covered X a b L ↔ ∃ u ∈ X, ∃ v ∈ X, a ≤ u ∧ u ≤ (a+b)/2 ∧
      (a+b)/2 ≤ v ∧ v ≤ b ∧ v-u ≤ L := by
  classical
  let z := (a+b)/2
  have az : a ≤ z := by dsimp [z]; linarith
  have zb : z ≤ b := by dsimp [z]; linarith
  constructor
  · intro hit
    let left := X.filter fun x => x ≤ z
    let right := X.filter fun x => z ≤ x
    have al : a ∈ left := mem_filter.mpr ⟨ha,az⟩
    have br : b ∈ right := mem_filter.mpr ⟨hb,zb⟩
    let u := left.max' ⟨a,al⟩
    let v := right.min' ⟨b,br⟩
    have hu : u ∈ left := max'_mem _ _
    have hv : v ∈ right := min'_mem _ _
    have uhi := (mem_filter.mp hu).2
    have vlo := (mem_filter.mp hv).2
    have au : a ≤ u := le_max' _ _ al
    have vb : v ≤ b := min'_le _ _ br
    refine ⟨u,(mem_filter.mp hu).1,v,(mem_filter.mp hv).1,au,uhi,vlo,vb,?_⟩
    by_contra! large
    obtain ⟨x,hx,lo,hi⟩ := hit ((u+v-L)/2) (by linarith) (by linarith)
    by_cases h : x ≤ z
    · have xu : x ≤ u := le_max' _ _ (mem_filter.mpr ⟨hx,h⟩ : x ∈ left)
      linarith
    · have vx : v ≤ x := min'_le _ _ (mem_filter.mpr ⟨hx,le_of_not_ge h⟩ : x ∈ right)
      linarith
  · rintro ⟨u,hu,v,hv,au,uz,zv,vb,step⟩ t at0 at1
    by_cases h1 : t ≤ u
    · exact ⟨u,hu,h1,by linarith⟩
    by_cases h2 : t ≤ v
    · exact ⟨v,hv,h2,by linarith⟩
    · exact ⟨b,hb,by linarith,by linarith⟩

end NormalNumbers.SqrtTwoRoutes.MidpointGap
