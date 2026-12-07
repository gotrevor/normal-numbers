/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib

/-!
# Resonant rays: no common root gives a uniform margin

Read `../../../MAZE.md` and `docs/sqrt-two-routes/pair-checker.md` (design and status).

At a resonant ray `s* = p/q` the top real terms of a pair-certificate form tie, and their sum is a
polynomial in `ρ = X^q / U^p` (the census in `experiments/`).  A single form fails there if that
tie polynomial has a positive root.  The sideways condition: the tie polynomials of *all* forms
available at `s*` have no **common** positive root.  Then a finite `ρ`-mesh of forms suffices, and
this file gives the quantitative core of that step: on a compact `ρ`-interval, no common root
forces a uniform positive lower bound on `Σ fᵢ(ρ)²`, hence on `max |fᵢ(ρ)|`.

Weight: an abstract compactness lemma, the margin a `(s, ρ)` cell checker would consume.  It
proves nothing about which spaces of tie polynomials occur.
-/

namespace NormalNumbers.SqrtTwoRoutes.PairResonantMesh

open Polynomial

/-- **No common root on `[a, b]` gives a uniform margin**: some `ε > 0` bounds `Σ fᵢ(ρ)²` below
on the whole interval. -/
theorem sumSq_margin {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) {a b : ℝ}
    (hno : ∀ ρ ∈ Set.Icc a b, ∃ i ∈ s, (f i).eval ρ ≠ 0) :
    ∃ ε > 0, ∀ ρ ∈ Set.Icc a b, ε ≤ ∑ i ∈ s, ((f i).eval ρ)^2 := by
  rcases (Set.Icc a b).eq_empty_or_nonempty with h | hne
  · exact ⟨1, one_pos, by simp [h]⟩
  have hc : Continuous fun ρ => ∑ i ∈ s, ((f i).eval ρ)^2 :=
    continuous_finsetSum _ fun i _ => ((f i).continuous).pow 2
  obtain ⟨ρ0, hρ0, hmin⟩ := isCompact_Icc.exists_isMinOn hne hc.continuousOn
  refine ⟨∑ i ∈ s, ((f i).eval ρ0)^2, ?_, fun ρ hρ => hmin hρ⟩
  obtain ⟨i, hi, hne0⟩ := hno ρ0 hρ0
  exact lt_of_lt_of_le (by positivity)
    (Finset.single_le_sum (f := fun i => ((f i).eval ρ0)^2) (fun j _ => sq_nonneg _) hi)

/-- The same margin for one witness: at every `ρ ∈ [a, b]` some form in the family has
`fᵢ(ρ)² ≥ ε / (#s + 1)`, so a mesh assigns each `ρ` a form with an explicit nonvanishing margin. -/
theorem witness_margin {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) {a b : ℝ}
    (hno : ∀ ρ ∈ Set.Icc a b, ∃ i ∈ s, (f i).eval ρ ≠ 0) :
    ∃ ε > 0, ∀ ρ ∈ Set.Icc a b, ∃ i ∈ s, ε ≤ ((f i).eval ρ)^2 := by
  obtain ⟨ε, hε, hb⟩ := sumSq_margin s f hno
  refine ⟨ε / (s.card + 1), by positivity, fun ρ hρ => ?_⟩
  obtain ⟨i0, hi0, _⟩ := hno ρ hρ
  have hs : s.Nonempty := ⟨i0, hi0⟩
  by_contra hall
  push Not at hall
  have hsum : ∑ i ∈ s, ((f i).eval ρ)^2 < ∑ _i ∈ s, ε / (s.card + 1) :=
    Finset.sum_lt_sum_of_nonempty hs fun i hi => hall i hi
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have hc : (s.card : ℝ) * (ε / (s.card + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  linarith [hb ρ hρ]

end NormalNumbers.SqrtTwoRoutes.PairResonantMesh
