/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Architect
import NormalNumbers.ConjugateDrift.CollatzHeight
import NormalNumbers.ConjugateDrift.CollatzFiniteState

/-!
# Complexity of contracting `3x + 1` itineraries of algebraic irrationals

The Adamczewski-Bugeaud theorem (the base-`b` expansion of an algebraic irrational has factor
complexity `p(n) / n → ∞`) for the `3x + 1` itinerary, on the class where the height-aware rung
(`CollatzHeight.rational_of_contracting_stammer`) has the threshold of the shift.

* `LinearComplexity b C` : `b` has at most `C n` factors of length `n` for arbitrarily large `n`.
* `stammers_or_periodic_of_linearComplexity` : such a sequence is eventually periodic or stammers
  (`u + v ≤ C (ℓ - v)` for arbitrarily long `U V`).  Pigeonhole on the first `C n + 1` windows.
* `isRat_of_eventually_periodic` : an eventually periodic `3x + 1` itinerary belongs to a rational.
* `complexity_of_algebraic_blockCover` : **under Subspace + Ridout, the block-covered `3x + 1`
  itinerary of an irrational algebraic 2-adic integer has `p(n) > C n` for all large `n`, for
  every `C`.**
* `not_algebraic_of_blockCover_linearComplexity` : the same as an exclusion.

**Weight.**  Conditional on the two literature hypotheses.  Block-covered itineraries are not
normal, so this bounds from below the complexity of a class of sequences the dichotomy forbids
anyway; what it adds is that the forbidding is a theorem (under Subspace) at every linear
complexity level, not only for long initial repetitions.

**Attribution.**  Adamczewski-Bugeaud, *On the complexity of algebraic numbers I*, Ann. of Math.
165 (2007) for the base-`b` statement and the pigeonhole step; recalled, not re-read this lap.
-/

namespace NormalNumbers.ConjugateDrift.CollatzComplexity

open Function
open NormalNumbers.ConjugateDrift.CollatzBorel NormalNumbers.ConjugateDrift.CollatzStammer
  NormalNumbers.ConjugateDrift.CollatzSubspace NormalNumbers.ConjugateDrift.CollatzRational
  NormalNumbers.ConjugateDrift.CollatzContracting NormalNumbers.ConjugateDrift.CollatzHeight

/-- The factor of `b` of length `n` at position `i`. -/
def factor (b : ℕ → Bool) (n i : ℕ) : Fin n → Bool := fun j => b (i + j)

/-- At most `C n` factors of length `n`, for arbitrarily large `n`. -/
def LinearComplexity (b : ℕ → Bool) (C : ℕ) : Prop :=
  ∀ N, ∃ n, N ≤ n ∧ (Set.range (factor b n)).ncard ≤ C * n

/-- Pigeonhole: with at most `C n` factors, two of the first `C n + 1` windows coincide. -/
theorem exists_factor_eq (b : ℕ → Bool) (C n : ℕ)
    (h : (Set.range (factor b n)).ncard ≤ C * n) :
    ∃ i j, i < j ∧ j ≤ C * n ∧ factor b n i = factor b n j := by
  classical
  have hfin : (Set.range (factor b n)).Finite := Set.toFinite _
  have hcard : hfin.toFinset.card < (Finset.range (C * n + 1)).card := by
    rw [Finset.card_range, ← Set.ncard_eq_toFinset_card _ hfin]
    omega
  obtain ⟨x, hx, y, hy, hne, hxy⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
    (f := factor b n) (fun a _ => by simp)
  rw [Finset.mem_range] at hx hy
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact ⟨x, y, hlt, by omega, hxy⟩
  · exact ⟨y, x, hlt, by omega, hxy.symm⟩

/-- Two equal windows give a period. -/
theorem period_of_factor_eq (b : ℕ → Bool) (n i j : ℕ) (hij : i < j)
    (h : factor b n i = factor b n j) (k : ℕ) (h1 : i ≤ k) (h2 : k + (j - i) < i + (j - i + n)) :
    b (k + (j - i)) = b k := by
  have hr : k - i < n := by omega
  have := congrFun h ⟨k - i, hr⟩
  simp only [factor] at this
  rw [show k + (j - i) = j + (k - i) by omega, ← this, show i + (k - i) = k by omega]

/-- **Linear complexity gives periodicity or stammering.** -/
theorem stammers_or_periodic_of_linearComplexity (b : ℕ → Bool) (C : ℕ)
    (hC : LinearComplexity b C) :
    (∃ m p : ℕ, 0 < p ∧ ∀ k ≥ m, b (k + p) = b k) ∨
    (∀ N : ℕ, ∃ u v ℓ : ℕ, N ≤ u + v ∧ 0 < v ∧
      (∀ k, u ≤ k → k + v < u + ℓ → b (k + v) = b k) ∧ u + v ≤ C * (ℓ - v)) := by
  by_cases hst : ∀ N : ℕ, ∃ u v ℓ : ℕ, N ≤ u + v ∧ 0 < v ∧
      (∀ k, u ≤ k → k + v < u + ℓ → b (k + v) = b k) ∧ u + v ≤ C * (ℓ - v)
  · exact Or.inr hst
  · left
    push Not at hst
    obtain ⟨N₀, hN₀⟩ := hst
    -- every long window length has a coincidence `i < j < N₀`
    have hlab : ∀ N, ∃ s ∈ (Finset.range N₀ ×ˢ Finset.range N₀), ∃ n, N ≤ n ∧ s.1 < s.2 ∧
        ∀ k, s.1 ≤ k → k + (s.2 - s.1) < s.1 + (s.2 - s.1 + n) → b (k + (s.2 - s.1)) = b k := by
      intro N
      obtain ⟨n, hn, hcard⟩ := hC N
      obtain ⟨i, j, hij, hj, heq⟩ := exists_factor_eq b C n hcard
      have hper := period_of_factor_eq b n i j hij heq
      have hsmall : j < N₀ := by
        by_contra hcon
        push Not at hcon
        refine absurd (show i + (j - i) ≤ C * (j - i + n - (j - i)) by
          rw [Nat.add_sub_cancel_left]; omega)
          (not_le.2 (hN₀ i (j - i) (j - i + n) (by omega) (by omega) hper))
      exact ⟨(i, j), by simp; omega, n, hn, hij, hper⟩
    obtain ⟨⟨i, j⟩, -, hall⟩ := exists_forall_of_finset (Finset.range N₀ ×ˢ Finset.range N₀)
      (fun (s : ℕ × ℕ) (N : ℕ) => ∃ n, N ≤ n ∧ s.1 < s.2 ∧
        ∀ k, s.1 ≤ k → k + (s.2 - s.1) < s.1 + (s.2 - s.1 + n) → b (k + (s.2 - s.1)) = b k)
      (by
        rintro s N N' hNN' ⟨n, hn, rest⟩
        exact ⟨n, hNN'.trans hn, rest⟩)
      hlab
    obtain ⟨-, -, hij, -⟩ := hall 0
    simp only at hij
    refine ⟨i, j - i, by omega, fun k hk => ?_⟩
    obtain ⟨n, hn, -, hper⟩ := hall (k + 1)
    exact hper k hk (by simp only; omega)

/-- An eventually periodic `3x + 1` itinerary belongs to a rational 2-adic integer. -/
theorem isRat_of_eventually_periodic (o : ℕ → ℤ_[2]) (b : ℕ → Bool)
    (horb : IsOrbit (3 : ℤ_[2]) 1 o b) (m p : ℕ) (hp : 0 < p)
    (hper : ∀ k ≥ m, b (k + p) = b k) : IsRat (o 0) := by
  have horb' : IsOrbit ((3 : ℤ) : ℤ_[2]) ((1 : ℤ) : ℤ_[2]) o b := by simpa using horb
  have h1 : IsOrbit ((3 : ℤ) : ℤ_[2]) ((1 : ℤ) : ℤ_[2]) (fun k => o (m + k))
      (fun k => b (m + k)) := fun k => horb' (m + k)
  have h2 : IsOrbit ((3 : ℤ) : ℤ_[2]) ((1 : ℤ) : ℤ_[2]) (fun k => o (m + p + k))
      (fun k => b (m + k)) := by
    intro k
    have := horb' (m + p + k)
    rw [show m + p + k = m + k + p by omega, hper (m + k) (by omega)] at this
    show 2 * o (m + p + (k + 1)) = if b (m + k) then ((3 : ℤ) : ℤ_[2]) * o (m + p + k) +
      ((1 : ℤ) : ℤ_[2]) else o (m + p + k)
    rw [show m + p + (k + 1) = m + k + p + 1 by omega, show m + p + k = m + k + p by omega]
    exact this
  have heq : o m = o (m + p) := by
    simpa using CollatzFiniteState.itinerary_injective 3 1 (by decide) h1 h2
  have hinj : ¬ Injective o := fun hinj => by
    have := hinj heq
    omega
  exact rational_of_not_injective (R := ℤ_[2]) 3 1 (by decide) o b horb' hinj

/-- **Linear complexity is excluded on block-covered itineraries of algebraic irrationals**, under
the Subspace and Ridout hypotheses. -/
theorem isRat_of_blockCover_linearComplexity (hS : SubspaceTwoThree) (hR : RidoutTwoThree)
    (o : ℕ → ℤ_[2]) (b : ℕ → Bool) (horb : IsOrbit (3 : ℤ_[2]) 1 o b)
    (halg : IsAlgebraic ℤ (o 0)) (L : ℕ) (hcov : BlockCover b L) (C : ℕ)
    (hC : LinearComplexity b C) : IsRat (o 0) := by
  rcases stammers_or_periodic_of_linearComplexity b C hC with ⟨m, p, hp, hper⟩ | hst
  · exact isRat_of_eventually_periodic o b horb m p hp hper
  · rcases Nat.eq_zero_or_pos C with rfl | hCpos
    · obtain ⟨u, v, ℓ, hN, hv, -, hle⟩ := hst 1
      omega
    · exact rational_of_blockCover_stammer hS hR o b horb halg L hcov C hCpos hst

/-- **Conditional Adamczewski-Bugeaud for `3x + 1` on contracting itineraries.**  Under the
Subspace and Ridout hypotheses, the block-covered `3x + 1` itinerary of an irrational algebraic
2-adic integer has more than `C n` factors of length `n` for all large `n`, for every `C`. -/
@[blueprint (title := "Contracting 3x+1 itineraries of algebraic irrationals have superlinear complexity (under Subspace + Ridout)")]
theorem complexity_of_algebraic_blockCover (hS : SubspaceTwoThree) (hR : RidoutTwoThree)
    (o : ℕ → ℤ_[2]) (b : ℕ → Bool) (horb : IsOrbit (3 : ℤ_[2]) 1 o b)
    (halg : IsAlgebraic ℤ (o 0)) (hirr : ¬ IsRat (o 0)) (L : ℕ) (hcov : BlockCover b L) (C : ℕ) :
    ∃ N, ∀ n, N ≤ n → C * n < (Set.range (factor b n)).ncard := by
  by_contra hcon
  push Not at hcon
  exact hirr (isRat_of_blockCover_linearComplexity hS hR o b horb halg L hcov C hcon)

/-- The same as an exclusion: a block-covered, not eventually periodic itinerary of linear
complexity belongs to a transcendental 2-adic integer (under Subspace + Ridout). -/
theorem not_algebraic_of_blockCover_linearComplexity (hS : SubspaceTwoThree)
    (hR : RidoutTwoThree) (o : ℕ → ℤ_[2]) (b : ℕ → Bool) (horb : IsOrbit (3 : ℤ_[2]) 1 o b)
    (L : ℕ) (hcov : BlockCover b L) (C : ℕ) (hC : LinearComplexity b C)
    (hap : ¬ ∃ m p : ℕ, 0 < p ∧ ∀ k ≥ m, b (k + p) = b k) : ¬ IsAlgebraic ℤ (o 0) :=
  fun halg => not_isRat_of_blockCover o b horb L hcov hap
    (isRat_of_blockCover_linearComplexity hS hR o b horb halg L hcov C hC)

end NormalNumbers.ConjugateDrift.CollatzComplexity
