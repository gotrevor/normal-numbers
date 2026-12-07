/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib

/-!
# Avoiding spoiled prefixes: finite counting plus compactness of Cantor space

Infinite binary paths are `f : ℕ → Bool`, and `pre f d` is the length-`d` prefix of `f`.
Countably many events are given: event `i` spoils a finite set `S i` of prefixes, all of length
`d i`.  If every finite partial sum of the spoiled weights `card (S i) / 2 ^ d i` is below `1`,
then some infinite path avoids every spoiled prefix.

* `card_bad_le`: among strings `Fin D → Bool`, at most `card s * 2 ^ (D - n)` have their
  length-`n` prefix in `s` (for `n ≤ D`).
* `exists_path_avoiding_finite`: the finite version, by a double count over
  `Finset.univ : Finset (Fin D → Bool)`.
* `isClosed_good`: the set of paths avoiding the first `I` events is closed in `ℕ → Bool`.
* `exists_path_avoiding`: the infinite version, by Cantor's intersection theorem in the compact
  space `ℕ → Bool`.

The engine is generic: nothing here depends on the arithmetic application.
-/

namespace NormalNumbers.SqrtTwoRoutes.PathCounting

open Finset

/-- The length-`d` prefix of an infinite binary path. -/
def pre (f : ℕ → Bool) (d : ℕ) : List Bool := List.ofFn (fun k : Fin d => f k)

/-- Extend a finite string `Fin D → Bool` to an infinite path by `false`. -/
def extend {D : ℕ} (g : Fin D → Bool) : ℕ → Bool :=
  fun n => if h : n < D then g ⟨n, h⟩ else false

lemma extend_of_lt {D : ℕ} (g : Fin D → Bool) {n : ℕ} (h : n < D) :
    extend g n = g ⟨n, h⟩ := by
  simp [extend, h]

/-- Strings of length `D` with a prescribed length-`n` prefix number at most `2 ^ (D - n)`. -/
lemma card_fiber_le (D n : ℕ) (hn : n ≤ D) (w : List Bool) :
    (univ.filter (fun g : Fin D → Bool => pre (extend g) n = w)).card ≤ 2 ^ (D - n) := by
  have key : (univ.filter (fun g : Fin D → Bool => pre (extend g) n = w)).card
      ≤ (univ : Finset (Fin (D - n) → Bool)).card := by
    refine Finset.card_le_card_of_injOn (fun g j => g ⟨n + j, by omega⟩)
      (fun _ _ => mem_univ _) ?_
    intro g₁ hg₁ g₂ hg₂ heq
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hg₁ hg₂
    funext ⟨k, hkD⟩
    by_cases hk : k < n
    · have h := hg₁.trans hg₂.symm
      unfold pre at h
      have := congrFun (List.ofFn_injective h) ⟨k, hk⟩
      simpa [extend_of_lt _ hkD] using this
    · have := congrFun heq ⟨k - n, by omega⟩
      have e : n + (k - n) = k := by omega
      simpa only [e] using this
  simpa using key

/-- Strings of length `D` whose length-`n` prefix lies in `s` number at most
`card s * 2 ^ (D - n)`. -/
lemma card_bad_le (D n : ℕ) (hn : n ≤ D) (s : Finset (List Bool)) :
    (univ.filter (fun g : Fin D → Bool => pre (extend g) n ∈ s)).card
      ≤ s.card * 2 ^ (D - n) := by
  calc _ ≤ (s.biUnion fun w =>
          univ.filter (fun g : Fin D → Bool => pre (extend g) n = w)).card := by
        apply card_le_card
        intro g hg
        simp only [mem_filter, mem_univ, true_and] at hg
        simp only [mem_biUnion, mem_filter, mem_univ, true_and]
        exact ⟨_, hg, rfl⟩
    _ ≤ ∑ w ∈ s, (univ.filter (fun g : Fin D → Bool => pre (extend g) n = w)).card :=
        card_biUnion_le
    _ ≤ ∑ _w ∈ s, 2 ^ (D - n) := sum_le_sum fun w _ => card_fiber_le D n hn w
    _ = s.card * 2 ^ (D - n) := by simp

/-- Finite version: if the first `I` spoiled weights sum to less than `1`, some path avoids the
first `I` events. -/
theorem exists_path_avoiding_finite (d : ℕ → ℕ) (S : ℕ → Finset (List Bool)) (I : ℕ)
    (hsum : ∑ i ∈ range I, ((S i).card : ℝ) / 2 ^ d i < 1) :
    ∃ f : ℕ → Bool, ∀ i < I, pre f (d i) ∉ S i := by
  set D := (range I).sup d
  have hD : ∀ i < I, d i ≤ D := fun i hi => le_sup (f := d) (mem_range.2 hi)
  set B := (range I).biUnion fun i =>
    univ.filter (fun g : Fin D → Bool => pre (extend g) (d i) ∈ S i) with hBdef
  have hB : (B.card : ℝ) < 2 ^ D := by
    calc (B.card : ℝ) ≤ ∑ i ∈ range I, ((S i).card : ℝ) * 2 ^ (D - d i) := by
          have h1 := card_biUnion_le (s := range I) (t := fun i =>
            univ.filter (fun g : Fin D → Bool => pre (extend g) (d i) ∈ S i))
          have h2 : ∑ i ∈ range I,
              (univ.filter (fun g : Fin D → Bool => pre (extend g) (d i) ∈ S i)).card
                ≤ ∑ i ∈ range I, (S i).card * 2 ^ (D - d i) :=
            sum_le_sum fun i hi => card_bad_le D (d i) (hD i (mem_range.1 hi)) (S i)
          exact_mod_cast h1.trans h2
      _ = 2 ^ D * ∑ i ∈ range I, ((S i).card : ℝ) / 2 ^ d i := by
          rw [mul_sum]
          refine sum_congr rfl fun i hi => ?_
          rw [pow_sub₀ _ two_ne_zero (hD i (mem_range.1 hi))]
          field_simp
      _ < 2 ^ D * 1 := by gcongr
      _ = 2 ^ D := mul_one _
  have hne : B ≠ univ := by
    intro h
    have : (B.card : ℝ) = 2 ^ D := by rw [h, card_univ]; simp
    linarith
  obtain ⟨g, hg⟩ : ∃ g, g ∉ B := by
    by_contra h
    push Not at h
    exact hne (eq_univ_of_forall h)
  refine ⟨extend g, fun i hi hmem => hg ?_⟩
  simp only [hBdef, mem_biUnion, mem_filter, mem_univ, true_and, mem_range]
  exact ⟨i, hi, hmem⟩

/-- Paths avoiding the first `I` events. -/
def good (d : ℕ → ℕ) (S : ℕ → Finset (List Bool)) (I : ℕ) : Set (ℕ → Bool) :=
  ⋂ i, ⋂ (_ : i < I), {f | pre f (d i) ∉ S i}

lemma mem_good {d : ℕ → ℕ} {S : ℕ → Finset (List Bool)} {I : ℕ} {f : ℕ → Bool} :
    f ∈ good d S I ↔ ∀ i < I, pre f (d i) ∉ S i := by
  simp [good]

/-- Avoiding a set of length-`n` prefixes is a closed condition (it depends on finitely many
coordinates). -/
lemma isClosed_avoid (n : ℕ) (s : Finset (List Bool)) :
    IsClosed {f : ℕ → Bool | pre f n ∉ s} := by
  have hc : Continuous (fun f : ℕ → Bool => fun k : Fin n => f k) :=
    continuous_pi fun k => continuous_apply _
  exact (isClosed_discrete {g : Fin n → Bool | List.ofFn g ∉ s}).preimage hc

lemma isClosed_good (d : ℕ → ℕ) (S : ℕ → Finset (List Bool)) (I : ℕ) :
    IsClosed (good d S I) :=
  isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_avoid (d i) (S i)

/-- **Path avoidance.**  If every finite partial sum of the spoiled weights
`card (S i) / 2 ^ d i` is below `1`, some infinite binary path avoids every spoiled prefix.

The length hypothesis `_hlen` is not used: a word of the wrong length can never equal
`pre f (d i)`, so it only inflates the weight.  It is kept to match the intended interface. -/
theorem exists_path_avoiding (d : ℕ → ℕ) (S : ℕ → Finset (List Bool))
    (_hlen : ∀ i, ∀ w ∈ S i, w.length = d i)
    (hsum : ∀ I, ∑ i ∈ Finset.range I, ((S i).card : ℝ) / 2 ^ d i < 1) :
    ∃ f : ℕ → Bool, ∀ i, pre f (d i) ∉ S i := by
  have hne : (⋂ I, good d S I).Nonempty := by
    refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (good d S)
      (fun I f hf => mem_good.2 fun i hi => mem_good.1 hf i (by omega))
      (fun I => ?_) (isClosed_good d S 0).isCompact (isClosed_good d S)
    obtain ⟨f, hf⟩ := exists_path_avoiding_finite d S I (hsum I)
    exact ⟨f, mem_good.2 hf⟩
  obtain ⟨f, hf⟩ := hne
  exact ⟨f, fun i => mem_good.1 (Set.mem_iInter.1 hf (i + 1)) i (by omega)⟩

end NormalNumbers.SqrtTwoRoutes.PathCounting
