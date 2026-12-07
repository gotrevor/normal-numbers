/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FibSST

/-!
# Density SST: contraction at a positive share of levels suffices

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", fibbinary cover).

`FibSST.SelfTranslateContraction` asks the self-translate step at EVERY level `n ≥ n0`.  The
supports are nested (`Zs θ n ⊆ Zs θ (n + 2)`), so a failed step costs nothing: the cover width
never grows.
* `StepAt θ λ n`: the single SST step at level `n` (SST is `∀ n ≥ n0, StepAt θ λ n`, `sst_iff`).
* `cover_density`: `CoverW θ (n0 + 2k) (λ ^ goodCount)`, where `goodCount` counts the levels
  `n0 + 2i`, `i < k`, at which the step holds.  No condition on `λ` and none on the bad levels.
* `fibCoverAt_of_goodSteps`: at `θ = 1/√2`, `0 ≤ λ ≤ 1`, `j ≤ goodCount` and
  `λ^j ≤ 2^-(m+5)` give `FibWitness.FibCoverAt (n0 + 2k) m`.  So for fixed `0 < λ < 1` and good
  levels of positive lower density `ρ` along ONE parity chain `n0 + 2i`, the bit length is still
  LINEAR in `m` (about `2 log(2^(m+5)) / (ρ log(1/λ))`).

**POSITIVE (kernel), exact reduction with a weaker hypothesis** (implied by SST; `sst_iff` is a
definitional equivalence, and no actual base is shown to separate the two).  Real step failures
(for `1/√2`, the full-level failure at `n = 13`) are now harmless if they are not almost all
levels.  Scope: SST failure at `n` means `2^(n+1) θ` lies in the bad set `B_n` of `Z_n`
(`FibBadShift.bad_eq`); `B_n` depends on `θ` itself, not only on its first `n` binary digits
(`θ = 1/4, 1/3` share a first digit but have different bad arcs at `n = 1`).  So the needed
input is a density statement for the doubling orbit of `θ` against the moving targets `B_n(θ)`,
with no head/tail independence.  OPEN.
-/

namespace NormalNumbers.SqrtTwoRoutes.FibDensitySST
open FibBadShift FibWitness FibSST

/-- The self-translate step at the single level `n`. -/
def StepAt (θ lam : ℝ) (n : ℕ) : Prop :=
  ∀ δ : ℝ, CoverW θ n δ →
    ∀ t, ¬ Misses (Zs θ n ∪ (fun b => b + 2 ^ (n + 1) * θ) '' Zs θ n) t (lam * δ)

theorem sst_iff (θ lam : ℝ) (n0 : ℕ) :
    SelfTranslateContraction θ lam n0 ↔ ∀ n ≥ n0, StepAt θ lam n := Iff.rfl

/-- A shorter arc misses whenever a longer one does. -/
theorem misses_len {X : Set ℝ} {t δ δ' : ℝ} (hδ : δ ≤ δ') (h : Misses X t δ') : Misses X t δ :=
  fun x hx k hk => h x hx k ⟨hk.1, by linarith [hk.2]⟩

theorem cover_len {θ : ℝ} {n : ℕ} {δ δ' : ℝ} (hδ : δ ≤ δ') (h : CoverW θ n δ) :
    CoverW θ n δ' :=
  fun t ht => h t (misses_len hδ ht)

/-- Nested supports: a cover at level `n` persists at level `n + 2`. -/
theorem cover_up {θ δ : ℝ} {n : ℕ} (h : CoverW θ n δ) : CoverW θ (n + 2) δ :=
  fun t ht => h t (misses_mono (Set.subset_union_left.trans (union_sub θ n)) ht)

open Classical in
/-- Number of good steps among the first `k` double-levels from `n0`. -/
noncomputable def goodCount (θ lam : ℝ) (n0 k : ℕ) : ℕ :=
  ((Finset.range k).filter (fun i => StepAt θ lam (n0 + 2 * i))).card

open Classical in
theorem goodCount_succ (θ lam : ℝ) (n0 k : ℕ) :
    goodCount θ lam n0 (k + 1) =
      goodCount θ lam n0 k + if StepAt θ lam (n0 + 2 * k) then 1 else 0 := by
  unfold goodCount
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

theorem cover_density (θ lam : ℝ) (n0 k : ℕ) :
    CoverW θ (n0 + 2 * k) (lam ^ goodCount θ lam n0 k) := by
  induction k with
  | zero => simpa [goodCount] using cover_one θ n0
  | succ k ih =>
    have e : n0 + 2 * (k + 1) = n0 + 2 * k + 2 := by ring
    rw [goodCount_succ, e]
    by_cases hg : StepAt θ lam (n0 + 2 * k)
    · rw [if_pos hg]
      intro t ht
      apply hg _ ih t
      rw [← pow_succ']
      exact misses_mono (union_sub θ (n0 + 2 * k)) ht
    · rw [if_neg hg, add_zero]
      exact cover_up ih

theorem fibCoverAt_of_goodSteps {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) {n0 k j m : ℕ}
    (hj : j ≤ goodCount (1 / √2) lam n0 k) (hm : lam ^ j ≤ 1 / 2 ^ (m + 5)) :
    FibCoverAt (n0 + 2 * k) m := by
  intro x
  have hc := cover_len (pow_le_pow_of_le_one h0 h1 hj) (cover_density (1 / √2) lam n0 k) x
  unfold Misses at hc
  push Not at hc
  obtain ⟨y, ⟨F, hF, hf, rfl⟩, i, h1, h2⟩ := hc
  have e : (F : ℝ) / √2 + i = F * (1 / √2) + i := by ring
  refine ⟨F, hF, hf, i, by rw [e]; exact h1, ?_⟩
  rw [e]; linarith

end NormalNumbers.SqrtTwoRoutes.FibDensitySST
