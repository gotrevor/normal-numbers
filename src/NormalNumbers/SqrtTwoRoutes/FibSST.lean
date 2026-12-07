/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FibBadShift
import NormalNumbers.SqrtTwoRoutes.FibWitness
import NormalNumbers.SqrtTwoRoutes.FibCover

/-!
# Single self-translate contraction gives linear-length fibbinary covers

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", off-resonance sieve).

`Zs θ n = {F θ : F < 2^n no-11}` and `CoverW θ n δ`: every closed arc of length `δ` (mod 1)
meets `Zs θ n` (equivalently, max gap `≤ δ`).
* `fib_high`: a no-11 `F < 2^n` stays no-11 after setting bit `n + 1`, so
  `Zs θ n ∪ (Zs θ n + 2^(n+1) θ) ⊆ Zs θ (n + 2)` (`union_sub`).
* `SelfTranslateContraction θ λ n0` (named OPEN hypothesis): for `n ≥ n0`, whenever `Zs θ n`
  covers at `δ`, the single translate union covers at `λ δ`.  By `FibBadShift.bad_eq` its failure
  at `n` means `2^(n+1) θ ∈ E_L(Z_n) - E_L(Z_n)`.
* `cover_iter`: SST gives `CoverW θ (n0 + 2k) (λ^k)` (the base case `δ = 1` is free).
* `fibCoverAt_of_sst`: at `θ = 1/√2`, `λ^k ≤ 2^-(m+5)` gives `FibWitness.FibCoverAt (n0 + 2k) m`:
  bit length LINEAR in `m`.

**POSITIVE (kernel), exact reduction.**  Numerically (fib_sst, n = 10..29) `1/√2` satisfies the
step with `λ = 0.78` at every tested `n` (median 0.55); `1/√3`, the golden conjugate and a random
real behave alike, sparse fails (0.997 at n = 15).  OPEN: SST itself, for any `λ < 1`.
-/

namespace NormalNumbers.SqrtTwoRoutes.FibSST
open FibBadShift FibWitness

/-- Fibbinary phases below `2^n`. -/
def Zs (θ : ℝ) (n : ℕ) : Set ℝ := {y | ∃ F : ℕ, F < 2 ^ n ∧ Fib F ∧ y = F * θ}

/-- Every closed arc of length `δ` meets `Zs θ n` mod 1. -/
def CoverW (θ : ℝ) (n : ℕ) (δ : ℝ) : Prop := ∀ t, ¬ Misses (Zs θ n) t δ

theorem fib_high {n F : ℕ} (hF : F < 2 ^ n) (hf : Fib F) : Fib (2 ^ (n + 1) + F) := by
  unfold Fib at *
  rw [FibCover.fib_iff] at hf ⊢
  have hlt : 2 ^ (n + 1) + F < 2 ^ (n + 2) := by rw [pow_succ 2 (n + 1)]; omega
  intro i hi
  rcases lt_trichotomy (i + 1) (n + 1) with h | h | h
  · rw [Nat.testBit_two_pow_add_gt (by omega)] at hi ⊢
    exact hf i hi
  · have hin : i = n := by omega
    subst hin
    rw [Nat.testBit_two_pow_add_gt (by omega), Nat.testBit_eq_false_of_lt hF] at hi
    exact absurd hi (by simp)
  · exact Nat.testBit_eq_false_of_lt
      (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (by omega)))

theorem union_sub (θ : ℝ) (n : ℕ) :
    Zs θ n ∪ (fun b => b + 2 ^ (n + 1) * θ) '' Zs θ n ⊆ Zs θ (n + 2) := by
  rintro y (⟨F, hF, hf, rfl⟩ | ⟨_, ⟨F, hF, hf, rfl⟩, rfl⟩)
  · exact ⟨F, lt_of_lt_of_le hF (Nat.pow_le_pow_right (by norm_num) (by omega)), hf, rfl⟩
  · refine ⟨2 ^ (n + 1) + F, by rw [pow_succ 2 (n + 1)]; omega, fib_high hF hf, ?_⟩
    push_cast; ring

theorem misses_mono {X Y : Set ℝ} (hXY : X ⊆ Y) {t L : ℝ} (h : Misses Y t L) : Misses X t L :=
  fun x hx k hk => h x (hXY hx) k hk

/-- **Single self-translate contraction** (named OPEN). -/
def SelfTranslateContraction (θ lam : ℝ) (n0 : ℕ) : Prop :=
  ∀ n ≥ n0, ∀ δ : ℝ, CoverW θ n δ →
    ∀ t, ¬ Misses (Zs θ n ∪ (fun b => b + 2 ^ (n + 1) * θ) '' Zs θ n) t (lam * δ)

theorem cover_one (θ : ℝ) (n : ℕ) : CoverW θ n 1 := by
  intro t h
  apply h 0 ⟨0, by positivity, by simp [Fib], by simp⟩ ⌈t⌉
  constructor
  · simpa using Int.le_ceil t
  · have := Int.ceil_lt_add_one t; simp; linarith

theorem cover_iter {θ lam : ℝ} {n0 : ℕ} (h : SelfTranslateContraction θ lam n0) (k : ℕ) :
    CoverW θ (n0 + 2 * k) (lam ^ k) := by
  induction k with
  | zero => simpa using cover_one θ n0
  | succ k ih =>
    intro t ht
    have hs := h (n0 + 2 * k) (by omega) _ ih t
    have e : n0 + 2 * (k + 1) = n0 + 2 * k + 2 := by ring
    rw [e] at ht
    apply hs
    rw [← pow_succ']
    exact misses_mono (union_sub θ (n0 + 2 * k)) ht

/-- **Linear-length covers at `1/√2` from SST.** -/
theorem fibCoverAt_of_sst {lam : ℝ} {n0 : ℕ}
    (h : SelfTranslateContraction (1 / √2) lam n0) {k m : ℕ}
    (hk : lam ^ k ≤ 1 / 2 ^ (m + 5)) : FibCoverAt (n0 + 2 * k) m := by
  intro x
  have hc := cover_iter h k x
  unfold Misses at hc
  push Not at hc
  obtain ⟨y, ⟨F, hF, hf, rfl⟩, j, h1, h2⟩ := hc
  have e : (F : ℝ) / √2 + j = F * (1 / √2) + j := by ring
  refine ⟨F, hF, hf, j, by rw [e]; exact h1, ?_⟩
  rw [e]; linarith

end NormalNumbers.SqrtTwoRoutes.FibSST
