/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FourRun
import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# The four-run cover at the golden ratio (phase abstraction)

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", fibbinary cover).

The four-run assembly (`FourRun`) runs at any phase denominator `σ > 0` whose near-integers
obey the quadratic-norm bound `BadEvent.NormLower σ`.  This file supplies the golden-ratio
instance.

* `normLower_gold`: `|X/φ - J| < 1/2` forces `|X/φ - J| ≥ 1/(4X)`.  With `p = X + J`,
  `X/φ - J = X φ - p` and `(X φ - p)(X ψ - p) = J^2 + X J - X^2`, a nonzero integer, while
  `|X ψ - p| = X φ + J < 4X`.  Same constant `1/4` as `BadEvent.norm_lower` at `√2`.
* `phaseCoverAt_nearlin_gold`: `PhaseCoverAt φ (4096 (m+8) (log₂(2(m+8)) + 1)^2) m`: legal
  (fibbinary) labels `F` with `F/φ mod 1` in every window of width `2^-(m+5)`.
* `mulCoverAt_nearlin_gold`: the same in the `F φ` spelling.  `φ - 1 = 1/φ` gives
  `F φ = F/φ + F`, so the lift `k - F` turns a witness for `F/φ` into one for `F φ` with the
  same `F` and the same window.

**POSITIVE (kernel, unconditional).**  Scope: covering by fibbinary labels at the phase `1/φ`
(equivalently `φ`), at the same near-linear budget as `FourRun.fibCoverAt_nearlin` at `1/√2`.
The label set is the fibbinary (no `11`) set chosen for the `1/√2` text; nothing here relates
it to a recurrence or a digit expansion of `φ`.  The sqrt2-derived Pell `Good` pairs are not
transported.
-/

namespace NormalNumbers.SqrtTwoRoutes.GoldenFourRun

open Real

/-- **Quadratic norm at `1/φ`.** -/
theorem normLower_gold : BadEvent.NormLower goldenRatio := by
  intro X hX J h
  have hφ : 0 < goldenRatio := goldenRatio_pos
  have hφ1 : 1 < goldenRatio := one_lt_goldenRatio
  have hφ2 : goldenRatio < 2 := goldenRatio_lt_two
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hinv : goldenRatio⁻¹ = goldenRatio - 1 := by
    rw [inv_goldenRatio, ← one_sub_goldenConj]; ring
  set y : ℝ := (X : ℝ) / goldenRatio with hy
  have hy' : y = X * (goldenRatio - 1) := by rw [hy, div_eq_mul_inv, hinv]
  set r : ℝ := y - J
  have hJlo : y - 1 / 2 < J := by have := (abs_lt.mp h).2; linarith
  have hJhi : (J : ℝ) < y + 1 / 2 := by have := (abs_lt.mp h).1; linarith
  have hsq : goldenRatio ^ 2 = goldenRatio + 1 := goldenRatio_sq
  -- the norm identity
  have hnorm : ((J ^ 2 + X * J - (X : ℤ) ^ 2 : ℤ) : ℝ) = -(r * (X * goldenRatio + J)) := by
    push_cast; simp only [r]; rw [hy']; linear_combination (X : ℝ) ^ 2 * hsq
  have hy0 : 0 < y := by rw [hy']; nlinarith
  have hc_pos : 0 < (X : ℝ) * goldenRatio + J := by nlinarith
  have hc_le : (X : ℝ) * goldenRatio + J ≤ 4 * X := by rw [hy'] at hJhi; nlinarith
  have hN : J ^ 2 + X * J - (X : ℤ) ^ 2 ≠ 0 := by
    intro h0
    have hirr : Irrational y := by
      have := goldenRatio_irrational.inv.natCast_mul (m := X) hX.ne'
      rwa [hy, div_eq_mul_inv]
    have hr0 : r = 0 := by
      have := hnorm; rw [h0] at this; push_cast at this
      rcases mul_eq_zero.mp (neg_eq_zero.mp this.symm) with h1 | h1
      · exact h1
      · linarith
    exact hirr.ne_int J (by simp only [r] at hr0; linarith)
  have h1 : (1 : ℝ) ≤ |((J ^ 2 + X * J - (X : ℤ) ^ 2 : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hN
  rw [hnorm, abs_neg, abs_mul, abs_of_pos hc_pos] at h1
  have hX4 : (0 : ℝ) < 4 * X := by positivity
  rw [div_le_iff₀ hX4]
  nlinarith [abs_nonneg r]

/-- **Near-linear fibbinary cover at `1/φ`**, unconditionally. -/
theorem phaseCoverAt_nearlin_gold (m : ℕ) :
    FourRun.PhaseCoverAt goldenRatio (4096 * (m + 8) * (Nat.log 2 (2 * (m + 8)) + 1) ^ 2) m :=
  FourRun.phaseCoverAt_nearlin goldenRatio_pos normLower_gold m

/-- The `F φ` spelling of a `1/φ` cover: the same labels and windows, lift `k - F`. -/
theorem mulCover_of_phaseCover {n m : ℕ} (h : FourRun.PhaseCoverAt goldenRatio n m) (x : ℝ) :
    ∃ F : ℕ, F < 2 ^ n ∧ FibWitness.Fib F ∧ ∃ k : ℤ,
      x ≤ (F : ℝ) * goldenRatio + k ∧ (F : ℝ) * goldenRatio + k ≤ x + 1 / 2 ^ (m + 5) := by
  obtain ⟨F, hF, hFf, k, h1, h2⟩ := h x
  have e : (F : ℝ) / goldenRatio = F * goldenRatio - F := by
    rw [div_eq_mul_inv, inv_goldenRatio, ← one_sub_goldenConj]; ring
  refine ⟨F, hF, hFf, k - F, ?_, ?_⟩ <;> push_cast <;> linarith

/-- **Near-linear fibbinary cover of `F φ mod 1`**, unconditionally. -/
theorem mulCoverAt_nearlin_gold (m : ℕ) (x : ℝ) :
    ∃ F : ℕ, F < 2 ^ (4096 * (m + 8) * (Nat.log 2 (2 * (m + 8)) + 1) ^ 2) ∧
      FibWitness.Fib F ∧ ∃ k : ℤ,
        x ≤ (F : ℝ) * goldenRatio + k ∧ (F : ℝ) * goldenRatio + k ≤ x + 1 / 2 ^ (m + 5) :=
  mulCover_of_phaseCover (phaseCoverAt_nearlin_gold m) x

end NormalNumbers.SqrtTwoRoutes.GoldenFourRun
