/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.MetricFibCover

/-!
# The fixed-base bridge from the metric proof

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", fibbinary cover).

At scale `s = m + 6`, `r = 3s`, `w = 2^-s`, `M = 2^r`, put `R = V / (M w)`
(`MetricFibCover.V`, base average `1 - w`).  Three statements stay distinct:
actual coverage; the sufficient gap threshold `V < M² w³`, i.e. `R < M w² = 2^s`; and the far
stronger Poisson-scale bound `R ≤ C`.  The gap estimate is one way: neither variance bound is
necessary for coverage, and the uniform average over `θ` says nothing at a prescribed `θ`.
* `cover_of_V_lt`: at one scale, `V θ r w < w (M w)²` gives every closed arc of length `2w` a
  phase `Fv S θ` (contrapositive of `MetricFibCover.gap_forces`).
* `GapThreshold θ` (named OPEN, the reader-facing target): eventually in `m`, the threshold holds.
* `fibCoverAt_of_gapThreshold`: `GapThreshold (1/√2)` gives `FibWitness.FibCoverAt (6 (m+6)) m`
  for all large `m`: LINEAR bit length at `1/√2`.
* `gapThreshold_of_poisson`: the optional corollary, `R ≤ C` eventually implies `GapThreshold`
  (since `M w² = 2^s → ∞`).

**CONDITIONAL (kernel edge).**  `GapThreshold (1/√2)` is OPEN.  Numerics
(`experiments/allphase/fib_variance_rate.py`) report `R`, `R / 2^s` and the largest gap over `2w`.
-/

namespace NormalNumbers.SqrtTwoRoutes.FixedBaseVariance
open MeasureTheory Filter Finset BaseMean MetricFibCover

theorem cover_of_V_lt {θ w : ℝ} (h0 : 0 < w) (hh : w ≤ 1/2) {r : ℕ}
    (hV : V θ r w < w * (2^r * w)^2) (x : ℝ) :
    ∃ S ∈ (range r).powerset, ∃ k : ℤ,
      x ≤ (PrimeAvgDecay.Fv S : ℝ) * θ + k ∧ (PrimeAvgDecay.Fv S : ℝ) * θ + k ≤ x + 2 * w := by
  by_contra hno
  exact absurd (gap_forces h0 hh θ r x (fun S hS k hk => hno ⟨S, hS, k, hk.1.le, hk.2.le⟩))
    (not_le.2 hV)

/-- **Gap threshold** (named OPEN): eventually `V < w (M w)²` at `w = 2^-(m+6)`, `r = 3(m+6)`. -/
def GapThreshold (θ : ℝ) : Prop :=
  ∀ᶠ m in atTop, V θ (3*(m+6)) (1 / 2^(m+6)) <
    (1 / 2^(m+6) : ℝ) * (2^(3*(m+6)) * (1 / 2^(m+6)))^2

theorem two_w (m : ℕ) : 2 * (1 / 2^(m+6) : ℝ) = 1 / 2^(m+5) := by
  rw [pow_succ]; field_simp

theorem fibCoverAt_of_gapThreshold (h : GapThreshold (1 / √2)) :
    ∀ᶠ m in atTop, FibWitness.FibCoverAt (6*(m+6)) m := by
  filter_upwards [h] with m hm x
  obtain ⟨S, hS, k, h1, h2⟩ := cover_of_V_lt (w_pos m) (w_le m) hm x
  have hlo := RoughHeads.Fv_low_lt S (3*(m+6))
    (fun j hj => Finset.mem_range.mp (Finset.mem_powerset.mp hS hj))
  have h4 : (4:ℕ)^(3*(m+6)) = 2^(6*(m+6)) := by
    rw [show (4:ℕ) = 2^2 by norm_num, ← pow_mul]; ring_nf
  have e : (PrimeAvgDecay.Fv S : ℝ) * (1 / √2) = (PrimeAvgDecay.Fv S : ℝ) / √2 := by ring
  refine ⟨PrimeAvgDecay.Fv S, by omega, PrimeAvgDecay.fib_Fv S, k, ?_, ?_⟩
  · rw [← e]; exact h1
  · rw [← e, ← two_w]; exact h2

/-- `M w² = 2^s` at the scale of `GapThreshold`. -/
theorem Mw2 (m : ℕ) : (2:ℝ)^(3*(m+6)) * (1 / 2^(m+6))^2 = 2^(m+6) := by
  rw [show 3*(m+6) = (m+6) + (m+6) + (m+6) by ring, pow_add, pow_add]; field_simp

/-- **Optional corollary**: a Poisson-scale bound `V ≤ C M w` eventually gives the threshold. -/
theorem gapThreshold_of_poisson {θ C : ℝ}
    (h : ∀ᶠ m in atTop, V θ (3*(m+6)) (1 / 2^(m+6)) ≤
      C * (2^(3*(m+6)) * (1 / 2^(m+6)))) : GapThreshold θ := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C (by norm_num : (1:ℝ) < 2)
  filter_upwards [h, eventually_ge_atTop n] with m hm hmn
  have hMw : (0:ℝ) < 2^(3*(m+6)) * (1 / 2^(m+6)) := by positivity
  have hC : C < 2^(m+6) := hn.trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
  have key : (1 / 2^(m+6) : ℝ) * (2^(3*(m+6)) * (1 / 2^(m+6)))^2 =
      (2^(m+6)) * (2^(3*(m+6)) * (1 / 2^(m+6))) := by
    have e1 : (1 / 2^(m+6) : ℝ) * (2^(3*(m+6)) * (1 / 2^(m+6)))^2 =
        ((2:ℝ)^(3*(m+6)) * (1 / 2^(m+6))^2) * (2^(3*(m+6)) * (1 / 2^(m+6))) := by ring
    rw [e1, Mw2 m]
  rw [key]
  exact hm.trans_lt (mul_lt_mul_of_pos_right hC hMw)

end NormalNumbers.SqrtTwoRoutes.FixedBaseVariance
