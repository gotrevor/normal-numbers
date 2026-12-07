/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.FourierThreeBudget
import NormalNumbers.CollatzMirror.FourierThreeDrift

/-!
# The drift constant as a level series; `K ≠ 0` reduced to one measure-free tail estimate

Lane G, lap 8 (review).  The drift law (`tendsto_sqrt_mul_nuHat_driftConstant`) is unconditional,
so the open question of the lane is `driftConstant ν ≠ 0` (`DriftConstantNonzero`).

**The level series.**  `ν̂(2^x) = Σ_k pathC 1 x 0 k · ν̂(3^{-k})` (`pathG_eq_sum_pathC`) with
measure-free coefficients, and the level masses are summable (`levelMassSummable_one`, from
`deepDecay` through the pairing chain).  Fubini gives

    Σ_x ν̂(2^x) = Σ_k levelSum k · ν̂(3^{-k}),   levelSum k = Σ_x pathC 1 x 0 k

(`tsum_nuHat_two_pow_eq_level`), hence
`driftConstant ν = ½ Σ_k levelSum k · ν̂(3^{-k}) - ½ ν̂(1/2)` (`driftConstant_eq_level`).
`levelSum k` is a 3-adic exponential sum (the dual Syracuse characteristic function averaged
over the twists `2^m` with weights `2^{-m}`); it does not involve `ν`.

**The reduction.**  `driftConstant_ne_zero_of_levelTail`: if the measure-free tail
`Σ_{k ≥ J} ‖levelSum k‖` is at most `T` (`LevelTailBound J T`) and the finite sum
`‖Σ_{k<J} levelSum k · ν̂(3^{-k}) - ν̂(1/2)‖` exceeds `T`, then `driftConstant ν ≠ 0`.

Numerics (`experiments/collatz_mirror/dual_syracuse_level_probe_run.txt`): `|levelSum k|` =
`2, 1.155, 0.712, 0.107, 0.200, 0.113, 0.004, 0.033, 0.055, 0.044, 0.029, 0.019, 0.014, 0.011,
0.008` for `k = 0..14` (about `0.76^k`).  With `ν̂(1/2) = 0.9031 + 0.3747i` the finite gap is
`1.416, 1.084, 1.183, 1.448, 1.561` at `J = 2, 3, 4, 6, 10`, against numerical tails `≈ 1.38,
0.67, 0.56, 0.25, 0.11`.  So `J = 6` needs an effective tail within a factor `≈ 5.6` of the
truth, `J = 10` within `≈ 14`.  The `deepDecay` route is non-effective (tower constants), so
`LevelTailBound` for any explicit `(J, T)` is open.
-/

namespace NormalNumbers.ConjecturePoolCollatzFourier

open MeasureTheory Filter Topology Finset
open NormalNumbers.CollatzMirror

/-- The level masses are summable (from `deepDecay` through the pairing chain). -/
theorem levelMassSummable_one : LevelMassSummable 1 :=
  levelMassSummable_of_dualPairDecay (dualPairDecay_of_cosWalkDecay
    (cosWalkDecay_of_deepStep (deepStep_of_deepDecay deepDecay) (by norm_num)))

/-- The measure-free level coefficient `levelSum k = Σ_x pathC 1 x 0 k`. -/
noncomputable def levelSum (k : ℕ) : ℂ :=
  ∑' x : ℕ, pathC 1 x 0 k

/-- `pathC 1 x 0 k = 0` for `k > x`. -/
theorem pathC_one_eq_zero_of_lt {x k : ℕ} (h : x < k) : pathC 1 x 0 k = 0 := by
  have := norm_pathC_le 1 x 0 k (Nat.zero_le k)
  rw [Nat.sub_zero, Nat.choose_eq_zero_of_lt h, Nat.cast_zero, mul_zero] at this
  exact norm_le_zero_iff.mp this

/-- The bound `M k` on the level masses, as a function. -/
theorem exists_levelMass_bound : ∃ M : ℕ → ℝ, Summable M ∧
    (∀ k, Summable fun x : ℕ => ‖pathC 1 x 0 k‖) ∧
    ∀ k, ∑' x : ℕ, ‖pathC 1 x 0 k‖ ≤ M k := by
  obtain ⟨M, hM, hle⟩ := levelMassSummable_one
  have hs : ∀ k, Summable fun x : ℕ => ‖pathC 1 x 0 k‖ := fun k =>
    summable_of_sum_range_le (fun _ => norm_nonneg _) (hle k)
  exact ⟨M, hM, hs, fun k => Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _) (hle k)⟩

/-- The absolute double series `(k, x) ↦ ‖pathC 1 x 0 k‖` is summable. -/
theorem summable_norm_pathC_prod :
    Summable fun p : ℕ × ℕ => ‖pathC 1 p.2 0 p.1‖ := by
  obtain ⟨M, hM, hs, hle⟩ := exists_levelMass_bound
  refine (summable_prod_of_nonneg (fun _ => norm_nonneg _)).2 ⟨hs, ?_⟩
  exact Summable.of_nonneg_of_le (fun k => tsum_nonneg fun _ => norm_nonneg _) hle hM

/-- `‖levelSum k‖ ≤ Σ_x ‖pathC 1 x 0 k‖`. -/
theorem norm_levelSum_le (k : ℕ) : ‖levelSum k‖ ≤ ∑' x : ℕ, ‖pathC 1 x 0 k‖ := by
  obtain ⟨M, hM, hs, hle⟩ := exists_levelMass_bound
  exact norm_tsum_le_tsum_norm (hs k)

/-- `Σ_k ‖levelSum k‖ < ∞`. -/
theorem summable_norm_levelSum : Summable fun k : ℕ => ‖levelSum k‖ := by
  obtain ⟨M, hM, hs, hle⟩ := exists_levelMass_bound
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun k => (norm_levelSum_le k).trans (hle k)) hM

/-- **The level series.**  `Σ_x ν̂(2^x) = Σ_k levelSum k · ν̂(3^{-k})`. -/
@[blueprint (title := "Collatz mirror: the 2^x axis sum is a level series with measure-free coefficients")]
theorem tsum_nuHat_two_pow_eq_level {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) :
    ∑' x : ℕ, nuHat ν ((2 : ℝ) ^ x) = ∑' k : ℕ, levelSum k * nuHat ν (1 / 3 ^ k) := by
  set f : ℕ → ℕ → ℂ := fun x k => pathC 1 x 0 k * nuHat ν (1 / 3 ^ k) with hf
  -- each axis value is the (finitely supported) row sum
  have hrow : ∀ x, nuHat ν ((2 : ℝ) ^ x) = ∑' k, f x k := by
    intro x
    rw [← pathG_one_axis hν, pathG_eq_sum_pathC hν 1 (x + 1) x 0 (by omega)]
    rw [tsum_eq_sum (s := range (x + 1))]
    intro k hk
    simp only [mem_range, not_lt] at hk
    simp [hf, pathC_one_eq_zero_of_lt (show x < k by omega)]
  -- absolute summability on `ℕ × ℕ`
  have hsum : Summable (Function.uncurry f) := by
    have h0 := summable_norm_pathC_prod.prod_symm
    refine Summable.of_norm_bounded h0 (fun p => ?_)
    simp only [Function.uncurry, hf, norm_mul, Prod.swap]
    calc ‖pathC 1 p.1 0 p.2‖ * ‖nuHat ν (1 / 3 ^ p.2)‖ ≤ ‖pathC 1 p.1 0 p.2‖ * 1 := by
          gcongr; exact norm_nuHat_le_one hν _
      _ = ‖pathC 1 p.1 0 p.2‖ := mul_one _
  calc ∑' x : ℕ, nuHat ν ((2 : ℝ) ^ x) = ∑' x, ∑' k, f x k := tsum_congr hrow
    _ = ∑' k, ∑' x, f x k := hsum.tsum_comm.symm
    _ = ∑' k : ℕ, levelSum k * nuHat ν (1 / 3 ^ k) := by
        refine tsum_congr fun k => ?_
        simp only [hf, levelSum]
        exact tsum_mul_right

/-- `driftConstant ν = ½ Σ_x ν̂(2^x) - ½ ν̂(1/2)` (uniqueness of the two drift limits). -/
theorem driftConstant_eq_half_sub {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) :
    driftConstant ν = (1 / 2 : ℂ) * ∑' x : ℕ, nuHat ν ((2 : ℝ) ^ x)
      - (1 / 2 : ℂ) * nuHat ν (1 / 2) :=
  tendsto_nhds_unique (tendsto_sqrt_mul_nuHat_driftConstant hν)
    (tendsto_sqrt_mul_nuHat_twelve_pow hν)

/-- **The drift constant in level form.** -/
@[blueprint (title := "Collatz mirror: the drift constant as a level series with measure-free coefficients")]
theorem driftConstant_eq_level {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) :
    driftConstant ν = (1 / 2 : ℂ) * ∑' k : ℕ, levelSum k * nuHat ν (1 / 3 ^ k)
      - (1 / 2 : ℂ) * nuHat ν (1 / 2) := by
  rw [driftConstant_eq_half_sub hν, tsum_nuHat_two_pow_eq_level hν]

/-- **Open node (measure-free, effective).**  The level tail from `J` on is at most `T`.

Numerics: `Σ_{k ≥ J} |levelSum k| ≈ 1.38, 0.67, 0.56, 0.25, 0.11` at `J = 2, 3, 4, 6, 10`
(`levelSum` decays about `0.76^k` through `k = 14`).  Believed true for those numerical values; a
*proof* for any explicit `(J, T)` with `T` below the finite gap needs an
effective decay bound for the dual Syracuse characteristic function with moderate constants
(for `J = 10`: `Σ_{k ≥ 10} |levelSum k| ≤ 1.5`, true value `≈ 0.11`).  No mechanism with usable
constants is known: Tao's architecture and `deepDecay` give tower-type constants. -/
def LevelTailBound (J : ℕ) (T : ℝ) : Prop :=
  ∑' k : ℕ, ‖levelSum (k + J)‖ ≤ T

/-- **Edge: `K ≠ 0` from a measure-free tail bound and a finite gap.** -/
@[blueprint (title := "Collatz mirror: a measure-free level tail bound plus a finite gap gives a nonzero drift constant")]
theorem driftConstant_ne_zero_of_levelTail {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) {J : ℕ}
    {T : ℝ} (hT : LevelTailBound J T)
    (hgap : T < ‖∑ k ∈ range J, levelSum k * nuHat ν (1 / 3 ^ k) - nuHat ν (1 / 2)‖) :
    driftConstant ν ≠ 0 := by
  have hs : Summable fun k : ℕ => levelSum k * nuHat ν (1 / 3 ^ k) := by
    refine Summable.of_norm_bounded summable_norm_levelSum (fun k => ?_)
    rw [norm_mul]
    calc ‖levelSum k‖ * ‖nuHat ν (1 / 3 ^ k)‖ ≤ ‖levelSum k‖ * 1 := by
          gcongr; exact norm_nuHat_le_one hν _
      _ = ‖levelSum k‖ := mul_one _
  have htail : ‖∑' k : ℕ, levelSum (k + J) * nuHat ν (1 / 3 ^ (k + J))‖ ≤ T := by
    refine (norm_tsum_le_tsum_norm ((summable_nat_add_iff J).2 hs).norm).trans
      (le_trans ?_ hT)
    refine Summable.tsum_le_tsum (fun k => ?_) ((summable_nat_add_iff J).2 hs).norm
      ((summable_nat_add_iff J).2 summable_norm_levelSum)
    rw [norm_mul]
    calc ‖levelSum (k + J)‖ * ‖nuHat ν (1 / 3 ^ (k + J))‖ ≤ ‖levelSum (k + J)‖ * 1 := by
          gcongr; exact norm_nuHat_le_one hν _
      _ = ‖levelSum (k + J)‖ := mul_one _
  intro h0
  rw [driftConstant_eq_level hν, ← hs.sum_add_tsum_nat_add J] at h0
  have hEq : ∑ k ∈ range J, levelSum k * nuHat ν (1 / 3 ^ k) - nuHat ν (1 / 2)
      = -∑' k : ℕ, levelSum (k + J) * nuHat ν (1 / 3 ^ (k + J)) := by
    linear_combination 2 * h0
  rw [hEq, norm_neg] at hgap
  linarith

/-- **Open conjecture node.**  The drift constant of the two-map measure is nonzero.

Evidence: `√(πa) |ν̂(12^a)|` reaches `0.817` at `a = 1000` (`fourier_decay_probe.py`); the
limit predicted by `driftConstant_eq_level` with 15 levels is `|K| ≈ 0.827`
(`K ≈ -0.773 + 0.294i`), and by the axis sum (`telescope_check.py`, `x ≤ 240`) the same value;
the gap `|Σ_x ν̂(2^x) - ν̂(1/2)| ≈ 1.65` is large against every computed tail.
Implies the sharp rate `‖ν̂(12^a)‖ ≥ c/√a` (`exists_lower_bound_nuHat_twelve_pow`) and that no
`(log ξ)^{-A}`, `A > 1`, decay holds on `12^a` (`not_log_decay_of_driftConstant_ne_zero`).
Route: `driftConstant_ne_zero_of_levelTail` with an effective `LevelTailBound`. -/
def DriftConstantNonzero : Prop :=
  ∀ ν : Measure ℝ, IsTwoMapMeasure ν → driftConstant ν ≠ 0

end NormalNumbers.ConjecturePoolCollatzFourier
