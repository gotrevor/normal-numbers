/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjecturePoolCollatzFourier
import NormalNumbers.CollatzMirror.FourierAbel

/-!
# The `2^x` axis as finite exponential sums: the crux without the measure

Lane G.  The tail of the twisted path recursion
(`tailG`) is exactly `2^{-n} ν̂(3^{-j})` (`tailG_eq`): the renewal identity at `ξ = 3^{-j}`, i.e.
memorylessness of the geometric gaps.  Hence the path recursion closes on the finitely many low
frequencies `3^{-k}` (`pathG_eq_sum_pathC`):

    pathG ν c n j = Σ_k pathC c n j k · ν̂(3^{-k}),

where the coefficients `pathC` satisfy the same recursion with the tail replaced by `2^{-n}[k = j]`
and do **not** depend on `ν`.  Unrolled, `pathC 1 x 0 j = 2^{-x} Σ_{S ⊆ [0,x), |S| = j}
e(Σ_i 2^{s_i}/3^i)` (`s_1 > s_2 > ⋯`); this closed form is not formalized here, the recursion is
the definition.  Since `‖ν̂‖ ≤ 1`:

* `norm_pathG_le`: `‖pathG ν c x 0‖ ≤ Σ_k ‖pathC c x 0 k‖`;
* `summable_axis_of_subsetPhaseSummable`: the ν-free node `SubsetPhaseSummable 1` gives the first
  conjunct of `AxisSummable`, hence the drift law (`tendsto_sqrt_mul_nuHat_drift_of_subsetPhaseSummable`);
* `dualSyracuseUniform_of_subsetPhaseUniform`: the uniform-in-twist node gives
  `DualSyracuseUniform ν` for every two-map measure `ν`.

Numerics (`experiments/collatz_mirror/subset_coef_probe.py`): the identity holds to `1e-17` at
every `x ≤ 70`; `Σ_k |pathC 1 x 0 k|` tracks `|ν̂(2^x)|` within a factor `≤ 3` from `x = 8` on, and
its partial sums over `x ≤ 70` reach `5.6143`, stable from `x = 50` on.
-/

namespace NormalNumbers.ConjecturePoolCollatzFourier

open MeasureTheory Finset Filter Topology
open NormalNumbers.CollatzMirror

/-- **The tail is a single low frequency.**  `tailG ν n j = 2^{-n} ν̂(3^{-j})`. -/
theorem tailG_eq {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) (n j : ℕ) :
    tailG ν n j = (1 / 2 : ℂ) ^ n * nuHat ν (1 / 3 ^ j) := by
  have hS := (hasSum_nuHat_renewal hν (1 / 3 ^ j)).mul_left ((1 / 2 : ℂ) ^ n)
  unfold tailG
  rw [← hS.tsum_eq]
  congr 1
  funext g
  have key : (2 : ℝ) ^ n / (3 ^ (j + 1) * 2 ^ (n + g + 1)) = 1 / 3 ^ j / (3 * 2 ^ (g + 1)) := by
    field_simp
    ring
  rw [key]
  ring

/-- **The coefficients.**  The path recursion with the tail replaced by `2^{-n}[k = j]`; the
coefficient of `ν̂(3^{-k})` in `pathG ν c n j`.  No measure enters. -/
noncomputable def pathC (c : ℕ) : ℕ → ℕ → ℕ → ℂ
  | n, j, k => (∑ g : Fin n, (1 / 2 : ℂ) ^ (g.1 + 1) * ex (sitePhase c (n - g.1 - 1) (j + 1)) *
      pathC c (n - g.1 - 1) (j + 1) k) + if k = j then (1 / 2 : ℂ) ^ n else 0
termination_by n => n
decreasing_by have := g.2; omega

/-- **The path recursion closes on the low frequencies `3^{-k}`.** -/
@[blueprint (title := "Collatz mirror: the twisted axis transform is a finite combination of nu-hat at 3^-k with measure-free coefficients")]
theorem pathG_eq_sum_pathC {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) (c K : ℕ) :
    ∀ n j, n + j < K →
      pathG ν c n j = ∑ k ∈ range K, pathC c n j k * nuHat ν (1 / 3 ^ k) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro j hK
    rw [pathG, tailG_eq hν]
    have hC : ∀ k, pathC c n j k = (∑ g : Fin n, (1 / 2 : ℂ) ^ (g.1 + 1) *
        ex (sitePhase c (n - g.1 - 1) (j + 1)) * pathC c (n - g.1 - 1) (j + 1) k)
        + if k = j then (1 / 2 : ℂ) ^ n else 0 := fun k => by rw [pathC]
    simp_rw [hC, add_mul, sum_add_distrib, Finset.sum_mul]
    rw [Finset.sum_comm]
    congr 1
    · refine Finset.sum_congr rfl fun g _ => ?_
      have hg := g.2
      rw [ih (n - g.1 - 1) (by omega) (j + 1) (by omega), Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    · rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb
        simp [hb]
      · intro h
        exact absurd (mem_range.mpr (by omega)) h

/-- `‖pathG ν c x 0‖ ≤ Σ_k ‖pathC c x 0 k‖`. -/
theorem norm_pathG_le {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) (c x : ℕ) :
    ‖pathG ν c x 0‖ ≤ ∑ k ∈ range (x + 1), ‖pathC c x 0 k‖ := by
  rw [pathG_eq_sum_pathC hν c (x + 1) x 0 (by omega)]
  refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
  rw [norm_mul]
  calc ‖pathC c x 0 k‖ * ‖nuHat ν (1 / 3 ^ k)‖ ≤ ‖pathC c x 0 k‖ * 1 := by
        gcongr
        exact norm_nuHat_le_one hν _
    _ = ‖pathC c x 0 k‖ := mul_one _

/-- **Open node (the crux, measure-free).**  The absolute coefficient mass of the `2^x` axis is
summable: `Σ_x Σ_k |pathC c x 0 k| < ∞`.  For `c = 1` this is
`Σ_x 2^{-x} Σ_j |Σ_{S ⊆ [0,x), |S| = j} e(Σ_i 2^{s_i}/3^i)| < ∞`, a statement about base-3 digits
of powers of 2.

Evidence (`subset_coef_probe.py`, control: the identity `pathG_eq_sum_pathC` reproduces
`ν̂(2^x)` to `1e-17`): the mass at `x` is within a factor `3` of `|ν̂(2^x)|` for `8 ≤ x ≤ 70`
and decays at the same rate (about `e^{-0.19x}`); partial sums `5.6141` at `x = 50`, `5.6143` at
`x = 70`.  Believed true; no proof mechanism known; it is a Tao-type decay statement for the
dual Syracuse variable at a summable rate. -/
def SubsetPhaseSummable (c : ℕ) : Prop :=
  Summable fun x : ℕ => ∑ k ∈ range (x + 1), ‖pathC c x 0 k‖

/-- **Open node, uniform form.**  A summable majorant for the coefficient mass, uniform over
unit twists. -/
def SubsetPhaseUniform : Prop :=
  ∃ B : ℕ → ℝ, Summable B ∧ ∀ x c : ℕ, ¬ 3 ∣ c → ∑ k ∈ range (x + 1), ‖pathC c x 0 k‖ ≤ B x

/-- The measure-free node gives the first conjunct of `AxisSummable`. -/
@[blueprint (title := "Collatz mirror: a measure-free exponential-sum statement implies summability on the 2^x axis")]
theorem summable_axis_of_subsetPhaseSummable {ν : Measure ℝ} (hν : IsTwoMapMeasure ν)
    (h : SubsetPhaseSummable 1) : Summable fun x : ℕ => ‖nuHat ν ((2 : ℝ) ^ x)‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun x => ?_) h
  rw [← pathG_one_axis hν]
  exact norm_pathG_le hν 1 x

/-- The uniform measure-free node gives `DualSyracuseUniform ν` for every two-map measure. -/
theorem dualSyracuseUniform_of_subsetPhaseUniform {ν : Measure ℝ} (hν : IsTwoMapMeasure ν)
    (h : SubsetPhaseUniform) : DualSyracuseUniform ν := by
  obtain ⟨B, hB, hle⟩ := h
  exact ⟨B, hB, fun x c hc => (norm_pathG_le hν c x).trans (hle x c hc)⟩

/-- **The drift law from the measure-free node** (with the cited Li–Sahlsten decay). -/
theorem tendsto_sqrt_mul_nuHat_drift_of_subsetPhaseSummable (hLS : LiSahlstenTwoMap)
    {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) (h : SubsetPhaseSummable 1) :
    Tendsto (fun a : ℕ => (Real.sqrt (Real.pi * a) : ℂ) * nuHat ν ((2 : ℝ) ^ (2 * a) * 3 ^ a))
      atTop (𝓝 ((1 / 2 : ℂ) * ∑' x : ℕ, nuHat ν ((2 : ℝ) ^ x)
        - (1 / 2 : ℂ) * nuHat ν (1 / 2))) :=
  tendsto_sqrt_mul_nuHat_drift_of_summable_two hν (tendsto_nuHat_three_pow_half hLS hν)
    (summable_axis_of_subsetPhaseSummable hν h)

end NormalNumbers.ConjecturePoolCollatzFourier
