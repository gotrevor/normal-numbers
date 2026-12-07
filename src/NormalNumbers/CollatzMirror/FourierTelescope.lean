/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.FourierExit

/-!
# The `3^y` axis telescopes: the drift law needs only the `2^x` axis

Lane G.  At `ξ = 3^(y+1)` the self-similarity phase is
`e(3^y / 2) = -1` (`3^y` is odd), so

    ν̂(3^(y+1)) = ½ ν̂(3^(y+1)/2) - ½ ν̂(3^y/2),

a difference.  Hence `Σ_{y=1}^{Y} ν̂(3^y) = ½ ν̂(3^Y/2) - ½ ν̂(1/2)`
(`sum_nuHat_three_pow_succ`), and the `3^y` side of the exit formula can be summed by parts
against the monotone binomial exit weights.  Its contribution to `√(πa) ν̂(12^a)` tends to
`-½ ν̂(1/2)` as soon as `ν̂(3^y/2) → 0`, which the cited Li–Sahlsten theorem supplies.

* `tendsto_sqrt_mul_nuHat_drift_of_summable_two`: the drift law with only the **first** conjunct
  of `AxisSummable` and `ν̂(3^y/2) → 0`; the limit is `½ Σ ν̂(2^x) - ½ ν̂(1/2)`.
* `driftConstant_eq_of_axisSummable`: under `AxisSummable` (and `ν̂(3^y/2) → 0`) the recorded
  constant is `½ Σ ν̂(2^x) - ½ ν̂(1/2)`; so `K ≠ 0` iff `Σ ν̂(2^x) ≠ ν̂(1/2)`.

Numerics (`experiments/collatz_mirror/telescope_check.py`): identity residual `≤ 3e-16`,
`ν̂(1/2) = 0.90312 + 0.37465 i`, and `½ Σ_{x<140} ν̂(2^x) - ½ ν̂(1/2) = -0.77279 + 0.29385 i`,
the recorded `K`.

**Weight.**  The second conjunct of the open premise (`Σ_y ‖ν̂(3^y)‖ < ∞`, the "dual triangle",
base-2 digits of powers of 3) is not needed for the drift law: its contribution is the explicit
number `-½ ν̂(1/2)`.  The open input is now one axis.
-/

namespace NormalNumbers.CollatzMirror

open MeasureTheory Filter Topology Finset
open BinomialLocal

/-- `e(3^y / 2) = -1`. -/
theorem exp_three_pow_half (y : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * (((3 : ℝ) ^ y / 2 : ℝ) : ℂ)) = -1 := by
  obtain ⟨k, hk⟩ : Odd ((3 : ℕ) ^ y) := Odd.pow (by norm_num)
  have hr : (3 : ℝ) ^ y / 2 = (k : ℝ) + 1 / 2 := by
    have : (((3 : ℕ) ^ y : ℕ) : ℝ) = 2 * k + 1 := by exact_mod_cast hk
    push_cast at this
    rw [this]
    ring
  rw [hr]
  push_cast
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((k : ℂ) + 1 / 2)
      = k * (2 * Real.pi * Complex.I) + Real.pi * Complex.I by ring,
    Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, Complex.exp_pi_mul_I, one_mul]

/-- **The `3^y` axis is a difference.**  `ν̂(3^(y+1)) = ½ ν̂(3^(y+1)/2) - ½ ν̂(3^y/2)`. -/
theorem nuHat_three_pow_succ {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) (y : ℕ) :
    nuHat ν ((3 : ℝ) ^ (y + 1))
      = (1 / 2 : ℂ) * nuHat ν ((3 : ℝ) ^ (y + 1) / 2) - (1 / 2 : ℂ) * nuHat ν ((3 : ℝ) ^ y / 2) := by
  rw [nuHat_selfSimilar hν]
  have h6 : (3 : ℝ) ^ (y + 1) / 6 = (3 : ℝ) ^ y / 2 := by rw [pow_succ]; ring
  rw [h6, exp_three_pow_half]
  ring

/-- **Telescoping.**  `Σ_{y=1}^{Y} ν̂(3^y) = ½ ν̂(3^Y/2) - ½ ν̂(1/2)`. -/
theorem sum_nuHat_three_pow_succ {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) (Y : ℕ) :
    ∑ y ∈ range Y, nuHat ν ((3 : ℝ) ^ (y + 1))
      = (1 / 2 : ℂ) * nuHat ν ((3 : ℝ) ^ Y / 2) - (1 / 2 : ℂ) * nuHat ν (1 / 2) := by
  induction Y with
  | zero => simp
  | succ Y ih =>
    rw [sum_range_succ, ih, nuHat_three_pow_succ hν]
    ring

/-- Li–Sahlsten gives `ν̂(3^y/2) → 0`. -/
theorem tendsto_nuHat_three_pow_half (hLS : LiSahlstenTwoMap) {ν : Measure ℝ}
    (hν : IsTwoMapMeasure ν) :
    Tendsto (fun y : ℕ => nuHat ν ((3 : ℝ) ^ y / 2)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun y : ℕ => (3 : ℝ) ^ y / 2) atTop (cocompact ℝ) :=
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3)).atTop_div_const
      (by norm_num)).mono_right atTop_le_cocompact
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact (hLS ν hν).comp h1

/-- Partial sums of the `3^y` axis converge to `-½ ν̂(1/2)` when `ν̂(3^y/2) → 0`. -/
theorem tendsto_sum_nuHat_three_pow {ν : Measure ℝ} (hν : IsTwoMapMeasure ν)
    (hh : Tendsto (fun y : ℕ => nuHat ν ((3 : ℝ) ^ y / 2)) atTop (𝓝 0)) :
    Tendsto (fun Y => ∑ y ∈ range Y, nuHat ν ((3 : ℝ) ^ (y + 1))) atTop
      (𝓝 (-((1 / 2 : ℂ) * nuHat ν (1 / 2)))) := by
  simp_rw [sum_nuHat_three_pow_succ hν]
  have := (hh.const_mul (1 / 2 : ℂ)).sub_const ((1 / 2 : ℂ) * nuHat ν (1 / 2))
  simpa using this

/-- **A Toeplitz lemma.**  Nonnegative row weights with bounded row sums, each column tending to
`0`, against a null sequence give a null sequence. -/
theorem tendsto_sum_mul_of_toeplitz (d : ℕ → ℕ → ℝ) (h : ℕ → ℂ) (M : ℝ)
    (hd0 : ∀ a j, 0 ≤ d a j) (hM : ∀ a, ∑ j ∈ range a, d a j ≤ M)
    (hdj : ∀ j, Tendsto (fun a => d a j) atTop (𝓝 0)) (hh : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun a => ∑ j ∈ range a, (d a j : ℂ) * h j) atTop (𝓝 0) := by
  have hM0 : 0 ≤ M := by simpa using hM 0
  rw [Metric.tendsto_atTop]
  intro ε hε
  set ε' := ε / (2 * (M + 1)) with hε'
  have hε'0 : 0 < ε' := by positivity
  obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp hh) ε' hε'0
  have hg : Tendsto (fun a => ∑ j ∈ range J, d a j * ‖h j‖) atTop (𝓝 0) := by
    have := tendsto_finsetSum (range J) (fun j _ => (hdj j).mul_const ‖h j‖)
    simpa using this
  obtain ⟨A, hA⟩ := (Metric.tendsto_atTop.mp hg) (ε / 2) (by positivity)
  refine ⟨A, fun a ha => ?_⟩
  rw [dist_zero_right]
  have hterm : ∀ j ∈ range a, ‖(d a j : ℂ) * h j‖
      ≤ ε' * d a j + (if j < J then d a j * ‖h j‖ else 0) := by
    intro j hj
    have hj' : j < a := mem_range.mp hj
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hd0 a j)]
    split_ifs with hjJ
    · have : 0 ≤ ε' * d a j := mul_nonneg hε'0.le (hd0 a j)
      linarith
    · have hle : ‖h j‖ ≤ ε' := by
        have := hJ j (by omega)
        rw [dist_zero_right] at this
        exact this.le
      have := mul_le_mul_of_nonneg_left hle (hd0 a j)
      linarith
  have hsum := (norm_sum_le _ _).trans (sum_le_sum hterm)
  rw [sum_add_distrib, ← mul_sum] at hsum
  have hfilt : ∑ j ∈ range a, (if j < J then d a j * ‖h j‖ else 0)
      ≤ ∑ j ∈ range J, d a j * ‖h j‖ := by
    rw [← sum_filter]
    refine sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) (fun j hj _ => ?_)
    · simp only [mem_filter, mem_range] at hj ⊢; exact hj.2
    · exact mul_nonneg (hd0 a j) (norm_nonneg _)
  have hgA := hA a ha
  rw [Real.dist_eq, sub_zero] at hgA
  have hgA' := (le_abs_self _).trans_lt hgA
  have hεM : ε' * ∑ j ∈ range a, d a j ≤ ε / 2 := by
    calc ε' * ∑ j ∈ range a, d a j ≤ ε' * M := mul_le_mul_of_nonneg_left (hM a) hε'0.le
      _ ≤ ε / 2 := by
        rw [hε', div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
  linarith

/-- The binomial exit weights on the `3^y` axis are nonincreasing in the exit row. -/
theorem wy_succ_le (a j : ℕ) : wy a (j + 1) ≤ wy a j := by
  rcases Nat.lt_or_ge j a with hj | hj
  swap
  · unfold wy; rw [show a - (j + 1) = a - j by omega]
  unfold wy
  have hc : (2 * a).choose (a - (j + 1)) ≤ (2 * a).choose (a - j) := by
    have := Nat.choose_le_succ_of_lt_half_left (n := 2 * a) (r := a - (j + 1)) (by omega)
    rwa [show a - (j + 1) + 1 = a - j by omega] at this
  have hc' : ((2 * a).choose (a - (j + 1)) : ℝ) ≤ (2 * a).choose (a - j) := by exact_mod_cast hc
  gcongr

/-- **The `3^y` side of the drift ray.**  If `ν̂(3^y/2) → 0`, the rescaled `3^y` exit sum on
`(2a, a)` tends to `-½ ν̂(1/2)`. -/
theorem tendsto_wy_sum_nuHat_three_pow {ν : Measure ℝ} (hν : IsTwoMapMeasure ν)
    (hh : Tendsto (fun y : ℕ => nuHat ν ((3 : ℝ) ^ y / 2)) atTop (𝓝 0)) :
    Tendsto (fun a : ℕ => ∑ j ∈ range a, (wy a (j + 1) : ℂ) * nuHat ν ((3 : ℝ) ^ (j + 1)))
      atTop (𝓝 (-((1 / 2 : ℂ) * nuHat ν (1 / 2)))) := by
  set H : ℕ → ℂ := fun y => nuHat ν ((3 : ℝ) ^ y / 2) with hH
  set d : ℕ → ℕ → ℝ := fun a j => wy a j - wy a (j + 1) with hd
  have hsplit : ∀ a, ∑ j ∈ range a, (wy a (j + 1) : ℂ) * nuHat ν ((3 : ℝ) ^ (j + 1))
      = (1 / 2 : ℂ) * ((wy a a : ℂ) * H a - (wy a 0 : ℂ) * H 0
          + ∑ j ∈ range a, (d a j : ℂ) * H j) := by
    intro a
    have e1 : ∀ j ∈ range a, (wy a (j + 1) : ℂ) * nuHat ν ((3 : ℝ) ^ (j + 1))
        = (1 / 2 : ℂ) * (((wy a (j + 1) : ℂ) * H (j + 1) - (wy a j : ℂ) * H j)
          + (d a j : ℂ) * H j) := by
      intro j _
      rw [nuHat_three_pow_succ hν]
      simp only [hH, hd]
      push_cast
      ring
    have htel : ∑ j ∈ range a, ((wy a (j + 1) : ℂ) * H (j + 1) - (wy a j : ℂ) * H j)
        = (wy a a : ℂ) * H a - (wy a 0 : ℂ) * H 0 :=
      Finset.sum_range_sub (fun j => (wy a j : ℂ) * H j) a
    rw [sum_congr rfl e1, ← mul_sum, sum_add_distrib, htel]
  simp_rw [hsplit]
  have hHb : Tendsto (fun a => (wy a a : ℂ) * H a) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h0 := (tendsto_zero_iff_norm_tendsto_zero.mp hh).const_mul (√Real.pi)
    rw [mul_zero] at h0
    refine squeeze_zero (fun _ => norm_nonneg _) (fun a => ?_) h0
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (wy_nonneg a a)]
    exact mul_le_mul_of_nonneg_right (wy_le a a) (norm_nonneg _)
  have hH0 : Tendsto (fun a => (wy a 0 : ℂ) * H 0) atTop (𝓝 (H 0)) := by
    have := ((tendsto_wy 0).ofReal).mul_const (H 0)
    simpa using this
  have hT : Tendsto (fun a => ∑ j ∈ range a, (d a j : ℂ) * H j) atTop (𝓝 0) := by
    refine tendsto_sum_mul_of_toeplitz d H (√Real.pi) (fun a j => ?_) (fun a => ?_)
      (fun j => ?_) hh
    · simp only [hd]; linarith [wy_succ_le a j]
    · have htel : ∑ j ∈ range a, d a j = wy a 0 - wy a a :=
        Finset.sum_range_sub' (fun j => wy a j) a
      rw [htel]
      linarith [wy_le a 0, wy_nonneg a a]
    · have := (tendsto_wy j).sub (tendsto_wy (j + 1))
      simpa [hd] using this
  have hlim := ((hHb.sub hH0).add hT).const_mul (1 / 2 : ℂ)
  have hH0v : H 0 = nuHat ν (1 / 2) := by simp [hH]
  have hval : -((1 / 2 : ℂ) * nuHat ν (1 / 2)) = (1 / 2 : ℂ) * (0 - H 0 + 0) := by
    rw [hH0v]; ring
  rw [hval]
  exact hlim

/-- **The drift law from one axis.**  With `Σ_x ‖ν̂(2^x)‖ < ∞` and `ν̂(3^y/2) → 0` (Li–Sahlsten),
`√(π a) ν̂(12^a) → ½ Σ_x ν̂(2^x) - ½ ν̂(1/2)`.  No hypothesis on the `3^y` axis. -/
theorem tendsto_sqrt_mul_nuHat_drift_of_summable_two {ν : Measure ℝ} (hν : IsTwoMapMeasure ν)
    (hh : Tendsto (fun y : ℕ => nuHat ν ((3 : ℝ) ^ y / 2)) atTop (𝓝 0))
    (hS : Summable fun x : ℕ => ‖nuHat ν ((2 : ℝ) ^ x)‖) :
    Tendsto (fun a : ℕ => (Real.sqrt (Real.pi * a) : ℂ) * nuHat ν ((2 : ℝ) ^ (2 * a) * 3 ^ a))
      atTop (𝓝 ((1 / 2 : ℂ) * ∑' x : ℕ, nuHat ν ((2 : ℝ) ^ x)
        - (1 / 2 : ℂ) * nuHat ν (1 / 2))) := by
  set X : ℕ → ℂ := fun j => nuHat ν ((2 : ℝ) ^ j) with hX
  set f : ℕ → ℕ → ℂ := fun a j => if j < 2 * a then (wx a j : ℂ) * X j else 0 with hf
  have hsplit : ∀ a : ℕ, 1 ≤ a → (Real.sqrt (Real.pi * a) : ℂ) * nuHat ν ((2 : ℝ) ^ (2 * a) * 3 ^ a)
      = ∑' j, f a j + ∑ j ∈ range a, (wy a (j + 1) : ℂ) * nuHat ν ((3 : ℝ) ^ (j + 1)) := by
    intro a ha
    rw [nuHat_exit_formula hν (2 * a) a (by omega) ha, mul_add,
      tsum_eq_sum (s := Finset.range (2 * a)) (fun j hj => by simp [hf] at hj ⊢; omega),
      sum_Icc_one_eq_sum_range, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Finset.mem_range] at hj
      simp only [hf, if_pos hj, wx, hX]
      push_cast
      ring
    · refine Finset.sum_congr rfl fun j hj => ?_
      simp only [wy]
      push_cast
      ring
  have hfl : Tendsto (fun a => ∑' j, f a j) atTop (𝓝 (∑' j, (1 / 2 : ℂ) * X j)) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun j => Real.sqrt Real.pi * ‖X j‖)
      (hS.mul_left _) (fun j => ?_) (Eventually.of_forall fun a j => ?_)
    · have h := ((tendsto_wx j).ofReal).mul_const (X j)
      push_cast at h
      refine h.congr' (eventually_atTop.mpr ⟨j + 1, fun a ha => ?_⟩)
      simp only [hf, if_pos (show j < 2 * a by omega)]
    · simp only [hf]
      split_ifs with hj
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (wx_nonneg a j)]
        exact mul_le_mul_of_nonneg_right (wx_le a j hj) (norm_nonneg _)
      · simp only [norm_zero]; positivity
  have hlim := hfl.add (tendsto_wy_sum_nuHat_three_pow hν hh)
  rw [tsum_mul_left, ← sub_eq_add_neg] at hlim
  exact hlim.congr' (eventually_atTop.mpr ⟨1, fun a ha => (hsplit a ha).symm⟩)

/-- **The drift constant, rewritten.**  Under `AxisSummable` and `ν̂(3^y/2) → 0`,
`driftConstant ν = ½ Σ_x ν̂(2^x) - ½ ν̂(1/2)`. -/
theorem driftConstant_eq_of_axisSummable {ν : Measure ℝ} (hν : IsTwoMapMeasure ν)
    (hh : Tendsto (fun y : ℕ => nuHat ν ((3 : ℝ) ^ y / 2)) atTop (𝓝 0)) (hS : AxisSummable ν) :
    driftConstant ν = (1 / 2 : ℂ) * ∑' x : ℕ, nuHat ν ((2 : ℝ) ^ x)
      - (1 / 2 : ℂ) * nuHat ν (1 / 2) := by
  exact tendsto_nhds_unique (tendsto_sqrt_mul_nuHat_drift hν hS)
    (tendsto_sqrt_mul_nuHat_drift_of_summable_two hν hh hS.1)

/-- **The sharp lower bound from one axis.**  If `Σ_x ‖ν̂(2^x)‖ < ∞`, `ν̂(3^y/2) → 0` and
`Σ_x ν̂(2^x) ≠ ν̂(1/2)`, then `‖ν̂(12^a)‖ ≥ c/√a` eventually. -/
theorem exists_lower_bound_nuHat_drift_of_summable_two {ν : Measure ℝ} (hν : IsTwoMapMeasure ν)
    (hh : Tendsto (fun y : ℕ => nuHat ν ((3 : ℝ) ^ y / 2)) atTop (𝓝 0))
    (hS : Summable fun x : ℕ => ‖nuHat ν ((2 : ℝ) ^ x)‖)
    (hK : ∑' x : ℕ, nuHat ν ((2 : ℝ) ^ x) ≠ nuHat ν (1 / 2)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ a : ℕ in atTop,
      c / Real.sqrt a ≤ ‖nuHat ν ((2 : ℝ) ^ (2 * a) * 3 ^ a)‖ := by
  have hK0 : (1 / 2 : ℂ) * ∑' x : ℕ, nuHat ν ((2 : ℝ) ^ x) - (1 / 2 : ℂ) * nuHat ν (1 / 2) ≠ 0 := by
    intro h0
    apply hK
    linear_combination 2 * h0
  set K := (1 / 2 : ℂ) * ∑' x : ℕ, nuHat ν ((2 : ℝ) ^ x) - (1 / 2 : ℂ) * nuHat ν (1 / 2)
  have hKp : 0 < ‖K‖ := norm_pos_iff.mpr hK0
  have hπ : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hlim := (tendsto_sqrt_mul_nuHat_drift_of_summable_two hν hh hS).norm
  refine ⟨‖K‖ / 2 / Real.sqrt Real.pi, by positivity, ?_⟩
  filter_upwards [hlim.eventually_const_lt (half_lt_self hKp), eventually_ge_atTop 1] with a h ha
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr (by exact_mod_cast ha)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sqrt_mul Real.pi_pos.le] at h
  rw [div_le_iff₀ hsa, div_le_iff₀ hπ]
  linarith

end NormalNumbers.CollatzMirror
