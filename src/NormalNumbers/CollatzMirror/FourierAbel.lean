/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Architect
import NormalNumbers.CollatzMirror.FourierTelescope

/-!
# The drift law from conditional convergence of one axis

Lane G.  `FourierTelescope.lean` removed the `3^y` axis
from the open premise.  Here the `2^x` axis premise is weakened from absolute summability to
**convergence of the partial sums** `Σ_{x<n} ν̂(2^x) → L`, by Abel summation against the exit
weights `wx a j`, which are unimodal in `j` (`wx_succ_le`: nonincreasing from `j = 1` on).

* `tendsto_sqrt_mul_nuHat_drift_of_tendsto_sum`: if `ν̂(3^y/2) → 0` (Li–Sahlsten) and
  `Σ_{x<n} ν̂(2^x) → L`, then `√(πa) ν̂(12^a) → ½ L - ½ ν̂(1/2)`.

So the open input for the drift law on `12^a` is the single conditionally convergent series
`Σ_x ν̂(2^x)`, and the constant is nonzero iff its sum is not `ν̂(1/2)`.
-/

namespace NormalNumbers.CollatzMirror

open MeasureTheory Filter Topology Finset
open BinomialLocal

/-- **Toeplitz, signed form.**  Row weights with eventually bounded absolute row sums over
`range (N a)`, each column tending to `0`, against a null sequence give a null sequence. -/
theorem tendsto_sum_mul_of_toeplitz_abs (N : ℕ → ℕ) (d : ℕ → ℕ → ℝ) (h : ℕ → ℂ) (M : ℝ)
    (hM : ∀ᶠ a in atTop, ∑ j ∈ range (N a), |d a j| ≤ M)
    (hdj : ∀ j, Tendsto (fun a => d a j) atTop (𝓝 0)) (hh : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun a => ∑ j ∈ range (N a), (d a j : ℂ) * h j) atTop (𝓝 0) := by
  obtain ⟨A0, hA0⟩ := eventually_atTop.mp hM
  have hM0 : 0 ≤ M := le_trans (sum_nonneg fun j _ => abs_nonneg _) (hA0 A0 le_rfl)
  rw [Metric.tendsto_atTop]
  intro ε hε
  set ε' := ε / (2 * (M + 1)) with hε'
  have hε'0 : 0 < ε' := by positivity
  obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp hh) ε' hε'0
  have hg : Tendsto (fun a => ∑ j ∈ range J, |d a j| * ‖h j‖) atTop (𝓝 0) := by
    have := tendsto_finsetSum (range J) (fun j _ => ((hdj j).abs).mul_const ‖h j‖)
    simpa using this
  obtain ⟨A, hA⟩ := (Metric.tendsto_atTop.mp hg) (ε / 2) (by positivity)
  refine ⟨max A A0, fun a ha => ?_⟩
  have haA : A ≤ a := le_trans (le_max_left _ _) ha
  have haA0 : A0 ≤ a := le_trans (le_max_right _ _) ha
  rw [dist_zero_right]
  have hterm : ∀ j ∈ range (N a), ‖(d a j : ℂ) * h j‖
      ≤ ε' * |d a j| + (if j < J then |d a j| * ‖h j‖ else 0) := by
    intro j _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    split_ifs with hjJ
    · have : 0 ≤ ε' * |d a j| := mul_nonneg hε'0.le (abs_nonneg _)
      linarith
    · have hle : ‖h j‖ ≤ ε' := by
        have := hJ j (by omega)
        rw [dist_zero_right] at this
        exact this.le
      have := mul_le_mul_of_nonneg_left hle (abs_nonneg (d a j))
      linarith
  have hsum := (norm_sum_le _ _).trans (sum_le_sum hterm)
  rw [sum_add_distrib, ← mul_sum] at hsum
  have hfilt : ∑ j ∈ range (N a), (if j < J then |d a j| * ‖h j‖ else 0)
      ≤ ∑ j ∈ range J, |d a j| * ‖h j‖ := by
    rw [← sum_filter]
    refine sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) (fun j _ _ => ?_)
    · simp only [mem_filter, mem_range] at hj ⊢; exact hj.2
    · exact mul_nonneg (abs_nonneg _) (norm_nonneg _)
  have hgA := hA a haA
  rw [Real.dist_eq, sub_zero] at hgA
  have hgA' := (le_abs_self _).trans_lt hgA
  have hεM : ε' * ∑ j ∈ range (N a), |d a j| ≤ ε / 2 := by
    calc ε' * ∑ j ∈ range (N a), |d a j| ≤ ε' * M :=
          mul_le_mul_of_nonneg_left (hA0 a haA0) hε'0.le
      _ ≤ ε / 2 := by
        rw [hε', div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
  linarith

/-- **Abel summation**, finite form. -/
theorem sum_mul_eq_abel (w : ℕ → ℝ) (X : ℕ → ℂ) (L : ℂ) (N : ℕ) :
    ∑ j ∈ range N, (w j : ℂ) * X j
      = (w 0 : ℂ) * L + (w N : ℂ) * (∑ i ∈ range N, X i - L)
        + ∑ j ∈ range N, ((w j - w (j + 1) : ℝ) : ℂ) * (∑ i ∈ range (j + 1), X i - L) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e1 : ∑ j ∈ range (N + 1), (w j : ℂ) * X j
        = ∑ j ∈ range N, (w j : ℂ) * X j + (w N : ℂ) * X N := sum_range_succ _ _
    have e2 : ∑ j ∈ range (N + 1), ((w j - w (j + 1) : ℝ) : ℂ) * (∑ i ∈ range (j + 1), X i - L)
        = ∑ j ∈ range N, ((w j - w (j + 1) : ℝ) : ℂ) * (∑ i ∈ range (j + 1), X i - L)
          + ((w N - w (N + 1) : ℝ) : ℂ) * (∑ i ∈ range (N + 1), X i - L) := sum_range_succ _ _
    have e3 : ∑ i ∈ range (N + 1), X i = ∑ i ∈ range N, X i + X N := sum_range_succ _ _
    rw [e1, e2, ih, e3]
    push_cast
    ring

/-- The exit weights on the `2^x` axis are nonincreasing from `j = 1` on (for `a ≥ 2`). -/
theorem wx_succ_le (a j : ℕ) (ha : 2 ≤ a) (hj : 1 ≤ j) : wx a (j + 1) ≤ wx a j := by
  rcases Nat.lt_or_ge j a with hja | hja
  · -- the binomial ratio `2 (a - j) / (2a - j - 1) ≤ 1`
    obtain ⟨m, hm⟩ : ∃ m, m = 2 * a - j - 2 := ⟨_, rfl⟩
    have hc := Nat.choose_mul_succ_eq m (a - 1)
    rw [show m + 1 - (a - 1) = a - j by omega] at hc
    have h2 : 2 * m.choose (a - 1) ≤ (m + 1).choose (a - 1) := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < m + 1 by omega)
      calc 2 * m.choose (a - 1) * (m + 1) = 2 * ((m + 1).choose (a - 1) * (a - j)) := by
            rw [mul_assoc, hc]
        _ = (m + 1).choose (a - 1) * (2 * (a - j)) := by ring
        _ ≤ (m + 1).choose (a - 1) * (m + 1) := Nat.mul_le_mul_left _ (by omega)
    have h2' : (2 : ℝ) * (m.choose (a - 1) : ℝ) ≤ ((m + 1).choose (a - 1) : ℝ) := by
      exact_mod_cast h2
    unfold wx
    rw [show 2 * a - (j + 1) - 1 = m by omega, show 2 * a - (j + 1) = m + 1 by omega,
      show 2 * a - j - 1 = m + 1 by omega, show 2 * a - j = m + 1 + 1 by omega]
    have hs : 0 ≤ √(Real.pi * a) := Real.sqrt_nonneg _
    have hP : (0 : ℝ) < 2 ^ (m + 1) := by positivity
    rw [div_le_div_iff₀ (by positivity) (by positivity), pow_succ (2 : ℝ) (m + 1)]
    nlinarith [mul_le_mul_of_nonneg_left h2' (mul_nonneg hs hP.le)]
  · -- beyond the support
    have h0 : (2 * a - (j + 1) - 1).choose (a - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have : wx a (j + 1) = 0 := by unfold wx; rw [h0]; simp
    rw [this]
    exact wx_nonneg a j

theorem wx_two_mul (a : ℕ) (ha : 2 ≤ a) : wx a (2 * a) = 0 := by
  unfold wx
  rw [show 2 * a - 2 * a - 1 = 0 by omega, Nat.choose_eq_zero_of_lt (by omega : 0 < a - 1)]
  simp

/-- The total variation of the `2^x` exit weights is bounded. -/
theorem sum_abs_wx_sub_le (a : ℕ) (ha : 2 ≤ a) :
    ∑ j ∈ range (2 * a), |wx a j - wx a (j + 1)| ≤ 3 * √Real.pi := by
  obtain ⟨b, hb⟩ : ∃ b, 2 * a = b + 1 := ⟨2 * a - 1, by omega⟩
  rw [hb, sum_range_succ']
  have hmono : ∀ i ∈ range b, |wx a (i + 1) - wx a (i + 1 + 1)|
      = wx a (i + 1) - wx a (i + 1 + 1) := fun i _ =>
    abs_of_nonneg (sub_nonneg.mpr (wx_succ_le a (i + 1) ha (by omega)))
  rw [sum_congr rfl hmono]
  have htel : ∑ i ∈ range b, (wx a (i + 1) - wx a (i + 1 + 1)) = wx a 1 - wx a (b + 1) :=
    Finset.sum_range_sub' (fun i => wx a (i + 1)) b
  rw [htel]
  try simp only [zero_add]
  have h1 := wx_le a 1 (by omega)
  have h0 := wx_le a 0 (by omega)
  have hn0 := wx_nonneg a 0
  have hn1 := wx_nonneg a 1
  have hnb := wx_nonneg a (b + 1)
  have habs : |wx a 0 - wx a 1| ≤ 2 * √Real.pi := by
    rw [abs_le]; constructor <;> linarith
  linarith

/-- **The drift law from a conditionally convergent axis.**  If `ν̂(3^y/2) → 0` (Li–Sahlsten)
and the partial sums of `ν̂(2^x)` converge to `L`, then `√(πa) ν̂(12^a) → ½ L - ½ ν̂(1/2)`. -/
@[blueprint (title := "Collatz mirror: the drift law needs only convergence of the series of nu-hat at 2^x")]
theorem tendsto_sqrt_mul_nuHat_drift_of_tendsto_sum {ν : Measure ℝ} (hν : IsTwoMapMeasure ν)
    (hh : Tendsto (fun y : ℕ => nuHat ν ((3 : ℝ) ^ y / 2)) atTop (𝓝 0)) {L : ℂ}
    (hL : Tendsto (fun n => ∑ x ∈ range n, nuHat ν ((2 : ℝ) ^ x)) atTop (𝓝 L)) :
    Tendsto (fun a : ℕ => (Real.sqrt (Real.pi * a) : ℂ) * nuHat ν ((2 : ℝ) ^ (2 * a) * 3 ^ a))
      atTop (𝓝 ((1 / 2 : ℂ) * L - (1 / 2 : ℂ) * nuHat ν (1 / 2))) := by
  set X : ℕ → ℂ := fun j => nuHat ν ((2 : ℝ) ^ j) with hX
  have hsplit : ∀ a : ℕ, 1 ≤ a → (Real.sqrt (Real.pi * a) : ℂ) * nuHat ν ((2 : ℝ) ^ (2 * a) * 3 ^ a)
      = ∑ j ∈ range (2 * a), (wx a j : ℂ) * X j
        + ∑ j ∈ range a, (wy a (j + 1) : ℂ) * nuHat ν ((3 : ℝ) ^ (j + 1)) := by
    intro a ha
    rw [nuHat_exit_formula hν (2 * a) a (by omega) ha, mul_add,
      sum_Icc_one_eq_sum_range, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp only [wx, hX]
      push_cast
      ring
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp only [wy]
      push_cast
      ring
  have hS1 : Tendsto (fun j => ∑ i ∈ range (j + 1), X i - L) atTop (𝓝 0) := by
    have := (hL.comp (tendsto_add_atTop_nat 1)).sub_const L
    simpa using this
  have hT : Tendsto (fun a => ∑ j ∈ range (2 * a), ((wx a j - wx a (j + 1) : ℝ) : ℂ)
      * (∑ i ∈ range (j + 1), X i - L)) atTop (𝓝 0) := by
    refine tendsto_sum_mul_of_toeplitz_abs (fun a => 2 * a) (fun a j => wx a j - wx a (j + 1))
      (fun j => ∑ i ∈ range (j + 1), X i - L) (3 * √Real.pi)
      (eventually_atTop.mpr ⟨2, fun a ha => sum_abs_wx_sub_le a ha⟩) (fun j => ?_) hS1
    have := (tendsto_wx j).sub (tendsto_wx (j + 1))
    simpa using this
  have hB : Tendsto (fun a => (wx a (2 * a) : ℂ) * (∑ i ∈ range (2 * a), X i - L)) atTop
      (𝓝 0) := by
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨2, fun a ha => ?_⟩)
    simp [wx_two_mul a ha]
  have h0 : Tendsto (fun a => (wx a 0 : ℂ) * L) atTop (𝓝 ((1 / 2 : ℂ) * L)) := by
    have := ((tendsto_wx 0).ofReal).mul_const L
    simpa using this
  have hxpart : Tendsto (fun a => ∑ j ∈ range (2 * a), (wx a j : ℂ) * X j) atTop
      (𝓝 ((1 / 2 : ℂ) * L)) := by
    have := (h0.add hB).add hT
    rw [add_zero, add_zero] at this
    refine this.congr' (Eventually.of_forall fun a => ?_)
    exact (sum_mul_eq_abel (wx a) X L (2 * a)).symm
  have hlim := hxpart.add (tendsto_wy_sum_nuHat_three_pow hν hh)
  rw [← sub_eq_add_neg] at hlim
  exact hlim.congr' (eventually_atTop.mpr ⟨1, fun a ha => (hsplit a ha).symm⟩)

/-- Under `LiSahlstenTwoMap`, the same with the cited decay supplying `ν̂(3^y/2) → 0`. -/
theorem tendsto_sqrt_mul_nuHat_drift_of_tendsto_sum_LS (hLS : LiSahlstenTwoMap) {ν : Measure ℝ}
    (hν : IsTwoMapMeasure ν) {L : ℂ}
    (hL : Tendsto (fun n => ∑ x ∈ range n, nuHat ν ((2 : ℝ) ^ x)) atTop (𝓝 L)) :
    Tendsto (fun a : ℕ => (Real.sqrt (Real.pi * a) : ℂ) * nuHat ν ((2 : ℝ) ^ (2 * a) * 3 ^ a))
      atTop (𝓝 ((1 / 2 : ℂ) * L - (1 / 2 : ℂ) * nuHat ν (1 / 2))) :=
  tendsto_sqrt_mul_nuHat_drift_of_tendsto_sum hν (tendsto_nuHat_three_pow_half hLS hν) hL

end NormalNumbers.CollatzMirror
