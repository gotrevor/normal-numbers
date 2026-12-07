/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.AffineFourier

/-!
# Tests of spatial spacing as an input to finite Fourier scarcity

The interval-support large-sieve cost keeps the actual frequency span. Its
numerical expression alone cannot give the required exception bound at late
horizons, irrespective of the spatial separation. This is a limitation of
that cost, not a refutation of Fourier scarcity for bounded-height roots.

A second control uses an exact dyadic grid: its late orbit phases are all one,
despite uniform spatial separation. A spacing-only bound cannot replace the
frequency span by the number of nonzero coefficients without further input.
-/

namespace NormalNumbers.BorelClass.AffineSpacing

open NormalNumbers AffineFourier DecayAeNormal
open Filter Topology

/-- The largest individual support width of `h*b^n`, `n < N+1`, over
`1 ≤ h ≤ R`. We retain the inclusive-width term; no large-sieve theorem is
asserted here. -/
noncomputable def spanWidth (b N R : ℕ) : ℝ :=
  R * ((b : ℝ) ^ N - 1) + 1

/-- The cost obtained if each mode is bounded by an interval-support sieve
with constant `spanWidth + separation⁻¹`, followed by the full mode union and
Chebyshev. The horizon is `N+1`. This defines the candidate bound, not a claim
that it holds. -/
noncomputable def spanCost (b N R : ℕ) (separation delta : ℝ) : ℝ :=
  (2 * R : ℝ) * (spanWidth b N R + separation⁻¹) /
    ((N + 1 : ℕ) * delta ^ 2)

theorem sq_succ_le_two_pow {N : ℕ} (hN : 6 ≤ N) :
    ((N + 1 : ℕ) : ℝ) ^ 2 ≤ (2 : ℝ) ^ N := by
  induction N, hN using Nat.le_induction with
  | base => norm_num
  | succ N hN ih =>
    rw [show (2 : ℝ) ^ (N + 1) = 2 ^ N * 2 from pow_succ _ _]
    have hNr : (6 : ℝ) ≤ N := by exact_mod_cast hN
    push_cast at ih ⊢
    nlinarith [sq_nonneg ((N : ℝ) - 1)]

/-- Even perfect separation does not remove the exponential interval width. -/
theorem horizon_le_spanCost {b N R : ℕ} (hb : 2 ≤ b) (hN : 6 ≤ N)
    (hR : 1 ≤ R) {separation delta : ℝ} (hs : 0 < separation)
    (hd : 0 < delta) (hd1 : delta ≤ 1) :
    ((N + 1 : ℕ) : ℝ) ≤ spanCost b N R separation delta := by
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hRr : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hp : (1 : ℝ) ≤ (b : ℝ) ^ N := one_le_pow₀ (by linarith)
  have hwidth : (b : ℝ) ^ N ≤ spanWidth b N R := by
    dsimp [spanWidth]
    nlinarith [mul_nonneg (sub_nonneg.mpr hRr) (sub_nonneg.mpr hp)]
  have hsq := (sq_succ_le_two_pow hN).trans (pow_le_pow_left₀ (by norm_num) hbR N)
  have hd2 : delta ^ 2 ≤ 1 := by nlinarith
  have hs0 : 0 ≤ separation⁻¹ := le_of_lt (inv_pos.mpr hs)
  have hw0 : 0 ≤ spanWidth b N R := (by positivity : 0 ≤ (b : ℝ) ^ N).trans hwidth
  unfold spanCost
  apply (le_div_iff₀ (by positivity)).mpr
  have hNr : (0 : ℝ) ≤ (N + 1 : ℕ) := by positivity
  calc
    ((N + 1 : ℕ) : ℝ) * ((N + 1 : ℕ) * delta ^ 2) ≤
        ((N + 1 : ℕ) : ℝ) ^ 2 := by nlinarith [mul_nonneg (sq_nonneg (((N + 1 : ℕ) : ℝ))) (sub_nonneg.mpr hd2)]
    _ ≤ (b : ℝ) ^ N := hsq
    _ ≤ spanWidth b N R := hwidth
    _ ≤ (2 * R : ℝ) * (spanWidth b N R + separation⁻¹) := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ 2 * (R : ℝ) - 1) hw0]

/-- At the actual affine frequency budget, the candidate cost cannot be
strictly below `M²` for any horizon `N+1 ≥ max 7 M²`. Height does not enter
this obstruction, so inserting a height-based spacing bound cannot fix it. -/
@[blueprint (title := "Interval-support sieve cost cannot certify affine Fourier scarcity")]
theorem not_spanCost_lt_affine_target {b N M K : ℕ} (hb : 2 ≤ b)
    (hN : 6 ≤ N) (hMN : M ^ 2 ≤ N + 1) (hK : 1 ≤ K)
    {separation delta : ℝ} (hs : 0 < separation) (hd : 0 < delta)
    (hd1 : delta ≤ 1) :
    ¬ spanCost b N ((2 * M + 1) * K) separation delta < (M : ℝ) ^ 2 := by
  have hR : 1 ≤ (2 * M + 1) * K := by nlinarith
  have hbound := horizon_le_spanCost hb hN hR hs hd hd1
  have hMN' : (M : ℝ) ^ 2 ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast hMN
  exact not_lt_of_ge (hMN'.trans hbound)

/-- An exact grid phase after its terminating base-`b` prefix. -/
theorem grid_phase {b : ℕ} (hb : 0 < b) (L k n : ℕ) (hn : L ≤ n) :
    ee ((b : ℝ) ^ n * ((k : ℝ) / (b : ℝ) ^ L)) = 1 := by
  have hb0 : (b : ℝ) ^ L ≠ 0 := pow_ne_zero _ (by exact_mod_cast hb.ne')
  have he : (b : ℝ) ^ n * ((k : ℝ) / (b : ℝ) ^ L) =
      ((k * b ^ (n - L) : ℕ) : ℝ) := by
    conv_lhs => rw [← Nat.add_sub_of_le hn, pow_add]
    push_cast
    field_simp
  rw [he]
  exact ee_intCast (k * b ^ (n - L))

/-- A uniformly spaced terminating grid has large Fourier mean at all late
horizons. This is a control, not a bounded-height irrational-root counterexample. -/
@[blueprint (title := "Separated terminating grids retain large lacunary Fourier means")]
theorem grid_mean_lower {b : ℕ} (hb : 0 < b) (L k T : ℕ)
    (hN : 0 < L + T) :
    1 - 2 * L / ((L + T : ℕ) : ℝ) ≤
      ‖fourierMean (orbit b ((k : ℝ) / (b : ℝ) ^ L)) 1 (L + T)‖ := by
  rw [fourierMean_orbit_eq_rawMean, rawMean, norm_div, Complex.norm_natCast]
  simp only [Int.cast_one, one_mul, Finset.sum_range_add]
  have he : (∑ n ∈ Finset.range T,
      ee ((b : ℝ) ^ (L + n) * ((k : ℝ) / (b : ℝ) ^ L))) = (T : ℂ) := by
    simp [grid_phase hb L k (L + _) (by omega)]
  rw [he]
  let z := ∑ n ∈ Finset.range L, ee ((b : ℝ) ^ n * ((k : ℝ) / (b : ℝ) ^ L))
  have hz : ‖z‖ ≤ L := by
    exact (norm_sum_le _ _).trans (by simp [norm_ee])
  have hT : (T : ℝ) ≤ ‖z + T‖ + ‖z‖ := by
    have ht := norm_sub_le (z + (T : ℂ)) z
    simpa using ht
  apply (le_div_iff₀ (by exact_mod_cast hN)).mpr
  have hNr : ((L + T : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  dsimp [z] at hT hz
  have hid : (1 - 2 * (L : ℝ) / ((L + T : ℕ) : ℝ)) * ((L + T : ℕ) : ℝ) =
      (T : ℝ) - L := by field_simp; push_cast; ring
  rw [hid]
  linarith

/-- The same grid has a half-sized deviation already by four prefix lengths. -/
theorem grid_mean_half {b : ℕ} (hb : 0 < b) (L k T : ℕ)
    (hN : 0 < L + T) (hT : 3 * L ≤ T) :
    (1 / 2 : ℝ) ≤
      ‖fourierMean (orbit b ((k : ℝ) / (b : ℝ) ^ L)) 1 (L + T)‖ := by
  apply le_trans _ (grid_mean_lower hb L k T hN)
  have hTr : 3 * (L : ℝ) ≤ T := by exact_mod_cast hT
  have hNr : (0 : ℝ) < (L + T : ℕ) := by exact_mod_cast hN
  have hdiv : 2 * (L : ℝ) / ((L + T : ℕ) : ℝ) ≤ 1 / 2 := by
    apply (div_le_iff₀ hNr).mpr
    push_cast
    linarith
  linarith

/-- Exact spacing of the control grid. -/
theorem grid_separation {b : ℕ} (hb : 0 < b) (L : ℕ) {j k : ℕ} (hjk : j < k) :
    1 / (b : ℝ) ^ L ≤ |(k : ℝ) / (b : ℝ) ^ L - (j : ℝ) / (b : ℝ) ^ L| := by
  have hbj : (0 : ℝ) < (b : ℝ) ^ L := pow_pos (by exact_mod_cast hb) _
  have hjkR : (j : ℝ) + 1 ≤ k := by exact_mod_cast hjk
  rw [← sub_div, abs_div, abs_of_pos hbj, abs_of_nonneg (by linarith : 0 ≤ (k : ℝ) - j)]
  exact div_le_div_of_nonneg_right (by linarith) hbj.le

/-- Finite-horizon large deviations persist on a common neighborhood of every
point of the grid. -/
theorem grid_shift_neighborhood (L T : ℕ) (hN : 0 < L + T) (hT : 3 * L ≤ T) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ η : ℝ, |η| < ε → ∀ (k : ℕ), k < 2 ^ L →
      (1 / 3 : ℝ) < ‖fourierMean (orbit 2 ((k : ℝ) / 2 ^ L + η)) 1 (L + T)‖ := by
  have hall : ∀ᶠ η : ℝ in 𝓝 0, ∀ k ∈ Finset.range (2 ^ L),
      (1 / 3 : ℝ) < ‖rawMean 2 ((k : ℝ) / 2 ^ L + η) 1 (L + T)‖ := by
    apply (Finset.eventually_all _).mpr
    intro k _
    have hc : Continuous (fun η : ℝ =>
        ‖rawMean 2 ((k : ℝ) / 2 ^ L + η) 1 (L + T)‖) := by
      unfold rawMean ee
      fun_prop
    have hv : (1 / 3 : ℝ) < ‖rawMean 2 ((k : ℝ) / 2 ^ L + 0) 1 (L + T)‖ := by
      have hh := grid_mean_half (by norm_num : 0 < 2) L k T hN hT
      rw [fourierMean_orbit_eq_rawMean] at hh
      simp only [add_zero]
      linarith
    exact hc.continuousAt.eventually (lt_mem_nhds hv)
  obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp hall
  refine ⟨ε, hε, fun η hη k hk => ?_⟩
  rw [fourierMean_orbit_eq_rawMean]
  exact he (by simpa [Metric.mem_ball, Real.dist_eq] using hη) k (Finset.mem_range.mpr hk)

/-- Irrational controls can be chosen as one common quadratic translate of
the dyadic grid. Their height is unrestricted and may grow with the horizon;
this is not a counterexample to `PolynomialFourierScarcity`. -/
@[blueprint (title := "Quadratic translates preserve the separated-grid Fourier obstruction")]
theorem exists_quadratic_grid (L T : ℕ) (hN : 0 < L + T) (hT : 3 * L ≤ T) :
    ∃ q : ℕ, 0 < q ∧ ∀ (k : ℕ), k < 2 ^ L →
      let y := (k : ℝ) / 2 ^ L + Real.sqrt 2 / q
      Irrational y ∧ 0 < y ∧ y < 1 ∧
        (1 / 3 : ℝ) < ‖fourierMean (orbit 2 y) 1 (L + T)‖ := by
  obtain ⟨ε, hε, he⟩ := grid_shift_neighborhood L T hN hT
  have hs : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  let d : ℝ := min ε (1 / 2 ^ L)
  have hd : 0 < d := lt_min hε (by positivity)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos hd hs)
  let q := n + 1
  have hq : (0 : ℝ) < q := by dsimp [q]; positivity
  have hsmall : Real.sqrt 2 / q < d := by
    have hn' : (1 : ℝ) / q < d / Real.sqrt 2 := by simpa [q] using hn
    have hm := (mul_lt_mul_of_pos_left hn' hs)
    field_simp at hm ⊢
    nlinarith
  have heta : (0 : ℝ) < Real.sqrt 2 / q := div_pos hs hq
  refine ⟨q, by dsimp [q]; omega, fun k hk => ?_⟩
  dsimp
  have hkR : (k : ℝ) + 1 ≤ (2 : ℝ) ^ L := by exact_mod_cast hk
  have hQ : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
  have hratio : (k : ℝ) / 2 ^ L + 1 / 2 ^ L ≤ 1 := by
    rw [← add_div, div_le_one hQ]
    exact hkR
  have hi := (irrational_sqrt_two.div_natCast (by dsimp [q]; omega : q ≠ 0)).ratCast_add
    ((k : ℚ) / (2 : ℚ) ^ L)
  refine ⟨by simpa using hi, by positivity, ?_, ?_⟩
  · have := hsmall.trans_le (min_le_right _ _)
    linarith
  · exact he _ (by rw [abs_of_pos heta]; exact hsmall.trans_le (min_le_left _ _)) k hk

/-- The translates in `exists_quadratic_grid` satisfy an explicit quadratic.
No uniform coefficient-height budget is claimed. -/
theorem shifted_grid_polynomial (L k q : ℕ) (hq : 0 < q) :
    let Q : ℝ := 2 ^ L
    let y : ℝ := (k : ℝ) / Q + Real.sqrt 2 / q
    ((q : ℝ) * Q) ^ 2 * y ^ 2 - 2 * k * (q : ℝ) ^ 2 * Q * y +
      ((k : ℝ) * q) ^ 2 - 2 * Q ^ 2 = 0 := by
  dsimp
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hQ : (2 : ℝ) ^ L ≠ 0 := by positivity
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  field_simp
  nlinarith [hs]

theorem shifted_grid_separation (L : ℕ) (η : ℝ) {j k : ℕ} (hjk : j < k) :
    1 / (2 : ℝ) ^ L ≤ |((k : ℝ) / 2 ^ L + η) - ((j : ℝ) / 2 ^ L + η)| := by
  simpa only [add_sub_add_right_eq_sub, Nat.cast_ofNat] using
    grid_separation (by norm_num : 0 < 2) L hjk

end NormalNumbers.BorelClass.AffineSpacing
