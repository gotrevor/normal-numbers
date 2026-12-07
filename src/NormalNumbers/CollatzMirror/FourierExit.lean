/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.FourierLattice
import NormalNumbers.CollatzMirror.BinomialLocal

/-!
# The exit formula and the `a^(-1/2)` law on the drift ray

Read `docs/collatz-mirror/fourier-resonance.md`.

The lattice walk of `FourierLattice.lean`, stopped on the axes, gives an exact formula for
`ν̂(2^x 3^y)` in terms of the axis values `ν̂(2^x')` and `ν̂(3^y')`.  On the drift ray
`(x, y) = (2a, a)` each exit weight is of order `a^(-1/2)`, so if the axis values are summable
(`AxisSummable`, an **open premise**: this is the decay question for the dual Syracuse variable)
then `√(π a) · ν̂(12^a)` converges to the constant `driftConstant`.

**Weight.**  The exit formula is exact and unconditional.  The limit is conditional on an
unproved premise; numerically the premise holds with room and the constant has modulus about
`0.827` (`experiments/collatz_mirror/exit_formula_check.py`).  A statement about the Syracuse
model measure; nothing about any integer's orbit.
-/

namespace NormalNumbers.CollatzMirror

open MeasureTheory Filter Topology
open scoped ENNReal

/-- **FROZEN.**  The stopped lattice walk: `ν̂(2^x 3^y)` from the axis values. -/
theorem nuHat_exit_formula {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) (x y : ℕ) (hx : 1 ≤ x)
    (hy : 1 ≤ y) :
    nuHat ν ((2 : ℝ) ^ x * 3 ^ y)
      = ∑ x' ∈ Finset.range x,
          ((x - x' - 1).choose (y - 1) : ℂ) / 2 ^ (x - x') * nuHat ν ((2 : ℝ) ^ x')
        + ∑ y' ∈ Finset.Icc 1 y,
          (x.choose (y - y') : ℂ) / 2 ^ x * nuHat ν ((3 : ℝ) ^ y') := by
  have := BinomialLocal.exit_formula_of_step (fun x y => nuHat ν ((2 : ℝ) ^ x * 3 ^ y))
    (fun x y => nuHat_lattice_step hν x y) x y hy
  simpa only [pow_zero, mul_one, one_mul] using this

/-- **Open premise.**  The axis values are absolutely summable. -/
def AxisSummable (ν : Measure ℝ) : Prop :=
  (Summable fun x : ℕ => ‖nuHat ν ((2 : ℝ) ^ x)‖) ∧
    Summable fun y : ℕ => ‖nuHat ν ((3 : ℝ) ^ y)‖

/-- The limit constant `½ ∑_{x ≥ 0} ν̂(2^x) + ∑_{y ≥ 1} ν̂(3^y)`. -/
noncomputable def driftConstant (ν : Measure ℝ) : ℂ :=
  (1 / 2 : ℂ) * ∑' x : ℕ, nuHat ν ((2 : ℝ) ^ x) + ∑' y : ℕ, nuHat ν ((3 : ℝ) ^ (y + 1))

/-- Under `AxisSummable` the rescaled transform on `12^a` converges to `driftConstant`. -/
theorem tendsto_sqrt_mul_nuHat_drift {ν : Measure ℝ} (hν : IsTwoMapMeasure ν)
    (hS : AxisSummable ν) :
    Tendsto (fun a : ℕ => (Real.sqrt (Real.pi * a) : ℂ) * nuHat ν ((2 : ℝ) ^ (2 * a) * 3 ^ a))
      atTop (𝓝 (driftConstant ν)) := by
  open BinomialLocal in
  set X : ℕ → ℂ := fun j => nuHat ν ((2 : ℝ) ^ j) with hX
  set Y : ℕ → ℂ := fun j => nuHat ν ((3 : ℝ) ^ (j + 1)) with hY
  set f : ℕ → ℕ → ℂ := fun a j => if j < 2 * a then (wx a j : ℂ) * X j else 0 with hf
  set g : ℕ → ℕ → ℂ := fun a j => if j < a then (wy a (j + 1) : ℂ) * Y j else 0 with hg
  have hsplit : ∀ a : ℕ, 1 ≤ a → (Real.sqrt (Real.pi * a) : ℂ) * nuHat ν ((2 : ℝ) ^ (2 * a) * 3 ^ a)
      = ∑' j, f a j + ∑' j, g a j := by
    intro a ha
    rw [nuHat_exit_formula hν (2 * a) a (by omega) ha, mul_add,
      tsum_eq_sum (s := Finset.range (2 * a)) (fun j hj => by simp [hf] at hj ⊢; omega),
      tsum_eq_sum (s := Finset.range a) (fun j hj => by simp [hg] at hj ⊢; omega),
      sum_Icc_one_eq_sum_range, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Finset.mem_range] at hj
      simp only [hf, if_pos hj, wx, hX]
      push_cast
      ring
    · refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Finset.mem_range] at hj
      simp only [hg, if_pos hj, wy, hY]
      push_cast
      ring
  have hfl : Tendsto (fun a => ∑' j, f a j) atTop (𝓝 (∑' j, (1 / 2 : ℂ) * X j)) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun j => Real.sqrt Real.pi * ‖X j‖)
      (hS.1.mul_left _) (fun j => ?_) (Eventually.of_forall fun a j => ?_)
    · have h := ((tendsto_wx j).ofReal).mul_const (X j)
      push_cast at h
      refine h.congr' (eventually_atTop.mpr ⟨j + 1, fun a ha => ?_⟩)
      simp only [hf, if_pos (show j < 2 * a by omega)]
    · simp only [hf]
      split_ifs with hj
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (wx_nonneg a j)]
        exact mul_le_mul_of_nonneg_right (wx_le a j hj) (norm_nonneg _)
      · simp only [norm_zero]; positivity
  have hgl : Tendsto (fun a => ∑' j, g a j) atTop (𝓝 (∑' j, Y j)) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun j => Real.sqrt Real.pi * ‖Y j‖)
      (((summable_nat_add_iff 1).mpr hS.2).mul_left _) (fun j => ?_)
      (Eventually.of_forall fun a j => ?_)
    · have h := ((tendsto_wy (j + 1)).ofReal).mul_const (Y j)
      push_cast at h
      rw [one_mul] at h
      refine h.congr' (eventually_atTop.mpr ⟨j + 1, fun a ha => ?_⟩)
      simp only [hg, if_pos (show j < a by omega)]
    · simp only [hg]
      split_ifs with hj
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (wy_nonneg a (j + 1))]
        exact mul_le_mul_of_nonneg_right (wy_le a (j + 1)) (norm_nonneg _)
      · simp only [norm_zero]; positivity
  have hlim := hfl.add hgl
  rw [tsum_mul_left] at hlim
  refine hlim.congr' (eventually_atTop.mpr ⟨1, fun a ha => (hsplit a ha).symm⟩)

/-- **DRAFT.**  If moreover the constant is nonzero, the transform is at least of order
`a^(-1/2)` on `12^a`: no decay faster than `(log ξ)^(-1/2)`. -/
theorem exists_lower_bound_nuHat_drift {ν : Measure ℝ} (hν : IsTwoMapMeasure ν)
    (hS : AxisSummable ν) (hK : driftConstant ν ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ a : ℕ in atTop,
      c / Real.sqrt a ≤ ‖nuHat ν ((2 : ℝ) ^ (2 * a) * 3 ^ a)‖ := by
  have hK : 0 < ‖driftConstant ν‖ := norm_pos_iff.mpr hK
  have hπ : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hlim := (tendsto_sqrt_mul_nuHat_drift hν hS).norm
  refine ⟨‖driftConstant ν‖ / 2 / Real.sqrt Real.pi, by positivity, ?_⟩
  filter_upwards [hlim.eventually_const_lt (half_lt_self hK), eventually_ge_atTop 1] with a h ha
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr (by exact_mod_cast ha)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sqrt_mul Real.pi_pos.le] at h
  rw [div_le_iff₀ hsa, div_le_iff₀ hπ]
  linarith

end NormalNumbers.CollatzMirror
