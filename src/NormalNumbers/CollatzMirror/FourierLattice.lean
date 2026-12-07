/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.MirrorMeasure

/-!
# The Fourier transform of the two-map measure on the lattice `2^x 3^y`

Read `docs/collatz-mirror/fourier-resonance.md`.

The self-similarity equation gives `ν̂(ξ) = ½ ν̂(ξ/2) + ½ e(ξ/6) ν̂(ξ/6)`.  At `ξ = 2^(x+1) 3^(y+1)`
the phase is `1`, so on the lattice `F(x, y) = ν̂(2^x 3^y)` the transform is harmonic for the
walk "`x` down by one, `y` down by one with probability `½`": the Collatz drift of two halvings
per tripling.  Iterating gives a binomial average.

**Weight.**  Exact identities, unconditional, elementary.  They are the mechanism behind the
numerical finding that `|ν̂(12^a)|` decays like `a^(-1/2)`; that finding itself is not proved
here.
-/

namespace NormalNumbers.CollatzMirror

open MeasureTheory Filter Topology
open scoped ENNReal

/-- The Fourier transform `ν̂(ξ) = ∫ e(ξ x) dν`. -/
noncomputable def nuHat (ν : Measure ℝ) (ξ : ℝ) : ℂ :=
  ∫ x, Complex.exp (2 * Real.pi * Complex.I * ξ * x) ∂ν

private lemma cont_e (ξ : ℝ) :
    Continuous (fun x : ℝ => Complex.exp (2 * Real.pi * Complex.I * ξ * x)) := by fun_prop

private lemma norm_e (ξ x : ℝ) : ‖Complex.exp (2 * Real.pi * Complex.I * ξ * x)‖ = 1 := by
  rw [Complex.norm_exp]
  simp

private lemma integrable_e (μ : Measure ℝ) [IsFiniteMeasure μ] (ξ : ℝ) :
    Integrable (fun x : ℝ => Complex.exp (2 * Real.pi * Complex.I * ξ * x)) μ :=
  (integrable_const (1 : ℝ)).mono' (cont_e ξ).aestronglyMeasurable
    (ae_of_all _ fun x => (norm_e ξ x).le)

private lemma exp_nat_phase (m : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * ((m : ℝ) : ℂ)) = 1 := by
  rw [show (2 * Real.pi * Complex.I * ((m : ℝ) : ℂ)) = (m : ℂ) * (2 * Real.pi * Complex.I) by
    push_cast; ring]
  exact Complex.exp_nat_mul_two_pi_mul_I m

/-- **FROZEN.**  The self-similarity equation on the Fourier side. -/
theorem nuHat_selfSimilar {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) (ξ : ℝ) :
    nuHat ν ξ = (1 / 2 : ℂ) * nuHat ν (ξ / 2)
      + (1 / 2 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (ξ / 6 : ℝ)) * nuHat ν (ξ / 6) := by
  obtain ⟨hP, hEq⟩ := hν
  have hd : Measurable dMap := by unfold dMap; fun_prop
  have he : Measurable eMap := by unfold eMap; fun_prop
  have : IsFiniteMeasure (ν.map dMap) := Measure.isFiniteMeasure_map _ _
  have : IsFiniteMeasure (ν.map eMap) := Measure.isFiniteMeasure_map _ _
  unfold nuHat
  conv_lhs => rw [hEq]
  rw [integral_add_measure ((integrable_e _ ξ).smul_measure (by simp))
      ((integrable_e _ ξ).smul_measure (by simp)),
    integral_smul_measure, integral_smul_measure,
    integral_map hd.aemeasurable (cont_e ξ).aestronglyMeasurable,
    integral_map he.aemeasurable (cont_e ξ).aestronglyMeasurable,
    ← integral_const_mul]
  have h1 : ∀ x : ℝ, Complex.exp (2 * Real.pi * Complex.I * ξ * (dMap x : ℝ))
      = Complex.exp (2 * Real.pi * Complex.I * (ξ / 2 : ℝ) * x) := by
    intro x; unfold dMap; push_cast; ring_nf
  have h2 : ∀ x : ℝ, Complex.exp (2 * Real.pi * Complex.I * ξ * (eMap x : ℝ))
      = Complex.exp (2 * Real.pi * Complex.I * (ξ / 6 : ℝ))
        * Complex.exp (2 * Real.pi * Complex.I * (ξ / 6 : ℝ) * x) := by
    intro x; unfold eMap; rw [← Complex.exp_add]; push_cast; ring_nf
  simp_rw [h1, h2]
  rw [integral_const_mul, integral_const_mul]
  simp [ENNReal.toReal_inv]
  ring

/-- **FROZEN.**  One step of the lattice walk: the phase is trivial inside the quadrant. -/
theorem nuHat_lattice_step {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) (x y : ℕ) :
    nuHat ν ((2 : ℝ) ^ (x + 1) * 3 ^ (y + 1))
      = (1 / 2 : ℂ) * nuHat ν ((2 : ℝ) ^ x * 3 ^ (y + 1))
        + (1 / 2 : ℂ) * nuHat ν ((2 : ℝ) ^ x * 3 ^ y) := by
  rw [nuHat_selfSimilar hν]
  have h2 : (2 : ℝ) ^ (x + 1) * 3 ^ (y + 1) / 2 = 2 ^ x * 3 ^ (y + 1) := by ring
  have h6 : (2 : ℝ) ^ (x + 1) * 3 ^ (y + 1) / 6 = ((2 ^ x * 3 ^ y : ℕ) : ℝ) := by
    push_cast; ring
  rw [h2, h6, exp_nat_phase]
  push_cast
  ring

/-- **FROZEN.**  `n` steps: a binomial average. -/
theorem nuHat_lattice_binomial {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) (x y n : ℕ) :
    nuHat ν ((2 : ℝ) ^ (x + n) * 3 ^ (y + n))
      = (1 / 2 : ℂ) ^ n * ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℂ) * nuHat ν ((2 : ℝ) ^ x * 3 ^ (y + n - k)) := by
  set G : ℕ → ℂ := fun m => nuHat ν ((2 : ℝ) ^ x * 3 ^ m) with hG
  show _ = (1 / 2 : ℂ) ^ n * ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * G (y + n - k)
  induction n generalizing y with
  | zero => simp [hG]
  | succ n ih =>
    rw [show x + (n + 1) = (x + n) + 1 by omega, show y + (n + 1) = (y + n) + 1 by omega,
      nuHat_lattice_step hν, show y + n + 1 = (y + 1) + n by omega, ih (y + 1), ih y]
    rw [Finset.sum_range_succ' _ (n + 1)]
    simp_rw [Nat.choose_succ_succ', Nat.cast_add, add_mul, Finset.sum_add_distrib]
    have e1 : ∀ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * G (y + 1 + n - (k + 1))
        = (n.choose k : ℂ) * G (y + n - k) := by
      intro k _; congr 2; omega
    have e2 : ∑ k ∈ Finset.range (n + 1), (n.choose (k + 1) : ℂ) * G (y + 1 + n - (k + 1))
        + ((n + 1).choose 0 : ℂ) * G (y + 1 + n - 0)
        = ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * G (y + 1 + n - k) := by
      rw [Finset.sum_range_succ, Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero,
        Finset.sum_range_succ' (fun k => (n.choose k : ℂ) * G (y + 1 + n - k))]
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul]
    rw [Finset.sum_congr rfl e1]
    linear_combination (1 / 2 : ℂ) ^ (n + 1) * e2 - (1 / 2 : ℂ) ^ n * e2

/-- **FROZEN.**  The mirror measure at the frequencies `2^x 3^(y+1)`. -/
theorem mirrorHat_lattice {ν μ : Measure ℝ} (hν : IsTwoMapMeasure ν) (hμ : μ = ν.map hMap)
    (x y : ℕ) :
    ∫ t, Complex.exp (2 * Real.pi * Complex.I * ((2 : ℝ) ^ (x + 1) * 3 ^ (y + 1) : ℝ) * t) ∂μ
      = nuHat ν ((2 : ℝ) ^ (x + 1) * 3 ^ y) := by
  have hh : Measurable hMap := by unfold hMap; fun_prop
  subst hμ
  rw [integral_map hh.aemeasurable (cont_e _).aestronglyMeasurable]
  unfold nuHat
  have h : ∀ t : ℝ,
      Complex.exp (2 * Real.pi * Complex.I * ((2 : ℝ) ^ (x + 1) * 3 ^ (y + 1) : ℝ) * (hMap t : ℝ))
        = Complex.exp (2 * Real.pi * Complex.I * ((2 : ℝ) ^ (x + 1) * 3 ^ y : ℝ) * t) := by
    intro t
    have := exp_nat_phase (2 ^ (x + 1) * 3 ^ y)
    rw [← one_mul (Complex.exp (2 * Real.pi * Complex.I * ((2 : ℝ) ^ (x + 1) * 3 ^ y : ℝ) * t)),
      ← this, ← Complex.exp_add]
    unfold hMap; push_cast; ring_nf
  simp_rw [h]

/-- **FROZEN.**  Every lattice value in the quadrant is bounded by the largest axis-side value it
averages: the transform cannot be larger inside than on the row it is averaged from. -/
theorem norm_nuHat_lattice_le {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) (x y n : ℕ) (B : ℝ)
    (hB : ∀ k, k ≤ n → ‖nuHat ν ((2 : ℝ) ^ x * 3 ^ (y + k))‖ ≤ B) :
    ‖nuHat ν ((2 : ℝ) ^ (x + n) * 3 ^ (y + n))‖ ≤ B := by
  rw [nuHat_lattice_binomial hν, norm_mul, norm_pow]
  have hsum : ‖∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℂ) * nuHat ν ((2 : ℝ) ^ x * 3 ^ (y + n - k))‖
        ≤ ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * B := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    rw [norm_mul, Complex.norm_natCast]
    simp only [Finset.mem_range] at hk
    rw [show y + n - k = y + (n - k) by omega]
    exact mul_le_mul_of_nonneg_left (hB (n - k) (by omega)) (Nat.cast_nonneg _)
  rw [← Finset.sum_mul] at hsum
  have hc : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) = 2 ^ n := by
    exact_mod_cast Nat.sum_range_choose n
  rw [hc] at hsum
  have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  rw [this]
  calc (1 / 2 : ℝ) ^ n * _ ≤ (1 / 2) ^ n * (2 ^ n * B) := by gcongr
    _ = B := by rw [← mul_assoc, ← mul_pow]; norm_num

end NormalNumbers.CollatzMirror
