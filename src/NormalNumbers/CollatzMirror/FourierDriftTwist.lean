/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.FourierMixedNormal

/-!
# Drift constants of the integer twists, and their `×2, ×3` invariance

Lane G, review lap 20.  For an integer `K ≠ 0` the lattice `F(x, y) = ν̂(K 2^x 3^y)` obeys the
same harmonic step as `K = 1` (`nuHat_int_lattice_step`: the phase `e(K 2^x 3^y)` is `1`), so it has
its own drift law along `12^a` with constant

  `K_K = ½ Σ_x ν̂(K 2^x) + Σ_{y ≥ 1} ν̂(K 3^y)`        (`driftTwist`, `tendsto_sqrt_mul_nuHat_twist`).

**Invariance** (`driftTwist_two_mul`, `driftTwist_three_mul`): `K_{2K} = K_K = K_{3K}`.  On the
Fourier side this says that `D = ½ Σ_x (T_2^x)_*(ν - λ) + Σ_{y ≥ 1} (T_3^y)_*(ν - λ)` (`T_m x = m x`
mod 1, `λ` Lebesgue), whose Fourier coefficients are the `K_K`, is a `×2, ×3`-invariant
distribution: the drift constants depend only on the `{2,3}`-free part of the twist.

**Edge** (`not_poly_decay_of_driftTwist_ne_zero`): if some `K_K ≠ 0`, then `ν̂` has no polynomial
decay (Fourier dimension `0`), since `‖ν̂(K 12^a)‖ ≥ c/√a`.  So the open node
`DriftDistributionNonzero` (some `K_K ≠ 0`) is weaker than `DriftConstantNonzero` (`K_1 ≠ 0`) and
already gives the sharp-order phenomenon.
-/

namespace NormalNumbers.CollatzMirror

open MeasureTheory Filter Topology Finset
open NormalNumbers.ConjecturePoolCollatzFourier

/-- The drift constant of the lattice twisted by `K`. -/
noncomputable def driftTwist (ν : Measure ℝ) (K : ℤ) : ℂ :=
  (1 / 2 : ℂ) * ∑' x : ℕ, nuHat ν ((K : ℝ) * 2 ^ x) + ∑' y : ℕ, nuHat ν ((K : ℝ) * 3 ^ (y + 1))

theorem driftTwist_one (ν : Measure ℝ) : driftTwist ν 1 = driftConstant ν := by
  simp [driftTwist, driftConstant]

theorem summable_twist_two {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) {K : ℤ} (hK : K ≠ 0) :
    Summable fun x : ℕ => ‖nuHat ν ((K : ℝ) * 2 ^ x)‖ := by
  obtain ⟨M, -, hM⟩ := exists_uniform_axes_int
  exact summable_of_sum_range_le (fun _ => norm_nonneg _) (hM ν hν K hK).1

theorem summable_twist_three {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) {K : ℤ} (hK : K ≠ 0) :
    Summable fun y : ℕ => ‖nuHat ν ((K : ℝ) * 3 ^ y)‖ := by
  obtain ⟨M, -, hM⟩ := exists_uniform_axes_int
  exact summable_of_sum_range_le (fun _ => norm_nonneg _) (hM ν hν K hK).2

/-! ### The twisted drift law -/

/-- **The twisted drift law.**  `√(πa) ν̂(K 2^{2a} 3^a) → K_K` for every integer `K ≠ 0`. -/
theorem tendsto_sqrt_mul_nuHat_twist {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) {K : ℤ}
    (hK : K ≠ 0) :
    Tendsto (fun a : ℕ => (Real.sqrt (Real.pi * a) : ℂ) *
      nuHat ν ((K : ℝ) * 2 ^ (2 * a) * 3 ^ a)) atTop (𝓝 (driftTwist ν K)) := by
  open BinomialLocal in
  set X : ℕ → ℂ := fun j => nuHat ν ((K : ℝ) * 2 ^ j) with hX
  set Y : ℕ → ℂ := fun j => nuHat ν ((K : ℝ) * 3 ^ (j + 1)) with hY
  set f : ℕ → ℕ → ℂ := fun a j => if j < 2 * a then (wx a j : ℂ) * X j else 0 with hf
  set g : ℕ → ℕ → ℂ := fun a j => if j < a then (wy a (j + 1) : ℂ) * Y j else 0 with hg
  have hsplit : ∀ a : ℕ, 1 ≤ a → (Real.sqrt (Real.pi * a) : ℂ) *
      nuHat ν ((K : ℝ) * 2 ^ (2 * a) * 3 ^ a) = ∑' j, f a j + ∑' j, g a j := by
    intro a ha
    rw [nuHat_int_exit_formula hν K (2 * a) a ha, mul_add,
      tsum_eq_sum (s := Finset.range (2 * a)) (fun j hj => by simp [hf] at hj ⊢; omega),
      tsum_eq_sum (s := Finset.range a) (fun j hj => by simp [hg] at hj ⊢; omega),
      sum_Icc_one_eq_sum_range, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Finset.mem_range] at hj
      simp only [hf, if_pos hj, wx, hX, pow_zero, mul_one]
      push_cast
      ring
    · refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Finset.mem_range] at hj
      simp only [hg, if_pos hj, wy, hY, pow_zero, mul_one]
      push_cast
      ring
  have hS2 := summable_twist_two hν hK
  have hS3 := summable_twist_three hν hK
  have hfl : Tendsto (fun a => ∑' j, f a j) atTop (𝓝 (∑' j, (1 / 2 : ℂ) * X j)) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun j => Real.sqrt Real.pi * ‖X j‖)
      (hS2.mul_left _) (fun j => ?_) (Eventually.of_forall fun a j => ?_)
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
      (((summable_nat_add_iff 1).mpr hS3).mul_left _) (fun j => ?_)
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

/-! ### Invariance under `×2` and `×3` -/

/-- **`K_{2K} = K_K`.** -/
theorem driftTwist_two_mul {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) {K : ℤ} (hK : K ≠ 0) :
    driftTwist ν (2 * K) = driftTwist ν K := by
  have hS2 := (summable_twist_two hν hK).of_norm
  have hS3 := (summable_twist_three hν hK).of_norm
  have hS3' : Summable fun y : ℕ => nuHat ν ((K : ℝ) * 3 ^ (y + 1)) :=
    (summable_nat_add_iff 1).mpr hS3
  -- the `2^x` axis shifts by one
  have hx : ∑' x : ℕ, nuHat ν (((2 * K : ℤ) : ℝ) * 2 ^ x) =
      ∑' x : ℕ, nuHat ν ((K : ℝ) * 2 ^ x) - nuHat ν (K : ℝ) := by
    rw [hS2.tsum_eq_zero_add]
    simp only [pow_zero, mul_one]
    have : (fun x : ℕ => nuHat ν (((2 * K : ℤ) : ℝ) * 2 ^ x)) =
        fun x : ℕ => nuHat ν ((K : ℝ) * 2 ^ (x + 1)) := by
      funext x; congr 1; push_cast; ring
    rw [this]; ring
  -- the `3^y` axis: one lattice step at `x = 0`
  have hstep : ∀ y : ℕ, nuHat ν (((2 * K : ℤ) : ℝ) * 3 ^ (y + 1)) =
      (1 / 2 : ℂ) * nuHat ν ((K : ℝ) * 3 ^ (y + 1)) + (1 / 2 : ℂ) * nuHat ν ((K : ℝ) * 3 ^ y) := by
    intro y
    have := nuHat_int_lattice_step hν K 0 y
    simp only [pow_zero, mul_one, zero_add, pow_one] at this
    rw [← this]; congr 1; push_cast; ring
  have hy : ∑' y : ℕ, nuHat ν (((2 * K : ℤ) : ℝ) * 3 ^ (y + 1)) =
      ∑' y : ℕ, nuHat ν ((K : ℝ) * 3 ^ (y + 1)) + (1 / 2 : ℂ) * nuHat ν (K : ℝ) := by
    simp_rw [hstep]
    rw [(hS3'.mul_left _).tsum_add (hS3.mul_left _), tsum_mul_left, tsum_mul_left,
      hS3.tsum_eq_zero_add]
    simp only [pow_zero, mul_one]
    ring
  unfold driftTwist
  rw [hx, hy]
  ring

/-- **`K_{3K} = K_K`.** -/
theorem driftTwist_three_mul {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) {K : ℤ} (hK : K ≠ 0) :
    driftTwist ν (3 * K) = driftTwist ν K := by
  have hK3 : (3 * K : ℤ) ≠ 0 := by omega
  have hS2 := (summable_twist_two hν hK).of_norm
  have hA := (summable_twist_two hν hK3).of_norm
  have hS3 := (summable_twist_three hν hK).of_norm
  have hS3' : Summable fun y : ℕ => nuHat ν ((K : ℝ) * 3 ^ (y + 1)) :=
    (summable_nat_add_iff 1).mpr hS3
  -- one lattice step at `y = 0`
  have hstep : ∀ x : ℕ, nuHat ν (((3 * K : ℤ) : ℝ) * 2 ^ (x + 1)) =
      (1 / 2 : ℂ) * nuHat ν (((3 * K : ℤ) : ℝ) * 2 ^ x) +
        (1 / 2 : ℂ) * nuHat ν ((K : ℝ) * 2 ^ x) := by
    intro x
    have := nuHat_int_lattice_step hν K x 0
    simp only [pow_zero, mul_one, zero_add, pow_one] at this
    have e1 : ((3 * K : ℤ) : ℝ) * 2 ^ (x + 1) = (K : ℝ) * 2 ^ (x + 1) * 3 := by push_cast; ring
    have e2 : ((3 * K : ℤ) : ℝ) * 2 ^ x = (K : ℝ) * 2 ^ x * 3 := by push_cast; ring
    rw [e1, e2, this]
  have h0 : ∑' x : ℕ, nuHat ν (((3 * K : ℤ) : ℝ) * 2 ^ x) =
      nuHat ν (((3 * K : ℤ) : ℝ)) + ∑' x : ℕ, nuHat ν (((3 * K : ℤ) : ℝ) * 2 ^ (x + 1)) := by
    rw [hA.tsum_eq_zero_add]; simp only [pow_zero, mul_one]
  have h1 : ∑' x : ℕ, nuHat ν (((3 * K : ℤ) : ℝ) * 2 ^ (x + 1)) =
      (1 / 2 : ℂ) * ∑' x : ℕ, nuHat ν (((3 * K : ℤ) : ℝ) * 2 ^ x) +
        (1 / 2 : ℂ) * ∑' x : ℕ, nuHat ν ((K : ℝ) * 2 ^ x) := by
    simp_rw [hstep]
    rw [(hA.mul_left _).tsum_add (hS2.mul_left _), tsum_mul_left, tsum_mul_left]
  have hAeq : ∑' x : ℕ, nuHat ν (((3 * K : ℤ) : ℝ) * 2 ^ x) =
      2 * nuHat ν (((3 * K : ℤ) : ℝ)) + ∑' x : ℕ, nuHat ν ((K : ℝ) * 2 ^ x) := by
    rw [h1] at h0
    linear_combination 2 * h0
  have hy : ∑' y : ℕ, nuHat ν (((3 * K : ℤ) : ℝ) * 3 ^ (y + 1)) =
      ∑' y : ℕ, nuHat ν ((K : ℝ) * 3 ^ (y + 1)) - nuHat ν (((3 * K : ℤ) : ℝ)) := by
    rw [hS3'.tsum_eq_zero_add]
    have : (fun y : ℕ => nuHat ν (((3 * K : ℤ) : ℝ) * 3 ^ (y + 1))) =
        fun y : ℕ => nuHat ν ((K : ℝ) * 3 ^ (y + 1 + 1)) := by
      funext y; congr 1; push_cast; ring
    rw [this]
    have e : (K : ℝ) * 3 ^ (0 + 1) = ((3 * K : ℤ) : ℝ) := by push_cast; ring
    rw [e]; ring
  unfold driftTwist
  rw [hAeq, hy]
  ring

/-- `K_{2^i 3^j K} = K_K`: the drift constant depends only on the `{2,3}`-free part. -/
theorem driftTwist_smooth_mul {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) {K : ℤ} (hK : K ≠ 0)
    (i j : ℕ) : driftTwist ν (2 ^ i * 3 ^ j * K) = driftTwist ν K := by
  induction i with
  | zero =>
    induction j with
    | zero => simp
    | succ j ih =>
      have h0 : (3 ^ j * K : ℤ) ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) hK
      rw [show (2 : ℤ) ^ 0 * 3 ^ (j + 1) * K = 3 * (3 ^ j * K) by ring,
        driftTwist_three_mul hν h0]
      simpa using ih
  | succ i ih =>
    have h0 : (2 ^ i * 3 ^ j * K : ℤ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))) hK
    rw [show (2 : ℤ) ^ (i + 1) * 3 ^ j * K = 2 * (2 ^ i * 3 ^ j * K) by ring,
      driftTwist_two_mul hν h0, ih]

/-! ### The edge to Fourier dimension zero -/

/-- If `K_K ≠ 0`, then `‖ν̂(K 12^a)‖ ≥ c/√a` for all large `a`. -/
theorem exists_lower_bound_nuHat_twist {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) {K : ℤ}
    (hK : K ≠ 0) (hD : driftTwist ν K ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ a : ℕ in atTop,
      c / Real.sqrt a ≤ ‖nuHat ν ((K : ℝ) * 2 ^ (2 * a) * 3 ^ a)‖ := by
  have hD : 0 < ‖driftTwist ν K‖ := norm_pos_iff.mpr hD
  have hπ : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hlim := (tendsto_sqrt_mul_nuHat_twist hν hK).norm
  refine ⟨‖driftTwist ν K‖ / 2 / Real.sqrt Real.pi, by positivity, ?_⟩
  filter_upwards [hlim.eventually_const_lt (half_lt_self hD), eventually_ge_atTop 1] with a h ha
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr (by exact_mod_cast ha)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sqrt_mul Real.pi_pos.le] at h
  rw [div_le_iff₀ hsa, div_le_iff₀ hπ]
  linarith

/-- **Open node.**  Some drift constant of an integer twist is nonzero: the `×2, ×3`-invariant
distribution `D` (module docstring) is not `0`.  Weaker than `DriftConstantNonzero` (`K = 1`).
Evidence: `K_1 ≈ -0.773 + 0.294i` numerically (lap-1 probe).  No mechanism: an
effective tail of `Σ_x ν̂(K 2^x)` is needed for every single `K` (the Maze row "K ≠ 0 by
certified numerics"), and positivity arguments on `D = lim (μ_N - (3N/2 - 1)λ)` lose a constant
factor against the main term. -/
def DriftDistributionNonzero (ν : Measure ℝ) : Prop :=
  ∃ K : ℤ, K ≠ 0 ∧ driftTwist ν K ≠ 0

/-- **Edge: Fourier dimension zero.**  If some twisted drift constant is nonzero, `ν̂` has no
polynomial decay. -/
@[blueprint (title := "Collatz mirror measure: a nonzero twisted drift constant forbids polynomial Fourier decay")]
theorem not_poly_decay_of_driftTwist_ne_zero {ν : Measure ℝ} (hν : IsTwoMapMeasure ν)
    (hD : DriftDistributionNonzero ν) :
    ¬ ∃ α C : ℝ, 0 < α ∧ ∀ ξ : ℝ, 1 ≤ |ξ| → ‖nuHat ν ξ‖ ≤ C * |ξ| ^ (-α) := by
  rintro ⟨α, C, hα, hC⟩
  obtain ⟨K, hK, hDK⟩ := hD
  obtain ⟨c, hc, hev⟩ := exists_lower_bound_nuHat_twist hν hK hDK
  have hK1 : (1 : ℝ) ≤ |(K : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hK
  -- `√a · 12^{-αa} → 0`
  have hlim : Tendsto (fun a : ℕ => (a : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-(α * Real.log 12) * a))
      atTop (𝓝 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / 2) (α * Real.log 12)
      (mul_pos hα (Real.log_pos (by norm_num)))).comp tendsto_natCast_atTop_atTop
  have hC0 : 0 < C + 1 := by
    have := hC (K : ℝ) hK1
    have h0 : 0 ≤ C * |(K : ℝ)| ^ (-α) := (norm_nonneg _).trans this
    have hp : 0 < |(K : ℝ)| ^ (-α) := Real.rpow_pos_of_pos (by linarith) _
    have : 0 ≤ C := nonneg_of_mul_nonneg_left h0 hp
    linarith
  have hsmall := hlim.eventually (gt_mem_nhds (show (0 : ℝ) < c / (C + 1) by positivity))
  obtain ⟨a, haN⟩ := (hev.and ((eventually_ge_atTop 1).and hsmall)).exists_forall_of_atTop
  obtain ⟨hlow, ha1, hsm⟩ := haN a le_rfl
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha1
  set ξ : ℝ := (K : ℝ) * 2 ^ (2 * a) * 3 ^ a with hξ
  have h12 : (2 : ℝ) ^ (2 * a) * 3 ^ a = 12 ^ a := by
    rw [pow_mul, ← mul_pow]; norm_num
  have habs : |ξ| = |(K : ℝ)| * 12 ^ a := by
    rw [hξ, mul_assoc, h12, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 12 ^ a)]
  have h12ge : (1 : ℝ) ≤ 12 ^ a := one_le_pow₀ (by norm_num)
  have hξ1 : 1 ≤ |ξ| := by rw [habs]; nlinarith
  have hup := hC ξ hξ1
  -- `|ξ|^{-α} ≤ 12^{-αa} = exp(-α log 12 · a)`
  have hpow : |ξ| ^ (-α) ≤ Real.exp (-(α * Real.log 12) * a) := by
    have h1 : |ξ| ^ (-α) ≤ ((12 : ℝ) ^ a) ^ (-α) := by
      apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
      rw [habs]; nlinarith
    refine h1.trans (le_of_eq ?_)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Real.rpow_def_of_pos (by norm_num)]
    congr 1; ring
  have hsq : Real.sqrt a = (a : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
  have hCnn : 0 ≤ C := by
    have h0 : 0 ≤ C * |ξ| ^ (-α) := (norm_nonneg _).trans hup
    exact nonneg_of_mul_nonneg_left h0 (Real.rpow_pos_of_pos (by linarith) _)
  have hchain : c / Real.sqrt a ≤ C * Real.exp (-(α * Real.log 12) * a) :=
    hlow.trans (hup.trans (mul_le_mul_of_nonneg_left hpow hCnn))
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha0
  rw [div_le_iff₀ hsa] at hchain
  have : c ≤ (C + 1) * ((a : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-(α * Real.log 12) * a)) := by
    rw [← hsq]
    have he : 0 ≤ Real.exp (-(α * Real.log 12) * a) := (Real.exp_pos _).le
    nlinarith
  have hsm' : (C + 1) * ((a : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-(α * Real.log 12) * a)) < c := by
    rw [lt_div_iff₀ hC0] at hsm; linarith
  linarith

end NormalNumbers.CollatzMirror
