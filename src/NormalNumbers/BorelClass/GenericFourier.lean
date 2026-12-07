/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.GenericAffine
import NormalNumbers.BorelClass.AffineSecondMoment

/-!
# The all-degree finite Fourier count and its exponent budget

A single Fourier witness propagates at the same horizon through the `q = 1`
slice, giving `M²` distinct roots at height `(d+1) H (4M)^d` and mode radius
`(2M+1) K`. Thus a height/mode count `T^θ R^ρ` fits this consumer when
`d θ + ρ < 2`. The cubic full-property count does not supply a cubic finite
Fourier count: the exact transport law changes the input mode to `q h`.

The analytic input below remains open. No all-degree lag estimate is
postulated or obtained by adding a degree parameter to the parked route.
-/

namespace NormalNumbers.BorelClass.GenericFourier

open Filter Topology
open NormalNumbers GenericAffine AffineFourier PrimitiveTriples AffineHeight
open scoped BigOperators

set_option maxHeartbeats 800000

/-- Distinct degree-at-most-`d`, height-at-most-`T` irrational roots in `(0,1)`
with a deviation at this one common horizon. -/
def fourierBadPoints (b d N R : ℕ) (delta : ℝ) (T : ℕ) : Set ℝ :=
  GenericAffine.badPoints (fun _ => False) d T ∩ {x | FourierDeviant b N R delta x}

theorem fourierBadPoints_finite (b d N R : ℕ) (delta : ℝ) (T : ℕ) :
    (fourierBadPoints b d N R delta T).Finite :=
  (GenericAffine.badPoints_finite (fun _ => False) d T).subset Set.inter_subset_left

/-- The finite statistic retains the height construction in every degree,
but only the two-parameter slice transports one fixed input mode. -/
@[blueprint (title := "One Fourier deviation amplifies to M squared roots in every degree")]
theorem unitSlice_fourier_lower (b : ℕ) {d H : ℕ} {x : ℝ}
    (hx : x ∈ GenericAffine.badPoints (fun _ => False) d H)
    (h : ℤ) (hh : h ≠ 0) (N M : ℕ) (delta : ℝ)
    (hdev : delta ≤ ‖fourierMean (orbit b x) h N‖) :
    M ^ 2 ≤ (fourierBadPoints b d N ((2 * M + 1) * h.natAbs) delta
      (height d H M)).ncard := by
  calc
    M ^ 2 = (unitSlice M).card := (card_unitSlice M).symm
    _ = (↑(unitSlice M) : Set Triple).ncard := (Set.ncard_coe_finset _).symm
    _ ≤ _ := by
      apply Set.ncard_le_ncard_of_injOn (point x)
        (ht := fourierBadPoints_finite _ _ _ _ _ _)
      · intro t ht
        refine ⟨GenericAffine.point_mem_badPoints (fun _ _ _ _ h => h) hx
          (unitSlice_mem_box ht), ?_⟩
        refine ⟨(denom t : ℤ) * h, Int.mul_ne_zero ?_ hh, ?_, ?_⟩
        · exact_mod_cast (denom_pos_of_mem_unitSlice ht).ne'
        · rw [Int.natAbs_mul, Int.natAbs_natCast]
          exact Nat.mul_le_mul_right h.natAbs (denom_le_of_mem_unitSlice ht)
        · rw [fourierMean_point (denom_pos_of_mem_unitSlice ht) b x h N]
          simpa [(mem_unitSlice.mp ht).2.2.1] using hdev
      · intro t ht u hu he
        exact point_injective x hx.1 M (unitSlice_mem_primitive ht)
          (unitSlice_mem_primitive hu) he

/-- The exact finite second-moment consumer, with the degree parameter in
the actual root set rather than only in a proposed analytic hypothesis. -/
@[blueprint (title := "All-degree Fourier exceptions obey the full mode second-moment budget")]
theorem count_mul_sq_le (b d N R T : ℕ) {delta : ℝ} (hd : 0 ≤ delta) :
    ((fourierBadPoints b d N R delta T).ncard : ℝ) * delta ^ 2 ≤
      ∑ h ∈ AffineSecondMoment.modes R,
        AffineSecondMoment.moment
          (GenericAffine.badPoints_finite (fun _ => False) d T).toFinset b N h := by
  classical
  have he : fourierBadPoints b d N R delta T =
      ↑((GenericAffine.badPoints_finite (fun _ => False) d T).toFinset.filter
        (FourierDeviant b N R delta)) := by
    ext x
    simp [fourierBadPoints]
  rw [he, Set.ncard_coe_finset]
  exact AffineSecondMoment.count_mul_sq_le _ _ _ _ hd

/-- Open input. The horizon
exponent may depend on degree; the same horizon must work for every root
and every mode in the counted box. No instance is asserted. -/
def DegreePolynomialFourierScarcity (b : ℕ) : Prop :=
  ∀ d : ℕ, 0 < d → ∃ kappa : ℕ, ∀ H K J : ℕ, ∃ C M₀ : ℕ, 0 < C ∧
    ∀ M N : ℕ, M₀ ≤ M → 1 ≤ M →
      C * (H + K + J + M + 1) ^ kappa ≤ N →
      (fourierBadPoints b d N ((2 * M + 1) * K)
        ((1 : ℝ) / (J + 1 : ℕ)) (height d H M)).ncard < M ^ 2

/-- A finite-Fourier input reaching the actual all-algebraic headline. -/
@[blueprint (title := "Degree-dependent polynomial Fourier scarcity implies the Borel conjecture")]
theorem borel_of_polynomialFourierScarcity (b : ℕ) (hb : 2 ≤ b)
    (hscar : DegreePolynomialFourierScarcity b) : Amplify.BorelConjecture b := by
  change AllAlgebraic (IsNormal b)
  by_contra hbad
  obtain ⟨d, H, hd, _, x, hx⟩ :=
    GenericAffine.exists_badPoints_of_failure (SquareClassCount.normal_affineStable b hb) hbad
  obtain ⟨h, hh, delta, hdelta, hlate⟩ :=
    cofinally_fourierDeviant_of_not_normal b hb x hx.2.2.2.1
  obtain ⟨J, hJ⟩ := exists_nat_one_div_lt hdelta
  obtain ⟨kappa, hkappa⟩ := hscar d hd
  obtain ⟨C, M₀, _, hcount⟩ := hkappa H h.natAbs J
  let M := max M₀ 1
  obtain ⟨N, hN, hdev⟩ := hlate (C * (H + h.natAbs + J + M + 1) ^ kappa)
  have hx' : x ∈ GenericAffine.badPoints (fun _ => False) d H :=
    ⟨hx.1, hx.2.1, hx.2.2.1, by simp, hx.2.2.2.2⟩
  have hthreshold : ((1 : ℝ) / (J + 1 : ℕ)) ≤
      ‖fourierMean (orbit b x) h N‖ := by
    simpa [Nat.cast_add, Nat.cast_one] using hJ.le.trans hdev
  have hlower := unitSlice_fourier_lower b hx' h hh N M _ hthreshold
  have hupper := hcount M N (le_max_left _ _) (le_max_right _ _) hN
  omega

/-- The growing mode radius has a real exponent cost. This bound is at the
actual amplifier height and allows all fixed constants to depend on degree. -/
theorem eventually_power_budget {d H K : ℕ} {theta rho C : ℝ}
    (hrho : 0 ≤ rho) (hbudget : (d : ℝ) * theta + rho < 2) :
    ∀ᶠ M : ℕ in atTop,
      C * (height d H M : ℝ) ^ theta * (((2 * M + 1) * K : ℕ) : ℝ) ^ rho <
        (M : ℝ) ^ 2 := by
  let A : ℝ := (d + 1 : ℕ) * H * 4 ^ d
  let B : ℝ := 3 * K
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have ht : Tendsto (fun M : ℕ => (M : ℝ) ^ (-(2 - ((d : ℝ) * theta + rho))))
      atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith : 0 < 2 - ((d : ℝ) * theta + rho))).comp
      tendsto_natCast_atTop_atTop
  have ht' := ht.const_mul (max C 0 * A ^ theta * B ^ rho)
  simp only [mul_zero] at ht'
  have hsmall : ∀ᶠ M : ℕ in atTop,
      (max C 0 * A ^ theta * B ^ rho) *
        (M : ℝ) ^ (-(2 - ((d : ℝ) * theta + rho))) < 1 :=
    by simpa using ht'.eventually_lt_const (by norm_num : (0 : ℝ) < 1)
  filter_upwards [hsmall, eventually_ge_atTop 1] with M hsmall hM
  have hMR : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have he : (height d H M : ℝ) = A * (M : ℝ) ^ d := by
    simp [height, A, mul_pow]; ring
  have hm : (((2 * M + 1) * K : ℕ) : ℝ) ≤ B * M := by
    dsimp [B]
    push_cast
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    nlinarith [show (0 : ℝ) ≤ K from Nat.cast_nonneg K]
  have hscale : max C 0 * (height d H M : ℝ) ^ theta * (B * M) ^ rho =
      ((max C 0 * A ^ theta * B ^ rho) *
        (M : ℝ) ^ (-(2 - ((d : ℝ) * theta + rho)))) * (M : ℝ) ^ 2 := by
    rw [he, Real.mul_rpow hA (by positivity), ← Real.rpow_natCast_mul hMR.le,
      Real.mul_rpow hB hMR.le]
    rw [← Real.rpow_natCast (M : ℝ) 2]
    rw [mul_assoc (max C 0 * A ^ theta * B ^ rho), ← Real.rpow_add hMR]
    norm_num only [Nat.cast_ofNat]
    rw [show -(2 - ((d : ℝ) * theta + rho)) + 2 = (d : ℝ) * theta + rho by ring,
      Real.rpow_add hMR]
    ring
  calc
    _ ≤ max C 0 * (height d H M : ℝ) ^ theta * (B * M) ^ rho := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg (by positivity) _)
      · exact Real.rpow_le_rpow (by positivity) hm hrho
      · positivity
      · positivity
    _ < (M : ℝ) ^ 2 := by
      rw [hscale]
      simpa using mul_lt_mul_of_pos_right hsmall (pow_pos hMR 2)

/-- Exact integer control of all growing parameters in the common horizon.
The degree is positive, so its height power also dominates the mode radius. -/
theorem parameter_bound (d H K J M : ℕ) (hd : 0 < d) (hM : 1 ≤ M) :
    height d H M + (2 * M + 1) * K + J + 1 ≤
      ((d + 1) * H * 4 ^ d + 3 * K + J + 1) * M ^ d := by
  have hMd : M ≤ M ^ d := by simpa using Nat.pow_le_pow_right hM hd
  have h1d : 1 ≤ M ^ d := one_le_pow₀ hM
  have he : height d H M = ((d + 1) * H * 4 ^ d) * M ^ d := by
    simp only [height, mul_pow]; ring
  rw [he]
  nlinarith [Nat.mul_le_mul_left K hMd, Nat.mul_le_mul_left J h1d]

/-- Open quantitative input.
For each degree the height and mode exponents must satisfy the actual
two-parameter amplifier budget. A single polynomial horizon works for
every root and mode at every larger observation time. Constants may depend
on degree and threshold, but not on height, mode radius, or horizon.
No cancellation mechanism or instance of this input is currently known. -/
def DegreeFourierPowerBound (b : ℕ) : Prop :=
  ∀ d : ℕ, 0 < d → ∃ theta rho : ℝ, 0 ≤ theta ∧ 0 ≤ rho ∧
    (d : ℝ) * theta + rho < 2 ∧ ∃ kappa : ℕ, ∀ J : ℕ, ∃ C : ℕ, 0 < C ∧
      ∀ T R N : ℕ, C * (T + R + J + 1) ^ kappa ≤ N →
        ((fourierBadPoints b d N R ((1 : ℝ) / (J + 1 : ℕ)) T).ncard : ℝ) ≤
          C * (T : ℝ) ^ theta * (R : ℝ) ^ rho

/-- The degree/height/mode count pays the precise amplifier cost. In
degree `d`, an input horizon of power `kappa` becomes power `d*kappa`
in the amplification parameter, with constants still allowed to depend
on the fixed seed height, mode and threshold. -/
@[blueprint (title := "Height and frequency powers below d theta plus rho equals two give Fourier scarcity")]
theorem polynomialFourierScarcity_of_powerBound {b : ℕ}
    (hbound : DegreeFourierPowerBound b) : DegreePolynomialFourierScarcity b := by
  intro d hd
  obtain ⟨theta, rho, _, hrho, hbudget, kappa, hbound⟩ := hbound d hd
  refine ⟨d * kappa, ?_⟩
  intro H K J
  obtain ⟨C, hC, hbound⟩ := hbound J
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp
    (eventually_power_budget (H := H) (K := K) (C := (C : ℝ)) hrho hbudget)
  let D := (d + 1) * H * 4 ^ d + 3 * K + J + 1
  refine ⟨C * D ^ kappa, M₀, Nat.mul_pos hC (pow_pos (by dsimp [D]; omega) _), ?_⟩
  intro M N hM₀' hM hN
  have htime : C * (height d H M + (2 * M + 1) * K + J + 1) ^ kappa ≤ N := by
    calc
      _ ≤ C * (D * M ^ d) ^ kappa := by
        exact Nat.mul_le_mul_left C (Nat.pow_le_pow_left (parameter_bound d H K J M hd hM) _)
      _ = (C * D ^ kappa) * M ^ (d * kappa) := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ (C * D ^ kappa) * (H + K + J + M + 1) ^ (d * kappa) := by
        gcongr
        omega
      _ ≤ N := hN
  have hcount := hbound (height d H M) ((2 * M + 1) * K) N htime
  have hlt := hcount.trans_lt (hM₀ M hM₀')
  exact_mod_cast hlt

@[blueprint (title := "All-degree polynomial height and frequency count bounds imply Borel normality")]
theorem borel_of_powerBound (b : ℕ) (hb : 2 ≤ b)
    (hbound : DegreeFourierPowerBound b) : Amplify.BorelConjecture b :=
  borel_of_polynomialFourierScarcity b hb (polynomialFourierScarcity_of_powerBound hbound)

/-- A linear loss from summing modes requires a height exponent below `1/d`,
not the full-property threshold `3/d`. -/
theorem linear_mode_budget_iff {d : ℕ} (hd : 0 < d) (theta : ℝ) :
    (d : ℝ) * theta + 1 < 2 ↔ theta < 1 / (d : ℝ) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  rw [lt_div_iff₀ hdR]
  constructor <;> intro h <;> nlinarith

/-- No fixed positive height exponent can meet this budget in all degrees,
even if the nonnegative mode exponent varies with degree. -/
theorem no_uniform_positive_height_exponent {theta : ℝ} (htheta : 0 < theta) :
    ¬ ∀ d : ℕ, 0 < d → ∃ rho : ℝ, 0 ≤ rho ∧ (d : ℝ) * theta + rho < 2 := by
  intro h
  apply GenericAffine.no_uniform_positive_exponent htheta
  intro d hd
  obtain ⟨rho, hrho, hbudget⟩ := h d hd
  linarith

/-- A mode loss of exponent two already exhausts the slice, even with no
height loss. This excludes an exponent budget, not normality itself. -/
theorem no_budget_of_two_le_modeExponent {d : ℕ} {theta rho : ℝ}
    (htheta : 0 ≤ theta) (hrho : 2 ≤ rho) :
    ¬ (d : ℝ) * theta + rho < 2 := by
  have : 0 ≤ (d : ℝ) * theta := mul_nonneg (Nat.cast_nonneg _) htheta
  linarith

/-- Known-answer control: an exponent affordable for the cubic full-property
count can fail the finite Fourier count even before paying for modes. -/
theorem cubic_budget_does_not_imply_fourier_budget :
    (2 : ℝ) * 1 < 3 ∧ ¬ ((2 : ℝ) * 1 + 0 < 2) := by norm_num

/-- Positive budget control in every positive degree, including a linear
mode loss. This asserts only the exponent arithmetic, not the count bound. -/
theorem feasible_budget (d : ℕ) (hd : 0 < d) :
    (d : ℝ) * (1 / (2 * d)) + 1 < 2 := by
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have he : (d : ℝ) * (1 / (2 * d)) = 1 / 2 := by field_simp
  rw [he]
  norm_num

/-- Constant-orbit control for the precise finite statistic. -/
theorem norm_fourierMean_base_one (x : ℝ) (h : ℤ) {N : ℕ} (hN : 0 < N) :
    ‖fourierMean (orbit 1 x) h N‖ = 1 := by
  rw [fourierMean_orbit_eq_rawMean]
  have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  simp only [rawMean, Nat.cast_one, one_pow, mul_one, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  rw [mul_div_cancel_left₀ _ hNC, DecayAeNormal.norm_ee]

/-- Known-false sibling: a constant radix orbit cannot satisfy the same
common-horizon count input. Irrational algebraic roots are retained, so
this control does not rely on admitting rational points to the family. -/
@[blueprint (title := "Constant radix orbits refute the all-degree Fourier scarcity input")]
theorem not_polynomialFourierScarcity_one : ¬ DegreePolynomialFourierScarcity 1 := by
  intro hscar
  have hbad : ¬ AllAlgebraic (fun _ => False) := by
    intro hall
    exact GenericAffine.not_degreeScarcity_false
      ((allAlgebraic_iff_degreeScarcity (fun _ _ _ _ h => h)).mp hall)
  obtain ⟨d, H, hd, _, x, hx⟩ :=
    GenericAffine.exists_badPoints_of_failure (fun _ _ _ _ h => h) hbad
  obtain ⟨kappa, hkappa⟩ := hscar d hd
  obtain ⟨C, M₀, _, hcount⟩ := hkappa H 1 0
  let M := max M₀ 1
  let N := max (C * (H + 1 + 0 + M + 1) ^ kappa) 1
  have hN : 0 < N := lt_of_lt_of_le (by decide : 0 < 1) (le_max_right _ _)
  have hlower := unitSlice_fourier_lower 1 hx 1 (by norm_num) N M 1
    (le_of_eq (norm_fourierMean_base_one x 1 hN).symm)
  have hupper := hcount M N (le_max_left _ _) (le_max_right _ _) (le_max_left _ _)
  norm_num only [Int.natAbs_one, Nat.cast_zero, Nat.zero_add, Nat.cast_one,
    one_div_one] at hlower hupper
  omega

theorem not_powerBound_one : ¬ DegreeFourierPowerBound 1 :=
  fun h => not_polynomialFourierScarcity_one (polynomialFourierScarcity_of_powerBound h)

end NormalNumbers.BorelClass.GenericFourier
