/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.SquareHorizon

/-!
# Uniformity forced by a subcritical Fourier count

Square-horizon power bounds recover the every-horizon bounds, preserving all
three exponents. The affine amplifier also tests the quantitative strength of
the count: below its exponent budget, even one exception can be amplified.
-/

namespace NormalNumbers.BorelClass.FourierUniformity

open NormalNumbers GenericAffine AffineFourier GenericFourier SquareHorizon
open Filter Topology

set_option maxHeartbeats 800000

/-- The preceding positive square loses at most a factor four in time. -/
theorem le_four_mul_sqrt_sq {N : ℕ} (hN : 0 < N) :
    N ≤ 4 * Nat.sqrt N ^ 2 := by
  have hj : 1 ≤ Nat.sqrt N := Nat.le_sqrt.2 (by omega)
  have hnext := Nat.lt_succ_sqrt N
  nlinarith [sq_nonneg ((Nat.sqrt N : ℤ) - 1)]

/-- Uniform set inclusion: every exceptional root and its witness mode
survive at the preceding square, at half the deviation threshold. -/
theorem badPoints_subset_square (b d N R J T : ℕ)
    (hN : 6 * (J + 1) ≤ Nat.sqrt N) :
    fourierBadPoints b d N R ((1 : ℝ) / (J + 1 : ℕ)) T ⊆
      fourierBadPoints b d (Nat.sqrt N ^ 2) R ((1 : ℝ) / (2 * J + 2 : ℕ)) T := by
  rintro x ⟨hx, h, hh, hR, hdev⟩
  refine ⟨hx, h, hh, hR, ?_⟩
  simpa [Nat.mul_add] using square_fourierMean_lower b x h hN hdev

theorem count_le_square (b d N R J T : ℕ)
    (hN : 6 * (J + 1) ≤ Nat.sqrt N) :
    (fourierBadPoints b d N R ((1 : ℝ) / (J + 1 : ℕ)) T).ncard ≤
      (fourierBadPoints b d (Nat.sqrt N ^ 2) R
        ((1 : ℝ) / (2 * J + 2 : ℕ)) T).ncard :=
  Set.ncard_le_ncard (badPoints_subset_square b d N R J T hN)
    (fourierBadPoints_finite _ _ _ _ _ _)

/-- The constant changes with the threshold, while the horizon exponent is
unchanged, including exponent zero. -/
theorem square_transfer_horizon {A B C k J N : ℕ}
    (hA : 1 ≤ A) (hB : B ≤ 2 * A)
    (hN : (4 * C * 2 ^ k + (6 * (J + 1)) ^ 2) * A ^ k ≤ N) :
    6 * (J + 1) ≤ Nat.sqrt N ∧ C * B ^ k ≤ Nat.sqrt N ^ 2 := by
  have hAk : 1 ≤ A ^ k := one_le_pow₀ hA
  have hroot : (6 * (J + 1)) ^ 2 ≤ N := by
    calc
      _ ≤ 4 * C * 2 ^ k + (6 * (J + 1)) ^ 2 := Nat.le_add_left _ _
      _ = (4 * C * 2 ^ k + (6 * (J + 1)) ^ 2) * 1 := by omega
      _ ≤ (4 * C * 2 ^ k + (6 * (J + 1)) ^ 2) * A ^ k :=
        Nat.mul_le_mul_left _ hAk
      _ ≤ N := hN
  have hpos : 0 < N := (pow_pos (by omega : 0 < 6 * (J + 1)) 2).trans_le hroot
  refine ⟨Nat.le_sqrt.2 (by simpa [sq] using hroot), ?_⟩
  have hfour := le_four_mul_sqrt_sq hpos
  have hpow : C * B ^ k ≤ C * (2 * A) ^ k :=
    Nat.mul_le_mul_left C (Nat.pow_le_pow_left hB k)
  rw [mul_pow] at hpow
  nlinarith [Nat.zero_le ((6 * (J + 1)) ^ 2 * A ^ k)]

/-- A square-only power count implies the every-horizon version with the
same height, mode, and horizon exponents. Only the threshold-dependent
constant changes. -/
@[blueprint (title := "Square Fourier power counts recover every-horizon counts without exponent loss")]
theorem powerBound_of_squarePowerBound {b : ℕ}
    (hbound : DegreeSquareFourierPowerBound b) : DegreeFourierPowerBound b := by
  intro d hd
  obtain ⟨theta, rho, htheta, hrho, hbudget, k, hbound⟩ := hbound d hd
  refine ⟨theta, rho, htheta, hrho, hbudget, k, ?_⟩
  intro J
  obtain ⟨C, hC, hbound⟩ := hbound (2 * J + 1)
  let D := 4 * C * 2 ^ k + (6 * (J + 1)) ^ 2
  have hCD : C ≤ D := by
    have : 1 ≤ 2 ^ k := one_le_pow₀ (by omega)
    dsimp [D]
    nlinarith
  refine ⟨D, lt_of_lt_of_le hC hCD, ?_⟩
  intro T R N hN
  obtain ⟨hroot, htime⟩ := square_transfer_horizon
    (B := T + R + (2 * J + 1) + 1) (by omega) (by omega) hN
  have hcount := hbound T R (Nat.sqrt N) htime
  have hle := count_le_square b d N R J T hroot
  have hleR :
      ((fourierBadPoints b d N R ((1 : ℝ) / (J + 1 : ℕ)) T).ncard : ℝ) ≤
        (fourierBadPoints b d (Nat.sqrt N ^ 2) R
          ((1 : ℝ) / (2 * J + 2 : ℕ)) T).ncard := by exact_mod_cast hle
  calc
    _ ≤ _ := hleR
    _ ≤ C * (T : ℝ) ^ theta * (R : ℝ) ^ rho := by
      simpa [Nat.add_assoc] using hcount
    _ ≤ D * (T : ℝ) ^ theta * (R : ℝ) ^ rho := by
      gcongr

@[blueprint (title := "Square and every-horizon Fourier power inputs are equivalent")]
theorem squarePowerBound_iff_powerBound (b : ℕ) :
    DegreeSquareFourierPowerBound b ↔ DegreeFourierPowerBound b :=
  ⟨powerBound_of_squarePowerBound, squarePowerBound_of_powerBound⟩

/-- A polynomial cutoff uniform over every root and mode in a box. The
constant may depend on the deviation threshold, and the exponent on degree.
This is a quantitative conclusion, not an asserted instance of normality. -/
def DegreePolynomialFourierCutoff (b : ℕ) : Prop :=
  ∀ d : ℕ, 0 < d → ∃ k : ℕ, ∀ J : ℕ, ∃ C : ℕ, 0 < C ∧
    ∀ T R N : ℕ, C * (T + R + J + 1) ^ k ≤ N →
      fourierBadPoints b d N R ((1 : ℝ) / (J + 1 : ℕ)) T = ∅

/-- Choosing the affine scale as a power of the original parameters absorbs
their height and mode losses whenever the original budget is strict. -/
theorem exists_scale_exponent {d : ℕ} {theta rho : ℝ}
    (hbudget : (d : ℝ) * theta + rho < 2) :
    ∃ s : ℕ, ((s * d + 1 : ℕ) : ℝ) * theta +
      ((s + 1 : ℕ) : ℝ) * rho ≤ ((2 * s : ℕ) : ℝ) := by
  obtain ⟨s, hs⟩ := exists_nat_gt ((theta + rho) / (2 - ((d : ℝ) * theta + rho)))
  have hs' := (div_lt_iff₀ (by linarith : 0 < 2 - ((d : ℝ) * theta + rho))).mp hs
  refine ⟨s, ?_⟩
  push_cast
  nlinarith

/-- The budget comparison is uniform in both original height and radius,
not just eventually true for each fixed box separately. -/
theorem scaled_power_budget {d s T R S B C : ℕ} {theta rho : ℝ}
    (hS : 1 ≤ S) (hT : T ≤ S) (hR : R ≤ S)
    (htheta : 0 ≤ theta) (hrho : 0 ≤ rho)
    (hexp : ((s * d + 1 : ℕ) : ℝ) * theta +
      ((s + 1 : ℕ) : ℝ) * rho ≤ ((2 * s : ℕ) : ℝ))
    (hB : (C : ℝ) * (height d 1 B : ℝ) ^ theta * ((2 * B + 1 : ℕ) : ℝ) ^ rho <
      (B : ℝ) ^ 2) :
    (C : ℝ) * (height d T (B * S ^ s) : ℝ) ^ theta *
      (((2 * (B * S ^ s) + 1) * R : ℕ) : ℝ) ^ rho <
        ((B * S ^ s : ℕ) : ℝ) ^ 2 := by
  have hSs : 1 ≤ S ^ s := one_le_pow₀ hS
  have hheight : height d T (B * S ^ s) ≤ height d 1 B * S ^ (s * d + 1) := by
    calc
      _ = height d 1 B * T * S ^ (s * d) := by
        simp only [height, mul_pow, pow_mul]
        ring
      _ ≤ height d 1 B * S * S ^ (s * d) := by gcongr
      _ = _ := by rw [pow_succ]; ring
  have hmode : (2 * (B * S ^ s) + 1) * R ≤ (2 * B + 1) * S ^ (s + 1) := by
    calc
      _ ≤ ((2 * B + 1) * S ^ s) * S := by
        apply Nat.mul_le_mul (by nlinarith) hR
      _ = _ := by rw [pow_succ]; ring
  have hSR : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have hSpos : (0 : ℝ) < S := by linarith
  have hhR : (height d T (B * S ^ s) : ℝ) ≤
      (height d 1 B : ℝ) * (S : ℝ) ^ (s * d + 1) := by exact_mod_cast hheight
  have hmR : (((2 * (B * S ^ s) + 1) * R : ℕ) : ℝ) ≤
      ((2 * B + 1 : ℕ) : ℝ) * (S : ℝ) ^ (s + 1) := by exact_mod_cast hmode
  let e : ℝ := ((s * d + 1 : ℕ) : ℝ) * theta + ((s + 1 : ℕ) : ℝ) * rho
  calc
    _ ≤ (C : ℝ) * ((height d 1 B : ℝ) * (S : ℝ) ^ (s * d + 1)) ^ theta *
        (((2 * B + 1 : ℕ) : ℝ) * (S : ℝ) ^ (s + 1)) ^ rho := by
      gcongr
    _ = ((C : ℝ) * (height d 1 B : ℝ) ^ theta *
        ((2 * B + 1 : ℕ) : ℝ) ^ rho) * (S : ℝ) ^ e := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast_mul hSpos.le, ← Real.rpow_natCast_mul hSpos.le,
        show (S : ℝ) ^ e = (S : ℝ) ^ (((s * d + 1 : ℕ) : ℝ) * theta) *
          (S : ℝ) ^ (((s + 1 : ℕ) : ℝ) * rho) from Real.rpow_add hSpos _ _]
      ring
    _ < (B : ℝ) ^ 2 * (S : ℝ) ^ e :=
      mul_lt_mul_of_pos_right hB (Real.rpow_pos_of_pos hSpos _)
    _ ≤ (B : ℝ) ^ 2 * (S : ℝ) ^ ((2 * s : ℕ) : ℝ) := by
      apply mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hSR hexp) (sq_nonneg _)
    _ = _ := by
      rw [Real.rpow_natCast]
      push_cast
      ring

/-- The amplified box still has a polynomial horizon in the original box.
This estimate retains all three original parameters, including threshold. -/
theorem scaled_parameter_bound {d T R J B s : ℕ} (hd : 0 < d) (hB : 1 ≤ B) :
    let S := T + R + J + 1
    height d T (B * S ^ s) + (2 * (B * S ^ s) + 1) * R + J + 1 ≤
      (((d + 1) * 4 ^ d + 4) * B ^ d) * S ^ (s * d + 1) := by
  dsimp only
  let S := T + R + J + 1
  have hS : 1 ≤ S := by dsimp [S]; omega
  have hM : 1 ≤ B * S ^ s := by
    simpa using Nat.mul_le_mul hB (one_le_pow₀ hS : 1 ≤ S ^ s)
  have hcoeff : (d + 1) * T * 4 ^ d + 3 * R + J + 1 ≤
      ((d + 1) * 4 ^ d + 4) * S := by
    have hT : T ≤ S := by dsimp [S]; omega
    have hR : R ≤ S := by dsimp [S]; omega
    have hJ : J + 1 ≤ S := by dsimp [S]; omega
    nlinarith [Nat.mul_le_mul_left ((d + 1) * 4 ^ d) hT]
  calc
    _ ≤ ((d + 1) * T * 4 ^ d + 3 * R + J + 1) * (B * S ^ s) ^ d :=
      parameter_bound d T R J (B * S ^ s) hd hM
    _ ≤ (((d + 1) * 4 ^ d + 4) * S) * (B * S ^ s) ^ d := by gcongr
    _ = _ := by simp only [mul_pow, ← pow_mul, pow_succ]; ring

/-- Any count below the affine exponent budget forces a polynomial cutoff
with no exceptional roots at all. The cutoff is uniform in original height
and mode radius; its exponent may depend only on degree. -/
@[blueprint (title := "Subcritical Fourier counts force a uniform polynomial cutoff with no exceptions")]
theorem cutoff_of_powerBound {b : ℕ} (hbound : DegreeFourierPowerBound b) :
    DegreePolynomialFourierCutoff b := by
  intro d hd
  obtain ⟨theta, rho, htheta, hrho, hbudget, k, hbound⟩ := hbound d hd
  obtain ⟨s, hs⟩ := exists_scale_exponent hbudget
  refine ⟨(s * d + 1) * k, ?_⟩
  intro J
  obtain ⟨C, hC, hbound⟩ := hbound J
  obtain ⟨B₀, hB₀⟩ := Filter.eventually_atTop.mp
    (eventually_power_budget (d := d) (H := 1) (K := 1) (C := (C : ℝ)) hrho hbudget)
  let B := max B₀ 1
  have hB : 1 ≤ B := le_max_right _ _
  have hbudgetB : (C : ℝ) * (height d 1 B : ℝ) ^ theta *
      ((2 * B + 1 : ℕ) : ℝ) ^ rho < (B : ℝ) ^ 2 := by
    simpa only [Nat.mul_one] using hB₀ B (le_max_left _ _)
  let E := ((d + 1) * 4 ^ d + 4) * B ^ d
  refine ⟨C * E ^ k, by dsimp [E]; positivity, ?_⟩
  intro T R N hN
  let S := T + R + J + 1
  let M := B * S ^ s
  have hS : 1 ≤ S := by dsimp [S]; omega
  have htime : C * (height d T M + (2 * M + 1) * R + J + 1) ^ k ≤ N := by
    calc
      _ ≤ C * (E * S ^ (s * d + 1)) ^ k :=
        Nat.mul_le_mul_left C
          (Nat.pow_le_pow_left (scaled_parameter_bound (T := T) (R := R) (J := J)
            (s := s) hd hB) k)
      _ = (C * E ^ k) * S ^ ((s * d + 1) * k) := by
        rw [mul_pow, ← pow_mul]; ring
      _ ≤ N := hN
  have hupper := hbound (height d T M) ((2 * M + 1) * R) N htime
  have hsmall := scaled_power_budget (d := d) (s := s) (T := T) (R := R) hS
    (show T ≤ S by dsimp [S]; omega) (show R ≤ S by dsimp [S]; omega)
    htheta hrho hs hbudgetB
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro x ⟨hx, h, hh, hR, hdev⟩
  have hlower := unitSlice_fourier_lower b hx h hh N M _ hdev
  have hmono : fourierBadPoints b d N ((2 * M + 1) * h.natAbs)
      ((1 : ℝ) / (J + 1 : ℕ)) (height d T M) ⊆
      fourierBadPoints b d N ((2 * M + 1) * R)
        ((1 : ℝ) / (J + 1 : ℕ)) (height d T M) := by
    rintro y ⟨hy, j, hj, hjR, hjdev⟩
    exact ⟨hy, j, hj, hjR.trans (Nat.mul_le_mul_left _ hR), hjdev⟩
  have hlower' := hlower.trans (Set.ncard_le_ncard hmono
    (fourierBadPoints_finite _ _ _ _ _ _))
  have hlowerR : (M : ℝ) ^ 2 ≤
      ((fourierBadPoints b d N ((2 * M + 1) * R)
        ((1 : ℝ) / (J + 1 : ℕ)) (height d T M)).ncard : ℝ) := by
    exact_mod_cast hlower'
  exact (not_lt_of_ge (hlowerR.trans hupper)) hsmall

/-- A cutoff implies the original count input with zero height and mode
exponents. This direction asserts only the consequence of the cutoff. -/
theorem powerBound_of_cutoff {b : ℕ} (hcut : DegreePolynomialFourierCutoff b) :
    DegreeFourierPowerBound b := by
  intro d hd
  obtain ⟨k, hk⟩ := hcut d hd
  refine ⟨0, 0, le_rfl, le_rfl, by norm_num, k, ?_⟩
  intro J
  obtain ⟨C, hC, hcut⟩ := hk J
  refine ⟨C, hC, ?_⟩
  intro T R N hN
  rw [hcut T R N hN]
  simp

@[blueprint (title := "Fourier power counts are equivalent to uniform polynomial elimination of exceptions")]
theorem powerBound_iff_cutoff (b : ℕ) :
    DegreeFourierPowerBound b ↔ DegreePolynomialFourierCutoff b :=
  ⟨cutoff_of_powerBound, powerBound_of_cutoff⟩

@[blueprint (title := "Square Fourier power counts already encode a uniform polynomial cutoff")]
theorem squarePowerBound_iff_cutoff (b : ℕ) :
    DegreeSquareFourierPowerBound b ↔ DegreePolynomialFourierCutoff b :=
  (squarePowerBound_iff_powerBound b).trans (powerBound_iff_cutoff b)

theorem not_cutoff_one : ¬ DegreePolynomialFourierCutoff 1 :=
  fun h => not_powerBound_one (powerBound_of_cutoff h)

/-- At budget equality, the original height/mode losses cannot be absorbed
by any polynomial amplifier scale. This controls only this budget argument. -/
theorem boundary_budget_control (s : ℕ) :
    ¬ (((s * 2 + 1 : ℕ) : ℝ) * (1 / 2) +
      ((s + 1 : ℕ) : ℝ) * 1 ≤ ((2 * s : ℕ) : ℝ)) := by
  push_cast
  linarith

end NormalNumbers.BorelClass.FourierUniformity
