/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.GenericFourier

/-!
# Square horizons suffice for the all-degree Fourier route

The finite Fourier input used by `GenericFourier` asks for a count bound at
every sufficiently late horizon.  That temporal uniformity is unnecessary.
Bounded exponential summands let one move an arbitrary horizon back to its
largest square with an error of order `1 / sqrt N`.  Consequently, count
bounds only at the square horizons `L^2` still imply the Borel conjecture.

This changes only the horizon schedule.  The all-degree height and growing
mode budgets remain unchanged, so the analytic counting input is still open.
-/

namespace NormalNumbers.BorelClass.SquareHorizon

open NormalNumbers GenericAffine AffineFourier GenericFourier
open scoped BigOperators

set_option maxHeartbeats 800000

/-- A bounded sequence's mean at `N` is controlled by its mean at the largest
square below `N`.  The coarse constant `3` keeps the natural-number endpoint
arithmetic transparent. -/
theorem norm_mean_le_square_add (z : ℕ → ℂ) (hz : ∀ k, ‖z k‖ ≤ 1)
    {N : ℕ} (hN : 0 < N) :
    ‖(∑ k ∈ Finset.range N, z k) / (N : ℂ)‖ ≤
      ‖(∑ k ∈ Finset.range (Nat.sqrt N ^ 2), z k) /
        ((Nat.sqrt N ^ 2 : ℕ) : ℂ)‖ + 3 / (Nat.sqrt N : ℝ) := by
  let S : ℕ → ℂ := fun n => ∑ k ∈ Finset.range n, z k
  let j := Nat.sqrt N
  have hj1 : 1 ≤ j := Nat.le_sqrt.2 (by omega)
  have hjN : j ^ 2 ≤ N := by rw [sq]; exact Nat.sqrt_le N
  have hNj : N < (j + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt N
  have hdiff : ‖S N - S (j ^ 2)‖ ≤ (N - j ^ 2 : ℕ) := by
    have : S N - S (j ^ 2) = ∑ k ∈ Finset.Ico (j ^ 2) N, z k := by
      simp only [S]
      rw [Finset.sum_range_sub_sum_range hjN, Finset.range_eq_Ico]
      congr 1
      ext k
      simp [Finset.mem_Ico]
      omega
    rw [this]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun k _ => hz k).trans ?_
    simp
  have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hNR : ((j : ℝ)) ^ 2 ≤ N := by exact_mod_cast hjN
  have hdR : ((N - j ^ 2 : ℕ) : ℝ) ≤ 3 * j := by
    have : N - j ^ 2 ≤ 3 * j := by
      have : (j + 1) ^ 2 = j ^ 2 + 2 * j + 1 := by ring
      omega
    exact_mod_cast this
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hj2pos : (0 : ℝ) < (j : ℝ) ^ 2 := by positivity
  change ‖S N / (N : ℂ)‖ ≤ ‖S (j ^ 2) / ((j ^ 2 : ℕ) : ℂ)‖ + 3 / (j : ℝ)
  rw [norm_div, norm_div]
  simp only [Complex.norm_natCast]
  push_cast
  have hSN : ‖S N‖ ≤ ‖S (j ^ 2)‖ + 3 * j := by
    have := norm_le_insert' (S N) (S (j ^ 2))
    linarith
  calc
    ‖S N‖ / N ≤ (‖S (j ^ 2)‖ + 3 * j) / N := by gcongr
    _ = ‖S (j ^ 2)‖ / N + 3 * j / N := add_div _ _ _
    _ ≤ ‖S (j ^ 2)‖ / (j : ℝ) ^ 2 + 3 * j / (j : ℝ) ^ 2 := by gcongr
    _ = ‖S (j ^ 2)‖ / (j : ℝ) ^ 2 + 3 / j := by
      congr 1
      field_simp

/-- A deviation at a sufficiently late arbitrary horizon survives, at half
the threshold, at the largest square horizon below it. -/
theorem square_fourierMean_lower (b : ℕ) (x : ℝ) (h : ℤ) {N J : ℕ}
    (hroot : 6 * (J + 1) ≤ Nat.sqrt N)
    (hdev : ((1 : ℝ) / (J + 1 : ℕ)) ≤
      ‖fourierMean (orbit b x) h N‖) :
    ((1 : ℝ) / (2 * (J + 1) : ℕ)) ≤
      ‖fourierMean (orbit b x) h (Nat.sqrt N ^ 2)‖ := by
  have hj : 0 < Nat.sqrt N := by omega
  have hN : 0 < N := Nat.sqrt_pos.mp hj
  have hinterp := norm_mean_le_square_add
    (fun n => DecayAeNormal.ee (h * (b : ℝ) ^ n * x))
    (fun n => (DecayAeNormal.norm_ee _).le) hN
  change ‖rawMean b x h N‖ ≤
    ‖rawMean b x h (Nat.sqrt N ^ 2)‖ + 3 / (Nat.sqrt N : ℝ) at hinterp
  rw [← fourierMean_orbit_eq_rawMean] at hinterp
  rw [← fourierMean_orbit_eq_rawMean] at hinterp
  have hrootR : (6 * (J + 1) : ℕ) ≤ (Nat.sqrt N : ℝ) := by
    exact_mod_cast hroot
  have herror : (3 : ℝ) / Nat.sqrt N ≤ 1 / (2 * (J + 1) : ℕ) := by
    have hjR : (0 : ℝ) < Nat.sqrt N := by exact_mod_cast hj
    have hJR : (0 : ℝ) < (2 * (J + 1) : ℕ) := by positivity
    rw [div_le_div_iff₀ hjR hJR]
    push_cast at hrootR ⊢
    nlinarith
  have hhalf : ((1 : ℝ) / (J + 1 : ℕ)) =
      2 * ((1 : ℝ) / (2 * (J + 1) : ℕ)) := by
    push_cast
    field_simp
  rw [hhalf] at hdev
  linarith

/-- Square-schedule version of the all-degree finite Fourier input.  The
polynomial lower bound is imposed on the actual observation time `L^2`, but
the count is required only on this cofinal schedule. -/
def DegreePolynomialSquareFourierScarcity (b : ℕ) : Prop :=
  ∀ d : ℕ, 0 < d → ∃ kappa : ℕ, ∀ H K J : ℕ, ∃ C M₀ : ℕ, 0 < C ∧
    ∀ M L : ℕ, M₀ ≤ M → 1 ≤ M →
      C * (H + K + J + M + 1) ^ kappa ≤ L ^ 2 →
      (fourierBadPoints b d (L ^ 2) ((2 * M + 1) * K)
        ((1 : ℝ) / (J + 1 : ℕ)) (height d H M)).ncard < M ^ 2

/-- Quantitative count input on the same square schedule.  Compared with
`DegreeFourierPowerBound`, this makes no assertion at nonsquare horizons;
the height, mode, threshold, and exponent budget are unchanged. -/
def DegreeSquareFourierPowerBound (b : ℕ) : Prop :=
  ∀ d : ℕ, 0 < d → ∃ theta rho : ℝ, 0 ≤ theta ∧ 0 ≤ rho ∧
    (d : ℝ) * theta + rho < 2 ∧ ∃ kappa : ℕ, ∀ J : ℕ, ∃ C : ℕ, 0 < C ∧
      ∀ T R L : ℕ, C * (T + R + J + 1) ^ kappa ≤ L ^ 2 →
        ((fourierBadPoints b d (L ^ 2) R ((1 : ℝ) / (J + 1 : ℕ)) T).ncard : ℝ) ≤
          C * (T : ℝ) ^ theta * (R : ℝ) ^ rho

/-- The previous every-later-horizon premise supplies the square-schedule
premise by restriction. -/
theorem squareScarcity_of_polynomialScarcity {b : ℕ}
    (hscar : DegreePolynomialFourierScarcity b) :
    DegreePolynomialSquareFourierScarcity b := by
  intro d hd
  obtain ⟨kappa, hkappa⟩ := hscar d hd
  refine ⟨kappa, ?_⟩
  intro H K J
  obtain ⟨C, M₀, hC, hcount⟩ := hkappa H K J
  exact ⟨C, M₀, hC, fun M L hM₀ hM hL => hcount M (L ^ 2) hM₀ hM hL⟩

/-- Restricting an every-horizon power bound gives its square-schedule
counterpart without changing any exponent. -/
theorem squarePowerBound_of_powerBound {b : ℕ}
    (hbound : DegreeFourierPowerBound b) : DegreeSquareFourierPowerBound b := by
  intro d hd
  obtain ⟨theta, rho, htheta, hrho, hbudget, kappa, hbound⟩ := hbound d hd
  refine ⟨theta, rho, htheta, hrho, hbudget, kappa, ?_⟩
  intro J
  obtain ⟨C, hC, hcount⟩ := hbound J
  exact ⟨C, hC, fun T R L hL => hcount T R (L ^ 2) hL⟩

/-- The usual amplifier exponent calculation needs the power estimate only at
the square observation times selected by the weakened premise. -/
@[blueprint (title := "Square-horizon height and frequency power bounds give Fourier scarcity")]
theorem squareFourierScarcity_of_powerBound {b : ℕ}
    (hbound : DegreeSquareFourierPowerBound b) :
    DegreePolynomialSquareFourierScarcity b := by
  intro d hd
  obtain ⟨theta, rho, _, hrho, hbudget, kappa, hbound⟩ := hbound d hd
  refine ⟨d * kappa, ?_⟩
  intro H K J
  obtain ⟨C, hC, hbound⟩ := hbound J
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp
    (eventually_power_budget (H := H) (K := K) (C := (C : ℝ)) hrho hbudget)
  let D := (d + 1) * H * 4 ^ d + 3 * K + J + 1
  refine ⟨C * D ^ kappa, M₀, Nat.mul_pos hC (pow_pos (by dsimp [D]; omega) _), ?_⟩
  intro M L hM₀' hM hL
  have htime : C * (height d H M + (2 * M + 1) * K + J + 1) ^ kappa ≤ L ^ 2 := by
    calc
      _ ≤ C * (D * M ^ d) ^ kappa := by
        exact Nat.mul_le_mul_left C
          (Nat.pow_le_pow_left (parameter_bound d H K J M hd hM) _)
      _ = (C * D ^ kappa) * M ^ (d * kappa) := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ (C * D ^ kappa) * (H + K + J + M + 1) ^ (d * kappa) := by
        gcongr
        omega
      _ ≤ L ^ 2 := hL
  have hcount := hbound (height d H M) ((2 * M + 1) * K) L htime
  have hlt := hcount.trans_lt (hM₀ M hM₀')
  exact_mod_cast hlt

/-- Count bounds only at square horizons still reach the all-algebraic
headline.  Nonnormality supplies a late deviation; interpolation moves it to
the preceding square before the affine slice amplifies it. -/
@[blueprint (title := "Square-horizon all-degree Fourier scarcity implies the Borel conjecture")]
theorem borel_of_squareFourierScarcity (b : ℕ) (hb : 2 ≤ b)
    (hscar : DegreePolynomialSquareFourierScarcity b) :
    Amplify.BorelConjecture b := by
  change AllAlgebraic (IsNormal b)
  by_contra hbad
  obtain ⟨d, H, hd, _, x, hx⟩ :=
    GenericAffine.exists_badPoints_of_failure
      (SquareClassCount.normal_affineStable b hb) hbad
  obtain ⟨h, hh, delta, hdelta, hlate⟩ :=
    cofinally_fourierDeviant_of_not_normal b hb x hx.2.2.2.1
  obtain ⟨J, hJ⟩ := exists_nat_one_div_lt hdelta
  let J' := 2 * J + 1
  obtain ⟨kappa, hkappa⟩ := hscar d hd
  obtain ⟨C, M₀, _, hcount⟩ := hkappa H h.natAbs J'
  let M := max M₀ 1
  let P := C * (H + h.natAbs + J' + M + 1) ^ kappa
  let Q := max (6 * (J + 1)) P
  obtain ⟨N, hN, hdev⟩ := hlate (Q ^ 2)
  have hQsqrt : Q ≤ Nat.sqrt N := by
    apply Nat.le_sqrt.2
    simpa [pow_two] using hN
  have hroot : 6 * (J + 1) ≤ Nat.sqrt N :=
    (le_max_left _ _).trans hQsqrt
  have hthreshold : ((1 : ℝ) / (J + 1 : ℕ)) ≤
      ‖fourierMean (orbit b x) h N‖ := by
    simpa [Nat.cast_add, Nat.cast_one] using hJ.le.trans hdev
  have hsquare := square_fourierMean_lower b x h hroot hthreshold
  have hx' : x ∈ GenericAffine.badPoints (fun _ => False) d H :=
    ⟨hx.1, hx.2.1, hx.2.2.1, by simp, hx.2.2.2.2⟩
  have hlower := unitSlice_fourier_lower b hx' h hh (Nat.sqrt N ^ 2) M _ hsquare
  have hP : P ≤ Nat.sqrt N := (le_max_right _ _).trans hQsqrt
  have hsqrt1 : 1 ≤ Nat.sqrt N := by omega
  have htime : P ≤ Nat.sqrt N ^ 2 := by nlinarith
  have hupper := hcount M (Nat.sqrt N) (le_max_left _ _) (le_max_right _ _) htime
  have hJJ : J' + 1 = 2 * (J + 1) := by
    dsimp [J']
    omega
  rw [hJJ] at hupper
  omega

/-- The square-schedule quantitative input reaches the Borel conjecture with
the same height/mode exponent budget as the previous every-horizon input. -/
@[blueprint (title := "Square-horizon Fourier power bounds imply the Borel conjecture")]
theorem borel_of_squarePowerBound (b : ℕ) (hb : 2 ≤ b)
    (hbound : DegreeSquareFourierPowerBound b) : Amplify.BorelConjecture b :=
  borel_of_squareFourierScarcity b hb (squareFourierScarcity_of_powerBound hbound)

/-- Constant-orbit control for the weakened schedule: restricting the input
to square horizons does not make the false radix-one case pass. -/
@[blueprint (title := "Constant radix orbits refute square-horizon Fourier scarcity")]
theorem not_squareFourierScarcity_one :
    ¬ DegreePolynomialSquareFourierScarcity 1 := by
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
  let P := C * (H + 1 + 0 + M + 1) ^ kappa
  let L := max P 1
  have hL : 0 < L := lt_of_lt_of_le (by decide : 0 < 1) (le_max_right _ _)
  have htime : P ≤ L ^ 2 := by
    have hPL : P ≤ L := le_max_left _ _
    have hL1 : 1 ≤ L := le_max_right _ _
    nlinarith
  have hLsq : 0 < L ^ 2 := pow_pos hL _
  have hlower := unitSlice_fourier_lower 1 hx 1 (by norm_num) (L ^ 2) M 1
    (le_of_eq (norm_fourierMean_base_one x 1 hLsq).symm)
  have hupper := hcount M L (le_max_left _ _) (le_max_right _ _) htime
  norm_num only [Int.natAbs_one, Nat.cast_zero, Nat.zero_add, Nat.cast_one,
    one_div_one] at hlower hupper
  omega

theorem not_squarePowerBound_one : ¬ DegreeSquareFourierPowerBound 1 :=
  fun h => not_squareFourierScarcity_one (squareFourierScarcity_of_powerBound h)

end NormalNumbers.BorelClass.SquareHorizon
