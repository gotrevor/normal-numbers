/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.FourierUniformity

/-!
# Relative-dense horizons suffice for the all-degree Fourier route

The power-count input isolated by `FourierUniformity` forces a uniform
polynomial cutoff, but that cutoff is stronger than the affine amplification
argument needs.  A bounded sequence whose mean is large at time `N` keeps
half of that deviation throughout a short interval after `N`.  Consequently,
it is enough to find one horizon with fewer than `M^2` exceptions in every
such relative interval.  The amplifier scale may be chosen arbitrarily large,
and its time threshold may depend on that scale with no polynomial bound.

`DegreeCofinalDenseFourierScarcity` records this weaker count input.
`DegreeCofinalDenseMomentBound` exposes the corresponding full signed
root/mode second moment.  Neither input is proved here.
-/

namespace NormalNumbers.BorelClass.RelativeHorizon

open NormalNumbers GenericAffine AffineFourier GenericFourier SquareHorizon
  FourierUniformity
open scoped BigOperators

set_option maxHeartbeats 800000

/-- A large mean persists forward over a relative interval.  The factor two
in the input threshold is spent on the new summands and the changed
normalization. -/
theorem norm_mean_later_lower (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ ≤ 1)
    {N L J : ℕ} (hN : 0 < N) (hNL : N ≤ L)
    (hspan : 2 * (J + 1) * (L - N) ≤ N)
    (hdev : ((2 : ℝ) / (J + 1 : ℕ)) ≤
      ‖(∑ n ∈ Finset.range N, z n) / (N : ℂ)‖) :
    ((1 : ℝ) / (J + 1 : ℕ)) ≤
      ‖(∑ n ∈ Finset.range L, z n) / (L : ℂ)‖ := by
  let S : ℕ → ℂ := fun n ↦ ∑ k ∈ Finset.range n, z k
  have hL : 0 < L := hN.trans_le hNL
  have hdiff : ‖S L - S N‖ ≤ (L - N : ℕ) := by
    have he : S L - S N = ∑ k ∈ Finset.Ico N L, z k := by
      simp only [S]
      rw [← Finset.sum_Ico_eq_sub _ hNL]
    rw [he]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun k _ ↦ hz k).trans ?_
    simp
  have htriangle : ‖S N‖ ≤ ‖S L‖ + (L - N : ℕ) := by
    have hnorm : ‖S N‖ ≤ ‖S L‖ + ‖S L - S N‖ := by
      have := norm_le_insert' (S N) (S L)
      simpa [norm_sub_rev] using this
    exact hnorm.trans (add_le_add le_rfl hdiff)
  change ((2 : ℝ) / (J + 1 : ℕ)) ≤ ‖S N / (N : ℂ)‖ at hdev
  change ((1 : ℝ) / (J + 1 : ℕ)) ≤ ‖S L / (L : ℂ)‖
  rw [norm_div, Complex.norm_natCast] at hdev ⊢
  push_cast at hdev ⊢
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have hq : (0 : ℝ) < J + 1 := by positivity
  have hq1 : (1 : ℝ) ≤ J + 1 := by norm_num
  have ht : (0 : ℝ) ≤ (L - N : ℕ) := by positivity
  have hsource : (2 * (N : ℝ)) / (J + 1 : ℝ) ≤ ‖S N‖ := by
    have := (le_div_iff₀ hNR).mp hdev
    convert this using 1 <;> ring
  have hspanR : 2 * ((J + 1 : ℕ) : ℝ) * (L - N : ℕ) ≤ N := by
    exact_mod_cast hspan
  push_cast at hspanR
  have hLN : (L : ℝ) = N + (L - N : ℕ) := by
    exact_mod_cast (Nat.add_sub_of_le hNL).symm
  have hwindow : ((J + 1 : ℕ) : ℝ) * (L - N : ℕ) +
      (L - N : ℕ) ≤ N := by
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.mpr hq1) ht]
  have harith : (L : ℝ) / (J + 1 : ℝ) + (L - N : ℕ) ≤
      (2 * (N : ℝ)) / (J + 1 : ℝ) := by
    rw [show (L : ℝ) / (J + 1 : ℝ) + (L - N : ℕ) =
      ((L : ℝ) + (L - N : ℕ) * (J + 1 : ℝ)) / (J + 1 : ℝ) by
        field_simp]
    rw [div_le_div_iff_of_pos_right hq]
    nlinarith
  have htarget : (L : ℝ) / (J + 1 : ℝ) ≤ ‖S L‖ := by
    nlinarith
  apply (le_div_iff₀ hLR).2
  convert htarget using 1 <;> ring

/-- Fourier specialization of forward persistence. -/
theorem fourierMean_later_lower (b : ℕ) (x : ℝ) (h : ℤ)
    {N L J : ℕ} (hN : 0 < N) (hNL : N ≤ L)
    (hspan : 2 * (J + 1) * (L - N) ≤ N)
    (hdev : ((2 : ℝ) / (J + 1 : ℕ)) ≤
      ‖fourierMean (orbit b x) h N‖) :
    ((1 : ℝ) / (J + 1 : ℕ)) ≤
      ‖fourierMean (orbit b x) h L‖ := by
  rw [fourierMean_orbit_eq_rawMean] at hdev
  rw [fourierMean_orbit_eq_rawMean]
  exact norm_mean_later_lower
    (fun n ↦ DecayAeNormal.ee (h * (b : ℝ) ^ n * x))
    (fun _ ↦ (DecayAeNormal.norm_ee _).le) hN hNL hspan hdev

/-- A horizon input weaker than a polynomial cutoff.  For every requested
lower amplifier scale, choose a larger scale.  Beyond an arbitrary
scale-dependent time, every starting horizon has one small-count horizon in
the displayed relative interval.  Lap 38: equivalent to the Borel conjecture,
`HorizonCircularity.cofinalDenseScarcity_iff_borel`. -/
def DegreeCofinalDenseFourierScarcity (b : ℕ) : Prop :=
  ∀ d : ℕ, 0 < d → ∀ H K J M₀ : ℕ, ∃ M N₀ : ℕ,
    M₀ ≤ M ∧ 1 ≤ M ∧ 0 < N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∃ L : ℕ, N ≤ L ∧ 2 * (J + 1) * (L - N) ≤ N ∧
        (fourierBadPoints b d L ((2 * M + 1) * K)
          ((1 : ℝ) / (J + 1 : ℕ)) (height d H M)).ncard < M ^ 2

/-- The previous polynomial-horizon scarcity input implies relative-dense
scarcity.  The converse is not used or claimed. -/
theorem cofinalDenseScarcity_of_polynomialScarcity {b : ℕ}
    (hscar : DegreePolynomialFourierScarcity b) :
    DegreeCofinalDenseFourierScarcity b := by
  intro d hd H K J Mbase
  obtain ⟨k, hk⟩ := hscar d hd
  obtain ⟨C, M₀, hC, hcount⟩ := hk H K J
  let M := max (max Mbase M₀) 1
  let N₀ := max (C * (H + K + J + M + 1) ^ k) 1
  refine ⟨M, N₀, le_max_left _ _ |>.trans (le_max_left _ _),
    le_max_right _ _, lt_of_lt_of_le (by decide) (le_max_right _ _), ?_⟩
  intro N hN
  refine ⟨N, le_rfl, by simp, ?_⟩
  apply hcount M N
  · exact (le_max_right Mbase M₀).trans (le_max_left _ _)
  · exact le_max_right _ _
  · exact (le_max_left _ _).trans hN

/-- Relative-dense finite-Fourier scarcity already rules out every
nonnormal algebraic irrational. -/
@[blueprint (title := "Relative-dense all-degree Fourier scarcity implies the Borel conjecture")]
theorem borel_of_cofinalDenseScarcity (b : ℕ) (hb : 2 ≤ b)
    (hscar : DegreeCofinalDenseFourierScarcity b) :
    Amplify.BorelConjecture b := by
  change AllAlgebraic (IsNormal b)
  by_contra hbad
  obtain ⟨d, H, hd, _, x, hx⟩ :=
    GenericAffine.exists_badPoints_of_failure
      (SquareClassCount.normal_affineStable b hb) hbad
  obtain ⟨h, hh, delta, hdelta, hlate⟩ :=
    cofinally_fourierDeviant_of_not_normal b hb x hx.2.2.2.1
  obtain ⟨J, hJ⟩ := exists_nat_one_div_lt (half_pos hdelta)
  obtain ⟨M, N₀, _, hM, hN₀, hcount⟩ := hscar d hd H h.natAbs J 1
  obtain ⟨N, hN, hdev⟩ := hlate N₀
  obtain ⟨L, hNL, hspan, hupper⟩ := hcount N hN
  have htwo : ((2 : ℝ) / (J + 1 : ℕ)) ≤ delta := by
    push_cast at hJ ⊢
    calc
      (2 : ℝ) / (J + 1) = 2 * ((1 : ℝ) / (J + 1)) := by ring
      _ ≤ 2 * (delta / 2) := (mul_lt_mul_of_pos_left hJ (by norm_num)).le
      _ = delta := by ring
  have hpersist := fourierMean_later_lower b x h (hN₀.trans_le hN) hNL hspan
    (htwo.trans hdev)
  have hx' : x ∈ GenericAffine.badPoints (fun _ ↦ False) d H :=
    ⟨hx.1, hx.2.1, hx.2.2.1, by simp, hx.2.2.2.2⟩
  have hlower := unitSlice_fourier_lower b hx' h hh L M _ hpersist
  omega

/-- The exact full signed root/mode moment for the all-degree family. -/
noncomputable def fullMoment (b d N R T : ℕ) : ℝ :=
  ∑ h ∈ AffineSecondMoment.modes R,
    AffineSecondMoment.moment
      (GenericAffine.badPoints_finite (fun _ ↦ False) d T).toFinset b N h

/-- Chebyshev in the all-degree family, packaged with `fullMoment`. -/
theorem count_mul_sq_le_fullMoment (b d N R T : ℕ) {delta : ℝ}
    (hdelta : 0 ≤ delta) :
    ((fourierBadPoints b d N R delta T).ncard : ℝ) * delta ^ 2 ≤
      fullMoment b d N R T := by
  simpa [fullMoment] using count_mul_sq_le b d N R T hdelta

/-- A strict full-moment budget gives the exact strict count needed by the
affine slice. -/
theorem count_lt_of_fullMoment (b d N R T M : ℕ) {delta : ℝ}
    (hdelta : 0 < delta)
    (hbudget : fullMoment b d N R T < (M : ℝ) ^ 2 * delta ^ 2) :
    (fourierBadPoints b d N R delta T).ncard < M ^ 2 := by
  have hc := count_mul_sq_le_fullMoment b d N R T hdelta.le
  have hsq : 0 < delta ^ 2 := sq_pos_of_pos hdelta
  have hlt : ((fourierBadPoints b d N R delta T).ncard : ℝ) < (M : ℝ) ^ 2 := by
    nlinarith
  exact_mod_cast hlt

/-- The full moment summed over a consecutive window of observation
horizons. -/
noncomputable def horizonMomentSum (b d N Q R T : ℕ) : ℝ :=
  ∑ L ∈ Finset.Icc N (N + Q), fullMoment b d L R T

/-- A strict average moment budget supplies one strictly good horizon in the
window. -/
theorem exists_fullMoment_lt_of_windowAverage (b d N Q R T : ℕ) (B : ℝ)
    (havg : horizonMomentSum b d N Q R T < ((Q + 1 : ℕ) : ℝ) * B) :
    ∃ L : ℕ, N ≤ L ∧ L ≤ N + Q ∧ fullMoment b d L R T < B := by
  have hcard : (Finset.Icc N (N + Q)).card = Q + 1 := by
    simp only [Nat.card_Icc]
    omega
  have hsum : (∑ L ∈ Finset.Icc N (N + Q), fullMoment b d L R T) <
      ∑ _L ∈ Finset.Icc N (N + Q), B := by
    simpa [horizonMomentSum, hcard] using havg
  obtain ⟨L, hL, hlt⟩ := Finset.exists_lt_of_sum_lt hsum
  exact ⟨L, (Finset.mem_Icc.mp hL).1, (Finset.mem_Icc.mp hL).2, hlt⟩

/-- Signed-moment version of the relative-dense input.  No instance is
asserted.  Lap 38 correction: `HorizonCircularity.cofinalDenseMomentBound_iff_borel`
proves this input *equivalent* to `Amplify.BorelConjecture b`, so it is the
headline restated, not a weaker analytic crux. -/
def DegreeCofinalDenseMomentBound (b : ℕ) : Prop :=
  ∀ d : ℕ, 0 < d → ∀ H K J M₀ : ℕ, ∃ M N₀ : ℕ,
    M₀ ≤ M ∧ 1 ≤ M ∧ 0 < N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∃ L : ℕ, N ≤ L ∧ 2 * (J + 1) * (L - N) ≤ N ∧
        fullMoment b d L ((2 * M + 1) * K) (height d H M) <
          (M : ℝ) ^ 2 * ((1 : ℝ) / (J + 1 : ℕ)) ^ 2

/-- An explicitly time-averaged sufficient input.  The averaging window has
relative length `1 / (2(J+1))`, exactly the scale on which a deviation is
guaranteed to persist.  Lap 38 correction:
`HorizonCircularity.windowAverageMomentBound_iff_borel` proves this input
equivalent to `Amplify.BorelConjecture b` (the arbitrary scale-dependent time
threshold absorbs every finite family). -/
def DegreeWindowAverageMomentBound (b : ℕ) : Prop :=
  ∀ d : ℕ, 0 < d → ∀ H K J M₀ : ℕ, ∃ M N₀ : ℕ,
    M₀ ≤ M ∧ 1 ≤ M ∧ 0 < N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      let Q := N / (2 * (J + 1))
      horizonMomentSum b d N Q ((2 * M + 1) * K) (height d H M) <
        ((Q + 1 : ℕ) : ℝ) *
          ((M : ℝ) ^ 2 * ((1 : ℝ) / (J + 1 : ℕ)) ^ 2)

/-- A short-window average supplies the relatively dense moment horizon. -/
theorem cofinalDenseMomentBound_of_windowAverage {b : ℕ}
    (haverage : DegreeWindowAverageMomentBound b) :
    DegreeCofinalDenseMomentBound b := by
  intro d hd H K J M₀
  obtain ⟨M, N₀, hM₀, hM, hN₀, haverage⟩ := haverage d hd H K J M₀
  refine ⟨M, N₀, hM₀, hM, hN₀, ?_⟩
  intro N hN
  let Q := N / (2 * (J + 1))
  let B := (M : ℝ) ^ 2 * ((1 : ℝ) / (J + 1 : ℕ)) ^ 2
  obtain ⟨L, hNL, hLQ, hbudget⟩ :=
    exists_fullMoment_lt_of_windowAverage b d N Q ((2 * M + 1) * K)
      (height d H M) B (haverage N hN)
  refine ⟨L, hNL, ?_, hbudget⟩
  have hsub : L - N ≤ Q := by omega
  calc
    2 * (J + 1) * (L - N) ≤ 2 * (J + 1) * Q :=
      Nat.mul_le_mul_left _ hsub
    _ ≤ N := by
      dsimp [Q]
      exact Nat.mul_div_le N (2 * (J + 1))

theorem cofinalDenseScarcity_of_momentBound {b : ℕ}
    (hmoment : DegreeCofinalDenseMomentBound b) :
    DegreeCofinalDenseFourierScarcity b := by
  intro d hd H K J M₀
  obtain ⟨M, N₀, hM₀, hM, hN₀, hmoment⟩ := hmoment d hd H K J M₀
  refine ⟨M, N₀, hM₀, hM, hN₀, ?_⟩
  intro N hN
  obtain ⟨L, hNL, hspan, hbudget⟩ := hmoment N hN
  refine ⟨L, hNL, hspan, ?_⟩
  exact count_lt_of_fullMoment b d L ((2 * M + 1) * K) (height d H M) M
    (by positivity) hbudget

@[blueprint (title := "Relative-dense full Fourier moment bounds imply the Borel conjecture")]
theorem borel_of_cofinalDenseMomentBound (b : ℕ) (hb : 2 ≤ b)
    (hmoment : DegreeCofinalDenseMomentBound b) :
    Amplify.BorelConjecture b :=
  borel_of_cofinalDenseScarcity b hb
    (cofinalDenseScarcity_of_momentBound hmoment)

@[blueprint (title := "Short-window averaged Fourier moments imply the Borel conjecture")]
theorem borel_of_windowAverageMomentBound (b : ℕ) (hb : 2 ≤ b)
    (haverage : DegreeWindowAverageMomentBound b) :
    Amplify.BorelConjecture b :=
  borel_of_cofinalDenseMomentBound b hb
    (cofinalDenseMomentBound_of_windowAverage haverage)

/-- The square-only qualitative scarcity input also recovers the original
every-horizon qualitative input.  Thus square scheduling is a proof
convenience for both existing quantitative statements, not a logical
weakening of either one. -/
@[blueprint (title := "Square and every-horizon polynomial Fourier scarcity are equivalent")]
theorem polynomialScarcity_of_squareScarcity {b : ℕ}
    (hscar : DegreePolynomialSquareFourierScarcity b) :
    DegreePolynomialFourierScarcity b := by
  intro d hd
  obtain ⟨k, hk⟩ := hscar d hd
  refine ⟨k, ?_⟩
  intro H K J
  obtain ⟨C, M₀, hC, hcount⟩ := hk H K (2 * J + 1)
  let D := 4 * C * 2 ^ k + (6 * (J + 1)) ^ 2
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D, M₀, hD, ?_⟩
  intro M N hM₀ hM hN
  let A := H + K + J + M + 1
  let B := H + K + (2 * J + 1) + M + 1
  have hA : 1 ≤ A := by dsimp [A]; omega
  have hB : B ≤ 2 * A := by dsimp [A, B]; omega
  obtain ⟨hroot, htime⟩ := square_transfer_horizon
    (A := A) (B := B) (C := C) (k := k) (J := J) hA hB hN
  have hsquare := hcount M (Nat.sqrt N) hM₀ hM htime
  have hle := count_le_square b d N ((2 * M + 1) * K) J (height d H M) hroot
  have hle' :
      (fourierBadPoints b d N ((2 * M + 1) * K)
        ((1 : ℝ) / (J + 1 : ℕ)) (height d H M)).ncard ≤
      (fourierBadPoints b d (Nat.sqrt N ^ 2) ((2 * M + 1) * K)
        ((1 : ℝ) / ((2 * J + 1) + 1 : ℕ)) (height d H M)).ncard := by
    simpa [Nat.add_assoc] using hle
  omega

theorem squareScarcity_iff_polynomialScarcity (b : ℕ) :
    DegreePolynomialSquareFourierScarcity b ↔
      DegreePolynomialFourierScarcity b :=
  ⟨polynomialScarcity_of_squareScarcity, squareScarcity_of_polynomialScarcity⟩

/-- Constant radix orbits fail even the weakened relative-dense input. -/
theorem not_cofinalDenseScarcity_one :
    ¬ DegreeCofinalDenseFourierScarcity 1 := by
  intro hscar
  have hbad : ¬ AllAlgebraic (fun _ ↦ False) := by
    intro hall
    exact GenericAffine.not_degreeScarcity_false
      ((allAlgebraic_iff_degreeScarcity (fun _ _ _ _ h ↦ h)).mp hall)
  obtain ⟨d, H, hd, _, x, hx⟩ :=
    GenericAffine.exists_badPoints_of_failure (fun _ _ _ _ h ↦ h) hbad
  obtain ⟨M, N₀, _, hM, hN₀, hcount⟩ := hscar d hd H 1 0 1
  obtain ⟨L, hNL, _, hupper⟩ := hcount N₀ le_rfl
  have hL : 0 < L := hN₀.trans_le hNL
  have hlower := unitSlice_fourier_lower 1 hx 1 (by norm_num) L M 1
    (le_of_eq (norm_fourierMean_base_one x 1 hL).symm)
  norm_num only [Int.natAbs_one, Nat.cast_zero, Nat.zero_add, Nat.cast_one,
    one_div_one] at hlower hupper
  omega

theorem not_cofinalDenseMomentBound_one :
    ¬ DegreeCofinalDenseMomentBound 1 :=
  fun h ↦ not_cofinalDenseScarcity_one
    (cofinalDenseScarcity_of_momentBound h)

theorem not_windowAverageMomentBound_one :
    ¬ DegreeWindowAverageMomentBound 1 :=
  fun h ↦ not_cofinalDenseMomentBound_one
    (cofinalDenseMomentBound_of_windowAverage h)

end NormalNumbers.BorelClass.RelativeHorizon
