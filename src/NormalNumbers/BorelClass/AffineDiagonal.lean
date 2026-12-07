/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.AffinePowerSaving
import NormalNumbers.QSpanCriterion

/-!
# The slow-growing affine family is a restatement

A tempting weakening of `PolynomialFourierScarcity` lets the amplification
scale grow arbitrarily slowly with the observation horizon.  This removes
every quantitative rate from the exceptional-set statement.  It does not,
however, create a weaker analytic route: the resulting proposition is
equivalent to normality of every real quadratic irrational.

The reverse implication is the important audit.  If every fixed quadratic is
normal, then every fixed finite height/frequency box is eventually free of
Fourier deviations.  A standard slow diagonal chooses a growing box that
stays behind those finitely many convergence thresholds.  Thus fixed-box
convergence plus diagonalisation cannot be used as an independent proof of
the quadratic-normality headline.
-/

namespace NormalNumbers.BorelClass.AffineDiagonal

open Filter Topology
open NormalNumbers AffineHeight AffineFourier AffineSecondMoment SquareClassCount
  NormalNumbers.QSpanCriterion

attribute [local instance] Classical.propDecidable

/-- Fourier scarcity along one arbitrarily slowly growing amplification scale.
The scale may depend on the seed height, input mode, and deviation threshold,
but it must tend to infinity and the count must hold at every sufficiently
late observation horizon. -/
def GrowingFourierScarcity (b : ℕ) : Prop :=
  ∀ H K J : ℕ, ∃ scale : ℕ → ℕ, Tendsto scale atTop atTop ∧
    ∀ᶠ N : ℕ in atTop,
      (fourierBadPoints b N ((2 * scale N + 1) * K)
        ((1 : ℝ) / (J + 1 : ℕ)) (9 * H * (scale N) ^ 2)).ncard < (scale N) ^ 2

/-- A strictly increasing majorant used to diagonalise fixed-scale eventual
statements. -/
def thresholdStair (N₀ : ℕ → ℕ) : ℕ → ℕ
  | 0 => N₀ 0
  | (k + 1) => max (thresholdStair N₀ k + 1) (N₀ (k + 1))

theorem le_thresholdStair (N₀ : ℕ → ℕ) : ∀ k, N₀ k ≤ thresholdStair N₀ k
  | 0 => le_rfl
  | (_k + 1) => le_max_right _ _

theorem self_le_thresholdStair (N₀ : ℕ → ℕ) : ∀ k, k ≤ thresholdStair N₀ k
  | 0 => Nat.zero_le _
  | (k + 1) => by
      have h₁ := self_le_thresholdStair N₀ k
      have h₂ : thresholdStair N₀ k + 1 ≤ thresholdStair N₀ (k + 1) :=
        le_max_left _ _
      omega

/-- Fixed-scale eventual statements hold along one scale tending to infinity.
No uniformity in the fixed scale is needed. -/
@[blueprint (title := "Fixed finite Fourier boxes admit a slow growing diagonal")]
theorem exists_growing_diagonal {P : ℕ → ℕ → Prop}
    (hP : ∀ M : ℕ, 1 ≤ M → ∀ᶠ N : ℕ in atTop, P M N) :
    ∃ scale : ℕ → ℕ, Tendsto scale atTop atTop ∧
      ∀ᶠ N : ℕ in atTop, P (scale N) N := by
  classical
  choose N₀ hN₀ using fun k : ℕ => Filter.eventually_atTop.mp (hP (k + 1) (by omega))
  let S := thresholdStair N₀
  let index : ℕ → ℕ := fun N => Nat.findGreatest (fun k => S k ≤ N) N
  have hindex_ge : ∀ k N : ℕ, S k ≤ N → k ≤ index N := by
    intro k N hk
    exact Nat.le_findGreatest (P := fun j => S j ≤ N)
      ((self_le_thresholdStair N₀ k).trans hk) hk
  have hindex_spec : ∀ k N : ℕ, S k ≤ N → S (index N) ≤ N := by
    intro k N hk
    exact Nat.findGreatest_spec (P := fun j => S j ≤ N) (m := k)
      ((self_le_thresholdStair N₀ k).trans hk) hk
  refine ⟨fun N => index N + 1, ?_, ?_⟩
  · refine tendsto_atTop.mpr fun M => ?_
    filter_upwards [Filter.eventually_ge_atTop (S M)] with N hN
    have hi := hindex_ge M N hN
    omega
  · filter_upwards [Filter.eventually_ge_atTop (S 0)] with N hN
    apply hN₀ (index N) N
    exact (le_thresholdStair N₀ (index N)).trans (hindex_spec 0 N hN)

set_option maxHeartbeats 800000 in
/-- Every bounded-height root is covered by the `AllQuadratic` headline. -/
theorem normal_of_mem_roots {b H : ℕ} (hall : AllQuadratic (IsNormal b))
    {x : ℝ} (hx : x ∈ roots H) : IsNormal b x := by
  obtain ⟨hi, _, _, _, a, c, d, ha, _, _, _, hr⟩ := (mem_roots H x).mp hx
  exact hall a c d ha x hi hr

/-- Normality gives decay of every fixed nonzero Fourier mode of the radix
orbit. -/
theorem tendsto_fourierMean_of_normal {b : ℕ} (hb : 2 ≤ b) {x : ℝ}
    (hx : IsNormal b x) (h : ℤ) (hh : h ≠ 0) :
    Tendsto (fourierMean (orbit b x) h) atTop (nhds 0) := by
  exact (weylAvg_tendsto_zero_of_isNormal b hb x hx h hh).congr fun N =>
    (fourierMean_orbit_eq b x h N).symm

/-- Under the quadratic-normality headline, a fixed height/frequency box has
no Fourier deviations at every sufficiently late horizon. -/
@[blueprint (title := "Normal quadratic points eventually clear every fixed Fourier box")]
theorem eventually_fourierBadPoints_empty_of_allQuadratic {b : ℕ} (hb : 2 ≤ b)
    (hall : AllQuadratic (IsNormal b)) (H R : ℕ) {delta : ℝ} (hd : 0 < delta) :
    ∀ᶠ N : ℕ in atTop, fourierBadPoints b N R delta H = ∅ := by
  have hmode : ∀ x ∈ roots H, ∀ h ∈ modes R,
      ∀ᶠ N : ℕ in atTop, ‖fourierMean (orbit b x) h N‖ < delta := by
    intro x hx h hh
    have ht := tendsto_fourierMean_of_normal hb (normal_of_mem_roots hall hx) h
      ((mem_modes R h).mp hh).1
    rw [Metric.tendsto_atTop] at ht
    obtain ⟨N₀, hN₀⟩ := ht delta hd
    filter_upwards [Filter.eventually_ge_atTop N₀] with N hN
    simpa only [dist_zero_right] using hN₀ N hN
  have hroot : ∀ x ∈ roots H,
      ∀ᶠ N : ℕ in atTop, ¬ FourierDeviant b N R delta x := by
    intro x hx
    have hmodes : ∀ᶠ N : ℕ in atTop, ∀ h ∈ modes R,
        ‖fourierMean (orbit b x) h N‖ < delta :=
      (Finset.eventually_all _).mpr fun h hh => hmode x hx h hh
    filter_upwards [hmodes] with N hN
    rintro ⟨h, hh, hR, hdev⟩
    exact (not_le_of_gt (hN h ((mem_modes R h).mpr ⟨hh, hR⟩))) hdev
  have hroots : ∀ᶠ N : ℕ in atTop, ∀ x ∈ roots H,
      ¬ FourierDeviant b N R delta x :=
    (Finset.eventually_all _).mpr fun x hx => hroot x hx
  filter_upwards [hroots] with N hN
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  exact hN x ((mem_roots H x).mpr hx.1) hx.2

/-- The slow-growing scarcity statement follows from the headline by a pure
diagonal argument. This is the direction that makes the proposed weakening
circular as a proof strategy. -/
@[blueprint (title := "Quadratic normality supplies slow-growing Fourier scarcity")]
theorem growingFourierScarcity_of_allQuadratic_normal {b : ℕ} (hb : 2 ≤ b)
    (hall : AllQuadratic (IsNormal b)) : GrowingFourierScarcity b := by
  intro H K J
  refine exists_growing_diagonal (P := fun M N =>
    (fourierBadPoints b N ((2 * M + 1) * K)
      ((1 : ℝ) / (J + 1 : ℕ)) (9 * H * M ^ 2)).ncard < M ^ 2) ?_
  intro M hM
  have he := eventually_fourierBadPoints_empty_of_allQuadratic hb hall
    (9 * H * M ^ 2) ((2 * M + 1) * K)
    (show (0 : ℝ) < 1 / (J + 1 : ℕ) by positivity)
  filter_upwards [he] with N hN
  rw [hN, Set.ncard_empty]
  exact pow_pos hM 2

/-- A slow-growing exceptional-set estimate still contradicts the affine
amplification of any one nonnormal quadratic, at the same horizon. -/
@[blueprint (title := "Slow-growing Fourier scarcity already implies quadratic normality")]
theorem allQuadratic_normal_of_growingFourierScarcity (b : ℕ) (hb : 2 ≤ b)
    (hscar : GrowingFourierScarcity b) : AllQuadratic (IsNormal b) := by
  by_contra hbad
  obtain ⟨H, x, hx⟩ := exists_badPoints_of_failure (normal_affineStable b hb) hbad
  obtain ⟨h, hh, delta, hdelta, hlate⟩ :=
    cofinally_fourierDeviant_of_not_normal b hb x hx.2.2.2.1
  obtain ⟨J, hJ⟩ := exists_nat_one_div_lt hdelta
  obtain ⟨scale, hscale, hcount⟩ := hscar H h.natAbs J
  have hone : ∀ᶠ N : ℕ in atTop, 1 ≤ scale N := hscale.eventually_ge_atTop 1
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hcount.and hone)
  obtain ⟨N, hN, hdev⟩ := hlate N₀
  have hthreshold : ((1 : ℝ) / (J + 1 : ℕ)) ≤
      ‖fourierMean (orbit b x) h N‖ := by
    simpa [Nat.cast_add, Nat.cast_one] using hJ.le.trans hdev
  have hlower := unitSlice_fourier_lower b hb hx h hh N (scale N)
    (hN₀ N hN).2 ((1 : ℝ) / (J + 1 : ℕ)) hthreshold
  have hupper := (hN₀ N hN).1
  omega

/-- The slow-growing quantifier pivot is exactly the degree-two normality
headline. It is therefore a restatement, not an intermediate estimate. -/
@[blueprint (title := "Slow-growing affine Fourier scarcity is equivalent to quadratic normality")]
theorem growingFourierScarcity_iff_allQuadratic_normal (b : ℕ) (hb : 2 ≤ b) :
    GrowingFourierScarcity b ↔ AllQuadratic (IsNormal b) :=
  ⟨allQuadratic_normal_of_growingFourierScarcity b hb,
    growingFourierScarcity_of_allQuadratic_normal hb⟩

/-- The current polynomial scarcity node implies the slow-growing one, but
only through their common quadratic-normality endpoint. -/
theorem growingFourierScarcity_of_polynomialFourierScarcity {b : ℕ} (hb : 2 ≤ b)
    (hscar : PolynomialFourierScarcity b) : GrowingFourierScarcity b :=
  growingFourierScarcity_of_allQuadratic_normal hb
    (allQuadratic_normal_of_polynomialFourierScarcity b hb hscar)

end NormalNumbers.BorelClass.AffineDiagonal
