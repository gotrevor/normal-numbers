/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.AffineSpacing

/-!
# The finite second moment for bounded-height quadratic roots

The frequency union in the finite deviation count is kept explicit. Expanding
the second moment exposes the root exponential sums at the lacunary differences
`h * (b^m - b^n)`. No cancellation estimate for these sums is assumed or proved.
-/

namespace NormalNumbers.BorelClass.AffineSecondMoment

open NormalNumbers AffineHeight AffineFourier DecayAeNormal
open scoped BigOperators
attribute [local instance] Classical.propDecidable

noncomputable def roots (H : ℕ) : Finset ℝ :=
  (badPoints_finite (fun _ => False) H).toFinset

@[simp] theorem mem_roots (H : ℕ) (x : ℝ) :
    x ∈ roots H ↔ x ∈ badPoints (fun _ => False) H := by
  simp [roots]

def modes (R : ℕ) : Finset ℤ := (Finset.Icc (-(R : ℤ)) R).erase 0

@[simp] theorem mem_modes (R : ℕ) (h : ℤ) :
    h ∈ modes R ↔ h ≠ 0 ∧ h.natAbs ≤ R := by
  simp only [modes, Finset.mem_erase, Finset.mem_Icc]
  constructor
  · rintro ⟨hh, hl, hu⟩
    refine ⟨hh, ?_⟩
    have : |h| ≤ (R : ℤ) := abs_le.mpr ⟨hl, hu⟩
    rw [← Int.natCast_natAbs] at this
    exact_mod_cast this
  · rintro ⟨hh, ha⟩
    have : |h| ≤ (R : ℤ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast ha
    exact ⟨hh, abs_le.mp this⟩

noncomputable def moment (S : Finset ℝ) (b N : ℕ) (h : ℤ) : ℝ :=
  ∑ x ∈ S, ‖fourierMean (orbit b x) h N‖ ^ 2

noncomputable def rootSum (S : Finset ℝ) (t : ℝ) : ℂ :=
  ∑ x ∈ S, ee (t * x)

/-- A union bound and Chebyshev, with every allowed Fourier mode still visible. -/
@[blueprint (title := "Finite Fourier exceptions are bounded by the full frequency second moment")]
theorem count_mul_sq_le (S : Finset ℝ) (b N R : ℕ) {delta : ℝ}
    (hdelta : 0 ≤ delta) :
    ((S.filter (FourierDeviant b N R delta)).card : ℝ) * delta ^ 2 ≤
      ∑ h ∈ modes R, moment S b N h := by
  classical
  let T := S.filter (FourierDeviant b N R delta)
  let f : ℝ → ℤ → ℝ := fun x h => ‖fourierMean (orbit b x) h N‖ ^ 2
  have hf : ∀ x h, 0 ≤ f x h := fun _ _ => sq_nonneg _
  have hrow : ∀ x ∈ T, delta ^ 2 ≤ ∑ h ∈ modes R, f x h := by
    intro x hx
    have hxdev : FourierDeviant b N R delta x := (Finset.mem_filter.mp hx).2
    obtain ⟨h, hh, hR, hd⟩ := hxdev
    have hs : delta ^ 2 ≤ f x h := pow_le_pow_left₀ hdelta hd 2
    exact hs.trans (Finset.single_le_sum (fun i _ => hf x i) ((mem_modes R h).mpr ⟨hh, hR⟩))
  have hfirst : (T.card : ℝ) * delta ^ 2 ≤ ∑ x ∈ T, ∑ h ∈ modes R, f x h := by
    calc
      _ = ∑ _x ∈ T, delta ^ 2 := by simp
      _ ≤ _ := Finset.sum_le_sum hrow
  have hsecond : (∑ x ∈ T, ∑ h ∈ modes R, f x h) ≤
      ∑ x ∈ S, ∑ h ∈ modes R, f x h := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro x _ _
    exact Finset.sum_nonneg fun h _ => hf x h
  have hfinal := hfirst.trans hsecond
  rw [Finset.sum_comm] at hfinal
  exact hfinal

/-- The count used by `PolynomialFourierScarcity`, with its exact ambient set. -/
theorem fourierBadPoints_mul_sq_le (b N R H : ℕ) {delta : ℝ}
    (hdelta : 0 ≤ delta) :
    ((fourierBadPoints b N R delta H).ncard : ℝ) * delta ^ 2 ≤
      ∑ h ∈ modes R, moment (roots H) b N h := by
  classical
  have he : fourierBadPoints b N R delta H =
      ↑((roots H).filter (FourierDeviant b N R delta)) := by
    ext x
    simp [fourierBadPoints]
  rw [he, Set.ncard_coe_finset]
  exact count_mul_sq_le _ _ _ _ hdelta

/-- The strict moment budget that is sufficient at one actual height,
frequency budget, and observation horizon. -/
theorem fourierBadPoints_lt_of_moment (b N R H M : ℕ) {delta : ℝ}
    (hdelta : 0 < delta)
    (hbudget : (∑ h ∈ modes R, moment (roots H) b N h) <
      (M : ℝ) ^ 2 * delta ^ 2) :
    (fourierBadPoints b N R delta H).ncard < M ^ 2 := by
  have hc := fourierBadPoints_mul_sq_le b N R H hdelta.le
  have hsq : 0 < delta ^ 2 := sq_pos_of_pos hdelta
  have hlt : ((fourierBadPoints b N R delta H).ncard : ℝ) < (M : ℝ) ^ 2 := by
    nlinarith
  exact_mod_cast hlt

/-- The exact second-moment expansion, including the zero-horizon case. -/
@[blueprint (title := "Quadratic-root Fourier moments expand at lacunary frequency differences")]
theorem moment_eq (S : Finset ℝ) (b N : ℕ) (h : ℤ) :
    moment S b N h =
      (∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
        (rootSum S ((h : ℝ) * ((b : ℝ) ^ m - (b : ℝ) ^ n))).re) / (N : ℝ) ^ 2 := by
  classical
  unfold moment
  simp only [fourierMean_orbit_eq_rawMean, rawMean, norm_div,
    Complex.norm_natCast, div_pow]
  rw [← Finset.sum_div]
  congr 1
  have hex (x : ℝ) := congrArg Complex.re
    (sq_norm_sum_ee (fun n => (h : ℝ) * (b : ℝ) ^ n * x) N)
  simp only [Complex.ofReal_re, Complex.re_sum] at hex
  simp_rw [hex]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  simp only [rootSum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro x _
  congr 2
  ring

@[simp] theorem rootSum_zero (S : Finset ℝ) : rootSum S 0 = S.card := by
  simp [rootSum, ee]

/-- The diagonal contribution is exactly `N * card S`; the rest is the
arithmetic correlation that an upper-count argument must control. -/
theorem moment_diagonal (S : Finset ℝ) (b N : ℕ) (h : ℤ) :
    (N : ℝ) ^ 2 * moment S b N h = (N : ℝ) * S.card +
      ∑ m ∈ Finset.range N, ∑ n ∈ (Finset.range N).erase m,
        (rootSum S ((h : ℝ) * ((b : ℝ) ^ m - (b : ℝ) ^ n))).re := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  rw [moment_eq, mul_div_cancel₀ _ (by positivity : (N : ℝ) ^ 2 ≠ 0)]
  have he (m : ℕ) (hm : m ∈ Finset.range N) :
      (∑ n ∈ Finset.range N,
        (rootSum S ((h : ℝ) * ((b : ℝ) ^ m - (b : ℝ) ^ n))).re) =
      (S.card : ℝ) + ∑ n ∈ (Finset.range N).erase m,
        (rootSum S ((h : ℝ) * ((b : ℝ) ^ m - (b : ℝ) ^ n))).re := by
    rw [← Finset.add_sum_erase _ _ hm]
    simp
  rw [Finset.sum_congr rfl he, Finset.sum_add_distrib]
  simp

end NormalNumbers.BorelClass.AffineSecondMoment
