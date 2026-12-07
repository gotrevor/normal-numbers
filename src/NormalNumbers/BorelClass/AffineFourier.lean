/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Architect
import NormalNumbers.BorelClass.AffineHeight
import NormalNumbers.DecayAeNormal

/-!
# Finite Fourier transport in the rational-affine quadratic family

For `y = (p + q*x)/(p+q+r)`, the denominator-scaled Fourier mean of the
base-`b` orbit of `y` is exactly the Fourier mean of `x` at the multiplied
frequency `q*h`:

`A_N(y, (p+q+r)h) = A_N(x, qh)`.

Thus one fixed nonzero mode of a nonnormal `x` propagates with a controlled
frequency budget through the `q=1` slice.  That slice has `M^2` distinct points
at quadratic height `9 H M^2`.  The third parameter of `AffineHeight` is not
free here: varying `q` changes the input frequency.

The final node `PolynomialFourierScarcity` is deliberately stronger than an
eventual finite-set criterion.  It asks for a uniform polynomial observation
horizon while the height and frequency budgets grow with `M`.  Its proved edge
to quadratic normality is the analytic target exposed by the transport law; no
estimate for the node is asserted here.
-/

namespace NormalNumbers.BorelClass.AffineFourier

open Filter Topology
open NormalNumbers
open NormalNumbers.BorelClass.AffineHeight
open NormalNumbers.BorelClass.PrimitiveTriples
open NormalNumbers.BorelClass.SquareClassCount

/-- The raw exponential form of a finite Fourier mean of a base-`b` orbit. -/
noncomputable def rawMean (b : ℕ) (x : ℝ) (h : ℤ) (N : ℕ) : ℂ :=
  (∑ n ∈ Finset.range N, DecayAeNormal.ee (h * (b : ℝ) ^ n * x)) / N

/-- The orbit Fourier mean equals its raw exponential form in every base. -/
theorem fourierMean_orbit_eq_rawMean (b : ℕ) (x : ℝ) (h : ℤ) (N : ℕ) :
    fourierMean (orbit b x) h N = rawMean b x h N := by
  unfold fourierMean rawMean
  refine congrArg (· / _) ?_
  refine Finset.sum_congr rfl fun n _ => ?_
  have he := DecayAeNormal.ee_int_mul_fract h (x * (b : ℝ) ^ n)
  unfold DecayAeNormal.ee at he ⊢
  unfold orbit
  push_cast at he ⊢
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (h : ℂ) *
      ((Int.fract (x * (b : ℝ) ^ n) : ℝ) : ℂ) =
      2 * Real.pi * Complex.I *
        ((h : ℂ) * ((Int.fract (x * (b : ℝ) ^ n) : ℝ) : ℂ)) by ring, he]
  push_cast
  ring_nf

lemma ee_intCast (m : ℤ) : DecayAeNormal.ee (m : ℝ) = 1 := by
  unfold DecayAeNormal.ee
  rw [Complex.exp_eq_one_iff]
  exact ⟨m, by push_cast; ring⟩

/-- Denominator scaling removes the rational denominator.  The numerator
coefficient `q` remains as a multiplier of the input frequency. -/
theorem rawMean_point {t : Triple} (ht : 0 < denom t) (b : ℕ) (x : ℝ)
    (h : ℤ) (N : ℕ) :
    rawMean b (point x t) ((denom t : ℤ) * h) N =
      rawMean b x ((t.2.1 : ℤ) * h) N := by
  unfold rawMean
  apply congrArg (fun z : ℂ => z / (N : ℂ))
  refine Finset.sum_congr rfl fun n _ => ?_
  have hden : (denom t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  have he : ((((denom t : ℤ) * h : ℤ) : ℝ) * (b : ℝ) ^ n * point x t) =
      ((((t.2.1 : ℤ) * h : ℤ) : ℝ) * (b : ℝ) ^ n * x) +
        ((h * ((t.1 * b ^ n : ℕ) : ℤ) : ℤ) : ℝ) := by
    dsimp [point]
    field_simp
    push_cast
    ring
  rw [he, DecayAeNormal.ee_add, ee_intCast, mul_one]

/-- The same transport identity stated for the repository's Fourier means. -/
@[blueprint (title := "Denominator-scaled Fourier transport in an affine quadratic family")]
theorem fourierMean_point {t : Triple} (ht : 0 < denom t) (b : ℕ) (x : ℝ)
    (h : ℤ) (N : ℕ) :
    fourierMean (orbit b (point x t)) ((denom t : ℤ) * h) N =
      fourierMean (orbit b x) ((t.2.1 : ℤ) * h) N := by
  rw [fourierMean_orbit_eq_rawMean, fourierMean_orbit_eq_rawMean,
    rawMean_point ht]

/-- The controlled slice of affine parameters has middle coordinate one. -/
def unitSlice (M : ℕ) : Finset Triple :=
  (Finset.Icc 1 M).product (({1} : Finset ℕ).product (Finset.Icc 1 M))

theorem mem_unitSlice {M p q r : ℕ} : (p, q, r) ∈ unitSlice M ↔
    1 ≤ p ∧ p ≤ M ∧ q = 1 ∧ 1 ≤ r ∧ r ≤ M := by
  simp [unitSlice]
  aesop

theorem card_unitSlice (M : ℕ) : (unitSlice M).card = M ^ 2 := by
  simp [unitSlice, Nat.card_Icc, pow_two]

theorem unitSlice_mem_box {M : ℕ} {t : Triple} (ht : t ∈ unitSlice M) :
    t ∈ box M := by
  rcases t with ⟨p, q, r⟩
  rw [mem_unitSlice] at ht
  obtain ⟨hp1, hpM, rfl, hr1, hrM⟩ := ht
  have hM : 1 ≤ M := hp1.trans hpM
  exact mem_box.mpr
    ⟨⟨hp1, hpM⟩, ⟨⟨by norm_num, hM⟩, ⟨hr1, hrM⟩⟩⟩

theorem unitSlice_mem_primitive {M : ℕ} {t : Triple} (ht : t ∈ unitSlice M) :
    t ∈ primitive M := by
  rw [primitive, Finset.mem_filter]
  refine ⟨unitSlice_mem_box ht, ?_⟩
  rcases t with ⟨p, q, r⟩
  rw [mem_unitSlice] at ht
  obtain ⟨_, _, rfl, _, _⟩ := ht
  simp [content]

theorem denom_pos_of_mem_unitSlice {M : ℕ} {t : Triple} (ht : t ∈ unitSlice M) :
    0 < denom t := by
  have hb := unitSlice_mem_box ht
  rcases mem_box.mp hb with ⟨hp, hq, hr⟩
  dsimp [denom]
  omega

theorem denom_le_of_mem_unitSlice {M : ℕ} {t : Triple} (ht : t ∈ unitSlice M) :
    denom t ≤ 2 * M + 1 := by
  rcases t with ⟨p, q, r⟩
  rw [mem_unitSlice] at ht
  obtain ⟨_, hpM, rfl, _, hrM⟩ := ht
  dsimp [denom]
  omega

/-- A finite Fourier deviation with both frequency and horizon visible. -/
def FourierDeviant (b N R : ℕ) (delta : ℝ) (x : ℝ) : Prop :=
  ∃ h : ℤ, h ≠ 0 ∧ h.natAbs ≤ R ∧
    delta ≤ ‖fourierMean (orbit b x) h N‖

/-- Bounded-height irrational quadratic points with a finite Fourier deviation. -/
def fourierBadPoints (b N R : ℕ) (delta : ℝ) (H : ℕ) : Set ℝ :=
  badPoints (fun _ => False) H ∩ {x | FourierDeviant b N R delta x}

theorem fourierBadPoints_finite (b N R : ℕ) (delta : ℝ) (H : ℕ) :
    (fourierBadPoints b N R delta H).Finite :=
  (badPoints_finite (fun _ => False) H).subset Set.inter_subset_left

/-! The next three lemmas are controls for the finite statistic.  Positive
frequency, positive horizon, and positive threshold are all content-bearing. -/

theorem not_fourierDeviant_zero_frequency (b N : ℕ) (delta x : ℝ) :
    ¬ FourierDeviant b N 0 delta x := by
  rintro ⟨h, hh, hR, _⟩
  have : h.natAbs = 0 := by omega
  exact hh (Int.natAbs_eq_zero.mp this)

theorem not_fourierDeviant_zero_horizon (b R : ℕ) {delta : ℝ} (hdelta : 0 < delta)
    (x : ℝ) : ¬ FourierDeviant b 0 R delta x := by
  rintro ⟨h, _, _, hdev⟩
  simp [fourierMean] at hdev
  linarith

theorem fourierDeviant_of_nonpos (b N R : ℕ) {delta : ℝ} (hdelta : delta ≤ 0)
    (hR : 1 ≤ R) (x : ℝ) : FourierDeviant b N R delta x := by
  refine ⟨1, by norm_num, by norm_num; omega, ?_⟩
  exact hdelta.trans (norm_nonneg _)

/-- A fixed nonzero input mode propagates through `M^2` distinct `q=1`
affine images.  The output frequency budget is multiplied by at most `2M+1`,
and the observation horizon is unchanged. -/
@[blueprint (title := "Quadratic Fourier deviations amplify along a controlled affine slice")]
theorem unitSlice_fourier_lower (b : ℕ) (hb : 2 ≤ b) {H : ℕ} {x : ℝ}
    (hx : x ∈ badPoints (IsNormal b) H) (h : ℤ) (hh : h ≠ 0)
    (N M : ℕ) (hM : 1 ≤ M) (delta : ℝ)
    (hdev : delta ≤ ‖fourierMean (orbit b x) h N‖) :
    M ^ 2 ≤ (fourierBadPoints b N ((2 * M + 1) * h.natAbs) delta
      (9 * H * M ^ 2)).ncard := by
  calc
    M ^ 2 = (unitSlice M).card := (card_unitSlice M).symm
    _ = (↑(unitSlice M) : Set Triple).ncard :=
      (Set.ncard_coe_finset (unitSlice M)).symm
    _ ≤ _ := by
      apply Set.ncard_le_ncard_of_injOn (point x)
        (ht := fourierBadPoints_finite _ _ _ _ _)
      · intro t ht
        have htbox := unitSlice_mem_box ht
        have htp := point_mem_badPoints (normal_affineStable b hb) hx htbox
        obtain ⟨hyi, hy0, hy1, _, a, c, d, ha0, ha, hc, hd, hroot⟩ := htp
        refine ⟨⟨hyi, hy0, hy1, by simp, a, c, d, ha0, ha, hc, hd, hroot⟩, ?_⟩
        refine ⟨(denom t : ℤ) * h, Int.mul_ne_zero ?_ hh, ?_, ?_⟩
        · exact_mod_cast (denom_pos_of_mem_unitSlice ht).ne'
        · rw [Int.natAbs_mul, Int.natAbs_natCast]
          exact Nat.mul_le_mul_right h.natAbs (denom_le_of_mem_unitSlice ht)
        · have hq : t.2.1 = 1 := (mem_unitSlice.mp ht).2.2.1
          rw [fourierMean_point (denom_pos_of_mem_unitSlice ht) b x h N]
          simpa [hq] using hdev
      · intro t ht u hu he
        exact point_injective x hx.1 M (unitSlice_mem_primitive ht)
          (unitSlice_mem_primitive hu) he

/-- A nonnormal number has one nonzero Fourier mode with deviations bounded
away from zero at arbitrarily late horizons. -/
theorem cofinally_fourierDeviant_of_not_normal (b : ℕ) (hb : 2 ≤ b) (x : ℝ)
    (hx : ¬ IsNormal b x) :
    ∃ h : ℤ, h ≠ 0 ∧ ∃ delta : ℝ, 0 < delta ∧
      ∀ N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧
        delta ≤ ‖fourierMean (orbit b x) h N‖ := by
  have hnot : ¬ ∀ h : ℤ, h ≠ 0 →
      Tendsto (fourierMean (orbit b x) h) atTop (𝓝 0) := by
    intro hW
    apply hx
    rw [isNormal_iff_equidistributed_orbit b hb]
    exact equidistributed_of_weyl _
      (fun n => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩) hW
  push_neg at hnot
  obtain ⟨h, hh, hlim⟩ := hnot
  rw [Metric.tendsto_atTop] at hlim
  push_neg at hlim
  obtain ⟨delta, hdelta, hlate⟩ := hlim
  refine ⟨h, hh, delta, hdelta, ?_⟩
  intro N₀
  obtain ⟨N, hN, hdist⟩ := hlate N₀
  exact ⟨N, hN, by simpa [dist_zero_right] using hdist⟩

/-- A concrete analytic target: after a polynomial observation horizon, fewer
than `M^2` bounded-height quadratics have a deviation at threshold `1/(J+1)`
and frequency at most `(2M+1)K`.  The exponent is uniform; constants and the
starting scale may depend on the seed height, frequency, and threshold.

This is intentionally stronger than saying that each fixed finite height set
eventually becomes Fourier-good.  No mechanism is presently
known for the growing bounded-height family. -/
def PolynomialFourierScarcity (b : ℕ) : Prop :=
  ∃ kappa : ℕ, ∀ H K J : ℕ, ∃ C M₀ : ℕ, 0 < C ∧
    ∀ M N : ℕ, M₀ ≤ M → 1 ≤ M →
      C * (H + K + J + M + 1) ^ kappa ≤ N →
      (fourierBadPoints b N ((2 * M + 1) * K)
        ((1 : ℝ) / (J + 1 : ℕ)) (9 * H * M ^ 2)).ncard < M ^ 2

/-- Polynomial-horizon scarcity of finite Fourier deviations rules out every
nonnormal real quadratic. -/
@[blueprint (title := "Polynomial finite-Fourier scarcity implies quadratic normality")]
theorem allQuadratic_normal_of_polynomialFourierScarcity (b : ℕ) (hb : 2 ≤ b)
    (hscar : PolynomialFourierScarcity b) : AllQuadratic (IsNormal b) := by
  by_contra hbad
  obtain ⟨H, x, hx⟩ := exists_badPoints_of_failure (normal_affineStable b hb) hbad
  obtain ⟨h, hh, delta, hdelta, hlate⟩ :=
    cofinally_fourierDeviant_of_not_normal b hb x hx.2.2.2.1
  obtain ⟨J, hJ⟩ := exists_nat_one_div_lt hdelta
  obtain ⟨kappa, hkappa⟩ := hscar
  obtain ⟨C, M₀, hC, hcount⟩ := hkappa H h.natAbs J
  let M := max M₀ 1
  have hM₀ : M₀ ≤ M := le_max_left _ _
  have hM : 1 ≤ M := le_max_right _ _
  let N₀ := C * (H + h.natAbs + J + M + 1) ^ kappa
  obtain ⟨N, hN₀, hNdev⟩ := hlate N₀
  have hthreshold : ((1 : ℝ) / (J + 1 : ℕ)) ≤
      ‖fourierMean (orbit b x) h N‖ := by
    simpa [Nat.cast_add, Nat.cast_one] using hJ.le.trans hNdev
  have hlower := unitSlice_fourier_lower b hb hx h hh N M hM
    ((1 : ℝ) / (J + 1 : ℕ)) hthreshold
  have hupper := hcount M N hM₀ hM hN₀
  omega

end NormalNumbers.BorelClass.AffineFourier
