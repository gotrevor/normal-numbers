/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.AffineFejer

/-!
# How much cancellation the affine argument needs

Any positive power saving in observation time, with polynomial losses in
height, mode and lag, suffices for polynomial Fourier scarcity.  The saving
is stated using integer powers to expose every quantifier without rounding
real exponents.  No such cancellation estimate is proved here.

The key point is that the Fejer consumer only needs each joint coefficient
lag to have norm at most the horizon.  There are O(M) modes but the allowed
exception count is M².  A fifth-power window pays the diagonal, and a larger
polynomial horizon absorbs the parameter loss in any fixed power saving.
-/

namespace NormalNumbers.BorelClass.AffinePowerSaving

open NormalNumbers AffineFourier AffineSecondMoment AffineCoefficients AffineFejer
open scoped BigOperators

/-- Open analytic input: after a polynomial horizon, the
signed average of each full coefficient lag has norm at most one. This asks
for no decay to zero and no square-root bound. Uniformity in coefficient
height, mode, and lag is essential. It is only an aggregate full-family
statement, not a bound on individual quadratic Weyl sums. -/
def PolynomialUnitLagBound (b : ℕ) : Prop :=
  ∃ a C : ℕ, ∀ H N : ℕ, ∀ h : ℤ, h ≠ 0 →
    ∀ d : ℕ, 0 < d → d < N →
      C * (H + h.natAbs + d + 1) ^ a ≤ N →
        ‖coefficientLag H b N 0 h d‖ ≤ N

/-- Open analytic input. For some fixed positive integer
`p`, the full primitive coefficient sum saves `N^(1/p)` against linear time,
with one polynomial loss in height, mode and lag. Constants may depend on
the base, but not on any of those growing parameters. Both root branches and
all observation times remain inside the norm. This is stronger than the
scarcity target; it is not a cited theorem or a claim about arbitrary sets. -/
def PolynomialLagPowerSaving (b : ℕ) : Prop :=
  ∃ a p C : ℕ, 0 < p ∧ ∀ H N : ℕ, ∀ h : ℤ, h ≠ 0 →
    ∀ d : ℕ, 0 < d → d < N →
      ‖coefficientLag H b N 0 h d‖ ^ p ≤
        (C : ℝ) * (H + h.natAbs + d + 1 : ℕ) ^ a * (N : ℝ) ^ (p - 1)

/-- Once the horizon absorbs the polynomial parameter loss, every positive
power saving gives the unit-per-time envelope needed by the affine count. -/
theorem le_horizon_of_power_bound {z : ℂ} {p N L : ℕ} (hp : 0 < p)
    (hL : L ≤ N) (hz : ‖z‖ ^ p ≤ (L : ℝ) * (N : ℝ) ^ (p - 1)) :
    ‖z‖ ≤ N := by
  apply (pow_le_pow_iff_left₀ (norm_nonneg z) (Nat.cast_nonneg N) hp.ne').mp
  calc
    ‖z‖ ^ p ≤ (L : ℝ) * (N : ℝ) ^ (p - 1) := hz
    _ ≤ (N : ℝ) * (N : ℝ) ^ (p - 1) := by gcongr
    _ = (N : ℝ) ^ p := by rw [← pow_succ']; congr 1; omega

/-- The cost of an envelope equal to the horizon is exactly eight times
the mode radius, independent of the number of quadratic roots. -/
theorem fejerBudget_horizon (H N K R : ℕ) (hN : 0 < N) :
    fejerBudget H N 0 K R (fun _ => N) =
      16 * R * (2 * (H : ℝ) + 1) ^ 3 / K + 8 * R := by
  unfold fejerBudget
  simp only [Nat.cast_zero, zero_div, zero_pow (by decide : 2 ≠ 0), mul_zero,
    zero_add, Finset.sum_const, nsmul_eq_mul, card_modes, Nat.cast_mul,
    Nat.cast_ofNat]
  have hNR : (N : ℝ) ≠ 0 := by positivity
  field_simp
  <;> ring

/-- A fifth-power window pays for the full root family even with a nonzero
linear-time correlation envelope. A larger horizon has no extra cost. -/
@[blueprint (title := "Linear-time joint lag bounds suffice at the affine counting scales")]
theorem affine_budget_of_horizon_error (H R M C N : ℕ)
    (hM : 0 < M) (hC : 0 < C) (hN : 0 < N) {delta : ℝ} (hd : 0 < delta)
    (hconstant : 192 * R * (18 * (H : ℝ) + 1) ^ 3 < C * delta ^ 2)
    (hscale : 48 * R < (M : ℝ) * delta ^ 2) :
    fejerBudget (9 * H * M ^ 2) N 0 (C * M ^ 5) ((2 * M + 1) * R)
      (fun _ => N) < (M : ℝ) ^ 2 * delta ^ 2 := by
  rw [fejerBudget_horizon _ _ _ _ hN]
  have hdiag := affine_diagonal_budget H R M C hM hC
    (delta := delta / 2) (by nlinarith [hconstant])
  rw [fejerBudget_zero_error] at hdiag
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have herr : 8 * (((2 * M + 1) * R : ℕ) : ℝ) <
      (M : ℝ) ^ 2 * delta ^ 2 / 2 := by
    push_cast
    have hs := mul_lt_mul_of_pos_right hscale hMR
    have : (2 * (M : ℝ) + 1) * R ≤ 3 * M * R := by
      nlinarith [show (0 : ℝ) ≤ R from Nat.cast_nonneg R]
    nlinarith
  have hpos : 0 < (M : ℝ) ^ 2 * delta ^ 2 := by positivity
  nlinarith

/-- At a fifth-power window, the entire height/mode/lag loss is bounded by
a fixed constant times M^5. This is an integer bound, including small M. -/
theorem affine_parameter_bound (H R W M : ℕ) (hM : 1 ≤ M)
    {h : ℤ} (hh : h.natAbs ≤ (2 * M + 1) * R) {d : ℕ}
    (hd : d < W * M ^ 5) :
    9 * H * M ^ 2 + h.natAbs + d + 1 ≤
      (9 * H + 3 * R + W + 1) * M ^ 5 := by
  have hM5 : M ≤ M ^ 5 := by simpa using Nat.pow_le_pow_right hM (by decide : 1 ≤ 5)
  have hM25 : M ^ 2 ≤ M ^ 5 := Nat.pow_le_pow_right hM (by decide)
  have h15 : 1 ≤ M ^ 5 := one_le_pow₀ hM
  have hmode : h.natAbs ≤ 3 * R * M ^ 5 := calc
    _ ≤ (2 * M + 1) * R := hh
    _ ≤ 3 * M * R := by nlinarith
    _ ≤ 3 * R * M ^ 5 := by nlinarith
  have hheight : 9 * H * M ^ 2 ≤ 9 * H * M ^ 5 := Nat.mul_le_mul_left _ hM25
  nlinarith

/-- A unit bound on the signed time average of full coefficient lags, after
a polynomial horizon, implies the frozen scarcity node. The horizon degree
is `5*a+5`. No decay of the time average to zero is required by this edge. -/
@[blueprint (title := "Polynomially uniform bounded coefficient-lag averages imply Fourier scarcity")]
theorem polynomialFourierScarcity_of_unitLagBound {b : ℕ}
    (hbound : PolynomialUnitLagBound b) : PolynomialFourierScarcity b := by
  obtain ⟨a, C, hbound⟩ := hbound
  refine ⟨5 * a + 5, ?_⟩
  intro H R J
  let W := 192 * R * (18 * H + 1) ^ 3 * (J + 1) ^ 2 + 1
  let D := 9 * H + 3 * R + W + 1
  let B := W + C * D ^ a + 1
  let M₀ := 48 * R * (J + 1) ^ 2 + 1
  refine ⟨B, M₀, by dsimp [B]; omega, ?_⟩
  intro M N hM₀ hM hN
  have hMp : 0 < M := by omega
  have hW : 0 < W := by dsimp [W]; omega
  have hpow5 : M ^ 5 ≤ M ^ (5 * a + 5) := Nat.pow_le_pow_right hM (by omega)
  have hpowA : M ^ (5 * a) ≤ M ^ (5 * a + 5) := Nat.pow_le_pow_right hM (by omega)
  have hbase : B * M ^ (5 * a + 5) ≤ N := by
    apply le_trans _ hN
    gcongr
    omega
  have hwindow : W * M ^ 5 ≤ N := calc
    _ ≤ B * M ^ (5 * a + 5) := Nat.mul_le_mul (by dsimp [B]; omega) hpow5
    _ ≤ N := hbase
  have hNp : 0 < N := lt_of_lt_of_le (Nat.mul_pos hW (pow_pos hMp _)) hwindow
  let delta : ℝ := 1 / (J + 1 : ℕ)
  have hd : 0 < delta := by dsimp [delta]; positivity
  have hJ : (0 : ℝ) < (J + 1 : ℕ) := by positivity
  have hcancel : delta ^ 2 * (J + 1 : ℕ) ^ 2 = (1 : ℝ) := by
    dsimp [delta]
    field_simp
  have hconstant : 192 * R * (18 * (H : ℝ) + 1) ^ 3 < W * delta ^ 2 := by
    have hWlt : 192 * R * (18 * (H : ℝ) + 1) ^ 3 * (J + 1 : ℕ) ^ 2 < W := by
      exact_mod_cast (show 192 * R * (18 * H + 1) ^ 3 * (J + 1) ^ 2 < W by dsimp [W]; omega)
    have ht := mul_lt_mul_of_pos_right hWlt (sq_pos_of_pos hd)
    nlinarith [hcancel]
  have hscale : 48 * R < (M : ℝ) * delta ^ 2 := by
    have hlt : (48 : ℝ) * R * (J + 1 : ℕ) ^ 2 < M := by
      exact_mod_cast (show 48 * R * (J + 1) ^ 2 < M by dsimp [M₀] at hM₀; omega)
    have ht := mul_lt_mul_of_pos_right hlt (sq_pos_of_pos hd)
    nlinarith [hcancel]
  apply fourierBadPoints_lt_of_fejer_budget (by omega) hNp
    (Nat.mul_pos hW (pow_pos hMp _)) (by simpa using hwindow)
    (fun _ => N) (fun _ _ => Nat.cast_nonneg N) ?_ hd
    (affine_budget_of_horizon_error H R M W N hMp hW hNp hd hconstant hscale)
  intro h hh d hd0 hdK
  have hm := (mem_modes _ _).mp hh
  have hparam := affine_parameter_bound H R W M hM hm.2 hdK
  have hparamN : C * (9 * H * M ^ 2 + h.natAbs + d + 1) ^ a ≤ N := calc
    _ ≤ C * (D * M ^ 5) ^ a := by dsimp [D]; gcongr
    _ = C * D ^ a * M ^ (5 * a) := by rw [mul_pow, ← pow_mul]; ring
    _ ≤ B * M ^ (5 * a + 5) := Nat.mul_le_mul (by dsimp [B]; omega) hpowA
    _ ≤ N := hbase
  exact hbound (9 * H * M ^ 2) N h hm.1 d hd0 (hdK.trans_le hwindow) hparamN

/-- Every fixed positive time-power saving supplies the weaker bounded
average input, with exactly the same polynomial parameter exponent. -/
theorem unitLagBound_of_powerSaving {b : ℕ}
    (hsaving : PolynomialLagPowerSaving b) : PolynomialUnitLagBound b := by
  obtain ⟨a, p, C, hp, hsaving⟩ := hsaving
  refine ⟨a, C, ?_⟩
  intro H N h hh d hd hdN hN
  apply le_horizon_of_power_bound hp hN
  simpa only [Nat.cast_mul, Nat.cast_pow] using hsaving H N h hh d hd hdN

@[blueprint (title := "Any polynomially uniform time-power saving implies quadratic Fourier scarcity")]
theorem polynomialFourierScarcity_of_powerSaving {b : ℕ}
    (hsaving : PolynomialLagPowerSaving b) : PolynomialFourierScarcity b :=
  polynomialFourierScarcity_of_unitLagBound (unitLagBound_of_powerSaving hsaving)

/-- Conditional degree-two endpoint from bounded aggregate lag averages. -/
@[blueprint (title := "Bounded full-family lag averages after polynomial time imply quadratic normality")]
theorem allQuadratic_normal_of_unitLagBound {b : ℕ} (hb : 2 ≤ b)
    (hbound : PolynomialUnitLagBound b) : SquareClassCount.AllQuadratic (IsNormal b) :=
  allQuadratic_normal_of_polynomialFourierScarcity b hb
    (polynomialFourierScarcity_of_unitLagBound hbound)

/-- Conditional degree-two endpoint, with the analytic premise still visible. -/
@[blueprint (title := "Polynomially uniform joint lag power savings imply normality of every quadratic")]
theorem allQuadratic_normal_of_powerSaving {b : ℕ} (hb : 2 ≤ b)
    (hsaving : PolynomialLagPowerSaving b) : SquareClassCount.AllQuadratic (IsNormal b) :=
  allQuadratic_normal_of_polynomialFourierScarcity b hb
    (polynomialFourierScarcity_of_powerSaving hsaving)

/-- Known-false control: a constant sequence cannot save any positive
power of the observation horizon. The witness is explicit, not asymptotic. -/
theorem coherent_no_power_saving (k L : ℕ) :
    ¬ ∀ N : ℕ, 2 ≤ N → (N - 1) ^ (k + 1) ≤ L * N ^ k := by
  intro h
  let m := (L + 1) * 2 ^ k + 1
  have hm : 0 < m := by dsimp [m]; omega
  have hmle : m ≤ 2 * m - 1 := by omega
  have hh := h (2 * m) (by omega)
  have hp : m ^ (k + 1) ≤ L * (2 * m) ^ k :=
    (Nat.pow_le_pow_left hmle (k + 1)).trans hh
  rw [pow_succ, mul_pow] at hp
  have hmk : 0 < m ^ k := pow_pos hm _
  have hcancel : m ≤ L * 2 ^ k := by nlinarith [hp]
  dsimp [m] at hcancel
  nlinarith [show 0 < 2 ^ k from pow_pos (by omega) k]

/-- The same obstruction is stated for the actual lag statistic used by
the consumer. Rational coherence is excluded by the quadratic hypothesis,
not by a formal manipulation of the time sum. -/
theorem singleton_zero_no_power_saving (b p C a : ℕ) (hp : 0 < p) :
    ¬ ∀ N : ℕ, 2 ≤ N →
      ‖AffineLag.lagSum ({0} : Finset ℝ) b N 0 1 1‖ ^ p ≤
        (C : ℝ) * (3 : ℝ) ^ a * (N : ℝ) ^ (p - 1) := by
  intro h
  apply coherent_no_power_saving (p - 1) (C * 3 ^ a)
  intro N hN
  have hh := h N hN
  rw [AffineLag.lagSum_singleton_zero] at hh
  simp only [Nat.sub_zero, Complex.norm_natCast] at hh
  have he : p - 1 + 1 = p := by omega
  rw [he]
  exact_mod_cast hh

/-- Scope control: bounded averages are weaker than a time-power saving.
The coherent singleton passes the unit bound at every horizon. Its presence
alone therefore cannot refute the full-family bounded-average criterion. -/
theorem singleton_zero_unit_bound (b N d : ℕ) (h : ℤ) :
    ‖AffineLag.lagSum ({0} : Finset ℝ) b N 0 h d‖ ≤ N := by
  rw [AffineLag.lagSum_singleton_zero]
  simp only [Nat.sub_zero, Complex.norm_natCast]
  exact_mod_cast Nat.sub_le N d

/-- A coherent pair inside `(0,1)` doubles the signed lag sum. This tests
the full-family bounded-average condition rather than just the stronger
power-saving condition. The Fourier mode is nonzero and both points are
distinct; they are rational, so neither belongs to the quadratic root set. -/
theorem rational_pair_lag (b N : ℕ) :
    AffineLag.lagSum ({(1 / 3 : ℝ), 2 / 3} : Finset ℝ) b N 0 3 1 =
      2 * ((N - 1 : ℕ) : ℂ) := by
  classical
  have he₁ (n : ℕ) : DecayAeNormal.ee
      ((3 : ℝ) * ((b : ℝ) ^ (n + 1) - (b : ℝ) ^ n) * (1 / 3)) = 1 := by
    convert ee_intCast ((b : ℤ) ^ (n + 1) - (b : ℤ) ^ n) using 1 <;> push_cast <;> ring
  have he₂ (n : ℕ) : DecayAeNormal.ee
      ((3 : ℝ) * ((b : ℝ) ^ (n + 1) - (b : ℝ) ^ n) * (2 / 3)) = 1 := by
    convert ee_intCast (2 * ((b : ℤ) ^ (n + 1) - (b : ℤ) ^ n)) using 1 <;> push_cast <;> ring
  simp only [AffineLag.lagSum, Nat.sub_zero, Nat.zero_add, Int.cast_ofNat,
    rootSum, Finset.sum_pair (by norm_num : (1 / 3 : ℝ) ≠ 2 / 3), he₁, he₂]
  simp
  <;> ring

/-- The unit-per-time bound fails for a coherent two-point rational family
at every horizon above two. Increasing the horizon cannot repair it. -/
theorem rational_pair_exceeds_unit_bound (b N : ℕ) (hN : 2 < N) :
    (N : ℝ) <
      ‖AffineLag.lagSum ({(1 / 3 : ℝ), 2 / 3} : Finset ℝ) b N 0 3 1‖ := by
  rw [rational_pair_lag, norm_mul, Complex.norm_ofNat, Complex.norm_natCast]
  exact_mod_cast (show N < 2 * (N - 1) by omega)

end NormalNumbers.BorelClass.AffinePowerSaving
