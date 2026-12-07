/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.AffinePowerSaving
import NormalNumbers.BorelClass.AffineWindow
import NormalNumbers.BorelClass.CellSieve

/-!
# Exact synchronization inside the quadratic coefficient family

The `b^L` inverse images `(x+k)/b^L` of one quadratic irrational are distinct
bounded-height quadratic irrationals. After time `L` their phases coincide
exactly. Thus coefficient averaging contains large blocks of identical time
sequences, even after removing rational points and repeated polynomials.

We retain the full-family moment when extracting consequences: a signed sum
over this subfamily is not a lower bound on the full coefficient lag.
-/

namespace NormalNumbers.BorelClass.AffineSynchronization

open NormalNumbers AffineHeight AffineFourier AffineSecondMoment
  AffineCoefficients AffineLag AffineFejer AffinePowerSaving RadicalDerivative DecayAeNormal
open scoped BigOperators
attribute [local instance] Classical.propDecidable

noncomputable def preimage (b L k : ℕ) (x : ℝ) : ℝ :=
  (x + k) / (b : ℝ) ^ L

noncomputable def fiber (b L : ℕ) (x : ℝ) : Finset ℝ :=
  (Finset.range (b ^ L)).image (fun k => preimage b L k x)

theorem preimage_injective {b : ℕ} (hb : 0 < b) (L : ℕ) (x : ℝ) :
    Function.Injective (fun k => preimage b L k x) := by
  intro j k he
  have hq : (b : ℝ) ^ L ≠ 0 := pow_ne_zero _ (by exact_mod_cast hb.ne')
  have h := (div_left_inj' hq).mp he
  exact_mod_cast (add_left_cancel h : (j : ℝ) = k)

@[simp] theorem card_fiber {b : ℕ} (hb : 0 < b) (L : ℕ) (x : ℝ) :
    (fiber b L x).card = b ^ L := by
  rw [fiber, Finset.card_image_of_injective _ (preimage_injective hb L x), Finset.card_range]

/-- All inverse branches are in the actual quadratic root family, with an
explicit quadratic cost in the number of branches. -/
theorem preimage_mem_roots {H b : ℕ} (hb : 0 < b) {x : ℝ}
    (hx : x ∈ roots H) (L : ℕ) {k : ℕ} (hk : k < b ^ L) :
    preimage b L k x ∈ roots (9 * H * (b ^ L) ^ 2) := by
  obtain ⟨hxi, hx0, hx1, _, a, c, e, ha0, ha, hc, he, hroot⟩ :=
    (mem_roots H x).mp hx
  have hq : 0 < b ^ L := pow_pos hb _
  have hqI : (0 : ℤ) ≤ (b : ℤ) ^ L := by positivity
  have hqR : (0 : ℝ) < (b : ℝ) ^ L := by exact_mod_cast hq
  have hkR : (k : ℝ) + 1 ≤ (b : ℝ) ^ L := by exact_mod_cast hk
  have hi : Irrational (preimage b L k x) := by
    simpa only [preimage, Nat.cast_pow] using
      (hxi.add_natCast k).div_natCast hq.ne'
  apply (mem_roots _ _).mpr
  refine ⟨hi, div_pos (by positivity) hqR, (div_lt_one hqR).mpr (by linarith),
    by simp, a * (b ^ L : ℕ) ^ 2, c * (b ^ L : ℕ) - 2 * a * k * (b ^ L : ℕ),
    a * (k : ℤ) ^ 2 - c * k + e, ?_, ?_, ?_, ?_, ?_⟩
  · exact mul_ne_zero ha0 (pow_ne_zero _ (by exact_mod_cast hq.ne'))
  · have hbounds := coefficient_bounds a c e k 1 (b ^ L) H (b ^ L)
      (by positivity) (by positivity) ha hc he (by positivity) (by exact_mod_cast hk.le)
      (by norm_num) (by exact_mod_cast hq) (by positivity) (by omega)
    simpa using hbounds.1
  · have hbounds := coefficient_bounds a c e k 1 (b ^ L) H (b ^ L)
      (by positivity) (by positivity) ha hc he (by positivity) (by exact_mod_cast hk.le)
      (by norm_num) (by exact_mod_cast hq) (by positivity) (by omega)
    simpa using hbounds.2.1
  · have hbounds := coefficient_bounds a c e k 1 (b ^ L) H (b ^ L)
      (by positivity) (by positivity) ha hc he (by positivity) (by exact_mod_cast hk.le)
      (by norm_num) (by exact_mod_cast hq) (by positivity) (by omega)
    simpa using hbounds.2.2
  · dsimp [preimage]
    push_cast
    field_simp
    linear_combination hroot

theorem fiber_subset_roots {H b : ℕ} (hb : 0 < b) {x : ℝ}
    (hx : x ∈ roots H) (L : ℕ) :
    fiber b L x ⊆ roots (9 * H * (b ^ L) ^ 2) := by
  intro y hy
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
  exact preimage_mem_roots hb hx L (Finset.mem_range.mp hk)

/-- An explicit irrational quadratic makes the synchronized-family test
nonvacuous already at input height two. -/
theorem sqrt_two_sub_one_mem_roots : Real.sqrt 2 - 1 ∈ roots 2 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs0 := Real.sqrt_nonneg (2 : ℝ)
  apply (mem_roots _ _).mpr
  refine ⟨?_, by nlinarith, by nlinarith, by simp, 1, 2, -1,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  · simpa using irrational_sqrt_two.sub_ratCast (1 : ℚ)
  · norm_num
    nlinarith

/-- Completing all inverse branches is an exact frequency filter. -/
theorem rootSum_fiber {b : ℕ} (hb : 0 < b) (L : ℕ) (x : ℝ) (t : ℤ) :
    rootSum (fiber b L x) t =
      if ((b ^ L : ℕ) : ℤ) ∣ t then
        (b ^ L : ℕ) * ee ((t : ℝ) * x / (b : ℝ) ^ L) else 0 := by
  unfold rootSum fiber
  rw [Finset.sum_image (preimage_injective hb L x).injOn]
  have he (k : ℕ) : ee ((t : ℝ) * preimage b L k x) =
      ee ((t : ℝ) * x / (b : ℝ) ^ L) *
        ee ((k : ℝ) * t / (b : ℝ) ^ L) := by
    rw [← ee_add]
    congr 1
    dsimp [preimage]
    ring
  simp_rw [he]
  rw [← Finset.mul_sum]
  have ho := CellSieve.sum_ee_mul_div (b ^ L) (pow_pos hb _) t
  change (∑ k ∈ Finset.range (b ^ L),
    ee ((k : ℝ) * t / (b ^ L : ℕ))) = _ at ho
  simp only [Nat.cast_pow] at ho
  rw [ho]
  split_ifs <;> simp_all [mul_comm]

/-- At unit mode, inverse-branch completion cancels precisely the rows
before the synchronization depth. -/
theorem rootSum_fiber_early {b : ℕ} (hb : 2 ≤ b) {L n : ℕ} (hn : n < L)
    (x : ℝ) : rootSum (fiber b L x) ((b : ℝ) ^ n) = 0 := by
  have hlt : b ^ n < b ^ L := Nat.pow_lt_pow_right (by omega) hn
  have hpos : 0 < b ^ n := pow_pos (by omega) _
  have hnd : ¬ ((b ^ L : ℕ) : ℤ) ∣ ((b ^ n : ℕ) : ℤ) := by
    intro hd
    have hd' : b ^ L ∣ b ^ n := by exact_mod_cast hd
    exact (not_le_of_gt hlt) (Nat.le_of_dvd hpos hd')
  have he := rootSum_fiber (by omega : 0 < b) L x ((b ^ n : ℕ) : ℤ)
  rw [if_neg hnd] at he
  simpa only [Int.cast_pow, Int.cast_natCast, Nat.cast_pow] using he

/-- Distinct quadratic roots in one inverse fiber have exactly the same
Fourier phase after the prefix; no approximation or normality is used. -/
@[blueprint (title := "Quadratic inverse branches synchronize exactly after their depth")]
theorem phase_preimage {b : ℕ} (hb : 0 < b) (L k n : ℕ) (x : ℝ) (h : ℤ) :
    ee ((h : ℝ) * (b : ℝ) ^ (L + n) * preimage b L k x) =
      ee ((h : ℝ) * (b : ℝ) ^ n * x) := by
  have hq : (b : ℝ) ^ L ≠ 0 := pow_ne_zero _ (by exact_mod_cast hb.ne')
  have he : (h : ℝ) * (b : ℝ) ^ (L + n) * preimage b L k x =
      (h : ℝ) * (b : ℝ) ^ n * x + ((h * (b : ℤ) ^ n * k : ℤ) : ℝ) := by
    dsimp [preimage]
    rw [pow_add]
    push_cast
    field_simp
    <;> ring
  rw [he, ee_add, ee_intCast, mul_one]

/-- The signed lag sum on this actual quadratic subfamily is multiplied by
the fiber cardinality, not by its square root. This is not an inequality
for the signed sum over all bounded-height roots. -/
@[blueprint (title := "Synchronized quadratic fibers multiply signed lag sums by their full size")]
theorem lagSum_fiber {b : ℕ} (hb : 0 < b) (L N d : ℕ) (x : ℝ) (h : ℤ) :
    lagSum (fiber b L x) b (L + N) L h d =
      (b ^ L : ℕ) * lagSum {x} b N 0 h d := by
  have phase (k n : ℕ) :
      ee ((h : ℝ) * ((b : ℝ) ^ (L + n + d) - (b : ℝ) ^ (L + n)) *
        preimage b L k x) =
      ee ((h : ℝ) * ((b : ℝ) ^ (0 + n + d) - (b : ℝ) ^ (0 + n)) * x) := by
    have he := phase_preimage hb L k n x (h * ((b : ℤ) ^ d - 1))
    convert he using 1 <;> congr 1 <;> push_cast <;> simp only [pow_add, zero_add] <;> ring
  simp only [lagSum, Nat.add_sub_cancel_left, Nat.sub_zero, rootSum,
    Finset.sum_singleton]
  simp only [fiber, Finset.sum_image (preimage_injective hb L x).injOn]
  simp_rw [phase, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [Finset.mul_sum]

theorem rootSum_fiber_late {b : ℕ} (hb : 0 < b) (L n : ℕ) (x : ℝ) :
    rootSum (fiber b L x) ((b : ℝ) ^ (L + n)) =
      (b ^ L : ℕ) * ee ((b : ℝ) ^ n * x) := by
  simp only [rootSum, fiber, Finset.sum_image (preimage_injective hb L x).injOn]
  have he (k : ℕ) := phase_preimage hb L k n x 1
  simp only [Int.cast_one, one_mul] at he
  simp_rw [he]
  simp

/-- At binary lag one, completion over all inverse branches cancels exactly
the first `L` rows. The entire subsequent signed time sum is multiplied by
`2^L`, so this completion gives no gain on the long-time part. -/
@[blueprint (title := "Binary inverse-branch completion cancels the prefix and preserves the full late lag")]
theorem binary_lag_fiber_from_zero (L N : ℕ) (hN : 0 < N) (x : ℝ) :
    lagSum (fiber 2 L x) 2 (L + N) 0 1 1 =
      (2 ^ L : ℕ) * lagSum {x} 2 N 0 1 1 := by
  have hf (n : ℕ) : (1 : ℝ) * ((2 : ℝ) ^ (0 + n + 1) - 2 ^ (0 + n)) =
      (2 : ℝ) ^ n := by simp only [zero_add, pow_succ]; ring
  simp only [lagSum, Nat.sub_zero, Int.cast_one, Nat.cast_ofNat, hf]
  rw [show L + N - 1 = L + (N - 1) by omega, Finset.sum_range_add]
  have hz : (∑ n ∈ Finset.range L, rootSum (fiber 2 L x) ((2 : ℝ) ^ n)) = 0 := by
    exact Finset.sum_eq_zero fun n hn =>
      rootSum_fiber_early (by decide) (Finset.mem_range.mp hn) x
  rw [hz, zero_add]
  have hlate (n : ℕ) : rootSum (fiber 2 L x) ((2 : ℝ) ^ (L + n)) =
      (2 ^ L : ℕ) * ee ((2 : ℝ) ^ n * x) := by
    simpa only [Nat.cast_ofNat] using rootSum_fiber_late (by decide : 0 < 2) L n x
  simp_rw [hlate, rootSum, Finset.sum_singleton]
  rw [Finset.mul_sum]

/-- A square-root-in-cardinality row bound fails on these distinct
quadratic inverse branches, with no rational or duplicate-root control. -/
theorem not_uniform_fiber_row_bound (x : ℝ) (C : ℕ) :
    ¬ ∀ L : ℕ, ‖rootSum (fiber 2 L x) ((2 : ℝ) ^ L)‖ ^ 2 ≤
      C * (fiber 2 L x).card := by
  intro h
  have hh := h (C + 1)
  have he := rootSum_fiber_late (by decide : 0 < 2) (C + 1) 0 x
  simp only [Nat.add_zero, pow_zero, one_mul, Nat.cast_ofNat] at he
  rw [he, norm_mul, Complex.norm_natCast, norm_ee, mul_one,
    card_fiber (by decide : 0 < 2)] at hh
  have hp : C < 2 ^ (C + 1) := (Nat.lt_succ_self C).trans (show C + 1 < 2 ^ (C + 1) from Nat.lt_two_pow_self)
  have hpR : (C : ℝ) < (2 ^ (C + 1) : ℕ) := by exact_mod_cast hp
  have hqR : (0 : ℝ) < (2 ^ (C + 1) : ℕ) := by positivity
  have := mul_pos hqR (sub_pos.mpr hpR)
  nlinarith

/-- The only discrepancy between synchronized means is the finite prefix.
This bound holds for every horizon, including horizons below the depth. -/
theorem rawMean_preimage_error {b : ℕ} (hb : 0 < b) (L k N : ℕ)
    (x : ℝ) (h : ℤ) :
    ‖rawMean b (preimage b L k x) h N - rawMean b x h N‖ ≤ 2 * L / N := by
  have he : (∑ n ∈ Finset.range N,
      ee ((h : ℝ) * (b : ℝ) ^ (n + L) * preimage b L k x)) =
      ∑ n ∈ Finset.range N, ee ((h : ℝ) * (b : ℝ) ^ n * x) := by
    apply Finset.sum_congr rfl
    intro n _
    simpa only [Nat.add_comm n L] using phase_preimage hb L k n x h
  have herr := AffineWindow.norm_sum_shift_sub
    (fun n => ee ((h : ℝ) * (b : ℝ) ^ n * preimage b L k x))
    (fun _ => (norm_ee _).le) N L
  rw [he] at herr
  simp only [rawMean, ← sub_div, norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right herr (Nat.cast_nonneg N)

/-- Synchronization forces mass in the full nonnegative moment. Unlike a
signed subfamily sum, this lower bound survives adding every other root. -/
@[blueprint (title := "A quadratic inverse fiber forces a full-family Fourier moment lower bound")]
theorem fiber_moment_lower {H b : ℕ} (hb : 0 < b) {x : ℝ}
    (hx : x ∈ roots H) (L N : ℕ) (h : ℤ) :
    (b ^ L : ℝ) * ‖rawMean b x h N‖ ^ 2 ≤
      2 * moment (roots (9 * H * (b ^ L) ^ 2)) b N h +
        8 * (b ^ L : ℝ) * ((L : ℝ) / N) ^ 2 := by
  have hp (y : ℝ) (hy : y ∈ fiber b L x) :
      ‖rawMean b x h N‖ ^ 2 ≤
        2 * ‖rawMean b y h N‖ ^ 2 + 8 * ((L : ℝ) / N) ^ 2 := by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
    have he := rawMean_preimage_error hb L k N x h
    have ht := norm_sub_le (rawMean b (preimage b L k x) h N)
      (rawMean b (preimage b L k x) h N - rawMean b x h N)
    simp only [sub_sub_cancel] at ht
    have hn : ‖rawMean b x h N‖ ≤
        ‖rawMean b (preimage b L k x) h N‖ + 2 * L / N := by linarith
    rw [mul_div_assoc] at hn
    have hs := pow_le_pow_left₀ (norm_nonneg _) hn 2
    nlinarith [sq_nonneg (‖rawMean b (preimage b L k x) h N‖ - 2 * ((L : ℝ) / N))]
  have hs := Finset.sum_le_sum hp
  simp only [Finset.sum_const, nsmul_eq_mul, card_fiber hb,
    Finset.sum_add_distrib, ← Finset.mul_sum, Nat.cast_pow] at hs
  have hsub : (∑ y ∈ fiber b L x, ‖rawMean b y h N‖ ^ 2) ≤
      moment (roots (9 * H * (b ^ L) ^ 2)) b N h := by
    simp only [moment, fourierMean_orbit_eq_rawMean]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fiber_subset_roots hb hx L)
      (fun _ _ _ => sq_nonneg _)
  nlinarith

/-- A full-family unit-lag estimate at a cardinality-sized window forces
a bounded full moment; there is no estimate for a subfamily lag here. -/
theorem moment_le_four_of_unit_lags (H b N K : ℕ) (h : ℤ)
    (hN : 0 < N) (hK : 0 < K) (hKN : K ≤ N)
    (hcard : (roots H).card ≤ K)
    (hlag : ∀ d, 0 < d → d < K → ‖coefficientLag H b N 0 h d‖ ≤ N) :
    moment (roots H) b N h ≤ 4 := by
  have ht := tailMoment_le_of_short_lags (roots H) b N 0 K h hN hK
    (by simpa using hKN) (Nat.cast_nonneg N)
    (fun d hd hdK => by simpa only [lagSum_eq_coefficients] using hlag d hd hdK)
  have he : tailMoment (roots H) b N 0 h = moment (roots H) b N h := by
    simp only [tailMoment, tailMean, moment, fourierMean_orbit_eq_rawMean, rawMean,
      ← Finset.range_eq_Ico]
  rw [he] at ht
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have hc : ((roots H).card : ℝ) / K ≤ 1 :=
    (div_le_one hKR).mpr (by exact_mod_cast hcard)
  have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp only [mul_div_assoc, div_self hNR, mul_one] at ht
  linarith

/-- A necessary quantitative consequence of the analytic premise: the
mean of each individual quadratic is at most `4 / sqrt(b^L)` at every
horizon beyond a polynomial in `b^L`. The exponent is independent of the
quadratic and mode. This is a reverse difficulty test, not a new sufficient
criterion for normality and not a proof of the analytic premise. -/
@[blueprint (title := "Full-family unit lag bounds force polynomial scales of individual quadratic cancellation")]
theorem geometric_scale_bound_of_unit_lags {b : ℕ} (hb : 2 ≤ b) (a C : ℕ)
    (hbound : ∀ H N : ℕ, ∀ h : ℤ, h ≠ 0 → ∀ d : ℕ, 0 < d → d < N →
      C * (H + h.natAbs + d + 1) ^ a ≤ N → ‖coefficientLag H b N 0 h d‖ ≤ N)
    {H : ℕ} {x : ℝ}
    (hx : x ∈ roots H) {h : ℤ} (hh : h ≠ 0) :
    ∃ B : ℕ, 0 < B ∧ ∀ L N : ℕ,
      B * (b ^ L) ^ (6 * a + 6) ≤ N → (b ^ L : ℝ) * ‖rawMean b x h N‖ ^ 2 ≤ 16 := by
  let W := 2 * (18 * H + 1) ^ 3
  let D := 9 * H + h.natAbs + W
  let B := W + C * D ^ a + 1
  refine ⟨B, by dsimp [B]; omega, ?_⟩
  intro L N hN
  let q := b ^ L
  let H' := 9 * H * q ^ 2
  let K := 2 * (2 * H' + 1) ^ 3
  have hq : 1 ≤ q := one_le_pow₀ (by omega)
  have hq2 : 1 ≤ q ^ 2 := one_le_pow₀ hq
  have hq6 : 1 ≤ q ^ 6 := one_le_pow₀ hq
  have hK : 0 < K := by dsimp [K]; positivity
  have hKle : K ≤ W * q ^ 6 := calc
    _ ≤ 2 * ((18 * H + 1) * q ^ 2) ^ 3 := by
      dsimp [K, H']
      gcongr
      nlinarith
    _ = W * q ^ 6 := by dsimp [W]; ring
  have hpow : q ^ 6 ≤ q ^ (6 * a + 6) := Nat.pow_le_pow_right hq (by omega)
  have hpowA : q ^ (6 * a) ≤ q ^ (6 * a + 6) := Nat.pow_le_pow_right hq (by omega)
  have hKN : K ≤ N := calc
    _ ≤ W * q ^ 6 := hKle
    _ ≤ B * q ^ (6 * a + 6) := Nat.mul_le_mul (by dsimp [B]; omega) hpow
    _ ≤ N := hN
  have hNp : 0 < N := hK.trans_le hKN
  have hparam : H' + h.natAbs + K ≤ D * q ^ 6 := by
    have h26 : q ^ 2 ≤ q ^ 6 := Nat.pow_le_pow_right hq (by decide)
    have hH : H' ≤ 9 * H * q ^ 6 := Nat.mul_le_mul_left _ h26
    have hhq : h.natAbs ≤ h.natAbs * q ^ 6 := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left h.natAbs hq6
    dsimp [D]
    nlinarith
  have hthreshold : C * (H' + h.natAbs + K) ^ a ≤ N := calc
    _ ≤ C * (D * q ^ 6) ^ a := by gcongr
    _ = C * D ^ a * q ^ (6 * a) := by rw [mul_pow, ← pow_mul]; ring
    _ ≤ B * q ^ (6 * a + 6) := Nat.mul_le_mul (by dsimp [B]; omega) hpowA
    _ ≤ N := hN
  have hm : moment (roots H') b N h ≤ 4 := by
    apply moment_le_four_of_unit_lags H' b N K h hNp hK hKN (card_roots_le H')
    intro d hd hdK
    apply hbound H' N h hh d hd (hdK.trans_le hKN)
    exact (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) a)).trans hthreshold
  have hf := fiber_moment_lower (by omega : 0 < b) hx L N h
  have hqN : q ^ 2 ≤ N := calc
    _ ≤ q ^ (6 * a + 6) := Nat.pow_le_pow_right hq (by omega)
    _ ≤ B * q ^ (6 * a + 6) := by
      have hB : 1 ≤ B := by dsimp [B]; omega
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right (q ^ (6 * a + 6)) hB
    _ ≤ N := hN
  have hLq : L ≤ q := by
    exact (show L < 2 ^ L from Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hb L)
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqNR : (q : ℝ) ^ 2 ≤ N := by exact_mod_cast hqN
  have hLqR : (L : ℝ) ≤ q := by exact_mod_cast hLq
  have hNR : (0 : ℝ) < N := by exact_mod_cast hNp
  have herr : (q : ℝ) * ((L : ℝ) / N) ^ 2 ≤ 1 := by
    rw [div_pow, ← mul_div_assoc, div_le_one (sq_pos_of_pos hNR)]
    calc
      _ ≤ (q : ℝ) * q ^ 2 := by gcongr
      _ ≤ (q : ℝ) ^ 2 * q ^ 2 := by gcongr; nlinarith
      _ ≤ (N : ℝ) ^ 2 := by nlinarith [sq_nonneg ((N : ℝ) - (q : ℝ) ^ 2)]
  have hf' : (q : ℝ) * ‖rawMean b x h N‖ ^ 2 ≤
      2 * moment (roots H') b N h + 8 * q * ((L : ℝ) / N) ^ 2 := by
    simpa only [q, H', Nat.cast_pow] using hf
  have hfinal : (q : ℝ) * ‖rawMean b x h N‖ ^ 2 ≤ 16 := by nlinarith
  simpa only [q, Nat.cast_pow] using hfinal

/-- Geometric-scale estimates with polynomial horizons give a positive power rate. -/
theorem power_bound_of_geometric_scales (b A B D : ℕ)
    (hb : 2 ≤ b) (hA : 0 < A) (hB : 0 < B)
    (f : ℕ → ℝ) (hf : ∀ N, 0 ≤ f N) (hle : ∀ N, f N ≤ 1)
    (hscale : ∀ L N : ℕ, B * (b ^ L) ^ A ≤ N →
      (b ^ L : ℝ) * f N ^ 2 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, (N : ℝ) * f N ^ (2 * A) ≤ C := by
  let C : ℝ := B * (b : ℝ) ^ A * (D : ℝ) ^ A + B + 1
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro N
  by_cases hBN : B ≤ N
  · have hbase : 1 < b ^ A := by
      have hp : b ^ 1 ≤ b ^ A := Nat.pow_le_pow_right (by omega) hA
      simpa using (lt_of_lt_of_le (by simpa using (show 1 < b by omega) : 1 < b ^ 1) hp)
    let L := Nat.log (b ^ A) (N / B)
    have hdiv : N / B ≠ 0 := (Nat.div_pos hBN hB).ne'
    have hlow : B * (b ^ L) ^ A ≤ N := by
      have hp := Nat.pow_log_le_self (b ^ A) hdiv
      have he : (b ^ A) ^ L = (b ^ L) ^ A := by rw [← pow_mul, ← pow_mul, Nat.mul_comm A L]
      change (b ^ A) ^ L ≤ N / B at hp
      rw [he] at hp
      simpa [Nat.mul_comm B] using (Nat.le_div_iff_mul_le hB).mp hp
    have hhigh : N < B * (b ^ (L + 1)) ^ A := by
      have hp := Nat.lt_pow_succ_log_self hbase (N / B)
      have he : (b ^ A) ^ (L + 1) = (b ^ (L + 1)) ^ A := by
        rw [← pow_mul, ← pow_mul, Nat.mul_comm A (L + 1)]
      change N / B < (b ^ A) ^ (L + 1) at hp
      rw [he] at hp
      have ht := (Nat.div_lt_iff_lt_mul hB).mp hp
      simpa [Nat.mul_comm B] using ht
    have hs : ((b : ℝ) ^ L) ^ A * f N ^ (2 * A) ≤ (D : ℝ) ^ A := by
      simpa only [mul_pow, pow_mul] using
        pow_le_pow_left₀ (by positivity : 0 ≤ (b ^ L : ℝ) * f N ^ 2)
          (hscale L N hlow) A
    have hn : (N : ℝ) ≤ (B : ℝ) * (b : ℝ) ^ A * ((b : ℝ) ^ L) ^ A := by
      have ht : (N : ℝ) < (B : ℝ) * ((b : ℝ) ^ (L + 1)) ^ A := by exact_mod_cast hhigh
      rw [pow_succ, mul_pow] at ht
      nlinarith
    calc
      (N : ℝ) * f N ^ (2 * A) ≤
          ((B : ℝ) * (b : ℝ) ^ A) * (((b : ℝ) ^ L) ^ A * f N ^ (2 * A)) := by
        calc
          _ ≤ ((B : ℝ) * (b : ℝ) ^ A * ((b : ℝ) ^ L) ^ A) * f N ^ (2 * A) :=
            mul_le_mul_of_nonneg_right hn (pow_nonneg (hf N) _)
          _ = _ := by ring
      _ ≤ (B : ℝ) * (b : ℝ) ^ A * (D : ℝ) ^ A :=
        mul_le_mul_of_nonneg_left hs (by positivity)
      _ ≤ C := by dsimp [C]; have := Nat.cast_nonneg (α := ℝ) B; linarith
  · have hp : f N ^ (2 * A) ≤ 1 := pow_le_one₀ (hf N) (hle N)
    have hn : (N : ℝ) ≤ B := by exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hBN))
    calc
      _ ≤ (N : ℝ) * 1 := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg N)
      _ ≤ B := by simpa using hn
      _ ≤ C := by
        dsimp [C]
        have : (0 : ℝ) ≤ B * (b : ℝ) ^ A * (D : ℝ) ^ A := by positivity
        linarith

theorem norm_rawMean_le_one (b : ℕ) (x : ℝ) (h : ℤ) (N : ℕ) :
    ‖rawMean b x h N‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [rawMean]
  · rw [rawMean, norm_div, Complex.norm_natCast, div_le_one (by exact_mod_cast hN)]
    exact (norm_sum_le _ _).trans (by simp [norm_ee])

/-- The bounded full-family lag premise already forces an individual
positive power rate, with one exponent for all quadratic roots and nonzero
modes. Normality without a quantitative rate does not establish this result.
No instance of the premise or conclusion is asserted. -/
@[blueprint (title := "Polynomial unit lag bounds force a uniform positive power rate at every quadratic")]
theorem individual_power_bound_of_unitLagBound {b : ℕ} (hb : 2 ≤ b)
    (hbound : PolynomialUnitLagBound b) :
    ∃ p : ℕ, 0 < p ∧ ∀ H : ℕ, ∀ x ∈ roots H, ∀ h : ℤ, h ≠ 0 →
      ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, (N : ℝ) * ‖rawMean b x h N‖ ^ p ≤ C := by
  obtain ⟨a, C, hbound⟩ := hbound
  refine ⟨2 * (6 * a + 6), by omega, ?_⟩
  intro H x hx h hh
  obtain ⟨B, hB, hscale⟩ := geometric_scale_bound_of_unit_lags hb a C hbound hx hh
  exact power_bound_of_geometric_scales b (6 * a + 6) B 16 hb (by omega) hB
    (fun N => ‖rawMean b x h N‖) (fun _ => norm_nonneg _)
    (norm_rawMean_le_one b x h) hscale

end NormalNumbers.BorelClass.AffineSynchronization
