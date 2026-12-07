/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.EvenOddSplit

/-!
# Whole-chain parity exclusion of Fourier peaks at `P = 1`

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", off-resonance sieve).
The `adjacent_bound` floor reuses `EvenOddSplit.four_dn_le`.

`poly z r = Π_(j<r) (1 + z^(4^j))`, so `amplitude r q = ‖f̂_r(q)‖` of `EvenOddSplit.fh`.
* `adjacent` is `EvenOddSplit.tele` in product form; `adjacent_bound` is `EvenOddSplit.pair_bound`.
* `overlap`: split `r = s + k`; the `2k` discarded factors cost at most `4^k`.
* `odd_gap`: `‖f̂_(s+k)(q)‖ ‖f̂_(s+k)(2·4^k q)‖ ≤ 4^k · 2(4^k q + 1)` (`EscapeBlocks.dn_lower`).
* `exclude_two_peaks`: for `2·4^k q ≤ H`, NOT both amplitudes exceed `H`, every `r` (also `k > r`).

**POSITIVE (kernel), unconditional.**  Peaks above `H` on one doubling chain have EVEN exponent
separation.  It does not choose the parity, nor count the chains that carry a peak.
-/

namespace NormalNumbers.SqrtTwoRoutes.OddGapOverlap
open EscapeBlocks

/-- The even-position digit polynomial, evaluated on the unit circle later. -/
def poly (z : ℂ) (r : ℕ) := ∏ j ∈ Finset.range r, (1 + z ^ (4^j))

theorem split (z : ℂ) (a b : ℕ) :
    poly z (a+b) = poly z a * poly (z^(4^a)) b := by
  simp only [poly, Finset.prod_range_add]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  rw [pow_add, pow_mul]

theorem cap (z : ℂ) (hz : ‖z‖ = 1) (r : ℕ) : ‖poly z r‖ ≤ 2^r := by
  rw [poly, norm_prod]
  calc
    _ ≤ ∏ _j ∈ Finset.range r, (2:ℝ) := by
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro j _
      exact (norm_add_le _ _).trans (by norm_num [hz])
    _ = _ := by simp

theorem overlap (z : ℂ) (hz : ‖z‖ = 1) (s k : ℕ) :
    ‖poly z (s+k)‖ * ‖poly ((z^(4^k))^2) (s+k)‖ ≤
      4^k * (‖poly (z^(4^k)) s‖ * ‖poly ((z^(4^k))^2) s‖) := by
  conv_lhs => lhs; rw [Nat.add_comm, split, norm_mul]
  conv_lhs => rhs; rw [split, norm_mul]
  have hcap := cap z hz k
  have hcap' := cap (((z^(4^k))^2)^(4^s)) (by simp [hz]) k
  calc
    _ ≤ ((2:ℝ)^k * ‖poly (z^(4^k)) s‖) * (‖poly ((z^(4^k))^2) s‖ * 2^k) := by gcongr
    _ = _ := by rw [show (4:ℝ)^k = 2^k*2^k by rw [←mul_pow]; norm_num]; ring

/-- The product at adjacent frequencies telescopes against the denominator. -/
theorem adjacent (z : ℂ) (r : ℕ) :
    poly z r * poly (z^2) r * (z-1) = z^(4^r)-1 := by
  induction r with
  | zero => simp [poly]
  | succ r ih =>
    simp only [poly, Finset.prod_range_succ] at ih ⊢
    rw [show (z^2)^(4^r) = (z^(4^r))^2 by rw [← pow_mul, ← pow_mul, Nat.mul_comm]]
    rw [show 4^(r+1) = 4^r*4 by rw [pow_succ], pow_mul]
    linear_combination (1 + z^(4^r)) * (1 + (z^(4^r))^2) * ih

theorem adjacent_bound (u : ℝ) (r : ℕ) :
    ‖poly (ee u) r‖ * ‖poly ((ee u)^2) r‖ * (4*dn u) ≤ 2 := by
  have hu : 4*dn u ≤ ‖ee u-1‖ := EvenOddSplit.four_dn_le u
  have h := congrArg norm (adjacent (ee u) r)
  simp only [norm_mul] at h
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left hu (by positivity)
    _ = _ := h
    _ ≤ 2 := (norm_sub_le _ _).trans (by norm_num [norm_ee])

/-- For nonzero integer frequencies on the sqrt(2) ray, all odd separations are bounded. -/
theorem odd_gap (s k q : ℕ) (hq : 0 < q) :
    let z := ee ((q:ℝ)/Real.sqrt 2)
    ‖poly z (s+k)‖ * ‖poly ((z^(4^k))^2) (s+k)‖ ≤
      4^k * (2 * ((4:ℝ)^k*q + 1)) := by
  dsimp only
  have hh := overlap (ee ((q:ℝ)/Real.sqrt 2)) (norm_ee _) s k
  have e : (ee ((q:ℝ)/Real.sqrt 2)) ^ (4^k) = ee (((4^k*q:ℕ):ℝ)/Real.sqrt 2) := by
    rw [←ee_nat_mul]; push_cast; congr 1; ring
  rw [e] at hh ⊢
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let n := 4^k*q
  change ‖poly (ee ((n:ℝ)/Real.sqrt 2)) s‖ * ‖poly ((ee ((n:ℝ)/Real.sqrt 2))^2) s‖ ≤ _
  have hn : 0 < n := by dsimp [n]; positivity
  have hlow := dn_lower n 1 hn (by decide)
  simp only [Nat.cast_one, mul_one, one_mul] at hlow
  have hinv := (div_le_iff₀ (show 0 < 4*((n:ℝ)+1) by positivity)).mp hlow
  have h := adjacent_bound ((n:ℝ)/Real.sqrt 2) s
  have hnon := mul_nonneg (norm_nonneg (poly (ee ((n:ℝ)/Real.sqrt 2)) s))
    (norm_nonneg (poly ((ee ((n:ℝ)/Real.sqrt 2))^2) s))
  have goal : ‖poly (ee ((n:ℝ)/Real.sqrt 2)) s‖ * ‖poly ((ee ((n:ℝ)/Real.sqrt 2))^2) s‖ ≤
      2*((n:ℝ)+1) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hinv) hnon,
      mul_le_mul_of_nonneg_right h (show 0 ≤ (n:ℝ)+1 by positivity)]
  simpa [n] using goal

noncomputable def amplitude (r q : ℕ) := ‖poly (ee ((q:ℝ)/Real.sqrt 2)) r‖

/-- Any two sufficiently large peaks on one dyadic chain have even exponent separation. -/
theorem exclude_two_peaks (r k q H : ℕ) (hq : 0 < q) (hh : 2*4^k*q ≤ H) :
    ¬ ((H:ℝ) < amplitude r q ∧ (H:ℝ) < amplitude r (2*4^k*q)) := by
  intro ⟨h1,h2⟩
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have ht : (1:ℝ) ≤ 4^k := one_le_pow₀ (by norm_num)
  have hH : 2*(4:ℝ)^k*q ≤ H := by exact_mod_cast hh
  have hN : (1:ℝ) ≤ 4^k * (q:ℝ) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hq1)]
  by_cases hkr : k ≤ r
  · obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le hkr
    have e : ee (((2*4^k*q:ℕ):ℝ)/Real.sqrt 2) =
        ((ee ((q:ℝ)/Real.sqrt 2))^(4^k))^2 := by
      rw [← pow_mul, ← ee_nat_mul]; push_cast; congr 1; ring
    have h := odd_gap s k q hq
    dsimp only at h
    have hr : r = s+k := by omega
    simp only [amplitude, hr, e] at h1 h2
    have hl := mul_lt_mul_of_pos_right h1 (by linarith : (0:ℝ) < H)
    have hr' := mul_lt_mul_of_pos_left h2 (lt_of_le_of_lt (by positivity : (0:ℝ) ≤ H) h1)
    have hbound : 4^k * (2 * ((4:ℝ)^k*q + 1)) ≤ (H:ℝ)*H := calc
      _ ≤ (2*(4:ℝ)^k)*(2*((4:ℝ)^k*q)) := by
        nlinarith [mul_nonneg (show 0 ≤ (4:ℝ)^k by positivity) (sub_nonneg.mpr hN)]
      _ ≤ (H:ℝ)*H := by
        apply mul_le_mul _ (by linarith : 2*((4:ℝ)^k*q) ≤ H) (by positivity) (by positivity)
        nlinarith [mul_nonneg (show 0 ≤ (4:ℝ)^k by positivity) (sub_nonneg.mpr hq1)]
    linarith
  · have hc := cap (ee ((q:ℝ)/Real.sqrt 2)) (norm_ee _) r
    have hsmall : (2:ℝ)^r ≤ 4^k :=
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : r ≤ k)).trans
      (pow_le_pow_left₀ (by norm_num) (by norm_num) k)
    unfold amplitude at h1
    nlinarith [mul_nonneg (show 0 ≤ (4:ℝ)^k by positivity) (sub_nonneg.mpr hq1)]

end NormalNumbers.SqrtTwoRoutes.OddGapOverlap
