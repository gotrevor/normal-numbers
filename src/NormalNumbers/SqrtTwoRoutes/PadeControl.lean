/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.PairWindow

/-!
# Positive control: a pair window below `2N` for `√(4^k + 1)`

Read `../../../MAZE.md`, `docs/sqrt-two-routes/pair-checker.md` and `ExponentClosure.lean`.

`ExponentClosure` reduces the sharp `√2` pair window `[N, 2N + 2)` to an effective dyadic
exponent `≤ √2`; the published `√2` exponent is `1.465`.  This file is the positive control: an
explicit quadratic number whose *explicit* dyadic exponent is below `√2`, so the generic pair
window (`PairWindow.pair_window_exp`) already beats `2N` for it.

* `BennettBugeaudPadeTwo` (literature `Prop`): Bennett–Bugeaud 2012, proof of Thm 1.4, base 2:
  `‖2^n √(4^k + 1)‖ > 10^(−7) · 48^(−n/k)` for `k ≥ 2`, `n > 9k³`.
* `zeroRunExp_of_eventual`: an eventual dyadic lower bound gives `ZeroRunExp` (no irrationality
  argument for the early range: an early run is either short or contains a late run).
* The multiplier trick: put `x = ξ / 3`, so `3x = ξ`.  An approximation `P / 2^u` to `ξ / 3` is
  the approximation `3P / 2^u` to `ξ`, so one bound on `ξ` controls both members of the pair.
* `pade_pair_window`: for `k ≥ 2`, `ξ/3` or `ξ` has `11` in every window `[N, N + L)` with
  `2^(N+L) ≥ B · 2^(κ²(N+1))`, `κ = 1 + log₂ 48 / k`.
* `kappa_fourteen_sq_lt_two`: at `k = 14`, `κ² < 2`, so the window is `[N, 1.96 N + C)`.
* `pade_pair_window_fourteen`: the headline instance.

Weight: a calibration of the `√2` reduction, not progress on `√2`.  It shows the `2N` barrier
in `ExponentClosure` is purely the size of `√2`'s effective exponent: the pair mechanism plus a
good enough Padé exponent gives sub-`2N` windows, and `κ → 1` as `k → ∞` gives `(1 + ε)N`.  It
does not touch single-stream `11`, and it does not transfer to `√2`: `2(4^k + 1)` is twice an odd
number, never a rational square, so `√2 ∉ ℚ · √(4^k + 1)`.  Numerics:
`experiments/bb_pade_pair_control.py` (worst observed pair ratio `1.26` at `k = 14`, against the
`√2` control's `1.09`; both far below the proved `κ²`).
-/

namespace NormalNumbers.SqrtTwoRoutes.PadeControl

open NormalNumbers NormalNumbers.Adder MultiImageRigidity TriplePin RigidRatio PairWindow

/-- **Bennett–Bugeaud (2012), proof of Theorem 1.4, base `b = 2`**, as a literature hypothesis.
Source: M. A. Bennett, Y. Bugeaud, *Effective results for restricted rational approximation to
quadratic irrationals*, Acta Arith. 155 (2012) 259–269, §3 (read from the paper 2026-11-23):
under (3.3), `n > 9 k³ log² b / log² 2`, they conclude `‖b^n √(b^(2k)+1)‖ > 10^(−7) · 48^(−n/k)`.
The case `b^k = 2` is treated separately there; we take `k ≥ 2`. -/
def BennettBugeaudPadeTwo : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ n : ℕ, 9 * k ^ 3 < n → ∀ P : ℤ,
    (1 / 10 ^ 7 : ℝ) * (48 : ℝ) ^ (-(n : ℝ) / k) < |(2 : ℝ) ^ n * Real.sqrt (4 ^ k + 1) - P|

/-- An eventual dyadic lower bound of exponent `κ` gives the zero-run bound `ZeroRunExp y κ`. -/
theorem zeroRunExp_of_eventual {y κ c : ℝ} {U₀ : ℕ} (hκ : 0 ≤ κ) (hc : 0 < c)
    (h : ∀ (P : ℤ) (u : ℕ), U₀ ≤ u → c / (2 : ℝ) ^ (κ * u) ≤ |y - P / 2 ^ u|) :
    ZeroRunExp y κ := by
  refine ⟨(2 : ℝ) ^ U₀ + (1 / c) * (2 : ℝ) ^ (κ * U₀), by positivity, fun u v huv hrun => ?_⟩
  have hκu : (1 : ℝ) ≤ (2 : ℝ) ^ (κ * u) := Real.one_le_rpow (by norm_num) (by positivity)
  have hcU : (0 : ℝ) ≤ (1 / c) * (2 : ℝ) ^ (κ * U₀) := by positivity
  rcases le_or_gt v U₀ with hv | hv
  · -- a short run
    have : (2 : ℝ) ^ v ≤ 2 ^ U₀ := pow_le_pow_right₀ (by norm_num) hv
    have h2U : (0 : ℝ) < 2 ^ U₀ := by positivity
    have hpos : (0 : ℝ) < (1 / c) * (2 : ℝ) ^ (κ * U₀) * (2 : ℝ) ^ (κ * u) := by positivity
    have hle : (2 : ℝ) ^ U₀ ≤ (2 : ℝ) ^ U₀ * (2 : ℝ) ^ (κ * u) := le_mul_of_one_le_right h2U.le hκu
    nlinarith
  · -- the late part `[u', v)` with `u' = max u U₀` is still a zero run
    set u' := max u U₀ with hu'
    have hu'v : u' ≤ v := max_le huv hv.le
    obtain ⟨P, hP⟩ := LinkGaps.dyadic_approx_of_run (a := Int.fract y) (w := 0)
      (Int.fract_nonneg y) le_rfl hu'v (fun i hi1 hi2 => by
        have := hrun i (le_trans (le_max_left _ _) hi1) hi2
        unfold dg at this
        rw [this]; simp [digitOf])
    have hu0 : (0 : ℝ) < 2 ^ u' := by positivity
    have e : y - ((P + ⌊y⌋ * 2 ^ u' : ℤ) : ℝ) / 2 ^ u' = (Int.fract y - 0) - P / 2 ^ u' := by
      rw [Int.fract]; push_cast; field_simp; ring
    have h1 := h (P + ⌊y⌋ * 2 ^ u') u' (le_max_right _ _)
    rw [e] at h1
    have hlt : c / (2 : ℝ) ^ (κ * u') < 1 / 2 ^ v := lt_of_le_of_lt h1 hP
    have hE : (0 : ℝ) < (2 : ℝ) ^ (κ * u') := by positivity
    have hv0 : (0 : ℝ) < 2 ^ v := by positivity
    rw [div_lt_div_iff₀ hE hv0] at hlt
    have hrv : (2 : ℝ) ^ v < (1 / c) * (2 : ℝ) ^ (κ * u') := by
      rw [div_mul_eq_mul_div, one_mul, lt_div_iff₀ hc]; linarith
    -- `2^(κ u') ≤ 2^(κ U₀) · 2^(κ u)` since `u' ≤ U₀ + u`
    have hsplit : (2 : ℝ) ^ (κ * u') ≤ (2 : ℝ) ^ (κ * U₀) * (2 : ℝ) ^ (κ * u) := by
      rw [← Real.rpow_add (by norm_num)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have : (u' : ℝ) ≤ U₀ + u := by
        have : u' ≤ U₀ + u := max_le (by omega) (by omega)
        exact_mod_cast this
      nlinarith
    have hc1 : (0 : ℝ) ≤ 1 / c := by positivity
    have := mul_le_mul_of_nonneg_left hsplit hc1
    have h2U : (0 : ℝ) ≤ 2 ^ U₀ := by positivity
    nlinarith [mul_nonneg h2U (le_trans zero_le_one hκu)]

/-- The exponent from Theorem 1.4 at `b = 2`. -/
noncomputable def kappa (k : ℕ) : ℝ := 1 + Real.logb 2 48 / k

theorem logb_48_pos : 0 < Real.logb 2 48 :=
  Real.logb_pos (by norm_num) (by norm_num)

theorem kappa_nonneg (k : ℕ) : 0 ≤ kappa k := by
  unfold kappa; have := logb_48_pos; positivity

/-- `48^(−n/k) = 1 / 2^((log₂ 48 / k) n)`. -/
theorem fortyEight_rpow (n k : ℕ) :
    (48 : ℝ) ^ (-(n : ℝ) / k) = 1 / (2 : ℝ) ^ (Real.logb 2 48 / k * n) := by
  set L := Real.logb 2 48 with hL
  have h48 : (48 : ℝ) = (2 : ℝ) ^ L := (Real.rpow_logb (by norm_num) (by norm_num)
    (by norm_num)).symm
  rw [h48, ← Real.rpow_mul (by norm_num), one_div, ← Real.rpow_neg (by norm_num)]
  congr 1
  ring

/-- **The dyadic bound for `ξ = √(4^k + 1)`** from `BennettBugeaudPadeTwo`, in the shape of
`zeroRunExp_of_eventual`, with exponent `κ = 1 + log₂ 48 / k` and `c = 10^(−7)`. -/
theorem xi_dyadic (lit : BennettBugeaudPadeTwo) {k : ℕ} (hk : 2 ≤ k) (P : ℤ) (u : ℕ)
    (hu : 9 * k ^ 3 + 1 ≤ u) :
    (1 / 10 ^ 7 : ℝ) / (2 : ℝ) ^ (kappa k * u) ≤ |Real.sqrt (4 ^ k + 1) - P / 2 ^ u| := by
  have h := lit k hk u (by omega) P
  rw [fortyEight_rpow] at h
  have hu0 : (0 : ℝ) < 2 ^ u := by positivity
  set E := (2 : ℝ) ^ (Real.logb 2 48 / k * u) with hE
  have hE0 : 0 < E := by positivity
  have key : |Real.sqrt (4 ^ k + 1) - P / 2 ^ u|
      = |(2 : ℝ) ^ u * Real.sqrt (4 ^ k + 1) - P| / 2 ^ u := by
    have : (2 : ℝ) ^ u * Real.sqrt (4 ^ k + 1) - P
        = (Real.sqrt (4 ^ k + 1) - P / 2 ^ u) * 2 ^ u := by field_simp
    rw [this, abs_mul, abs_of_pos hu0]; field_simp
  have hsplit : (2 : ℝ) ^ (kappa k * u) = (2 : ℝ) ^ u * E := by
    rw [hE, ← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
    unfold kappa; congr 1; ring
  rw [key, hsplit, le_div_iff₀ hu0]
  have : (1 / 10 ^ 7 : ℝ) / (2 ^ u * E) * 2 ^ u = 1 / 10 ^ 7 * (1 / E) := by
    field_simp
  rw [this]; exact h.le

/-- `ZeroRunExp ξ κ`. -/
theorem xi_zeroRun (lit : BennettBugeaudPadeTwo) {k : ℕ} (hk : 2 ≤ k) :
    ZeroRunExp (Real.sqrt (4 ^ k + 1)) (kappa k) :=
  zeroRunExp_of_eventual (kappa_nonneg k) (by norm_num) (fun P u hu => xi_dyadic lit hk P u hu)

/-- `ZeroRunExp (ξ / 3) κ`: an approximation `P / 2^u` to `ξ/3` is `3P / 2^u` to `ξ`. -/
theorem xi_third_zeroRun (lit : BennettBugeaudPadeTwo) {k : ℕ} (hk : 2 ≤ k) :
    ZeroRunExp (Real.sqrt (4 ^ k + 1) / 3) (kappa k) := by
  refine zeroRunExp_of_eventual (c := 1 / 10 ^ 7 / 3) (U₀ := 9 * k ^ 3 + 1) (kappa_nonneg k) (by norm_num)
    (fun P u hu => ?_)
  have h := xi_dyadic lit hk (3 * P) u hu
  have eq : Real.sqrt (4 ^ k + 1) - ((3 * P : ℤ) : ℝ) / 2 ^ u
      = 3 * (Real.sqrt (4 ^ k + 1) / 3 - P / 2 ^ u) := by push_cast; ring
  rw [eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at h
  have : (1 / 10 ^ 7 / 3 : ℝ) / (2 : ℝ) ^ (kappa k * u)
      = ((1 / 10 ^ 7 : ℝ) / (2 : ℝ) ^ (kappa k * u)) / 3 := by ring
  rw [this, div_le_iff₀ (by norm_num : (0 : ℝ) < 3)]
  linarith

/-- **Pair window for `√(4^k + 1)`.**  For `k ≥ 2`, `ξ/3` or `ξ` has `11` in every window
`[N, N + L)` with `B · 2^(κ²(N+1)) ≤ 2^(N+L)`, `κ = 1 + log₂ 48 / k`. -/
theorem pade_pair_window (lit : BennettBugeaudPadeTwo) {k : ℕ} (hk : 2 ≤ k) :
    ∃ B : ℝ, 0 < B ∧ ∀ N L : ℕ,
      B * (2 : ℝ) ^ (kappa k * kappa k * ((N : ℝ) + 1)) ≤ (2 : ℝ) ^ (N + L) →
      ∃ i, N ≤ i ∧ i < N + L ∧ (OccursAt 2 (Real.sqrt (4 ^ k + 1) / 3) [1, 1] i ∨
        OccursAt 2 (Real.sqrt (4 ^ k + 1)) [1, 1] i) := by
  have h3 : 3 * (Real.sqrt (4 ^ k + 1) / 3) = Real.sqrt (4 ^ k + 1) := by ring
  have := pair_window_exp (kappa_nonneg k) (xi_third_zeroRun lit hk)
    (by rw [h3]; exact xi_zeroRun lit hk)
  rw [h3] at this
  exact this

/-- `log₂ 48 < 28/5`, i.e. `48^5 < 2^28`. -/
theorem logb_48_lt : Real.logb 2 48 < 28 / 5 := by
  rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]
  by_contra hle
  push Not at hle
  have h5 : ((2 : ℝ) ^ ((28 : ℝ) / 5)) ^ (5 : ℕ) ≤ (48 : ℝ) ^ (5 : ℕ) :=
    pow_le_pow_left₀ (by positivity) hle 5
  have e : ((2 : ℝ) ^ ((28 : ℝ) / 5)) ^ (5 : ℕ) = 2 ^ (28 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  rw [e] at h5
  norm_num at h5

/-- At `k = 14`: `κ² < 2` (indeed `κ ≤ 7/5`, `κ² < 49/25`). -/
theorem kappa_fourteen_sq_lt_two : kappa 14 * kappa 14 < 2 := by
  have h1 := logb_48_lt
  have h0 := logb_48_pos
  unfold kappa
  have : Real.logb 2 48 / ((14 : ℕ) : ℝ) < 2 / 5 := by
    rw [div_lt_iff₀ (by norm_num)]; push_cast; linarith
  have hpos : 0 ≤ Real.logb 2 48 / ((14 : ℕ) : ℝ) := by positivity
  nlinarith

/-- **Headline instance.**  Under `BennettBugeaudPadeTwo`, with `ξ = √(4^14 + 1)`, there is an
exponent `ρ < 2` such that `ξ/3` or `ξ` has `11` in every window `[N, N + L)` with
`B · 2^(ρ(N+1)) ≤ 2^(N+L)`, i.e. every `[N, ρN + C)`. -/
theorem pade_pair_window_fourteen (lit : BennettBugeaudPadeTwo) :
    ∃ ρ : ℝ, ρ < 2 ∧ ∃ B : ℝ, 0 < B ∧ ∀ N L : ℕ,
      B * (2 : ℝ) ^ (ρ * ((N : ℝ) + 1)) ≤ (2 : ℝ) ^ (N + L) →
      ∃ i, N ≤ i ∧ i < N + L ∧ (OccursAt 2 (Real.sqrt (4 ^ 14 + 1) / 3) [1, 1] i ∨
        OccursAt 2 (Real.sqrt (4 ^ 14 + 1)) [1, 1] i) :=
  ⟨kappa 14 * kappa 14, kappa_fourteen_sq_lt_two, pade_pair_window lit (by norm_num)⟩

/-- `√2` is not a rational multiple of `√(4^k + 1)` for `k ≥ 1`: `2(4^k + 1) ≡ 2 (mod 8)` is not
a square (and an integer that is a rational square is an integer square), so the control cannot
be transported to `√2`.  (`k = 0` is the trivial `√2 = √2`.) -/
theorem two_mul_not_square {k : ℕ} (hk : 1 ≤ k) : ¬ IsSquare (2 * (4 ^ k + 1)) := by
  rintro ⟨r, hr⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h8 : (2 * (4 ^ (j + 1) + 1)) % 8 = 2 := by rw [pow_succ]; omega
  rw [hr, Nat.mul_mod] at h8
  have := Nat.mod_lt r (by norm_num : 8 > 0)
  interval_cases (r % 8) <;> simp_all

end NormalNumbers.SqrtTwoRoutes.PadeControl
