/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.BinomialLocal

/-!
# Smoothness of the symmetric binomial law

Lane G, lap 24.  Measure-free input for the binomial profile of `ν̂` on the `{2,3}` lattice
(`BinomialProfile.lean`).  Write `p_n(k) = C(n,k)/2^n`.

* `sum_choose_mul_choose_succ`: `Σ_k C(n,k) C(n,k+1) = C(2n, n+1)` (Vandermonde).
* `sum_sq_choose_succ_sub_le`: `Σ_k (C(n,k+1) − C(n,k))² ≤ 2 C(2n,n)/(n+1)`.
* `abs_binP_succ_sub_le`: `|p_n(k+1) − p_n(k)| ≤ δ_n := 2 (n+1)^{-3/4}` (with
  `C(2n,n)² (2n+1) ≤ 16^n`).
* the steps `|p_{n+1}(k+1) − p_n(k)| ≤ δ_n`, `|p_{n+1}(k) − p_n(k)| ≤ δ_n` (Pascal), and the chains
  `|p_{n+j+1}(k+1) − p_n(k)| ≤ (j+1) δ_n`, `|p_n(k+j) − p_n(k)| ≤ j δ_n`.
-/

namespace NormalNumbers.CollatzMirror.BinomialDiff

open Finset

/-- The symmetric binomial point mass `C(n,k)/2^n`. -/
noncomputable def binP (n k : ℕ) : ℝ := (n.choose k : ℝ) / 2 ^ n

/-- The step size `δ_n = 2 (n+1)^{-3/4}`. -/
noncomputable def delta (n : ℕ) : ℝ := 2 / ((n : ℝ) + 1) ^ ((3 : ℝ) / 4)

theorem binP_nonneg (n k : ℕ) : 0 ≤ binP n k := by unfold binP; positivity

theorem binP_le_one (n k : ℕ) : binP n k ≤ 1 := by
  unfold binP
  rw [div_le_one (by positivity)]
  exact_mod_cast (Nat.choose_le_two_pow n k)

theorem delta_pos (n : ℕ) : 0 < delta n := by unfold delta; positivity

theorem delta_anti {m n : ℕ} (h : m ≤ n) : delta n ≤ delta m := by
  unfold delta
  refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
  exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast (by omega : m + 1 ≤ n + 1))
    (by norm_num)

/-- `δ_m ≤ 4 (n+1)^{-3/4}` once `n + 1 ≤ 2(m+1)`. -/
theorem delta_le_of_half {m n : ℕ} (h : n + 1 ≤ 2 * (m + 1)) :
    delta m ≤ 4 / ((n : ℝ) + 1) ^ ((3 : ℝ) / 4) := by
  unfold delta
  have hn : (0 : ℝ) < ((n : ℝ) + 1) ^ ((3 : ℝ) / 4) := by positivity
  have hm : (0 : ℝ) < ((m : ℝ) + 1) ^ ((3 : ℝ) / 4) := by positivity
  rw [div_le_div_iff₀ hm hn]
  have h1 : ((n : ℝ) + 1) ^ ((3 : ℝ) / 4) ≤ (2 * ((m : ℝ) + 1)) ^ ((3 : ℝ) / 4) :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast h) (by norm_num)
  have h2 : (2 * ((m : ℝ) + 1)) ^ ((3 : ℝ) / 4)
      = (2 : ℝ) ^ ((3 : ℝ) / 4) * ((m : ℝ) + 1) ^ ((3 : ℝ) / 4) :=
    Real.mul_rpow (by norm_num) (by positivity)
  have h3 : (2 : ℝ) ^ ((3 : ℝ) / 4) ≤ 2 := by
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (3 : ℝ) / 4 ≤ 1)
    simpa using this
  nlinarith

/-- **Vandermonde, shifted.** -/
theorem sum_choose_mul_choose_succ (n : ℕ) :
    ∑ k ∈ range (n + 1), n.choose k * n.choose (k + 1) = (2 * n).choose (n + 1) := by
  rw [two_mul, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  conv_rhs => rw [Finset.sum_range_succ']
  simp only [Nat.sub_zero, Nat.choose_succ_self, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [show n + 1 - (k + 1) = n - k by omega, Nat.choose_symm (by omega), mul_comm]

/-- `(n+1) C(2n, n+1) = n C(2n, n)`. -/
theorem choose_two_mul_succ (n : ℕ) :
    ((2 * n).choose (n + 1) : ℝ) * (n + 1) = (2 * n).choose n * n := by
  have h := Nat.choose_succ_right_eq (2 * n) n
  rw [show 2 * n - n = n by omega] at h
  exact_mod_cast h

/-- **The squared increments of a row of Pascal's triangle.** -/
theorem sum_sq_choose_succ_sub_le (n : ℕ) :
    ∑ k ∈ range (n + 1), ((n.choose (k + 1) : ℝ) - n.choose k) ^ 2
      ≤ 2 * ((2 * n).choose n : ℝ) / (n + 1) := by
  have hsq : ∑ k ∈ range (n + 1), (n.choose k : ℝ) ^ 2 = ((2 * n).choose n : ℝ) := by
    exact_mod_cast Nat.sum_range_choose_sq n
  have hsq1 : ∑ k ∈ range (n + 1), (n.choose (k + 1) : ℝ) ^ 2 ≤ ((2 * n).choose n : ℝ) := by
    have h1 : ∑ k ∈ range (n + 1 + 1), (n.choose k : ℝ) ^ 2
        = ∑ k ∈ range (n + 1), (n.choose (k + 1) : ℝ) ^ 2 + (n.choose 0 : ℝ) ^ 2 :=
      Finset.sum_range_succ' _ _
    have h2 : ∑ k ∈ range (n + 1 + 1), (n.choose k : ℝ) ^ 2
        = ∑ k ∈ range (n + 1), (n.choose k : ℝ) ^ 2 + (n.choose (n + 1) : ℝ) ^ 2 :=
      Finset.sum_range_succ _ _
    rw [Nat.choose_succ_self] at h2
    have h0 : (0 : ℝ) ≤ (n.choose 0 : ℝ) ^ 2 := by positivity
    push_cast at h2
    linarith
  have hcross : ∑ k ∈ range (n + 1), (n.choose k : ℝ) * n.choose (k + 1)
      = ((2 * n).choose (n + 1) : ℝ) := by
    exact_mod_cast sum_choose_mul_choose_succ n
  have hexp : ∑ k ∈ range (n + 1), ((n.choose (k + 1) : ℝ) - n.choose k) ^ 2
      = ∑ k ∈ range (n + 1), (n.choose (k + 1) : ℝ) ^ 2 + ∑ k ∈ range (n + 1), (n.choose k : ℝ) ^ 2
        - 2 * ∑ k ∈ range (n + 1), (n.choose k : ℝ) * n.choose (k + 1) := by
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    ring
  rw [hexp, hsq, hcross]
  have hc := choose_two_mul_succ n
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [le_div_iff₀ hn]
  nlinarith

/-- **Increments of the binomial point mass.** -/
theorem abs_binP_succ_sub_le (n k : ℕ) : |binP n (k + 1) - binP n k| ≤ delta n := by
  -- the squared increment
  have hk : ((n.choose (k + 1) : ℝ) - n.choose k) ^ 2 ≤ 2 * ((2 * n).choose n : ℝ) / (n + 1) := by
    by_cases hkn : k < n + 1
    · refine le_trans ?_ (sum_sq_choose_succ_sub_le n)
      exact Finset.single_le_sum (f := fun k => ((n.choose (k + 1) : ℝ) - n.choose k) ^ 2)
        (fun _ _ => sq_nonneg _) (mem_range.2 hkn)
    · rw [Nat.choose_eq_zero_of_lt (by omega : n < k + 1), Nat.choose_eq_zero_of_lt (by omega : n < k)]
      simp only [Nat.cast_zero, sub_zero]
      norm_num
      positivity
  -- the central binomial coefficient
  have hc : ((2 * n).choose n : ℝ) ^ 2 * (2 * n + 1) ≤ 16 ^ n := by
    have := BinomialLocal.centralBinom_sq_mul_le n
    rw [Nat.centralBinom_eq_two_mul_choose] at this
    exact_mod_cast this
  set u : ℝ := |binP n (k + 1) - binP n k| with hu
  have hu0 : 0 ≤ u := abs_nonneg _
  have hu2 : u ^ 2 = ((n.choose (k + 1) : ℝ) - n.choose k) ^ 2 / 4 ^ n := by
    rw [hu, sq_abs, binP, binP, ← sub_div, div_pow, ← pow_mul, mul_comm n 2, pow_mul]
    norm_num
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h4n : (0 : ℝ) < 4 ^ n := by positivity
  -- `u⁴ ≤ 4/(n+1)³`
  have hu4 : u ^ 4 ≤ 4 / ((n : ℝ) + 1) ^ 3 := by
    have e : u ^ 4 = (u ^ 2) ^ 2 := by ring
    rw [e, hu2]
    have hq : ((n.choose (k + 1) : ℝ) - n.choose k) ^ 2 / 4 ^ n
        ≤ 2 * (((2 * n).choose n : ℝ) / 4 ^ n) / ((n : ℝ) + 1) := by
      rw [div_le_iff₀ h4n]
      calc ((n.choose (k + 1) : ℝ) - n.choose k) ^ 2 ≤ 2 * ((2 * n).choose n : ℝ) / (n + 1) := hk
        _ = 2 * (((2 * n).choose n : ℝ) / 4 ^ n) / ((n : ℝ) + 1) * 4 ^ n := by
            field_simp
    have hcb : (((2 * n).choose n : ℝ) / 4 ^ n) ^ 2 ≤ 1 / ((n : ℝ) + 1) := by
      rw [div_pow, ← pow_mul, show (4 : ℝ) ^ (n * 2) = 16 ^ n by rw [mul_comm, pow_mul]; norm_num,
        div_le_div_iff₀ (by positivity) hn1, one_mul]
      have h16 : (0 : ℝ) ≤ 16 ^ n := by positivity
      have hcn : (0 : ℝ) ≤ ((2 * n).choose n : ℝ) ^ 2 := by positivity
      nlinarith
    have hq0 : 0 ≤ ((n.choose (k + 1) : ℝ) - n.choose k) ^ 2 / 4 ^ n := by positivity
    calc (((n.choose (k + 1) : ℝ) - n.choose k) ^ 2 / 4 ^ n) ^ 2
        ≤ (2 * (((2 * n).choose n : ℝ) / 4 ^ n) / ((n : ℝ) + 1)) ^ 2 :=
          pow_le_pow_left₀ hq0 hq 2
      _ = 4 * (((2 * n).choose n : ℝ) / 4 ^ n) ^ 2 / ((n : ℝ) + 1) ^ 2 := by
          rw [div_pow, mul_pow]; norm_num
      _ ≤ 4 * (1 / ((n : ℝ) + 1)) / ((n : ℝ) + 1) ^ 2 := by gcongr
      _ = 4 / ((n : ℝ) + 1) ^ 3 := by rw [mul_one_div, div_div, ← pow_succ']
  -- `δ⁴ = 16/(n+1)³`
  have hd4 : delta n ^ 4 = 16 / ((n : ℝ) + 1) ^ 3 := by
    unfold delta
    rw [div_pow, ← Real.rpow_natCast (((n : ℝ) + 1) ^ ((3 : ℝ) / 4)) 4, ← Real.rpow_mul hn1.le]
    norm_num
  have hd0 := (delta_pos n).le
  refine (pow_le_pow_iff_left₀ hu0 hd0 (by norm_num : (4 : ℕ) ≠ 0)).mp ?_
  rw [hd4]
  refine hu4.trans ?_
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

/-- Pascal: `p_{n+1}(k+1) = (p_n(k) + p_n(k+1))/2`. -/
theorem binP_succ_succ (n k : ℕ) : binP (n + 1) (k + 1) = (binP n k + binP n (k + 1)) / 2 := by
  unfold binP
  rw [Nat.choose_succ_succ, pow_succ]
  push_cast
  field_simp

/-- **Diagonal step.** -/
theorem abs_binP_step_diag (n k : ℕ) : |binP (n + 1) (k + 1) - binP n k| ≤ delta n := by
  rw [binP_succ_succ]
  have h := abs_binP_succ_sub_le n k
  rw [show (binP n k + binP n (k + 1)) / 2 - binP n k = (binP n (k + 1) - binP n k) / 2 by ring,
    abs_div, abs_two]
  linarith [abs_nonneg (binP n (k + 1) - binP n k)]

/-- **Horizontal step.** -/
theorem abs_binP_step (n k : ℕ) : |binP (n + 1) k - binP n k| ≤ delta n := by
  rcases k with _ | k
  · -- `k = 0`: `|2^{-(n+1)} - 2^{-n}| = 2^{-(n+1)}`
    have e : binP (n + 1) 0 - binP n 0 = -(binP n 0 / 2) := by
      unfold binP; rw [pow_succ]; simp only [Nat.choose_zero_right, Nat.cast_one]; field_simp; ring
    rw [e, abs_neg, abs_of_nonneg (by have := binP_nonneg n 0; positivity)]
    have h := abs_binP_succ_sub_le n 0
    -- `p_n(0) ≤ p_n(1)` or not: use `p_n(0) = |p_n(0) - 0|` and the increment from `-1`
    have h1 : binP n 0 / 2 ≤ 1 / 2 ^ (n + 1) := by
      refine le_of_eq ?_
      unfold binP
      simp only [Nat.choose_zero_right, Nat.cast_one]
      rw [pow_succ]
      ring
    refine h1.trans ?_
    unfold delta
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have hr : ((n : ℝ) + 1) ^ ((3 : ℝ) / 4) ≤ (n : ℝ) + 1 := by
      have := Real.rpow_le_rpow_of_exponent_le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)] :
        (1 : ℝ) ≤ (n : ℝ) + 1) (by norm_num : (3 : ℝ) / 4 ≤ 1)
      simpa using this
    have h2 : (n : ℝ) + 1 ≤ 2 ^ n := by
      have := Nat.lt_two_pow_self (n := n)
      exact_mod_cast this
    have : (2 : ℝ) ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
    nlinarith
  · rw [binP_succ_succ]
    have h := abs_binP_succ_sub_le n k
    rw [show (binP n k + binP n (k + 1)) / 2 - binP n (k + 1) = -((binP n (k + 1) - binP n k) / 2) by
      ring, abs_neg, abs_div, abs_two]
    linarith [abs_nonneg (binP n (k + 1) - binP n k)]

/-- **The diagonal chain**: `|p_{n+j+1}(k+1) − p_n(k)| ≤ (j+1) δ_n`. -/
theorem abs_binP_chain (n k : ℕ) : ∀ j : ℕ,
    |binP (n + j + 1) (k + 1) - binP n k| ≤ ((j : ℝ) + 1) * delta n := by
  intro j
  induction j with
  | zero => simpa using abs_binP_step_diag n k
  | succ j ih =>
    have h1 := abs_binP_step (n + j + 1) (k + 1)
    have h2 := delta_anti (show n ≤ n + j + 1 by omega)
    calc |binP (n + (j + 1) + 1) (k + 1) - binP n k|
        ≤ |binP (n + j + 1 + 1) (k + 1) - binP (n + j + 1) (k + 1)|
          + |binP (n + j + 1) (k + 1) - binP n k| := by
          rw [show n + (j + 1) + 1 = n + j + 1 + 1 by ring]
          exact abs_sub_le _ _ _
      _ ≤ delta n + ((j : ℝ) + 1) * delta n := add_le_add (h1.trans h2) ih
      _ = (((j + 1 : ℕ) : ℝ) + 1) * delta n := by push_cast; ring

/-- **The vertical chain**: `|p_n(k+j) − p_n(k)| ≤ j δ_n`. -/
theorem abs_binP_vchain (n k : ℕ) : ∀ j : ℕ, |binP n (k + j) - binP n k| ≤ (j : ℝ) * delta n := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := abs_binP_succ_sub_le n (k + j)
    calc |binP n (k + (j + 1)) - binP n k|
        ≤ |binP n (k + j + 1) - binP n (k + j)| + |binP n (k + j) - binP n k| := by
          rw [show k + (j + 1) = k + j + 1 by ring]
          exact abs_sub_le _ _ _
      _ ≤ delta n + (j : ℝ) * delta n := add_le_add h1 ih
      _ = ((j + 1 : ℕ) : ℝ) * delta n := by push_cast; ring

end NormalNumbers.CollatzMirror.BinomialDiff
