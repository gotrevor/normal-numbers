/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.BinomialDiff

/-!
# The sharp increment bound for the symmetric binomial law

Lane G, lap 25.  `BinomialDiff.lean` bounds the increments of `p_n(k) = C(n,k)/2^n` by
`2(n+1)^{-3/4}` from the `L²` norm of the first difference alone.  Adding the second difference
gives the true order:

**`abs_binP_succ_sub_le_sharp`**: `|p_n(k+1) - p_n(k)| ≤ 3/(n+1)`.

Write `c_k = C(n,k)`, `D_k = c_{k+1} - c_k`, `E_k = D_{k+1} - D_k`.
* Vandermonde: `Σ c_k c_{k+2} = C(2n, n+2)`, so `Σ E_k² ≤ 6C - 8C(2n,n+1) + 2C(2n,n+2)
  = 12 C/((n+1)(n+2))` with `C = C(2n,n)` (`sum_sq_second_diff_le`).
* Discrete Sobolev: `D_k² = Σ_{j ≥ k} (D_j² - D_{j+1}²) = -Σ_{j ≥ k} E_j (D_j + D_{j+1})`, and
  AM-GM with weight `λ = (C/4^n)(n+1)` (`sq_diff_le`).
* `(C/4^n)² (2n+1) ≤ 1` (`BinomialLocal.centralBinom_sq_mul_le`).

Then the chains of `BinomialDiff` hold with `δ_n = 3/(n+1)` in place of `2(n+1)^{-3/4}`.
-/

namespace NormalNumbers.CollatzMirror.BinomialDiff

open Finset

/-- **Vandermonde, shifted by two.** -/
theorem sum_choose_mul_choose_add_two (n : ℕ) :
    ∑ k ∈ range (n + 1), n.choose k * n.choose (k + 2) = (2 * n).choose (n + 2) := by
  rw [two_mul, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  conv_rhs => rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have h0 : n.choose (n + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
  have h1 : n.choose (n + 2 - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
  simp only [Nat.sub_zero, zero_add, h0, h1, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [show n + 2 - (k + 1 + 1) = n - k by omega, Nat.choose_symm (by omega), mul_comm]

/-- `(n+2) C(2n, n+2) = (n-1) C(2n, n+1)`, over `ℝ` (also for `n = 0`). -/
theorem choose_two_mul_add_two (n : ℕ) :
    ((2 * n).choose (n + 2) : ℝ) * (n + 2) = (2 * n).choose (n + 1) * ((n : ℝ) - 1) := by
  rcases n with _ | m
  · simp
  · have h := Nat.choose_succ_right_eq (2 * (m + 1)) (m + 1 + 1)
    rw [show 2 * (m + 1) - (m + 1 + 1) = m by omega] at h
    have h' : ((2 * (m + 1)).choose (m + 1 + 1 + 1) : ℝ) * ((m : ℝ) + 1 + 1 + 1)
        = ((2 * (m + 1)).choose (m + 1 + 1) : ℝ) * m := by exact_mod_cast h
    rw [show m + 1 + 2 = m + 1 + 1 + 1 by ring]
    push_cast
    linarith [h']

/-- **The second differences of a row of Pascal's triangle.** -/
theorem sum_sq_second_diff_le (n : ℕ) :
    ∑ k ∈ range (n + 1),
        ((n.choose (k + 2) : ℝ) - 2 * n.choose (k + 1) + n.choose k) ^ 2
      ≤ 12 * ((2 * n).choose n : ℝ) / ((n + 1) * (n + 2)) := by
  set C : ℝ := ((2 * n).choose n : ℝ) with hC
  set c : ℕ → ℝ := fun k => (n.choose k : ℝ) with hc
  have hzero : ∀ k, n < k → c k = 0 := fun k hk => by
    simp only [hc, Nat.choose_eq_zero_of_lt hk, Nat.cast_zero]
  have hc0 : c 0 = 1 := by simp [hc]
  have hc1 : c 1 = n := by simp [hc]
  -- squares
  have hsq : ∑ k ∈ range (n + 1), c k ^ 2 = C := by
    simp only [hc, hC]; exact_mod_cast Nat.sum_range_choose_sq n
  have hsq2' : ∑ k ∈ range (n + 1 + 1), c k ^ 2 = C := by
    have e : ∑ k ∈ range (n + 1 + 1), c k ^ 2 = ∑ k ∈ range (n + 1), c k ^ 2 + c (n + 1) ^ 2 :=
      sum_range_succ (fun k => c k ^ 2) (n + 1)
    rw [e, hsq, hzero (n + 1) (by omega)]; ring
  have hsq3' : ∑ k ∈ range (n + 1 + 1 + 1), c k ^ 2 = C := by
    have e : ∑ k ∈ range (n + 1 + 1 + 1), c k ^ 2
        = ∑ k ∈ range (n + 1 + 1), c k ^ 2 + c (n + 1 + 1) ^ 2 :=
      sum_range_succ (fun k => c k ^ 2) (n + 1 + 1)
    rw [e, hsq2', hzero (n + 1 + 1) (by omega)]; ring
  have hsq1 : ∑ k ∈ range (n + 1), c (k + 1) ^ 2 = C - c 0 ^ 2 := by
    have e : ∑ k ∈ range (n + 1 + 1), c k ^ 2 = ∑ k ∈ range (n + 1), c (k + 1) ^ 2 + c 0 ^ 2 :=
      sum_range_succ' (fun k => c k ^ 2) (n + 1)
    linarith
  have hsq2 : ∑ k ∈ range (n + 1), c (k + 2) ^ 2 = C - c 0 ^ 2 - c 1 ^ 2 := by
    have e1 : ∑ k ∈ range (n + 1 + 1 + 1), c k ^ 2
        = ∑ k ∈ range (n + 1 + 1), c (k + 1) ^ 2 + c 0 ^ 2 :=
      sum_range_succ' (fun k => c k ^ 2) (n + 1 + 1)
    have e2 : ∑ k ∈ range (n + 1 + 1), c (k + 1) ^ 2
        = ∑ k ∈ range (n + 1), c (k + 2) ^ 2 + c 1 ^ 2 :=
      sum_range_succ' (fun k => c (k + 1) ^ 2) (n + 1)
    linarith
  -- cross terms
  have hx1 : ∑ k ∈ range (n + 1), c k * c (k + 1) = ((2 * n).choose (n + 1) : ℝ) := by
    simp only [hc]; exact_mod_cast sum_choose_mul_choose_succ n
  have hx2 : ∑ k ∈ range (n + 1), c k * c (k + 2) = ((2 * n).choose (n + 2) : ℝ) := by
    simp only [hc]; exact_mod_cast sum_choose_mul_choose_add_two n
  have hx1' : ∑ k ∈ range (n + 1), c (k + 1) * c (k + 2)
      = ((2 * n).choose (n + 1) : ℝ) - c 0 * c 1 := by
    have e1 : ∑ k ∈ range (n + 1 + 1), c k * c (k + 1)
        = ∑ k ∈ range (n + 1), c (k + 1) * c (k + 2) + c 0 * c 1 :=
      sum_range_succ' (fun k => c k * c (k + 1)) (n + 1)
    have e2 : ∑ k ∈ range (n + 1 + 1), c k * c (k + 1)
        = ∑ k ∈ range (n + 1), c k * c (k + 1) + c (n + 1) * c (n + 1 + 1) :=
      sum_range_succ (fun k => c k * c (k + 1)) (n + 1)
    rw [hzero (n + 1) (by omega), zero_mul, add_zero] at e2
    linarith
  -- expand
  have hexp : ∑ k ∈ range (n + 1), (c (k + 2) - 2 * c (k + 1) + c k) ^ 2
      = ∑ k ∈ range (n + 1), c (k + 2) ^ 2 + 4 * ∑ k ∈ range (n + 1), c (k + 1) ^ 2
        + ∑ k ∈ range (n + 1), c k ^ 2 - 4 * ∑ k ∈ range (n + 1), c (k + 1) * c (k + 2)
        - 4 * ∑ k ∈ range (n + 1), c k * c (k + 1) + 2 * ∑ k ∈ range (n + 1), c k * c (k + 2) := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    ring
  show ∑ k ∈ range (n + 1), (c (k + 2) - 2 * c (k + 1) + c k) ^ 2 ≤ _
  rw [hexp, hsq, hx1', hx1, hx2, hsq1, hsq2, hc0, hc1]
  -- the Vandermonde values
  have hA := choose_two_mul_succ n
  have hB := choose_two_mul_add_two n
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  set C1 : ℝ := ((2 * n).choose (n + 1) : ℝ) with hC1
  set C2 : ℝ := ((2 * n).choose (n + 2) : ℝ) with hC2
  have eC1 : C1 = C * n / (n + 1) := by rw [eq_div_iff hn1.ne']; linarith
  have eC2 : C2 = C1 * ((n : ℝ) - 1) / (n + 2) := by rw [eq_div_iff hn2.ne']; linarith
  have hval : 6 * C - 8 * C1 + 2 * C2 = 12 * C / ((n + 1) * (n + 2)) := by
    rw [eC2, eC1]; field_simp; ring
  nlinarith [sq_nonneg ((n : ℝ) - 2)]

/-- AM-GM in the form used by the discrete Sobolev bound. -/
theorem amgm_aux (a u v : ℝ) {l : ℝ} (hl : 0 < l) :
    -(a * (u + v)) ≤ l / 2 * a ^ 2 + 1 / l * (u ^ 2 + v ^ 2) := by
  have h1 : 0 ≤ (l * a + (u + v)) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (u - v) ^ 2 := sq_nonneg _
  have e : (l / 2 * a ^ 2 + 1 / l * (u ^ 2 + v ^ 2)) * l = l ^ 2 * a ^ 2 / 2 + (u ^ 2 + v ^ 2) := by
    field_simp
  have key : -(a * (u + v)) * l ≤ (l / 2 * a ^ 2 + 1 / l * (u ^ 2 + v ^ 2)) * l := by
    rw [e]; nlinarith [h1, h2]
  exact le_of_mul_le_mul_right key hl

/-- **Discrete Sobolev.**  `D_k² ≤ (λ/2) Σ E² + (2/λ) Σ D²` for `λ > 0`. -/
theorem sq_diff_le (n k : ℕ) {l : ℝ} (hl : 0 < l) :
    ((n.choose (k + 1) : ℝ) - n.choose k) ^ 2
      ≤ l / 2 * ∑ j ∈ range (n + 1),
          ((n.choose (j + 2) : ℝ) - 2 * n.choose (j + 1) + n.choose j) ^ 2
        + 2 / l * ∑ j ∈ range (n + 1), ((n.choose (j + 1) : ℝ) - n.choose j) ^ 2 := by
  set c : ℕ → ℝ := fun k => (n.choose k : ℝ) with hc
  set D : ℕ → ℝ := fun k => c (k + 1) - c k with hD
  set E : ℕ → ℝ := fun k => c (k + 2) - 2 * c (k + 1) + c k with hE
  have hzero : ∀ k, n < k → c k = 0 := fun k hk => by
    simp only [hc, Nat.choose_eq_zero_of_lt hk, Nat.cast_zero]
  have hED : ∀ j, E j = D (j + 1) - D j := fun j => by simp only [hE, hD]; ring
  have hSE : 0 ≤ ∑ j ∈ range (n + 1), E j ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hSD : 0 ≤ ∑ j ∈ range (n + 1), D j ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  show D k ^ 2 ≤ l / 2 * ∑ j ∈ range (n + 1), E j ^ 2 + 2 / l * ∑ j ∈ range (n + 1), D j ^ 2
  by_cases hk : n < k
  · have : D k = 0 := by simp only [hD, hzero k hk, hzero (k + 1) (by omega)]; ring
    rw [this, zero_pow two_ne_zero]
    exact add_nonneg (mul_nonneg (by positivity) hSE) (mul_nonneg (by positivity) hSD)
  push_neg at hk
  have hDn : D (n + 1) = 0 := by
    simp only [hD, hzero (n + 1) (by omega), hzero (n + 1 + 1) (by omega)]; ring
  -- telescoping
  have htel : ∀ r : ℕ, D k ^ 2 = D (k + r) ^ 2
      + ∑ i ∈ range r, (D (k + i) ^ 2 - D (k + i + 1) ^ 2) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [sum_range_succ, show k + (r + 1) = k + r + 1 by ring]
      linarith
  have htel' : D k ^ 2 = ∑ i ∈ range (n + 1 - k), (D (k + i) ^ 2 - D (k + i + 1) ^ 2) := by
    have := htel (n + 1 - k)
    rw [show k + (n + 1 - k) = n + 1 by omega, hDn] at this
    linarith
  -- termwise AM-GM
  have hterm : ∀ i, D (k + i) ^ 2 - D (k + i + 1) ^ 2
      ≤ l / 2 * E (k + i) ^ 2 + 1 / l * (D (k + i) ^ 2 + D (k + i + 1) ^ 2) := by
    intro i
    have hv : D (k + i + 1) = D (k + i) + E (k + i) := by rw [hED]; ring
    have key : D (k + i) ^ 2 - D (k + i + 1) ^ 2 = -(E (k + i) * (D (k + i) + D (k + i + 1))) := by
      rw [hv]; ring
    rw [key]
    exact amgm_aux _ _ _ hl
  -- shifted sums are bounded by full sums
  have hshift : ∀ f : ℕ → ℝ, (∀ j, 0 ≤ f j) →
      ∑ i ∈ range (n + 1 - k), f (k + i) ≤ ∑ j ∈ range (n + 1), f j := by
    intro f hf
    rw [← sum_Ico_eq_sum_range]
    refine sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ => hf j
    intro x hx
    simp only [mem_Ico, mem_range] at hx ⊢
    omega
  have hD1 : ∑ j ∈ range (n + 1), D (j + 1) ^ 2 ≤ ∑ j ∈ range (n + 1), D j ^ 2 := by
    have e1 : ∑ j ∈ range (n + 1 + 1), D j ^ 2 = ∑ j ∈ range (n + 1), D (j + 1) ^ 2 + D 0 ^ 2 :=
      sum_range_succ' (fun j => D j ^ 2) (n + 1)
    have e2 : ∑ j ∈ range (n + 1 + 1), D j ^ 2 = ∑ j ∈ range (n + 1), D j ^ 2 + D (n + 1) ^ 2 :=
      sum_range_succ (fun j => D j ^ 2) (n + 1)
    rw [hDn] at e2
    nlinarith [sq_nonneg (D 0)]
  have hS1 : ∑ i ∈ range (n + 1 - k), E (k + i) ^ 2 ≤ ∑ j ∈ range (n + 1), E j ^ 2 :=
    hshift (fun j => E j ^ 2) fun j => sq_nonneg _
  have hS2 : ∑ i ∈ range (n + 1 - k), D (k + i) ^ 2 ≤ ∑ j ∈ range (n + 1), D j ^ 2 :=
    hshift (fun j => D j ^ 2) fun j => sq_nonneg _
  have hS3 : ∑ i ∈ range (n + 1 - k), D (k + i + 1) ^ 2 ≤ ∑ j ∈ range (n + 1), D j ^ 2 :=
    le_trans (hshift (fun j => D (j + 1) ^ 2) fun j => sq_nonneg _) hD1
  have hsplit : ∑ i ∈ range (n + 1 - k),
        (l / 2 * E (k + i) ^ 2 + 1 / l * (D (k + i) ^ 2 + D (k + i + 1) ^ 2))
      = l / 2 * ∑ i ∈ range (n + 1 - k), E (k + i) ^ 2
        + 1 / l * (∑ i ∈ range (n + 1 - k), D (k + i) ^ 2
          + ∑ i ∈ range (n + 1 - k), D (k + i + 1) ^ 2) := by
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib]
  have hl2 : 0 ≤ l / 2 := by positivity
  have hl1 : 0 ≤ 1 / l := by positivity
  calc D k ^ 2 = ∑ i ∈ range (n + 1 - k), (D (k + i) ^ 2 - D (k + i + 1) ^ 2) := htel'
    _ ≤ ∑ i ∈ range (n + 1 - k),
          (l / 2 * E (k + i) ^ 2 + 1 / l * (D (k + i) ^ 2 + D (k + i + 1) ^ 2)) :=
        sum_le_sum fun i _ => hterm i
    _ = l / 2 * ∑ i ∈ range (n + 1 - k), E (k + i) ^ 2
          + 1 / l * (∑ i ∈ range (n + 1 - k), D (k + i) ^ 2
            + ∑ i ∈ range (n + 1 - k), D (k + i + 1) ^ 2) := hsplit
    _ ≤ l / 2 * ∑ j ∈ range (n + 1), E j ^ 2
          + 1 / l * (∑ j ∈ range (n + 1), D j ^ 2 + ∑ j ∈ range (n + 1), D j ^ 2) := by
        have := mul_le_mul_of_nonneg_left hS1 hl2
        have := mul_le_mul_of_nonneg_left (add_le_add hS2 hS3) hl1
        linarith
    _ = l / 2 * ∑ j ∈ range (n + 1), E j ^ 2 + 2 / l * ∑ j ∈ range (n + 1), D j ^ 2 := by ring

/-- **The sharp increment bound**: `|p_n(k+1) - p_n(k)| ≤ 3/(n+1)`. -/
theorem abs_binP_succ_sub_le_sharp (n k : ℕ) :
    |binP n (k + 1) - binP n k| ≤ 3 / ((n : ℝ) + 1) := by
  set C : ℝ := ((2 * n).choose n : ℝ) with hC
  have h4n : (0 : ℝ) < 4 ^ n := by positivity
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hC0 : 0 < C := by rw [hC]; exact_mod_cast Nat.choose_pos (by omega)
  set s : ℝ := C / 4 ^ n with hs
  have hs0 : 0 < s := by positivity
  have hs2 : s ^ 2 * (2 * n + 1) ≤ 1 := by
    have := BinomialLocal.centralBinom_sq_mul_le n
    rw [Nat.centralBinom_eq_two_mul_choose] at this
    have h' : (C ^ 2 * (2 * n + 1) : ℝ) ≤ 16 ^ n := by rw [hC]; exact_mod_cast this
    have h16 : ((4 : ℝ) ^ n) ^ 2 = 16 ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [hs, div_pow, h16, div_mul_eq_mul_div, div_le_one (by positivity)]
    exact h'
  set l : ℝ := s * (n + 1) with hl
  have hl0 : 0 < l := by positivity
  have hsob := sq_diff_le n k hl0
  have hE := sum_sq_second_diff_le n
  have hD := sum_sq_choose_succ_sub_le n
  have hDk : ((n.choose (k + 1) : ℝ) - n.choose k) ^ 2
      ≤ l / 2 * (12 * C / ((n + 1) * (n + 2))) + 2 / l * (2 * C / (n + 1)) := by
    refine hsob.trans ?_
    have h1 := mul_le_mul_of_nonneg_left hE (by positivity : (0 : ℝ) ≤ l / 2)
    have h2 := mul_le_mul_of_nonneg_left hD (by positivity : (0 : ℝ) ≤ 2 / l)
    linarith
  have hp : (binP n (k + 1) - binP n k) ^ 2
      = ((n.choose (k + 1) : ℝ) - n.choose k) ^ 2 / 4 ^ n := by
    unfold binP
    rw [← sub_div, div_pow, ← pow_mul, mul_comm n 2, pow_mul]; norm_num
  have hsq : (binP n (k + 1) - binP n k) ^ 2 ≤ 9 / ((n : ℝ) + 1) ^ 2 := by
    rw [hp, div_le_iff₀ h4n]
    refine hDk.trans ?_
    have e : l / 2 * (12 * C / ((n + 1) * (n + 2))) + 2 / l * (2 * C / (n + 1))
        = (6 * s ^ 2 / ((n : ℝ) + 2) + 4 / ((n : ℝ) + 1) ^ 2) * 4 ^ n := by
      rw [hl, hs]; field_simp; ring
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ h4n.le
    have h1 : 6 * s ^ 2 / ((n : ℝ) + 2) ≤ 5 / ((n : ℝ) + 1) ^ 2 := by
      rw [div_le_div_iff₀ hn2 (by positivity)]
      have hkey : 2 * ((n : ℝ) + 1) ^ 2 ≤ (2 * n + 1) * ((n : ℝ) + 2) := by nlinarith
      have h3 := mul_le_mul_of_nonneg_left hkey (by positivity : (0 : ℝ) ≤ 3 * s ^ 2)
      have h4 := mul_le_mul_of_nonneg_right hs2 hn2.le
      nlinarith
    have h2 : 5 / ((n : ℝ) + 1) ^ 2 + 4 / ((n : ℝ) + 1) ^ 2 = 9 / ((n : ℝ) + 1) ^ 2 := by ring
    linarith
  have h3 : (3 / ((n : ℝ) + 1)) ^ 2 = 9 / ((n : ℝ) + 1) ^ 2 := by rw [div_pow]; norm_num
  rw [← h3] at hsq
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (by positivity))

/-! ### The chains with the sharp step `3/(n+1)` -/

/-- The sharp step size. -/
noncomputable def deltaS (n : ℕ) : ℝ := 3 / ((n : ℝ) + 1)

theorem deltaS_pos (n : ℕ) : 0 < deltaS n := by unfold deltaS; positivity

theorem deltaS_anti {m n : ℕ} (h : m ≤ n) : deltaS n ≤ deltaS m := by
  unfold deltaS
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast (by omega : m + 1 ≤ n + 1))

theorem deltaS_le_of_half {m n : ℕ} (h : n + 1 ≤ 2 * (m + 1)) : deltaS m ≤ 6 / ((n : ℝ) + 1) := by
  unfold deltaS
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : (n : ℝ) + 1 ≤ 2 * ((m : ℝ) + 1) := by exact_mod_cast h
  linarith

theorem abs_binP_step_diag_sharp (n k : ℕ) : |binP (n + 1) (k + 1) - binP n k| ≤ deltaS n := by
  rw [binP_succ_succ]
  have h := abs_binP_succ_sub_le_sharp n k
  rw [show (binP n k + binP n (k + 1)) / 2 - binP n k = (binP n (k + 1) - binP n k) / 2 by ring,
    abs_div, abs_two]
  unfold deltaS
  linarith [abs_nonneg (binP n (k + 1) - binP n k)]

theorem abs_binP_step_sharp (n k : ℕ) : |binP (n + 1) k - binP n k| ≤ deltaS n := by
  rcases k with _ | k
  · have e : binP (n + 1) 0 - binP n 0 = -(binP n 0 / 2) := by
      unfold binP; rw [pow_succ]; simp only [Nat.choose_zero_right, Nat.cast_one]; field_simp; ring
    rw [e, abs_neg, abs_of_nonneg (by have := binP_nonneg n 0; positivity)]
    have h1 : binP n 0 / 2 = 1 / 2 ^ (n + 1) := by
      unfold binP
      simp only [Nat.choose_zero_right, Nat.cast_one]
      rw [pow_succ]
      ring
    rw [h1]
    unfold deltaS
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have h2 : (n : ℝ) + 1 ≤ 2 ^ n := by
      have := Nat.lt_two_pow_self (n := n)
      exact_mod_cast this
    have : (2 : ℝ) ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
    nlinarith
  · rw [binP_succ_succ]
    have h := abs_binP_succ_sub_le_sharp n k
    rw [show (binP n k + binP n (k + 1)) / 2 - binP n (k + 1) = -((binP n (k + 1) - binP n k) / 2) by
      ring, abs_neg, abs_div, abs_two]
    unfold deltaS
    linarith [abs_nonneg (binP n (k + 1) - binP n k)]

/-- **The diagonal chain, sharp**: `|p_{n+j+1}(k+1) − p_n(k)| ≤ (j+1) δ'_n`. -/
theorem abs_binP_chain_sharp (n k : ℕ) : ∀ j : ℕ,
    |binP (n + j + 1) (k + 1) - binP n k| ≤ ((j : ℝ) + 1) * deltaS n := by
  intro j
  induction j with
  | zero => simpa using abs_binP_step_diag_sharp n k
  | succ j ih =>
    have h1 := abs_binP_step_sharp (n + j + 1) (k + 1)
    have h2 := deltaS_anti (show n ≤ n + j + 1 by omega)
    calc |binP (n + (j + 1) + 1) (k + 1) - binP n k|
        ≤ |binP (n + j + 1 + 1) (k + 1) - binP (n + j + 1) (k + 1)|
          + |binP (n + j + 1) (k + 1) - binP n k| := by
          rw [show n + (j + 1) + 1 = n + j + 1 + 1 by ring]
          exact abs_sub_le _ _ _
      _ ≤ deltaS n + ((j : ℝ) + 1) * deltaS n := add_le_add (h1.trans h2) ih
      _ = (((j + 1 : ℕ) : ℝ) + 1) * deltaS n := by push_cast; ring

/-- **The vertical chain, sharp**: `|p_n(k+j) − p_n(k)| ≤ j δ'_n`. -/
theorem abs_binP_vchain_sharp (n k : ℕ) : ∀ j : ℕ,
    |binP n (k + j) - binP n k| ≤ (j : ℝ) * deltaS n := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := abs_binP_succ_sub_le_sharp n (k + j)
    calc |binP n (k + (j + 1)) - binP n k|
        ≤ |binP n (k + j + 1) - binP n (k + j)| + |binP n (k + j) - binP n k| := by
          rw [show k + (j + 1) = k + j + 1 by ring]
          exact abs_sub_le _ _ _
      _ ≤ deltaS n + (j : ℝ) * deltaS n := add_le_add h1 ih
      _ = ((j + 1 : ℕ) : ℝ) * deltaS n := by push_cast; ring

end NormalNumbers.CollatzMirror.BinomialDiff
