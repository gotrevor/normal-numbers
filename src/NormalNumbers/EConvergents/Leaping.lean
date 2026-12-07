/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib

/-!
# Leaping convergents of `e`, identified with `Real.exp 1` without hypotheses 🌿

The *leaping convergents* `P k / Q k` of `e` are the convergents `p_j / q_j` with
`j = 3k − 2` of Euler's continued fraction `e = [2; 1, 2, 1, 1, 4, 1, 1, 6, 1, …]`
(checked in exact integers for `k < 514` by `experiments/e_convergent_gap_pilot.py`; that
check is evidence, not used here).  They satisfy

  `P 0 = Q 0 = 1`, `P 1 = 3`, `Q 1 = 1`, `U (k+2) = (4k+6) U (k+1) + U k`.

This file proves, with no external input:

* `det_succ`: `P (k+1) Q k − P k Q (k+1) = (−1)^k · 2`;
* `error_eq`: `Q k · e − P k = (−1)^k · J k`, where
  `J k = Σ_m (k+m)! / (m! (2k+m+1)!) > 0`;
* `wronskian`: `Q (k+1) · J k + Q k · J (k+1) = 2`;
* `error_lt`: for `k ≥ 1`, `|Q k · e − P k| < 1 / ((2k+1) Q k)`.

The three-term recurrence of `J` is proved by creative telescoping with the certificate
`G m = (k+m)! · m (2k+m+5) (−m² − (2k+4) m + k + 3) / (m! (2k+m+5)!)`
(found by a polynomial ansatz; `G 0 = 0`, `|G m| ≤ t k m → 0`).  `J` is the
series form of Cohn's integral `∫₀¹ xᵏ (1−x)ᵏ eˣ / k! dx` (arXiv math/0601660), but no
integral is used.

Status: classical mathematics (Euler 1737), formalized here as the bridge for
`EulerConvergentGap`; not a new result.
-/

namespace NormalNumbers.EConvergents

open Nat Finset Filter Topology

/-! ### The leaping convergents and their determinant -/

/-- Consecutive pairs `((P k, Q k), (P (k+1), Q (k+1)))`. -/
def leap : ℕ → (ℕ × ℕ) × (ℕ × ℕ)
  | 0 => ((1, 1), (3, 1))
  | k + 1 =>
    let s := leap k
    (s.2, ((4 * k + 6) * s.2.1 + s.1.1, (4 * k + 6) * s.2.2 + s.1.2))

/-- Numerator of the `k`-th leaping convergent of `e`. -/
def P (k : ℕ) : ℕ := (leap k).1.1

/-- Denominator of the `k`-th leaping convergent of `e`. -/
def Q (k : ℕ) : ℕ := (leap k).1.2

@[simp] theorem P_zero : P 0 = 1 := rfl
@[simp] theorem P_one : P 1 = 3 := rfl
@[simp] theorem Q_zero : Q 0 = 1 := rfl
@[simp] theorem Q_one : Q 1 = 1 := rfl

theorem P_add_two (k : ℕ) : P (k + 2) = (4 * k + 6) * P (k + 1) + P k := rfl

theorem Q_add_two (k : ℕ) : Q (k + 2) = (4 * k + 6) * Q (k + 1) + Q k := rfl

/-- Anchors: `19/7`, `193/71`, `2721/1001`. -/
example : P 2 = 19 ∧ Q 2 = 7 ∧ P 3 = 193 ∧ Q 3 = 71 ∧ P 4 = 2721 ∧ Q 4 = 1001 := by decide

/-- **Determinant**: `P (k+1) Q k − P k Q (k+1) = (−1)^k · 2`. -/
theorem det_succ (k : ℕ) :
    (P (k + 1) : ℤ) * Q k - P k * Q (k + 1) = (-1) ^ k * 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [P_add_two, Q_add_two]
    push_cast
    rw [pow_succ]
    linear_combination (-1 : ℤ) * ih

theorem Q_pos (k : ℕ) : 0 < Q k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => decide
    | 1, _ => decide
    | k + 2, ih =>
      rw [Q_add_two]
      have := ih k (by omega)
      positivity

/-- `Q (k+2) ≥ (4k+6) Q (k+1)`, i.e. `Q (j+1) ≥ (4j+2) Q j` for `j ≥ 1`. -/
theorem Q_add_two_ge (k : ℕ) : (4 * k + 6) * Q (k + 1) ≤ Q (k + 2) := by
  rw [Q_add_two]; omega

theorem Q_odd (k : ℕ) : Odd (Q k) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => decide
    | 1, _ => decide
    | k + 2, ih =>
      rw [Q_add_two]
      have h := ih k (by omega)
      have he : Even ((4 * k + 6) * Q (k + 1)) :=
        (Nat.even_mul.mpr (Or.inl ⟨2 * k + 3, by ring⟩))
      exact he.add_odd h

/-! ### The positive series `J k` -/

/-- The summand `t k m = (k+m)! / (m! (2k+m+1)!)`. -/
noncomputable def t (k m : ℕ) : ℝ :=
  ((k + m)! : ℝ) / ((m ! : ℝ) * ((2 * k + m + 1)! : ℝ))

/-- `J k = Σ_m (k+m)! / (m! (2k+m+1)!)` (the series form of Cohn's integral). -/
noncomputable def J (k : ℕ) : ℝ := ∑' m, t k m

theorem t_pos (k m : ℕ) : 0 < t k m := by unfold t; positivity

theorem t_le (k m : ℕ) : t k m ≤ 1 / (m ! : ℝ) := by
  unfold t
  have h1 : ((k + m)! : ℝ) ≤ ((2 * k + m + 1)! : ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega)
  have hm : (0 : ℝ) < (m ! : ℝ) := by positivity
  have hc : (0 : ℝ) < ((2 * k + m + 1)! : ℝ) := by positivity
  rw [div_le_div_iff₀ (by positivity) hm]
  nlinarith

theorem summable_inv_factorial : Summable (fun m : ℕ => 1 / (m ! : ℝ)) := by
  simpa using Real.summable_pow_div_factorial 1

theorem summable_t (k : ℕ) : Summable (t k) :=
  Summable.of_nonneg_of_le (fun m => (t_pos k m).le) (t_le k) summable_inv_factorial

theorem J_pos (k : ℕ) : 0 < J k :=
  (summable_t k).tsum_pos (fun m => (t_pos k m).le) 0 (t_pos k 0)

theorem hasSum_inv_factorial : HasSum (fun m : ℕ => 1 / (m ! : ℝ)) (Real.exp 1) := by
  have h := summable_inv_factorial.hasSum
  have he : ∑' m : ℕ, 1 / (m ! : ℝ) = Real.exp 1 := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    simp
  rwa [he] at h

/-- `Σ_m 1/(m+j)! = e − Σ_{i<j} 1/i!`. -/
theorem hasSum_inv_factorial_shift (j : ℕ) :
    HasSum (fun m : ℕ => 1 / ((m + j)! : ℝ))
      (Real.exp 1 - ∑ i ∈ range j, 1 / (i ! : ℝ)) :=
  (hasSum_nat_add_iff' j).mpr hasSum_inv_factorial

theorem J_zero : J 0 = Real.exp 1 - 1 := by
  have h := hasSum_inv_factorial_shift 1
  simp only [range_one, sum_singleton, factorial_zero, Nat.cast_one, div_one] at h
  refine (HasSum.tsum_eq ?_)
  convert h using 1
  funext m
  unfold t
  simp only [zero_add, mul_zero]
  have : (m ! : ℝ) ≠ 0 := by positivity
  rw [show m + 1 = m + 1 from rfl]
  field_simp

theorem J_one : J 1 = 3 - Real.exp 1 := by
  have h2 : HasSum (fun m : ℕ => 1 / ((m + 2)! : ℝ)) (Real.exp 1 - 2) := by
    have h := hasSum_inv_factorial_shift 2
    rwa [show ∑ i ∈ range 2, 1 / (i ! : ℝ) = 2 by norm_num [Finset.sum_range_succ]] at h
  have h3 : HasSum (fun m : ℕ => 1 / ((m + 3)! : ℝ)) (Real.exp 1 - 5 / 2) := by
    have h := hasSum_inv_factorial_shift 3
    rwa [show ∑ i ∈ range 3, 1 / (i ! : ℝ) = 5 / 2 by
      norm_num [Finset.sum_range_succ, Nat.factorial]] at h
  have h := h2.sub (h3.mul_left 2)
  have ht : t 1 = fun m : ℕ => 1 / ((m + 2)! : ℝ) - 2 * (1 / ((m + 3)! : ℝ)) := by
    funext m
    unfold t
    have e1 : (1 + m)! = (m + 1) * m ! := by
      rw [show 1 + m = m + 1 by omega, Nat.factorial_succ]
    have e2' : (2 * 1 + m + 1)! = (m + 3) * ((m + 2) * ((m + 1) * m !)) := by
      rw [show 2 * 1 + m + 1 = m + 1 + 1 + 1 by omega, Nat.factorial_succ, Nat.factorial_succ,
        Nat.factorial_succ]
    have e3 : (m + 3)! = (m + 3) * ((m + 2) * ((m + 1) * m !)) := by
      rw [show m + 3 = m + 1 + 1 + 1 by omega, Nat.factorial_succ, Nat.factorial_succ,
        Nat.factorial_succ]
    have e4 : (m + 2)! = (m + 2) * ((m + 1) * m !) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]
    rw [e1, e2', e3, e4]
    push_cast
    have : (m ! : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  rw [J, ht, h.tsum_eq]
  ring

/-! ### The three-term recurrence by creative telescoping -/

/-- The telescoping certificate. -/
noncomputable def G (k m : ℕ) : ℝ :=
  ((k + m)! : ℝ) * (m : ℝ) * (2 * k + m + 5 : ℝ) *
      (-(m : ℝ) ^ 2 - (2 * k + 4) * m + k + 3) /
    ((m ! : ℝ) * ((2 * k + m + 5)! : ℝ))

theorem G_zero (k : ℕ) : G k 0 = 0 := by simp [G]

/-- The certificate identity `F m = G (m+1) − G m`. -/
theorem telescope (k m : ℕ) :
    t k m - (4 * k + 6) * t (k + 1) m - t (k + 2) m = G k (m + 1) - G k m := by
  unfold t G
  have a1 : (k + 1 + m)! = (k + m + 1) * (k + m)! := by
    rw [show k + 1 + m = (k + m) + 1 by omega, Nat.factorial_succ]
  have a2 : (k + 2 + m)! = (k + m + 2) * ((k + m + 1) * (k + m)!) := by
    rw [show k + 2 + m = (k + m) + 1 + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
  have a3 : (k + (m + 1))! = (k + m + 1) * (k + m)! := by
    rw [show k + (m + 1) = (k + m) + 1 by omega, Nat.factorial_succ]
  have f1 : (m + 1)! = (m + 1) * m ! := Nat.factorial_succ m
  set c := (2 * k + m + 1)! with hc
  have c3 : (2 * (k + 1) + m + 1)! = (2 * k + m + 3) * ((2 * k + m + 2) * c) := by
    rw [show 2 * (k + 1) + m + 1 = (2 * k + m + 1) + 1 + 1 by omega, Nat.factorial_succ,
      Nat.factorial_succ]
  have c5 : (2 * (k + 2) + m + 1)! =
      (2 * k + m + 5) * ((2 * k + m + 4) * ((2 * k + m + 3) * ((2 * k + m + 2) * c))) := by
    rw [show 2 * (k + 2) + m + 1 = (2 * k + m + 1) + 1 + 1 + 1 + 1 by omega,
      Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
  have c5' : (2 * k + m + 5)! =
      (2 * k + m + 5) * ((2 * k + m + 4) * ((2 * k + m + 3) * ((2 * k + m + 2) * c))) := by
    rw [show 2 * k + m + 5 = (2 * k + m + 1) + 1 + 1 + 1 + 1 by omega,
      Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
  have c6 : (2 * k + (m + 1) + 5)! = (2 * k + m + 6) *
      ((2 * k + m + 5) * ((2 * k + m + 4) * ((2 * k + m + 3) * ((2 * k + m + 2) * c)))) := by
    rw [show 2 * k + (m + 1) + 5 = (2 * k + m + 1) + 1 + 1 + 1 + 1 + 1 by omega,
      Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ,
      Nat.factorial_succ]
  rw [a1, a2, a3, f1, c3, c5, c5', c6]
  push_cast
  have ha : ((k + m)! : ℝ) ≠ 0 := by positivity
  have hf : (m ! : ℝ) ≠ 0 := by positivity
  have hcc : (c : ℝ) ≠ 0 := by rw [hc]; positivity
  field_simp
  ring

/-- `|G k m| ≤ t k m`. -/
theorem abs_G_le (k m : ℕ) : |G k m| ≤ t k m := by
  unfold G t
  set c := (2 * k + m + 1)! with hc
  have c5' : (2 * k + m + 5)! =
      (2 * k + m + 5) * ((2 * k + m + 4) * ((2 * k + m + 3) * ((2 * k + m + 2) * c))) := by
    rw [show 2 * k + m + 5 = (2 * k + m + 1) + 1 + 1 + 1 + 1 by omega,
      Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
  rw [c5']
  push_cast
  have ha : (0 : ℝ) < ((k + m)! : ℝ) := by positivity
  have hf : (0 : ℝ) < (m ! : ℝ) := by positivity
  have hcc : (0 : ℝ) < (c : ℝ) := by rw [hc]; positivity
  set M : ℝ := (m : ℝ) with hM
  set K : ℝ := (k : ℝ) with hK
  have hM0 : 0 ≤ M := Nat.cast_nonneg m
  have hK0 : 0 ≤ K := Nat.cast_nonneg k
  -- |m h(m)| ≤ (2k+m+2)(2k+m+3)(2k+m+4)
  have hpoly : |M * (-M ^ 2 - (2 * K + 4) * M + K + 3)| ≤
      (2 * K + M + 2) * ((2 * K + M + 3) * (2 * K + M + 4)) := by
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg hM0 hK0, mul_nonneg (mul_nonneg hM0 hK0) hK0,
      mul_nonneg (mul_nonneg hM0 hM0) hK0, sq_nonneg M, mul_nonneg (sq_nonneg M) hM0,
      mul_nonneg hK0 hK0, mul_nonneg (mul_nonneg hK0 hK0) hK0]
  have hD : (0 : ℝ) < (2 * K + M + 5) := by positivity
  have hE : (0 : ℝ) < (2 * K + M + 2) * ((2 * K + M + 3) * (2 * K + M + 4)) := by positivity
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (m ! : ℝ) * ((2 * K + M + 5) *
      ((2 * K + M + 4) * ((2 * K + M + 3) * ((2 * K + M + 2) * c)))))]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hrw : |((k + m)! : ℝ) * M * (2 * K + M + 5) * (-M ^ 2 - (2 * K + 4) * M + K + 3)| =
      ((k + m)! : ℝ) * (2 * K + M + 5) * |M * (-M ^ 2 - (2 * K + 4) * M + K + 3)| := by
    rw [show ((k + m)! : ℝ) * M * (2 * K + M + 5) * (-M ^ 2 - (2 * K + 4) * M + K + 3) =
      (((k + m)! : ℝ) * (2 * K + M + 5)) * (M * (-M ^ 2 - (2 * K + 4) * M + K + 3)) by ring,
      abs_mul, abs_of_pos (by positivity)]
  rw [hrw]
  have hmul := mul_le_mul_of_nonneg_left hpoly
    (show (0 : ℝ) ≤ ((k + m)! : ℝ) * (2 * K + M + 5) * ((m ! : ℝ) * c) by positivity)
  nlinarith [hmul]

theorem tendsto_G (k : ℕ) : Tendsto (G k) atTop (𝓝 0) := by
  have ht := (summable_t k).tendsto_atTop_zero
  refine squeeze_zero_norm (fun m => ?_) ht
  rw [Real.norm_eq_abs]
  exact abs_G_le k m

/-- **Three-term recurrence**: `J k = (4k+6) J (k+1) + J (k+2)`. -/
theorem J_rec (k : ℕ) : J k = (4 * k + 6) * J (k + 1) + J (k + 2) := by
  have hF : HasSum (fun m => t k m - (4 * k + 6) * t (k + 1) m - t (k + 2) m)
      (J k - (4 * k + 6) * J (k + 1) - J (k + 2)) :=
    (((summable_t k).hasSum).sub (((summable_t (k + 1)).hasSum).mul_left _)).sub
      (summable_t (k + 2)).hasSum
  have hpart : ∀ N, ∑ m ∈ range N, (t k m - (4 * k + 6) * t (k + 1) m - t (k + 2) m) =
      G k N := by
    intro N
    simp_rw [telescope]
    rw [Finset.sum_range_sub, G_zero, sub_zero]
  have h1 := hF.tendsto_sum_nat
  simp_rw [hpart] at h1
  have := tendsto_nhds_unique h1 (tendsto_G k)
  linarith

/-! ### The error of the leaping convergents -/

/-- **Identification**: `Q k · e − P k = (−1)^k · J k`. -/
theorem error_eq (k : ℕ) : (Q k : ℝ) * Real.exp 1 - P k = (-1) ^ k * J k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => simp [J_zero]
    | 1, _ => simp [J_one]
    | k + 2, ih =>
      have h0 := ih k (by omega)
      have h1 := ih (k + 1) (by omega)
      rw [P_add_two, Q_add_two]
      push_cast
      have hr := J_rec k
      rw [pow_succ, pow_succ] at *
      linear_combination (4 * (k : ℝ) + 6) * h1 + h0 + (-1) ^ k * hr

/-- **Wronskian**: `Q (k+1) · J k + Q k · J (k+1) = 2`. -/
theorem wronskian (k : ℕ) : (Q (k + 1) : ℝ) * J k + Q k * J (k + 1) = 2 := by
  have hd := det_succ k
  have hd' : (P (k + 1) : ℝ) * Q k - P k * Q (k + 1) = (-1) ^ k * 2 := by exact_mod_cast hd
  have e0 := error_eq k
  have e1 := error_eq (k + 1)
  have hs : ((-1 : ℝ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  rw [pow_succ] at e1
  have key : (-1 : ℝ) ^ k * ((Q (k + 1) : ℝ) * J k + Q k * J (k + 1)) = (-1) ^ k * 2 := by
    linear_combination -(Q (k + 1) : ℝ) * e0 + (Q k : ℝ) * e1 + hd'
  have hne : (-1 : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  exact mul_left_cancel₀ hne key

theorem abs_error_eq (k : ℕ) : |(Q k : ℝ) * Real.exp 1 - P k| = J k := by
  rw [error_eq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (J_pos k)]

/-- **Error bound**: `J (k+1) · (2k+3) · Q (k+1) < 1`, i.e. for `j = k + 1 ≥ 1`,
`|Q j · e − P j| < 1 / ((2j+1) Q j)`. -/
theorem J_mul_lt (k : ℕ) : J (k + 1) * ((2 * k + 3) * Q (k + 1)) < 1 := by
  have hw := wronskian (k + 1)
  have hJ := J_pos (k + 2)
  have hQ : (0 : ℝ) < Q (k + 1) := by exact_mod_cast Q_pos (k + 1)
  have hge : ((4 * k + 6) * Q (k + 1) : ℝ) ≤ Q (k + 2) := by exact_mod_cast Q_add_two_ge k
  have hJ1 := J_pos (k + 1)
  nlinarith [mul_pos hQ hJ]

theorem error_lt (j : ℕ) (hj : 1 ≤ j) :
    |(Q j : ℝ) * Real.exp 1 - P j| < 1 / ((2 * j + 1) * Q j) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  rw [abs_error_eq, lt_div_iff₀ (by have := Q_pos (k + 1); positivity)]
  have := J_mul_lt k
  push_cast
  linarith

end NormalNumbers.EConvergents
