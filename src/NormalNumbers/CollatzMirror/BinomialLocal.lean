/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib

/-!
# Helpers for the exit formula and the drift-ray limit

Pure combinatorics and binomial asymptotics, independent of any measure.

* `exit_formula_of_step`: any `F : ℕ → ℕ → ℂ` with `F (x+1) (y+1) = ½ F x (y+1) + ½ F x y`
  is determined in the quadrant by its axis values, with the exit weights of the stopped walk.
* `choose_div_two_pow_le`: `C(n, k) / 2^n ≤ 1 / √(n + 1)`, from `C(n, k)² (n + 1) ≤ 4^n`.
* `tendsto_sqrt_mul_centralBinom`: `√(π a) C(2a, a) / 4^a → 1`, from Stirling.
* `wx`, `wy`: the exit weights from `(2a, a)` times `√(π a)`; their pointwise limits `½` and `1`
  and the uniform bound `√π`.
-/

namespace NormalNumbers.CollatzMirror.BinomialLocal

open Finset Filter Topology Real

/-- The stopped lattice walk, for an abstract function obeying the step rule. -/
theorem exit_formula_of_step (F : ℕ → ℕ → ℂ)
    (hF : ∀ x y, F (x + 1) (y + 1) = (1 / 2 : ℂ) * F x (y + 1) + (1 / 2 : ℂ) * F x y)
    (x y : ℕ) (hy : 1 ≤ y) :
    F x y
      = ∑ x' ∈ Finset.range x, ((x - x' - 1).choose (y - 1) : ℂ) / 2 ^ (x - x') * F x' 0
        + ∑ y' ∈ Finset.Icc 1 y, (x.choose (y - y') : ℂ) / 2 ^ x * F 0 y' := by
  induction x generalizing y with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, div_one]
    rw [Finset.sum_eq_single y]
    · simp
    · intro b hb hne
      rw [Nat.choose_eq_zero_of_lt (by simp at hb; omega)]; simp
    · intro h; simp at h; omega
  | succ x ih =>
    obtain ⟨k, rfl⟩ : ∃ k, y = k + 1 := ⟨y - 1, by omega⟩
    rcases k with _ | k
    · -- `y = 1`
      have h1 : ∑ x' ∈ Finset.range x, (1 : ℂ) / 2 ^ (x + 1 - x') * F x' 0
          = (1 / 2 : ℂ) * ∑ x' ∈ Finset.range x, (1 : ℂ) / 2 ^ (x - x') * F x' 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x' hx' => ?_
        have : x + 1 - x' = (x - x') + 1 := by simp at hx'; omega
        rw [this, pow_succ]; field_simp
      rw [hF, ih (0 + 1) le_rfl, Finset.sum_range_succ]
      simp only [zero_add, Finset.Icc_self, Finset.sum_singleton, Nat.sub_self,
        Nat.choose_zero_right, Nat.cast_one]
      rw [show x + 1 - x = 1 by omega, h1]
      ring
    · -- `y = k + 2`
      have h1 : ∑ x' ∈ Finset.range (x + 1),
            ((x + 1 - x' - 1).choose (k + 1 + 1 - 1) : ℂ) / 2 ^ (x + 1 - x') * F x' 0
          = (1 / 2 : ℂ) * ∑ x' ∈ Finset.range x,
              ((x - x' - 1).choose (k + 1 + 1 - 1) : ℂ) / 2 ^ (x - x') * F x' 0
            + (1 / 2 : ℂ) * ∑ x' ∈ Finset.range x,
              ((x - x' - 1).choose (k + 1 - 1) : ℂ) / 2 ^ (x - x') * F x' 0 := by
        rw [Finset.sum_range_succ, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        have h0 : ((x + 1 - x - 1).choose (k + 1 + 1 - 1) : ℂ) = 0 := by
          rw [show x + 1 - x - 1 = 0 by omega]; simp
        rw [h0, zero_div, zero_mul, add_zero]
        refine Finset.sum_congr rfl fun x' hx' => ?_
        obtain ⟨d, rfl⟩ : ∃ d, x = x' + d + 1 := ⟨x - x' - 1, by simp at hx'; omega⟩
        have e1 : x' + d + 1 + 1 - x' - 1 = d + 1 := by omega
        have e2 : x' + d + 1 + 1 - x' = d + 1 + 1 := by omega
        have e3 : x' + d + 1 - x' - 1 = d := by omega
        have e4 : x' + d + 1 - x' = d + 1 := by omega
        rw [e1, e2, e3, e4, show k + 1 + 1 - 1 = k + 1 by omega, show k + 1 - 1 = k by omega,
          Nat.choose_succ_succ']
        push_cast
        field_simp
        ring
      have hs : ∑ y' ∈ Finset.Icc 1 (k + 1),
            ((x + 1).choose (k + 1 + 1 - y') : ℂ) / 2 ^ (x + 1) * F 0 y'
          = ∑ y' ∈ Finset.Icc 1 (k + 1),
            ((1 / 2 : ℂ) * ((x.choose (k + 1 + 1 - y') : ℂ) / 2 ^ x * F 0 y')
              + (1 / 2 : ℂ) * ((x.choose (k + 1 - y') : ℂ) / 2 ^ x * F 0 y')) := by
        refine Finset.sum_congr rfl fun y' hy' => ?_
        obtain ⟨j, hj⟩ : ∃ j, k + 1 = y' + j := ⟨k + 1 - y', by simp at hy'; omega⟩
        rw [show k + 1 + 1 - y' = j + 1 by omega, show k + 1 - y' = j by omega,
          Nat.choose_succ_succ']
        push_cast
        field_simp
        ring
      rw [hF, ih (k + 1 + 1) (by omega), ih (k + 1) (by omega), h1,
        Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1 + 1),
        Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1 + 1), hs, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]
      simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, pow_succ]
      field_simp
      ring

theorem centralBinom_sq_mul_le (m : ℕ) : m.centralBinom ^ 2 * (2 * m + 1) ≤ 16 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := Nat.succ_mul_centralBinom_succ m
    have hpos : 0 < (m + 1) ^ 2 := by positivity
    refine Nat.le_of_mul_le_mul_left ?_ hpos
    have hq : 4 * ((2 * m + 1) * (2 * m + 3)) ≤ (m + 1) ^ 2 * 16 := by nlinarith
    calc (m + 1) ^ 2 * ((m + 1).centralBinom ^ 2 * (2 * (m + 1) + 1))
        = ((m + 1) * (m + 1).centralBinom) ^ 2 * (2 * m + 3) := by ring
      _ = 4 * ((2 * m + 1) * (2 * m + 3)) * (m.centralBinom ^ 2 * (2 * m + 1)) := by
          rw [h]; ring
      _ ≤ 4 * ((2 * m + 1) * (2 * m + 3)) * 16 ^ m := Nat.mul_le_mul_left _ ih
      _ ≤ (m + 1) ^ 2 * 16 * 16 ^ m := Nat.mul_le_mul_right _ hq
      _ = (m + 1) ^ 2 * 16 ^ (m + 1) := by ring

theorem choose_sq_mul_le (n k : ℕ) : n.choose k ^ 2 * (n + 1) ≤ 4 ^ n := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · calc (2 * m).choose k ^ 2 * (2 * m + 1) ≤ m.centralBinom ^ 2 * (2 * m + 1) := by
          gcongr; exact Nat.choose_le_centralBinom k m
      _ ≤ 16 ^ m := centralBinom_sq_mul_le m
      _ = 4 ^ (2 * m) := by rw [pow_mul]; norm_num
  · have h1 : (2 * m + 1).choose k ≤ (2 * m + 1).choose m := by
      have := Nat.choose_le_middle k (2 * m + 1)
      rwa [show (2 * m + 1) / 2 = m by omega] at this
    have h2 : (m + 1).centralBinom = 2 * (2 * m + 1).choose m := by
      rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (m + 1) = 2 * m + 1 + 1 by ring,
        Nat.choose_succ_succ', Nat.choose_symm_half]; ring
    have h3 := centralBinom_sq_mul_le (m + 1)
    rw [h2] at h3
    have h4 : (2 * m + 1).choose k ^ 2 ≤ (2 * m + 1).choose m ^ 2 := Nat.pow_le_pow_left h1 2
    have : 4 * ((2 * m + 1).choose k ^ 2 * (2 * m + 1 + 1)) ≤ 4 * 4 ^ (2 * m + 1) := by
      calc 4 * ((2 * m + 1).choose k ^ 2 * (2 * m + 1 + 1))
          ≤ (2 * (2 * m + 1).choose m) ^ 2 * (2 * (m + 1) + 1) := by nlinarith
        _ ≤ 16 ^ (m + 1) := h3
        _ = 4 * 4 ^ (2 * m + 1) := by rw [pow_succ, pow_succ, pow_mul]; norm_num; ring
    omega

theorem choose_div_two_pow_le (n k : ℕ) : (n.choose k : ℝ) / 2 ^ n ≤ 1 / √(n + 1) := by
  have hs : 0 < √((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  rw [le_div_iff₀ hs]
  refine (pow_le_one_iff_of_nonneg (by positivity) two_ne_zero).mp ?_
  rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm n 2, pow_mul]
  rw [div_mul_eq_mul_div, div_le_one (by positivity)]
  have := choose_sq_mul_le n k
  norm_num
  exact_mod_cast this

theorem tendsto_sqrt_mul_centralBinom :
    Tendsto (fun a : ℕ => √(π * a) * ((2 * a).choose a : ℝ) / 2 ^ (2 * a)) atTop (𝓝 1) := by
  have hs := Stirling.tendsto_stirlingSeq_sqrt_pi
  have h2 : Tendsto (fun a : ℕ => Stirling.stirlingSeq (2 * a)) atTop (𝓝 √π) :=
    hs.comp (tendsto_id.const_mul_atTop' two_pos)
  have hπ : (√π) ^ 2 ≠ 0 := by positivity
  have hlim := (tendsto_const_nhds (x := √π)).mul (h2.div (hs.pow 2) hπ)
  have : √π * (√π / √π ^ 2) = 1 := by
    rw [Real.sq_sqrt Real.pi_pos.le, ← mul_div_assoc, Real.mul_self_sqrt Real.pi_pos.le,
      div_self Real.pi_pos.ne']
  rw [this] at hlim
  refine hlim.congr' (eventually_atTop.mpr ⟨1, fun a ha => ?_⟩)
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  show √π * (Stirling.stirlingSeq (2 * a) / Stirling.stirlingSeq a ^ 2) = _
  simp only [Stirling.stirlingSeq]
  rw [Nat.cast_choose ℝ (by omega : a ≤ 2 * a), show 2 * a - a = a by omega]
  push_cast
  rw [Real.sqrt_mul Real.pi_pos.le, show (2 : ℝ) * (2 * a) = 2 ^ 2 * a by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  simp only [div_pow, mul_pow]
  rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * a), ← pow_mul]
  have hsa : 0 < √(a : ℝ) := Real.sqrt_pos.mpr ha'
  have hsa2 : √(a : ℝ) ^ 2 = a := Real.sq_sqrt ha'.le
  have he : (0 : ℝ) < rexp 1 := Real.exp_pos 1
  field_simp
  ring_nf
  rw [hsa2]
  ring

theorem tendsto_add_div_add (p q : ℝ) :
    Tendsto (fun a : ℕ => ((a : ℝ) + p) / (a + q)) atTop (𝓝 1) := by
  have h : Tendsto (fun a : ℕ => (a : ℝ) + q) atTop atTop :=
    tendsto_atTop_add_const_right _ q tendsto_natCast_atTop_atTop
  have h2 := (h.inv_tendsto_atTop.const_mul (p - q)).const_add 1
  rw [mul_zero, add_zero] at h2
  refine h2.congr' ?_
  filter_upwards [h.eventually_gt_atTop 0] with a ha
  simp only [Pi.inv_apply]
  field_simp
  ring

/-- The weight of the exit at `(0, j)` from `(2a, a)`, times `√(π a)`. -/
noncomputable def wy (a j : ℕ) : ℝ := √(π * a) * ((2 * a).choose (a - j) : ℝ) / 2 ^ (2 * a)

/-- The weight of the exit at `(j, 0)` from `(2a, a)`, times `√(π a)`. -/
noncomputable def wx (a j : ℕ) : ℝ :=
  √(π * a) * ((2 * a - j - 1).choose (a - 1) : ℝ) / 2 ^ (2 * a - j)

theorem tendsto_wy (j : ℕ) : Tendsto (fun a => wy a j) atTop (𝓝 1) := by
  induction j with
  | zero => simpa [wy] using tendsto_sqrt_mul_centralBinom
  | succ j ih =>
    have hr := tendsto_add_div_add (-(j : ℝ)) (j + 1)
    have := ih.mul hr
    rw [mul_one] at this
    refine this.congr' (eventually_atTop.mpr ⟨j + 1, fun a ha => ?_⟩)
    obtain ⟨b, rfl⟩ : ∃ b, a = b + j + 1 := ⟨a - j - 1, by omega⟩
    have hc := Nat.choose_succ_right_eq (2 * (b + j + 1)) b
    rw [show 2 * (b + j + 1) - b = b + 2 * j + 2 by omega] at hc
    simp only [wy]
    rw [show b + j + 1 - (j + 1) = b by omega, show b + j + 1 - j = b + 1 by omega]
    have hc' : ((2 * (b + j + 1)).choose (b + 1) : ℝ) * (b + 1)
        = ((2 * (b + j + 1)).choose b : ℝ) * (b + 2 * j + 2) := by exact_mod_cast hc
    have hpos : (0 : ℝ) < b + j + 1 + (j + 1) := by positivity
    push_cast
    field_simp
    rw [show ((b : ℝ) + j + 1 + -j) = b + 1 by ring, hc']
    ring

theorem tendsto_wx (j : ℕ) : Tendsto (fun a => wx a j) atTop (𝓝 (1 / 2)) := by
  induction j with
  | zero =>
    have := tendsto_sqrt_mul_centralBinom.mul_const (1 / 2 : ℝ)
    rw [one_mul] at this
    refine this.congr' (eventually_atTop.mpr ⟨1, fun a ha => ?_⟩)
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    simp only [wx]
    rw [show 2 * (b + 1) - 0 - 1 = 2 * b + 1 by omega, show b + 1 - 1 = b by omega,
      show 2 * (b + 1) - 0 = 2 * (b + 1) by omega,
      show 2 * (b + 1) = 2 * b + 1 + 1 by ring, Nat.choose_succ_succ', Nat.choose_symm_half]
    push_cast
    ring
  | succ j ih =>
    have hr := tendsto_add_div_add (-(j : ℝ)) (-((j : ℝ) + 1) / 2)
    have := ih.mul hr
    rw [mul_one] at this
    refine this.congr' (eventually_atTop.mpr ⟨j + 2, fun a ha => ?_⟩)
    obtain ⟨b, rfl⟩ : ∃ b, a = b + j + 2 := ⟨a - j - 2, by omega⟩
    have hc := Nat.choose_mul_succ_eq (2 * b + j + 2) (b + j + 1)
    rw [show 2 * b + j + 2 + 1 - (b + j + 1) = b + 2 by omega] at hc
    simp only [wx]
    rw [show 2 * (b + j + 2) - (j + 1) - 1 = 2 * b + j + 2 by omega,
      show 2 * (b + j + 2) - j - 1 = 2 * b + j + 2 + 1 by omega,
      show 2 * (b + j + 2) - (j + 1) = 2 * b + j + 3 by omega,
      show 2 * (b + j + 2) - j = 2 * b + j + 3 + 1 by omega,
      show b + j + 2 - 1 = b + j + 1 by omega]
    have hc' : ((2 * b + j + 2).choose (b + j + 1) : ℝ) * (2 * b + j + 2 + 1)
        = ((2 * b + j + 2 + 1).choose (b + j + 1) : ℝ) * (b + 2) := by exact_mod_cast hc
    have hpos : (0 : ℝ) < b + j + 2 + -((j : ℝ) + 1) / 2 := by
      have : (0 : ℝ) ≤ j := by positivity
      have : (0 : ℝ) ≤ b := by positivity
      linarith
    push_cast
    rw [pow_succ]
    field_simp
    have hd : (2 * ((b : ℝ) + j + 2) + -((j : ℝ) + 1)) ≠ 0 := by
      have : (0 : ℝ) ≤ j := by positivity
      have : (0 : ℝ) ≤ b := by positivity
      linarith
    rw [div_eq_iff hd]
    linear_combination -hc'

theorem wy_nonneg (a j : ℕ) : 0 ≤ wy a j := by unfold wy; positivity
theorem wx_nonneg (a j : ℕ) : 0 ≤ wx a j := by unfold wx; positivity

theorem wy_le (a j : ℕ) : wy a j ≤ √π := by
  unfold wy
  have h := choose_div_two_pow_le (2 * a) (a - j)
  have hs : 0 < √((2 * a : ℕ) + 1 : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hle : √(a : ℝ) ≤ √((2 * a : ℕ) + 1 : ℝ) := Real.sqrt_le_sqrt (by push_cast; linarith [(Nat.cast_nonneg a : (0:ℝ) ≤ a)])
  rw [Real.sqrt_mul Real.pi_pos.le]
  calc √π * √(a : ℝ) * ((2 * a).choose (a - j) : ℝ) / 2 ^ (2 * a)
      = √π * (√(a : ℝ) * ((2 * a).choose (a - j) / 2 ^ (2 * a))) := by ring
    _ ≤ √π * (√((2 * a : ℕ) + 1 : ℝ) * (1 / √((2 * a : ℕ) + 1 : ℝ))) := by
        gcongr
    _ = √π := by field_simp

theorem wx_le (a j : ℕ) (hj : j < 2 * a) : wx a j ≤ √π := by
  unfold wx
  rcases Nat.lt_or_ge (2 * a - j - 1) (a - 1) with h | h
  · rw [Nat.choose_eq_zero_of_lt h]; simp
  · have hcd := choose_div_two_pow_le (2 * a - j - 1) (a - 1)
    rw [show 2 * a - j = (2 * a - j - 1) + 1 by omega]
    set n := 2 * a - j - 1 with hn
    have hna : (a : ℝ) ≤ n + 1 := by
      have : a ≤ n + 1 := by omega
      exact_mod_cast this
    have hs : 0 < √((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have hle : √(a : ℝ) ≤ √((n : ℝ) + 1) := Real.sqrt_le_sqrt hna
    rw [Real.sqrt_mul Real.pi_pos.le]
    calc √π * √(a : ℝ) * (n.choose (a - 1) : ℝ) / 2 ^ (n + 1)
        = √π * (√(a : ℝ) * ((n.choose (a - 1) : ℝ) / 2 ^ n)) / 2 := by rw [pow_succ]; ring
      _ ≤ √π * (√((n : ℝ) + 1) * (1 / √((n : ℝ) + 1))) / 2 := by gcongr
      _ = √π / 2 := by field_simp
      _ ≤ √π := by linarith [Real.sqrt_nonneg π]

theorem sum_Icc_one_eq_sum_range {M : Type*} [AddCommMonoid M] (h : ℕ → M) (a : ℕ) :
    ∑ y ∈ Finset.Icc 1 a, h y = ∑ j ∈ Finset.range a, h (j + 1) := by
  induction a with
  | zero => simp
  | succ a ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

end NormalNumbers.CollatzMirror.BinomialLocal
