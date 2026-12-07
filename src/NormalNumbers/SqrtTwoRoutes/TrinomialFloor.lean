/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib

/-!
# The floor bridge for the small root of `X^d - 4X + 2`

Read `../../../MAZE.md` (row "Trinomial family: every word in the small root").

With `D = 2^(d+1)` and
a root `z ∈ [1, 2]` of `z^d = D (z - 1)`, `z^d ≤ 2`: `block_residue`,
`⌊D^(r+1) z⌋ ≡ binom(d (r+1), r) / (r+1) (mod D)` once
`(1 + (r+2) d)^(r+2) 2^(r+3) < D`, which `eventually_size` supplies for all large `d`.  Finite
binomial recursion only: no infinite series and no general Lagrange inversion.
-/
namespace NormalNumbers.SqrtTwoRoutes.TrinomialFloor
open Finset

/-- The coefficients of the root raised to the a-th power. -/
def coeff (d : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | r+1, a => ∑ i ∈ range a, coeff d r (d+i)

/-- Finite Raney coefficient formula, obtained from Pascal by two inductions. -/
theorem coeff_closed (d : ℕ) (hd : 1≤d) (r a : ℕ) :
    (r+1)*coeff d (r+1) a = a*(d*(r+1)+a-1).choose r := by
  induction r generalizing a with
  | zero => simp [coeff]
  | succ r outer =>
    induction a with
    | zero => simp [coeff]
    | succ a inner =>
      let M := d*(r+2)+a-1
      have hM : M+1=d*(r+2)+a := by
        dsimp [M]
        have : 0<d*(r+2) := by positivity
        omega
      have hMr : r≤M := by dsimp [M]; nlinarith [Nat.sub_add_cancel (by nlinarith : 1≤d*(r+2)+a)]
      have hr := outer (d+a)
      have harg : d*(r+1)+(d+a)-1=M := by dsimp [M]; congr 1; ring
      rw [harg] at hr
      change (r+2)*coeff d (r+2) a=a*M.choose (r+1) at inner
      have hrec : coeff d (r+2) (a+1)=coeff d (r+2) a+coeff d (r+1) (d+a) :=
        sum_range_succ _ _
      change (r+2)*coeff d (r+2) (a+1) = (a+1)*(d*(r+2)+(a+1)-1).choose (r+1)
      rw [show d*(r+2)+(a+1)-1=M+1 by omega, Nat.choose_succ_succ', hrec, Nat.mul_add, inner]
      have hbin := Nat.choose_succ_right_eq M r
      have hsub := Nat.sub_add_cancel hMr
      have hmul : (r+1)*((r+2)*coeff d (r+1) (d+a)) =
          (r+1)*((a+1)*M.choose r + M.choose (r+1)) := by
        calc _ = (r+2)*((r+1)*coeff d (r+1) (d+a)) := by ring
             _ = _ := by
               rw [hr]
               nlinarith only [hbin, congrArg (· * M.choose r) hM,
                 congrArg (· * M.choose r) hsub]
      have heq := Nat.eq_of_mul_eq_mul_left (by omega : 0<r+1) hmul
      nlinarith only [heq]

/-- An integer truncation, scaled by D^r. -/
def packed (d D : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | r+1, a => D^(r+1) + ∑ i ∈ range a, packed d D r (d+i)

theorem prefix_step (d D r a : ℕ) :
    packed d D (r+1) a = D*packed d D r a + coeff d (r+1) a := by
  induction r generalizing a with
  | zero => simp [packed,coeff]
  | succ r ih =>
    simp only [packed,coeff]
    conv_lhs => enter [2,2,i]; rw [show D^(r+1) + ∑ k ∈ range (d+i), packed d D r (d+k)
      = packed d D (r+1) (d+i) from rfl, ih]
    rw [sum_add_distrib, ←mul_sum, mul_add, pow_succ (n := r+1)]
    simp only [coeff]
    ring

private theorem balance {D z : ℝ} {d : ℕ} (hz : z^d=D*(z-1)) (a : ℕ) :
    D*(z^a-1) = ∑ i ∈ range a, z^(d+i) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [sum_range_succ, ←ih, pow_add z d a, hz, pow_succ]
    ring

private def error (d D r a : ℕ) (z : ℝ) : ℝ := (D:ℝ)^r*z^a-packed d D r a

private theorem error_step {D d : ℕ} {z : ℝ} (hz : z^d=D*(z-1)) (r a : ℕ) :
    error d D (r+1) a z = ∑ i ∈ range a, error d D r (d+i) z := by
  simp only [error, packed, Nat.cast_add, Nat.cast_sum, sum_sub_distrib,
    ←mul_sum, ←balance hz, pow_succ]
  push_cast
  ring

/-- A fully finite truncation inequality, uniform over the allowed roots. -/
theorem remainder {D d : ℕ} {z : ℝ} (hz : z^d=D*(z-1)) (hz1 : 1≤z) (r a : ℕ) :
    0 ≤ (D:ℝ)^r*z^a-packed d D r a ∧
    (D:ℝ)*((D:ℝ)^r*z^a-packed d D r a) ≤
      ((a+(r+1)*d : ℕ):ℝ)^(r+1)*z^(a+(r+1)*d) := by
  change 0 ≤ error d D r a z ∧ _ * error d D r a z ≤ _
  induction r generalizing a with
  | zero =>
    simp only [error,packed,pow_zero,one_mul,Nat.cast_one]
    constructor
    · exact sub_nonneg.mpr (one_le_pow₀ hz1)
    · rw [balance hz]
      simp only [Nat.zero_add,Nat.one_mul,pow_one]
      calc ∑ i ∈ range a, z^(d+i) ≤ ∑ _i ∈ range a, z^(a+d) := by
             exact sum_le_sum fun i hi => pow_le_pow_right₀ hz1 (by have := mem_range.mp hi; omega)
           _ ≤ _ := by simp; gcongr; exact le_add_of_nonneg_right (by positivity)
  | succ r ih =>
    rw [error_step hz]
    constructor
    · exact sum_nonneg fun i _ => (ih (d+i)).1
    · rw [mul_sum]
      let M := a+(r+1+1)*d
      have hiM (i : ℕ) (hi : i ∈ range a) : d+i+(r+1)*d ≤ M := by
        have := mem_range.mp hi
        dsimp [M]; nlinarith
      calc ∑ i ∈ range a, (D:ℝ)*error d D r (d+i) z
          ≤ ∑ _i ∈ range a, (M:ℝ)^(r+1)*z^M := by
            refine sum_le_sum fun i hi => (ih (d+i)).2.trans ?_
            exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hiM i hi) _)
              (pow_le_pow_right₀ hz1 (hiM i hi)) (by positivity) (by positivity)
        _ ≤ _ := by
          simp only [sum_const,card_range,nsmul_eq_mul]
          change _ ≤ (M:ℝ)^(r+1+1)*z^M
          rw [pow_succ (n := r+1),mul_comm ((M:ℝ)^(r+1)) (M:ℝ),mul_assoc]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast (Nat.le_add_right a ((r+1+1)*d))

/-- Finite extractability criterion at order r. -/
theorem floor_packed {D d : ℕ} {z : ℝ} (hz : z^d=D*(z-1)) (hz1 : 1≤z)
    (hz2 : z≤2) (hzd : z^d≤2) (r : ℕ)
    (hsize : (1+(r+1)*d)^(r+1)*2^(r+2)<D) :
    ⌊(D:ℝ)^r*z⌋₊ = packed d D r 1 := by
  obtain ⟨hl,hu⟩ := remainder hz hz1 r 1
  rw [pow_one] at hl hu
  have hm : z^(1+(r+1)*d) ≤ 2^(r+2) := by
    rw [pow_add,pow_one, Nat.mul_comm (r+1) d,pow_mul]
    calc z*(z^d)^(r+1) ≤ 2*2^(r+1) :=
           mul_le_mul hz2 (pow_le_pow_left₀ (by positivity) hzd _) (by positivity) (by norm_num)
         _ = _ := by ring
  have hlt : (D:ℝ)*((D:ℝ)^r*z-packed d D r 1)<D := calc
    _ ≤ _ := hu
    _ ≤ _ := mul_le_mul_of_nonneg_left hm (by positivity)
    _ < _ := by exact_mod_cast hsize
  apply Nat.floor_eq_iff (by positivity : 0 ≤ (D:ℝ)^r*z) |>.2
  refine ⟨by linarith,?_⟩
  by_contra! h
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) D)
    (show 0≤(D:ℝ)^r*z-packed d D r 1-1 by linarith)]

open Filter Topology in
theorem eventually_size (r : ℕ) :
    ∀ᶠ d : ℕ in atTop, (1+(r+1)*d)^(r+1)*2^(r+2)<2^(d+1) := by
  let A : ℝ := (r+2:ℕ)^(r+1)*(2:ℝ)^(r+2)
  have hA : 0 < A := by dsimp [A]; positivity
  have h := (tendsto_pow_const_div_const_pow_of_one_lt (r+1) (by norm_num : (1:ℝ)<2)).eventually
    (eventually_lt_nhds (show (0:ℝ)<1/A by positivity))
  filter_upwards [h, eventually_ge_atTop 1] with d hd hd1
  have hA' : (d:ℝ)^(r+1)*A < (2:ℝ)^d := by
    rw [div_lt_div_iff₀ (by positivity) hA] at hd
    linarith
  have hbase : 1+(r+1)*d ≤ (r+2)*d := by nlinarith
  calc (1+(r+1)*d)^(r+1)*2^(r+2) ≤ ((r+2)*d)^(r+1)*2^(r+2) := by gcongr
       _ < 2^d := by
         dsimp [A] at hA'
         push_cast at hA'
         exact_mod_cast (show (((r:ℝ)+2)*d)^(r+1)*2^(r+2)<2^d by
           rw [mul_pow]; linarith only [hA'])
       _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

/-- The r-th block of the unscaled root has the stated closed-form residue.
In the normalized coordinates z=2x, floor(D^r z) is floor(2D^r x). -/
theorem block_residue (d r : ℕ) (hd : 1≤d) {z : ℝ}
    (hz : z^d=(2^(d+1):ℕ)*(z-1)) (hz1 : 1≤z) (hz2 : z≤2) (hzd : z^d≤2)
    (hsize : (1+(r+2)*d)^(r+2)*2^(r+3)<2^(d+1)) :
    ⌊(2^(d+1):ℝ)^(r+1)*z⌋₊ % 2^(d+1) =
      (((d*(r+1)).choose r)/(r+1)) % 2^(d+1) := by
  let D : ℕ := 2^(d+1)
  have hx := floor_packed (D := D) hz hz1 hz2 hzd (r+1) hsize
  have hc := coeff_closed d hd r 1
  simp only [Nat.add_sub_cancel,Nat.one_mul] at hc
  have heq : (d*(r+1)).choose r / (r+1) = coeff d (r+1) 1 := by
    rw [←hc, Nat.mul_div_cancel_left _ (by omega)]
  rw [heq]
  have he : (D:ℝ)=(2:ℝ)^(d+1) := by dsimp [D]; push_cast; rfl
  change ⌊(2^(d+1):ℝ)^(r+1)*z⌋₊ % D = _ % D
  rw [←he, hx, prefix_step, Nat.mul_add_mod_self_left]

end NormalNumbers.SqrtTwoRoutes.TrinomialFloor
