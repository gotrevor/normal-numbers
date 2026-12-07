/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib

/-!
# The small root of `X^d - 4X + 2`

Read `../../../MAZE.md` (row "Trinomial family: every word in the small root").

`small_branch`: for
`d ≥ 8` there is `z ∈ [1, 2]` with `z^d ≤ 2` and `z^d = 2^(d+1) (z - 1)`, i.e. `x = z/2` is a root
of `X^d - 4X + 2`.  `degree_digits`: `⌊2^(2d+3) x⌋ = 2^(2d+2) + 2^(d+1) + d`.
-/

namespace NormalNumbers.SqrtTwoRoutes.TrinomialDegreeDigits

private theorem geom_bound (y : ℝ) (hy : 0 ≤ y) (d : ℕ) :
    (1+y)^d*(1-d*y) ≤ 1 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, Nat.cast_succ, mul_assoc]
    apply le_trans (mul_le_mul_of_nonneg_left _ (by positivity)) ih
    nlinarith [mul_nonneg (by positivity : 0 ≤ (d:ℝ)+1) (sq_nonneg y)]

private theorem degree_bound (d : ℕ) (hd : 8 ≤ d) : 4*d*(d+1) ≤ 2^(d+1) := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ d hd ih =>
    rw [pow_succ]
    nlinarith

private theorem small_root (d : ℕ) (hd : 8 ≤ d) (t : ℝ) (ht : 0 < t)
    (hdt : 4*d*(d+1)*t ≤ 1) :
    ∃ y : ℝ, t+d*t^2 ≤ y ∧ y < t+(d+1)*t^2 ∧ y=t*(1+y)^d := by
  let L : ℝ := t+d*t^2
  let U : ℝ := t+(d+1)*t^2
  let u : ℝ := (d+1)*t
  have hdu : 4*(d:ℝ)*u ≤ 1 := by dsimp [u]; linarith only [hdt]
  have hd' : (8:ℝ) ≤ d := by exact_mod_cast hd
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hu1 : u ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hd') hu]
  have hcap : (d:ℝ)*(1+u)^2 < d+1 := by
    have h := mul_nonneg (mul_nonneg (Nat.cast_nonneg d) hu) (sub_nonneg.mpr hu1)
    nlinarith
  have huform : U = t*(1+u) := by dsimp [U,u]; ring
  have hU : 0 < U := by dsimp [U]; positivity
  have hstrict : t < U*(1-d*U) := by
    have h := mul_lt_mul_of_pos_left hcap (sq_pos_of_pos ht)
    rw [huform]
    dsimp [u] at *
    nlinarith only [h]
  have hpos : 0 < 1-d*U := by by_contra! h; linarith [mul_nonpos_of_nonneg_of_nonpos hU.le h]
  have upper : t*(1+U)^d < U := by
    apply lt_of_mul_lt_mul_right (a := 1-d*U) _ hpos.le
    calc t*(1+U)^d*(1-d*U) ≤ t*1 := by
           rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (geom_bound U hU.le d) ht.le
         _ < _ := by linarith
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have lower : L ≤ t*(1+L)^d := by
    have h := mul_le_mul_of_nonneg_left (one_add_mul_le_pow (by linarith : -2 ≤ L) d) ht.le
    dsimp [L] at *
    nlinarith [mul_nonneg (sq_nonneg (d:ℝ)) (pow_nonneg ht.le 3)]
  have hLU : L ≤ U := by dsimp [L,U]; nlinarith [sq_nonneg t]
  let f := fun y : ℝ => y-t*(1+y)^d
  obtain ⟨y,hy,he⟩ := intermediate_value_Icc hLU
    (show Continuous f by dsimp [f]; fun_prop).continuousOn
    (show (0:ℝ) ∈ Set.Icc (f L) (f U) by exact ⟨sub_nonpos.mpr lower,sub_nonneg.mpr upper.le⟩)
  have hy' : y=t*(1+y)^d := sub_eq_zero.mp he
  exact ⟨y,hy.1,lt_of_le_of_ne hy.2 (by rintro rfl; linarith),hy'⟩

/-- Normalize the distinguished root as z=2x.  Its d-th power is at most two. -/
theorem small_branch (d : ℕ) (hd : 8≤d) :
    ∃ z : ℝ, 1≤z ∧ z≤2 ∧ z^d≤2 ∧ z^d=2^(d+1)*(z-1) := by
  let D : ℝ := 2^(d+1)
  have hD : 0<D := by dsimp [D]; positivity
  have hb : 4*(d:ℝ)*(d+1) ≤ D := by dsimp [D]; exact_mod_cast degree_bound d hd
  have hd' : (8:ℝ)≤d := by exact_mod_cast hd
  have hdD : (d:ℝ)+1≤D := by nlinarith
  obtain ⟨y,hl,hu,he⟩ := small_root d hd (1/D) (by positivity)
    (by rw [mul_one_div,div_le_one hD]; exact hb)
  have he' : D*y=(1+y)^d := by
    calc D*y = D*(1/D*(1+y)^d) := congrArg (D*·) he
         _ = _ := by field_simp
  have hlo : 0≤y := hl.trans' (by positivity)
  have hu' : D*y≤2 := by
    field_simp [hD.ne'] at hu
    by_contra! h
    nlinarith [mul_pos hD (sub_pos.mpr h)]
  refine ⟨1+y,by linarith,?_,he' ▸ hu',by dsimp [D] at he'; linarith⟩
  by_contra! h; nlinarith [mul_pos hD (show 0<y-1 by linarith)]

/-- A root of the fixed-coefficient trinomial copies the entire binary representation
of its exponent in its fractional expansion. The last copied bit is bit 2d+3
after the binary point (one-based). -/
theorem degree_digits (d : ℕ) (hd : 8 ≤ d) :
    ∃ x : ℝ, x^d-4*x+2=0 ∧
      ⌊(2:ℝ)^(2*d+3)*x⌋ = ((2:ℤ)^(2*d+2)+2^(d+1)+d) := by
  let D : ℝ := 2^(d+1)
  have hD : 0 < D := by dsimp [D]; positivity
  have hb : 4*(d:ℝ)*(d+1) ≤ D := by dsimp [D]; exact_mod_cast degree_bound d hd
  obtain ⟨y,hlo,hhi,he⟩ := small_root d hd (1/D) (by positivity)
    (by rw [mul_one_div, div_le_one hD]; exact hb)
  have hp : (2:ℝ)^(2*d+2) = D^2 := by
    dsimp [D]; rw [←pow_mul]; congr 1; omega
  have hp' : (2:ℝ)^(2*d+3) = 2*D^2 := by rw [pow_succ, hp, mul_comm]
  have he' : D*y = (1+y)^d := by
    calc D*y = D*(1/D*(1+y)^d) := congrArg (D*·) he
         _ = _ := by field_simp
  refine ⟨(1+y)/2, ?_, ?_⟩
  · rw [div_pow, ←he']
    dsimp [D]; rw [pow_succ]
    field_simp
    ring
  · rw [Int.floor_eq_iff]
    push_cast
    rw [hp,hp']
    change D^2+D+d ≤ _ ∧ _ < D^2+D+d+1
    field_simp [hD.ne'] at hlo hhi
    constructor <;> nlinarith
end NormalNumbers.SqrtTwoRoutes.TrinomialDegreeDigits
