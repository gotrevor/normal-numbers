/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RoughHeads
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Exact averages over the base of the pair statistics

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", off-resonance sieve).

`triangle w x = max (w - ‖x‖) 0` on the circle (the overlap of two arcs of width `w ≤ 1/2`).
* `triangle_mean`: `∫₀¹ triangle w = w²`.
* `layer_mean`: for ANY selected set of ordered pairs `(S, T)`, the pair sum at the next-digit shift
  averaged over the base `θ` is exactly its uniform value (each nonzero integer difference times `θ`
  is uniform).
* `variance_mean`: the triangular pair statistic averages to `2^r w (1 - w)` over the base.

**POSITIVE (kernel), exact.**  The benchmark for `VarianceLedger` and the support layers: at the
fixed quadratic angle the excess over this average is the open quantity.
-/

namespace NormalNumbers.SqrtTwoRoutes.BaseMean
open Finset MeasureTheory

/-- Overlap of two circular arcs of common width w ≤ 1/2. -/
noncomputable def triangle (w x : ℝ) := max (w - ‖(x : UnitAddCircle)‖) 0

theorem triangle_cont (w : ℝ) : Continuous (triangle w) := by
  exact (continuous_const.sub (AddCircle.continuous_mk' (1:ℝ)).norm).max continuous_const

theorem triangle_per (w : ℝ) : Function.Periodic (triangle w) 1 := by
  intro x; unfold triangle; rw [AddCircle.coe_add_period]

theorem triangle_mean {w : ℝ} (h0 : 0 ≤ w) (hh : w ≤ 1/2) :
    (∫ t in (0:ℝ)..1, triangle w t) = w^2 := by
  let a : ℝ := 1/2
  have hc (u v : ℝ) : IntervalIntegrable (triangle w) volume u v :=
    (triangle_cont w).intervalIntegrable _ _
  have hn (x : ℝ) (hx : -a ≤ x ∧ x ≤ a) : ‖(x:UnitAddCircle)‖ = |x| :=
    (AddCircle.norm_coe_eq_abs_iff 1 (by norm_num : (1:ℝ) ≠ 0)).mpr
      (by norm_num; exact abs_le.mpr hx)
  have left : (∫ t in -a..-w, triangle w t) = 0 := by
    calc _ = ∫ _t in -a..-w, (0:ℝ) := by
           apply intervalIntegral.integral_congr; intro t ht
           rw [Set.uIcc_of_le (by dsimp [a]; linarith)] at ht
           obtain ⟨l,u⟩ := ht
           rw [triangle,hn _ ⟨l,by dsimp [a]; linarith⟩,abs_of_nonpos (by linarith),
             max_eq_right (by linarith)]
         _ = 0 := by simp
  have right : (∫ t in w..a, triangle w t) = 0 := by
    calc _ = ∫ _t in w..a, (0:ℝ) := by
           apply intervalIntegral.integral_congr; intro t ht
           rw [Set.uIcc_of_le hh] at ht
           obtain ⟨l,u⟩ := ht
           rw [triangle,hn _ ⟨by dsimp [a]; linarith,u⟩,abs_of_nonneg (by linarith),
             max_eq_right (by linarith)]
         _ = 0 := by simp
  have midL : (∫ t in -w..0, triangle w t) = ∫ t in -w..0, w+t := by
    apply intervalIntegral.integral_congr; intro t ht
    rw [Set.uIcc_of_le (by linarith)] at ht
    obtain ⟨l,u⟩ := ht
    rw [triangle,hn _ ⟨by dsimp [a]; linarith,by dsimp [a]; linarith⟩,abs_of_nonpos u,
      max_eq_left (by linarith)]; ring
  have midR : (∫ t in 0..w, triangle w t) = ∫ t in 0..w, w-t := by
    apply intervalIntegral.integral_congr; intro t ht
    rw [Set.uIcc_of_le h0] at ht
    obtain ⟨l,u⟩ := ht
    rw [triangle,hn _ ⟨by dsimp [a]; linarith,by dsimp [a]; linarith⟩,abs_of_nonneg l,
      max_eq_left (by linarith)]
  have hs := (triangle_per w).intervalIntegral_add_eq 0 (-a)
  simp only [zero_add] at hs
  rw [show -a+1=a by dsimp [a]; ring] at hs
  rw [hs,←intervalIntegral.integral_add_adjacent_intervals (hc ..) (hc ..) (b := -w),
      ←intervalIntegral.integral_add_adjacent_intervals (hc ..) (hc ..) (a := -w) (b := 0),
      ←intervalIntegral.integral_add_adjacent_intervals (hc ..) (hc ..) (a := 0) (b := w),
      left,right,midL,midR,
      intervalIntegral.integral_add (f := fun _ : ℝ => w) (g := fun t : ℝ => t)
        intervalIntegrable_const (continuous_id.intervalIntegrable ..),
      intervalIntegral.integral_sub (f := fun _ : ℝ => w) (g := fun t : ℝ => t)
        intervalIntegrable_const (continuous_id.intervalIntegrable ..)]
  simp [integral_id]; ring

private theorem mul_mean (f : ℝ → ℝ) (hc : Continuous f) (hp : Function.Periodic f 1)
    (k : ℤ) (hk : k ≠ 0) : (∫ t in (0:ℝ)..1, f ((k:ℝ)*t)) = ∫ t in (0:ℝ)..1, f t := by
  have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast hk
  have h := hp.intervalIntegral_add_zsmul_eq k 0 (fun a b => hc.intervalIntegrable a b)
  rw [intervalIntegral.integral_comp_mul_left f hk']
  simp only [mul_zero,mul_one]
  simp only [zsmul_eq_mul,zero_add,mul_one] at h
  rw [h,smul_eq_mul,←mul_assoc,inv_mul_cancel₀ hk',one_mul]

/-- At the next shift, every selected layer of ordered pairs has exactly zero raw centered
covariance after averaging the base. The base of the exponentials is the integration variable. -/
theorem layer_mean (r : ℕ) (L : Finset (Finset ℕ × Finset ℕ))
    (hL : ∀ p ∈ L, p.1 ⊆ range r) {w : ℝ} (h0 : 0 ≤ w) (hh : w ≤ 1/2) :
    (∫ θ in (0:ℝ)..1, ∑ p ∈ L, (triangle w ((((4^r:ℕ):ℝ) - PrimeAvgDecay.Fv p.1 +
      PrimeAvgDecay.Fv p.2)*θ) - w^2)) = 0 := by
  rw [intervalIntegral.integral_finsetSum (fun p _ => by
    exact (((triangle_cont w).comp (continuous_const.mul continuous_id)).sub
      continuous_const).intervalIntegrable _ _)]
  apply sum_eq_zero
  intro p hp
  let k : ℤ := (4^r:ℕ) - (PrimeAvgDecay.Fv p.1:ℤ) + (PrimeAvgDecay.Fv p.2:ℤ)
  have hlo := RoughHeads.Fv_low_lt p.1 r (fun j hj => mem_range.mp (hL p hp hj))
  have hfn : PrimeAvgDecay.Fv p.1 < (4^r:ℕ) := by omega
  have hz : (PrimeAvgDecay.Fv p.1:ℤ) < ((4^r:ℕ):ℤ) := Int.ofNat_lt.mpr hfn
  have hk : k ≠ 0 := ne_of_gt (add_pos_of_pos_of_nonneg (sub_pos.mpr hz) (Int.natCast_nonneg _))
  have he : (k:ℝ) = ((4^r:ℕ):ℝ) - PrimeAvgDecay.Fv p.1 + PrimeAvgDecay.Fv p.2 := by
    dsimp [k]; push_cast; ring
  rw [←he, intervalIntegral.integral_sub (f := fun t : ℝ => triangle w ((k:ℝ)*t))
      (g := fun _ => w^2)
      (((triangle_cont w).comp (continuous_const.mul continuous_id)).intervalIntegrable ..)
      intervalIntegrable_const,
    mul_mean _ (triangle_cont w) (triangle_per w) k hk, triangle_mean h0 hh]
  simp

/-- The integrated triangular pair statistic of the actual subset family has the independent
binomial benchmark, when the base is averaged uniformly over the circle. -/
theorem variance_mean (r : ℕ) {w : ℝ} (h0 : 0 ≤ w) (hh : w ≤ 1/2) :
    let X := (range r).powerset
    (∫ θ in (0:ℝ)..1, ∑ S ∈ X, ∑ T ∈ X,
      (triangle w (((PrimeAvgDecay.Fv S:ℝ)-PrimeAvgDecay.Fv T)*θ) - w^2)) =
      2^r*w*(1-w) := by
  let X := (range r).powerset
  change (∫ θ in (0:ℝ)..1, ∑ S ∈ X, ∑ T ∈ X, _) = _
  have cont (S T : Finset ℕ) : Continuous (fun θ : ℝ =>
      triangle w (((PrimeAvgDecay.Fv S:ℝ)-PrimeAvgDecay.Fv T)*θ)-w^2) :=
    ((triangle_cont w).comp (continuous_const.mul continuous_id)).sub continuous_const
  rw [intervalIntegral.integral_finsetSum
    (fun S _ => (continuous_finsetSum _ (fun T _ => cont S T)).intervalIntegrable ..)]
  have single (S T : Finset ℕ) : (∫ θ in (0:ℝ)..1,
      (triangle w (((PrimeAvgDecay.Fv S:ℝ)-PrimeAvgDecay.Fv T)*θ) - w^2)) =
      if S=T then w-w^2 else 0 := by
    by_cases he : S=T
    · subst T; simp [triangle,max_eq_left h0]
    · rw [if_neg he]
      let k : ℤ := (PrimeAvgDecay.Fv S:ℤ)-PrimeAvgDecay.Fv T
      have hf := RoughHeads.Fv_injective.ne he
      have hk : k ≠ 0 := by dsimp [k]; omega
      have heq : (k:ℝ) = (PrimeAvgDecay.Fv S:ℝ)-PrimeAvgDecay.Fv T := by simp [k]
      rw [←heq,intervalIntegral.integral_sub (f := fun t : ℝ => triangle w ((k:ℝ)*t))
          (g := fun _ => w^2)
          (((triangle_cont w).comp (continuous_const.mul continuous_id)).intervalIntegrable ..)
          intervalIntegrable_const,
        mul_mean _ (triangle_cont w) (triangle_per w) k hk, triangle_mean h0 hh]; simp
  have each (S) (hS : S ∈ X) : (∫ θ in (0:ℝ)..1, ∑ T ∈ X,
       (triangle w (((PrimeAvgDecay.Fv S:ℝ)-PrimeAvgDecay.Fv T)*θ)-w^2)) = w-w^2 := by
    rw [intervalIntegral.integral_finsetSum (fun T _ => (cont S T).intervalIntegrable ..)]
    simp_rw [single]
    simp [hS]
  rw [sum_congr rfl each]
  simp [X]; ring

end NormalNumbers.SqrtTwoRoutes.BaseMean
