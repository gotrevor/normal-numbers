/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.LnTwoRoutes.Strip.LogPrimeStrip
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Formal-series identities for the Padé pair and the cleared second coordinate.
-/

namespace NormalNumbers.LnTwoRoutes.Strip
open PowerSeries
open scoped PowerSeries

private abbrev PS := PowerSeries ℚ
private noncomputable def H : PS := mk A
private noncomputable def J : PS := mk B
private noncomputable def D : PS := 1-6*X+X^2
private noncomputable def P : PS := 3-X
private noncomputable def I : PS := mk fun n => match n with
  | 0 => 0
  | k+1 => A k/(k+1)

private noncomputable def op (f : PS) : PS :=
  let df := derivative f
  df-X*(C 6*df)+X*(X*df)-C 3*f+X*f

private theorem op_eq (f : PS) : op f=D*derivative f-P*f := by
  simp only [op,D,P,map_ofNat]; ring

private theorem op_coeff (f : PS) (n : ℕ) :
    coeff (n+1) (op f) =
    ((n:ℚ)+2)*coeff (n+2) f-3*(2*((n:ℚ)+1)+1)*coeff (n+1) f+
      ((n:ℚ)+1)*coeff n f := by
  cases n with
  | zero =>
    simp [op,map_sub,map_add,coeff_succ_X_mul,coeff_C_mul,coeff_derivative,coeff_zero_X_mul]; ring
  | succ n =>
    simp only [op,map_sub,map_add,coeff_succ_X_mul,coeff_C_mul,coeff_derivative,Nat.cast_add_one]
    ring

private theorem op_zero (f : PS) : coeff 0 (op f)=coeff 1 f-3*coeff 0 f := by
  simp [op]
  simpa only [Nat.cast_zero,zero_add,mul_one,coeff_zero_eq_constantCoeff_apply] using coeff_derivative f 0

private theorem equations : D*derivative H=P*H ∧ D*derivative J=P*J+2 := by
  have hH : op H=0 := by
    ext n; cases n with
    | zero => rw [op_zero]; norm_num [H,A,NormalNumbers.LnTwoRoutes.padePair]
    | succ n =>
      rw [op_coeff]; simp only [H,coeff_mk,map_zero]
      change ((n:ℚ)+2)*((_ - _)/(_ : ℚ)) - _ + _ = 0
      field_simp; ring
  have hJ : op J=C (2:ℚ) := by
    ext n; cases n with
    | zero => rw [op_zero]; norm_num [J,B,NormalNumbers.LnTwoRoutes.padePair]
    | succ n =>
      rw [op_coeff,coeff_C_of_ne_zero (by omega)]
      simp only [J,coeff_mk]
      change ((n:ℚ)+2)*((_ - _)/(_ : ℚ)) - _ + _ = 0
      field_simp; ring
  rw [op_eq,sub_eq_zero] at hH
  rw [op_eq,map_ofNat] at hJ
  exact ⟨hH,by linear_combination hJ⟩

private theorem dD : derivative D = -2*P := by
  have h6 : derivative (6:PS)=0 := by simpa only [map_ofNat] using (derivative_C (r := (6:ℚ)))
  simp [D,P,h6]; ring

private theorem dI : derivative I=H := by
  ext n
  rw [coeff_derivative]; simp only [I,H,coeff_mk]
  field_simp

private theorem first_integral : D*H^2=1 := by
  apply PowerSeries.derivative.ext
  · rw [Derivation.leibniz,PowerSeries.derivative_one,PowerSeries.derivative_pow,dD]
    simp only [smul_eq_mul,Nat.cast_ofNat]
    linear_combination 2*H*equations.1
  · norm_num [D,H,constantCoeff_mk,A,NormalNumbers.LnTwoRoutes.padePair]

private theorem cross_integral : D*H*J=2*I := by
  apply PowerSeries.derivative.ext
  · have h2 : derivative (2:PS)=0 := by simpa only [map_ofNat] using (derivative_C (r := (2:ℚ)))
    simp only [Derivation.leibniz,smul_eq_mul,dD,dI,h2,mul_zero,add_zero]
    linear_combination J*equations.1+H*equations.2
  · norm_num [D,H,J,I,constantCoeff_mk,A,B,NormalNumbers.LnTwoRoutes.padePair]

private theorem convolution : J=2*(I*H) := by
  linear_combination H*cross_integral - J*first_integral

/-- A common multiple of 1,…,n clears the half-denominator of B_n if all
first coefficients are integral. -/
theorem cleared_half (hA : ∀ k, ∃ z : ℤ, A k=z) (L n : ℕ)
    (hL : ∀ k, 0<k → k≤n → k∣L) :
    ∃ z : ℤ, (L:ℚ)*B n/2=z := by
  have hh := congrArg (coeff n) convolution
  simp only [J,coeff_mk] at hh
  have he : (2:PS)=C (2:ℚ) := by rw [map_ofNat]
  rw [he,coeff_C_mul,coeff_mul] at hh
  classical
  choose a ha using hA
  let F (ij : ℕ × ℕ) : ℤ := match ij.1 with
    | 0 => 0
    | j+1 => (L/(j+1):ℕ)*a j*a ij.2
  refine ⟨∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, F ij,?_⟩
  rw [hh]; push_cast
  rw [show (L:ℚ)*(2*∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, coeff ij.1 I*coeff ij.2 H)/2 =
    ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, (L:ℚ)*(coeff ij.1 I*coeff ij.2 H) by rw [← Finset.mul_sum]; ring]
  apply Finset.sum_congr rfl
  rintro ⟨j,k⟩ hj
  have hsum : j+k=n := by simpa using hj
  cases j with
  | zero => simp [I,F]
  | succ j =>
    have hd := hL (j+1) (by omega) (by omega)
    have hn := Nat.div_mul_cancel hd
    have hr : ((L/(j+1):ℕ):ℚ)*((j:ℚ)+1)=L := by exact_mod_cast hn
    simp only [I,H,coeff_mk,F,Int.cast_mul,Int.cast_natCast,ha]
    field_simp; linear_combination -(a j:ℚ)*(a k:ℚ)*hr

end NormalNumbers.LnTwoRoutes.Strip
