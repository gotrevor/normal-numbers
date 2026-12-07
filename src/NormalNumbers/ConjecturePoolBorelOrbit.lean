/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.Wall
import NormalNumbers.WallRational

namespace NormalNumbers

/-- At an irrational initial point, different integer multipliers have
different images on the circle. -/
theorem fract_nat_mul_injective_of_irrational {x : ℝ} (hx : Irrational x) :
    Function.Injective (fun n : ℕ => Int.fract ((n : ℝ)*x)) := by
  intro u v huv
  by_contra hne
  obtain ⟨z, hz⟩ := Int.fract_eq_fract.mp huv
  have hd : (u : ℤ) - v ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  apply (irrational_iff_ne_rational x).mp hx z ((u : ℤ)-v) hd
  apply (eq_div_iff (by exact_mod_cast hd)).2
  push_cast
  linarith only [hz]

/-- No base-3 orbit entry of an irrational is a doubled base-3 orbit entry.
The integer multipliers on the two sides have opposite parity.  This rules
out proving ×2 invariance by matching individual orbit entries exactly. -/
theorem ternary_orbit_ne_doubled_orbit {x : ℝ} (hx : Irrational x) (m n : ℕ) :
    orbit 3 x m ≠ orbit 3 (2*x) n := by
  intro he
  have he' : Int.fract (((3^m : ℕ) : ℝ)*x) =
      Int.fract (((2*3^n : ℕ) : ℝ)*x) := by
    push_cast
    unfold orbit at he
    norm_num at he
    convert he using 1 <;> congr 1 <;> ring
  have h := fract_nat_mul_injective_of_irrational hx he'
  have hodd : Odd (3^m) := (by decide : Odd 3).pow
  exact hodd.not_two_dvd_nat (h ▸ dvd_mul_right 2 (3^n))

/-- Positive control for the orbit obstruction: the two point sets are disjoint
even when both visit each interval with its Lebesgue frequency. -/
theorem ternary_disjoint_equidistributed_orbits {x : ℝ} (hx : Irrational x)
    (hn : IsNormal 3 x) : (∀ m n, orbit 3 x m ≠ orbit 3 (2*x) n) ∧
      Equidistributed (orbit 3 x) ∧ Equidistributed (orbit 3 (2*x)) := by
  refine ⟨ternary_orbit_ne_doubled_orbit hx, (isNormal_iff_equidistributed_orbit 3
    (by decide) x).mp hn, (isNormal_iff_equidistributed_orbit 3 (by decide) _).mp ?_⟩
  simpa using isNormal_rat_mul_add 3 (by decide) x 2 0 (by decide) hn

end NormalNumbers
