/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.TripleWindow

/-!
# The √2 endpoint of the sharp slope-two windows

Read `../../../MAZE.md` and `TripleWindow.lean`.

`TripleWindow.sqrtTwo_triple_window` closes with an endpoint argument: `√2` free of `11` on
`[N, 2N + 2)` and `3√2` zero on `[N + 1, 2N)` cannot both hold.  That argument does not use
`9√2`, so it serves every trio whose third multiple gives the same zero run of `3√2`
(`TrioFiveSharp`).  This module states it once as **`endpoint`**, with the digit test
`digit_test` and the integer square-root check `checked_sqrt`.  It lives in its own module so
that `TripleWindow` (imported by the certified eighteen-menu window) stays unchanged.
-/

namespace NormalNumbers.SqrtTwoRoutes.TripleWindowEndpoint
open NormalNumbers NormalNumbers.SqrtTwoRoutes
open MultiImageRigidity TriplePin RigidRatio PairWindowNorm

private def noPair (x : ℝ) (i : ℕ) := ¬(dg x i = 1 ∧ dg x (i+1) = 1)

private theorem carry_one {x : ℝ} {i : ℕ} (h : noPair x i) (hc : c3 x i = 1) :
    c3 x (i+1) = 1 ∧ dg (3*x) i = 0 := by
  unfold noPair at h
  have := col_three x i
  have := c3_bounds x (i+1)
  have := dg_le x i
  have := dg_le x (i+1)
  omega


/-- Every positive difference of a multiple of 16 and a square is ≥ 7,
apart from multiples of 16 (which are even larger). -/
private theorem mod16_gap (b a : ℤ) (h : 0 < 16*b-a^2) : 7 ≤ 16*b-a^2 := by
  have sq : a^2 % 16 = ((a%16)*(a%16))%16 := by
    conv_lhs => rw [pow_two, Int.mul_emod]
  have h0 := Int.emod_nonneg a (by decide : (16:ℤ) ≠ 0)
  have h1 := Int.emod_lt_of_pos a (by decide : (0:ℤ) < 16)
  have cases : a^2 % 16 = 0 ∨ a^2 % 16 = 1 ∨ a^2 % 16 = 4 ∨ a^2 % 16 = 9 := by
    rw [sq]
    generalize a % 16 = r at *
    interval_cases r <;> decide
  omega


private theorem mod144_gap (b a : ℤ) (hp : 0 < 144*b-a^2) : 23 ≤ 144*b-a^2 := by
  have tab : ∀ t : Fin 144, (t.val:ℤ)^2 % 144 ≤ 121 := by decide +kernel
  have h0 := Int.emod_nonneg a (by decide : (144:ℤ) ≠ 0)
  have h1 := Int.emod_lt_of_pos a (by decide : (0:ℤ) < 144)
  have hh := tab ⟨(a%144).toNat, by omega⟩
  simp only [Int.toNat_of_nonneg h0] at hh
  have eq : a^2 % 144 = (a%144)^2 % 144 := by
    conv_lhs => rw [pow_two, Int.mul_emod]
    rw [pow_two]
  rw [← eq] at hh
  omega

theorem digit_test (c n : ℕ) : OccursAt 2 ((c:ℝ)*Real.sqrt 2) [1,1] n ↔
    ((2 * (c*2^(n+2))^2).sqrt : ℤ) % 4 = 3 := by
  have eq : (c:ℝ)*Real.sqrt 2*2^(n+2) = Real.sqrt (((2*(c*2^(n+2))^2 : ℕ) : ℝ)) := by
    push_cast
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
    ring
  rw [SharpPair.pair_floor, eq, Real.floor_real_sqrt_eq_nat_sqrt]

theorem checked_sqrt (n k : ℕ) (lo : k^2 ≤ n) (hi : n < (k+1)^2) :
    n.sqrt = k := (Nat.eq_sqrt'.mpr ⟨lo,hi⟩).symm

/-- **The √2 endpoint**, shared by every trio whose third multiple yields one zero run of
`3√2`: for `N ≥ 2`, `√2` free of `11` at starts in `[N, 2N + 2)` and `3√2` zero on `[N + 1, 2N)`
cannot both hold. -/
theorem endpoint (N : ℕ) (hN : 2 ≤ N)
    (xfree : ∀ i, N ≤ i → i < 2*N+2 → ¬OccursAt 2 (Real.sqrt 2) [1,1] i)
    (run : ∀ i, N+1 ≤ i → i < 2*N+2-2 → dg (3*Real.sqrt 2) i = 0) : False := by
  let u := N+1
  let v := 2*N+2
  let q : ℤ := 2^u
  let r : ℝ := q * (3*Real.sqrt 2)
  let a : ℤ := ⌊r⌋
  have hu : N+1 = u := rfl
  have hv : 2*N+2 = v := rfl
  have hq : 0 < q := by dsimp [q]; positivity
  have qr : (2:ℝ)^u = (q:ℝ) := by simp [q]
  have q4 : q = 4*(2:ℤ)^(u-2) := by
    dsimp [q]
    conv_lhs => rw [show u=(u-2)+2 by omega, pow_add]
    ring
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have ha : 0 ≤ a := Int.floor_nonneg.mpr hr
  have hir : Irrational r := by
    have h := irrational_sqrt_two.intCast_mul (m := 3*q) (by positivity)
    convert h using 1
    dsimp [r]
    push_cast
    ring
  have hlt : (a:ℝ) < r := lt_of_le_of_ne (Int.floor_le r) (hir.ne_int a).symm
  have sq : r^2 = 18*(q:ℝ)^2 := by
    dsimp [r]; rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; ring
  let D := 18*q^2-a^2
  have pos : 0 < D := by
    have ha0 : (0:ℝ) ≤ a := by exact_mod_cast ha
    have : (a:ℝ)^2 < r^2 := by nlinarith [mul_pos (sub_pos.mpr hlt) (show 0 < r+a by linarith)]
    rw [sq] at this
    exact sub_pos.mpr (by exact_mod_cast this)
  have prod : (D:ℝ) < (r-(a:ℝ))*(9*(q:ℝ)) := by
    have sqrtlt : Real.sqrt 2 < 3/2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    have H := mul_lt_mul_of_pos_left sqrtlt (show (0:ℝ)<q by exact_mod_cast hq)
    have rlt : r < (9/2)*(q:ℝ) := by dsimp [r]; linarith
    have hh := mul_lt_mul_of_pos_left (show r+(a:ℝ) < 9*(q:ℝ) by linarith) (sub_pos.mpr hlt)
    dsimp [D]; push_cast; nlinarith only [sq,hh]
  have orbitEq : TwoFrequency.orb (3*Real.sqrt 2) u = r-a := by
    simp only [TwoFrequency.orb, Int.fract, a, r, q, Int.cast_pow, Int.cast_ofNat]
  by_cases hc : c3 (Real.sqrt 2) u = 1
  · have long : ∀ k, u+k < v → c3 (Real.sqrt 2) (u+k) = 1 := by
      intro k
      induction k with
      | zero => simpa using fun _ => hc
      | succ k ih =>
        intro hk
        exact (carry_one (i := u+k) (fun H => xfree _ (by omega) (by omega)
          ((occursAt_pair_iff _ _ _ _).2 H)) (ih (by omega))).1
    have bound := zero_run_orb (3*Real.sqrt 2) u v (by omega) (by
      intro p hp1 hp2
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hp1
      exact (carry_one (i := u+k) (fun H => xfree _ (by omega) hp2
        ((occursAt_pair_iff _ _ _ _).2 H)) (long k hp2)).2)
    rw [orbitEq, show v-u=u by omega, qr] at bound
    have e : D = 144 * (2 * ((2:ℤ)^(u-2))^2) - a^2 := by dsimp [D]; rw [q4]; ring
    have gap : (23:ℝ) ≤ D := by
      exact_mod_cast (e ▸ mod144_gap _ _ (e ▸ pos) : 23 ≤ D)
    nlinarith only [gap,prod,bound]
  · have cz : c3 (Real.sqrt 2) u = 0 := by have := c3_bounds (Real.sqrt 2) u; omega
    have y0 := run u (by omega) (by omega)
    have col := col_three (Real.sqrt 2) u
    rw [cz,y0] at col
    have cnext := (c3_bounds (Real.sqrt 2) (u+1)).1
    have xx : dg (Real.sqrt 2) u = 0 ∧ dg (Real.sqrt 2) (u+1) = 0 := by omega
    have short := zero_run_orb (Real.sqrt 2) u (u+2) (by omega) (by
      intro i hi hj
      rcases (by omega : i=u ∨ i=u+1) with rfl | rfl
      · exact xx.1
      · exact xx.2)
    let b : ℤ := ⌊(q:ℝ)*Real.sqrt 2⌋
    have small : ((q:ℝ)*Real.sqrt 2-(b:ℝ))*4 < 1 := by
      simpa only [TwoFrequency.orb, qr, Int.fract, b, show u+2-u=2 by omega,
        show (2:ℝ)^2=4 by norm_num] using short
    have ab : a = 3*b := by
      apply Int.floor_eq_iff.mpr
      push_cast
      dsimp [r]
      have base : (b:ℝ) ≤ q * Real.sqrt 2 := Int.floor_le _
      constructor <;> linarith
    let E := 2*q^2-b^2
    have de : D = 9*E := by dsimp [D,E]; rw [ab]; ring
    have ep : 0 < E := by omega
    have ee : E = 16*(2*((2:ℤ)^(u-2))^2)-b^2 := by dsimp [E]; rw [q4]; ring
    have gap : (63:ℝ) ≤ D := by
      have hE : 7 ≤ E := ee ▸ mod16_gap _ _ (ee ▸ ep)
      exact_mod_cast (by omega : 63 ≤ D)
    have bound := zero_run_orb (3*Real.sqrt 2) u (v-2) (by omega) run
    rw [orbitEq, show v-2-u=u-2 by omega] at bound
    have power : (q:ℝ) = 4*(2:ℝ)^(u-2) := by exact_mod_cast q4
    rw [power] at prod
    nlinarith only [gap, prod, bound]

end NormalNumbers.SqrtTwoRoutes.TripleWindowEndpoint
