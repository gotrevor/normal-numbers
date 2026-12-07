/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.PairWindowNorm
import NormalNumbers.SqrtTwoRoutes.SharpPair

/-!
# The sharp triple window for `11` in binary: √2, 3√2, 9√2

Read `../../../MAZE.md` and `docs/sqrt-two-routes/pair-checker.md` (design and status).

A window free of the word `11` in all three
of `x`, `3x`, `9x` forces a long zero run (`triple_free_zero_run`); for `x = √2` this gives a hit
in `[N, 2N + 2)` in at least one of √2, 3√2, 9√2 (`sqrtTwo_triple_window`), and the intercept is
sharp (`sharp_intercept`).  Weight: this is a three-way disjunction, not a window for √2 alone;
the pair window `2N + 2` and the single-√2 window stay open.
-/

namespace NormalNumbers.SqrtTwoRoutes.TripleWindow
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

/-- A one in the interior of 3x forces 11 nearby in x, 3x, or 9x. -/
private theorem middle_zero (x : ℝ) (j : ℕ)
    (hx : ∀ k, j ≤ k → k ≤ j+3 → noPair x k)
    (hy : ∀ k, j ≤ k → k ≤ j+1 → noPair (3*x) k)
    (hz : noPair (3*(3*x)) j) : dg (3*x) (j+1) = 0 := by
  by_contra hne
  have y1 : dg (3*x) (j+1) = 1 := by have := dg_le (3*x) (j+1); omega
  have hv0 := hy j (by omega) (by omega)
  have hv1 := hy (j+1) (by omega) (by omega)
  unfold noPair at hv0 hv1 hz
  have y0 : dg (3*x) j = 0 := by have := dg_le (3*x) j; omega
  simp only [show j+1+1=j+2 by omega] at hv1
  have y2 : dg (3*x) (j+2) = 0 := by have := dg_le (3*x) (j+2); omega
  have h1 : c3 x (j+1) = 0 := by
    have impl := carry_one (x := x) (i := j+1) (hx (j+1) (by omega) (by omega))
    have := c3_bounds x (j+1)
    omega
  have h2 : c3 x (j+2) = 1 := by
    have hc0 := col_three x j
    have hc1 := col_three x (j+1)
    have hc2 := col_three x (j+2)
    have ha := hx j (by omega) (by omega)
    unfold noPair at ha
    have := dg_le x j
    have := dg_le x (j+1)
    have := c3_bounds x (j+2)
    have := (c3_bounds x (j+3)).1
    simp only [show j+1+1=j+2 by omega, show j+2+1=j+3 by omega] at hc1 hc2
    omega
  obtain ⟨h3,_⟩ := carry_one (hx (j+2) (by omega) (by omega)) h2
  have y3 := (carry_one (hx (j+3) (by omega) (by omega)) h3).2
  have hc0 := col_three (3*x) j
  have hc1 := col_three (3*x) (j+1)
  have hc2 := col_three (3*x) (j+2)
  simp only [show j+1+1=j+2 by omega, show j+2+1=j+3 by omega] at hc1 hc2
  have := c3_bounds (3*x) (j+2)
  have := c3_bounds (3*x) (j+3)
  have := dg_le (3*(3*x)) j
  have := dg_le (3*(3*x)) (j+1)
  omega

/-- In a triple-free window [N,v), all digits of 3x on [N+1,v−2) vanish. -/
theorem triple_free_zero_run (x : ℝ) (N v : ℕ)
    (h : ∀ i, N ≤ i → i < v →
      ¬ (OccursAt 2 x [1,1] i ∨ OccursAt 2 (3*x) [1,1] i ∨ OccursAt 2 (9*x) [1,1] i)) :
    ∀ i, N+1 ≤ i → i < v-2 → dg (3*x) i = 0 := by
  intro i hi hv
  obtain ⟨j, rfl⟩ : ∃ j, i = j+1 := ⟨i-1, by omega⟩
  apply middle_zero x j
  · intro k hk hk'
    exact fun H => h k (by omega) (by omega) (Or.inl ((occursAt_pair_iff _ _ _ _).2 H))
  · intro k hk hk'
    exact fun H => h k (by omega) (by omega) (Or.inr (Or.inl ((occursAt_pair_iff _ _ _ _).2 H)))
  · rw [show 3*(3*x) = 9*x by ring]
    exact fun H => h j (by omega) (by omega) (Or.inr (Or.inr ((occursAt_pair_iff _ _ _ _).2 H)))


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

private theorem digit_test (c n : ℕ) : OccursAt 2 ((c:ℝ)*Real.sqrt 2) [1,1] n ↔
    ((2 * (c*2^(n+2))^2).sqrt : ℤ) % 4 = 3 := by
  have eq : (c:ℝ)*Real.sqrt 2*2^(n+2) = Real.sqrt (((2*(c*2^(n+2))^2 : ℕ) : ℝ)) := by
    push_cast
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
    ring
  rw [SharpPair.pair_floor, eq, Real.floor_real_sqrt_eq_nat_sqrt]

private theorem checked_sqrt (n k : ℕ) (lo : k^2 ≤ n) (hi : n < (k+1)^2) :
    n.sqrt = k := (Nat.eq_sqrt'.mpr ⟨lo,hi⟩).symm

abbrev tripleHit (i : ℕ) := OccursAt 2 (Real.sqrt 2) [1,1] i ∨
  OccursAt 2 (3*Real.sqrt 2) [1,1] i ∨ OccursAt 2 (9*Real.sqrt 2) [1,1] i

/-- Sharp additive constant for the window of slope two on √2, 3√2, 9√2. -/
theorem sqrtTwo_triple_window (N : ℕ) : ∃ i, N ≤ i ∧ i < 2*N+2 ∧ tripleHit i := by
  by_cases hsmall : N ≤ 1
  · refine ⟨1,hsmall,by omega, Or.inl ?_⟩
    simpa using (digit_test 1 1).2 (by
      rw [checked_sqrt (2*(1*2^(1+2))^2) 11 (by decide) (by decide)]
      decide)
  by_contra! hn
  have absent : ∀ i, N ≤ i → i < 2*N+2 → ¬tripleHit i := by
    intro i h1 h2
    have h := hn i h1 h2
    unfold tripleHit
    tauto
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
  have run := triple_free_zero_run (Real.sqrt 2) N v absent
  by_cases hc : c3 (Real.sqrt 2) u = 1
  · have long : ∀ k, u+k < v → c3 (Real.sqrt 2) (u+k) = 1 := by
      intro k
      induction k with
      | zero => simpa using fun _ => hc
      | succ k ih =>
        intro hk
        exact (carry_one (i := u+k) (fun H => absent _ (by omega) (by omega)
          (Or.inl ((occursAt_pair_iff _ _ _ _).2 H))) (ih (by omega))).1
    have bound := zero_run_orb (3*Real.sqrt 2) u v (by omega) (by
      intro p hp1 hp2
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hp1
      exact (carry_one (i := u+k) (fun H => absent _ (by omega) hp2
        (Or.inl ((occursAt_pair_iff _ _ _ _).2 H))) (long k hp2)).2)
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

theorem no_initial_hit : ¬tripleHit 0 := by
  have first := (digit_test 1 0).not.mpr (by
    rw [checked_sqrt (2*(1*2^(0+2))^2) 5 (by decide) (by decide)]
    decide)
  have second := (digit_test 3 0).not.mpr (by
    rw [checked_sqrt (2*(3*2^(0+2))^2) 16 (by decide) (by decide)]
    decide)
  have third := (digit_test 9 0).not.mpr (by
    rw [checked_sqrt (2*(9*2^(0+2))^2) 50 (by decide) (by decide)]
    decide)
  norm_num only [Nat.cast_ofNat, Nat.cast_one, one_mul] at first second third
  unfold tripleHit
  tauto

theorem sharp_intercept (C : ℕ) : (∀ N : ℕ, ∃ i, N ≤ i ∧ i < 2*N+C ∧ tripleHit i) ↔ 2 ≤ C := by
  constructor
  · intro H
    obtain ⟨i,_,hi,hh⟩ := H 0
    by_contra! h
    exact no_initial_hit ((by omega : i=0) ▸ hh)
  · intro h N
    obtain ⟨i,h1,h2,h3⟩ := sqrtTwo_triple_window N
    exact ⟨i,h1,by omega,h3⟩

end NormalNumbers.SqrtTwoRoutes.TripleWindow
