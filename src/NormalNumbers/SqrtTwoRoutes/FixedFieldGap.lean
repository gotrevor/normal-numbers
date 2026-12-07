/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.PairSqrtCount

/-!
# The delayed trio gap inside `ℚ(√2)`

Read `DelayedTrio.lean`.

`DelayedTrio` gets its delayed family from quadratics of growing height, and none of them lies in
any one field.  Here every member lies in `ℚ(√2)`, the field of the target.

* `pell`: for every `N` there are `h, d > 0` with `q² h² + h = 2 d²`, `q = 2^N`.  Start at
  `h = d = 1`; doubling `q` gives `h' = h(1 + q² h)` and `d' = d(1 + 2 q² h)`.
* `t q h d = 2d√2 − 2qh`.  `near`: `t > 0`, `t² + 4qh t = 4h`, `0 < 1/q − t` and
  `(1/q − t) · 4qh · q² < 1`.  This is `DelayedTrio`'s quadratic with `k = 4h`.
* `zero`: for `m ≤ 5`, bit `j ≥ N` of `m(1/2 − t)` is `0` under `5 · 2^(j+1) ≤ 4qh q²`.
* `height`: `3x`, `x = 1/2 − t`, is an irrational root of an explicit integer quadratic with
  coefficients `≤ H = 128 q h`.
* `initial`: `x`, `3x` and `5x` all have `11` at start `1`.
* **`delayed`**: for every `N ≥ 6`, the members `1..5` of one affine transform of `√2` have a common
  zero digit at every `j ≥ N` with `j + 9 ≤ 2N + log₂ H`.
* **`smaller_slope`**: for `α < 2`, any `β` and any start, there is a member beyond the start where
  a window `[N, αN + log₂ H + β)` fails for all five multiples, inside `ℚ(√2)`.

**Weight.**  A uniform finite-gap obstruction, even in the field that contains the target.  The
number and its `√2` coefficient depend on `N`, so this is NOT an avoidance result for one number.
`√2` itself, at fixed height, is untouched.
-/

namespace NormalNumbers.SqrtTwoRoutes.FixedFieldGap
open NormalNumbers PairSqrtCount TriplePin

/-- At every dyadic denominator, a Pell identity with the indicated factor of two. -/
theorem pell (N : ℕ) : ∃ h d : ℕ, 0 < h ∧ 0 < d ∧ (2^N)^2*h^2+h = 2*d^2 := by
  induction N with
  | zero => exact ⟨1,1,by decide,by decide,by decide⟩
  | succ N ih =>
    obtain ⟨h,d,hh,hd,e⟩ := ih
    let q := 2^N
    change q^2*h^2+h = 2*d^2 at e
    refine ⟨h*(1+q^2*h),d*(1+2*q^2*h),by positivity,by positivity,?_⟩
    rw [pow_succ]
    change (q*2)^2*(h*(1+q^2*h))^2+h*(1+q^2*h)=2*(d*(1+2*q^2*h))^2
    calc
      _ = (q^2*h^2+h)*(1+2*q^2*h)^2 := by ring
      _ = _ := by rw [e]; ring

/-- A small positive element of the specific field Q(sqrt 2). -/
noncomputable def t (q h d : ℕ) : ℝ := 2*d*Real.sqrt 2-2*q*h

theorem near {q h d : ℕ} (hq : 0<q) (hh : 0<h) (hd : 0<d)
    (e : q^2*h^2+h=2*d^2) :
    let z := t q h d
    0 < z ∧ z^2+4*q*h*z=4*h ∧ 0 < 1/(q:ℝ)-z ∧
      (1/(q:ℝ)-z)*(4*q*h)*q^2 < 1 := by
  dsimp only
  have er : (q:ℝ)^2*h^2+h=2*(d:ℝ)^2 := by exact_mod_cast e
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have ds : ((d:ℝ)*Real.sqrt 2)^2 = 2*(d:ℝ)^2 := by rw [mul_pow,sq]; ring
  have hr : (0:ℝ)<h := by exact_mod_cast hh
  have qr : (0:ℝ)<q := by exact_mod_cast hq
  have pos : 0<t q h d := by
    have lt : ((q:ℝ)*h)^2 < ((d:ℝ)*Real.sqrt 2)^2 := by rw [ds]; nlinarith only [er,hr]
    have := (sq_lt_sq₀ (by positivity : (0:ℝ)≤(q:ℝ)*h) (by positivity)).mp lt
    unfold t
    linarith
  have eq : (t q h d)^2+4*q*h*(t q h d)=4*h := by
    unfold t
    nlinarith only [ds,er]
  have scale : (t q h d)*q < 1 := by
    by_contra! contra
    have := mul_le_mul_of_nonneg_right contra (show (0:ℝ)≤4*h by positivity)
    nlinarith only [this,eq,sq_pos_of_pos pos]
  have err : (1/(q:ℝ)-t q h d)*(4*q*h)=(t q h d)^2 := by
    field_simp
    linear_combination -eq
  refine ⟨pos,eq,sub_pos.mpr ((lt_div_iff₀ qr).mpr scale),?_⟩
  rw [err, ← mul_pow]
  nlinarith only [mul_self_lt_mul_self (by positivity) scale]

/-- Each multiplier up to five has a zero digit whenever the requested scale still
fits inside the error of the dyadic approximation from above. -/
theorem zero {N j m h d : ℕ} (hN : 1≤N) (hj : N≤j) (hm : m≤5)
    (hh : 0<h) (hd : 0<d) (e : (2^N)^2*h^2+h=2*d^2)
    (budget : 5*2^(j+1) ≤ 4*2^N*h*(2^N)^2) :
    dg ((m:ℝ)*(1/2-t (2^N) h d)) j = 0 := by
  let q : ℕ := 2^N
  let z := t q h d
  obtain ⟨_,_,err,dist⟩ := near (q:=q) (by dsimp [q]; positivity) hh hd e
  change 0 < 1/(q:ℝ)-z at err
  change (1/(q:ℝ)-z)*(4*q*h)*q^2<1 at dist
  have scale : (5:ℝ)*2^(j+1) ≤ 4*q*h*(q:ℝ)^2 := by exact_mod_cast budget
  have mr : (m:ℝ)≤5 := by exact_mod_cast hm
  let v := (2:ℝ)^j*m*(1/(q:ℝ)-z)
  have vp : 0≤v := by dsimp [v]; positivity
  have vs : 2*v<1 := by
    have a := mul_le_mul_of_nonneg_right scale err.le
    have b := mul_le_mul_of_nonneg_right mr (show 0≤(2:ℝ)^(j+1) by positivity)
    have c := mul_le_mul_of_nonneg_right b err.le
    rw [pow_succ] at a c
    dsimp [v]
    linarith only [dist,a,c]
  have eq1 : (2:ℝ)^j = 2^(j-1)*2 := by rw [←pow_succ]; congr 1; omega
  have eqN : (2:ℝ)^j = 2^(j-N)*(q:ℝ) := by
    dsimp [q]; push_cast; rw [←pow_add]; congr 1; omega
  let A : ℤ := (m:ℤ)*(2^(j-1)-2^(j-N))
  have decomp : (2:ℝ)^j*(m*(1/2-z)) = v+(A:ℝ) := by
    have half : (2:ℝ)^j/2=2^(j-1) := by rw [eq1]; ring
    have divq : (2:ℝ)^j/(q:ℝ)=2^(j-N) := by
      apply (div_eq_iff (by dsimp [q]; positivity)).mpr
      exact eqN
    dsimp [A,v]; push_cast
    linear_combination (m:ℝ)*half - (m:ℝ)*divq
  change dg ((m:ℝ)*(1/2-z)) j=0
  have f := dg_eq_floor ((m:ℝ)*(1/2-z)) j
  rw [decomp,Int.fract_add_intCast,Int.fract_eq_self.mpr ⟨vp,by linarith⟩,
    Int.floor_eq_zero_iff.mpr ⟨by positivity,vs⟩] at f
  exact_mod_cast f

/-- The height bound is for an explicit polynomial of 3x, with x in Q(sqrt 2). -/
theorem height {q h d : ℕ} (hq : 4≤q) (hh : 0<h) (hd : 0<d)
    (e : q^2*h^2+h=2*d^2) :
    let x := 1/2-t q h d
    let B : ℤ := 4*q*h
    let c : ℤ := 9+18*B-144*h
    Irrational (3*x) ∧
    4*(3*x)^2-12*(1+(B:ℝ))*(3*x)+(c:ℝ)=0 ∧
    |(4:ℤ)| ≤ 32*B ∧ |12*(1+B)| ≤ 32*B ∧ |c| ≤ 32*B := by
  dsimp only
  have dr : (0:ℝ)<d := by exact_mod_cast hd
  have ⟨_,eq,_,_⟩ := near (q:=q) (by omega) hh hd e
  have qh : 4*h≤q*h := Nat.mul_le_mul_right h hq
  have qhz : 4*(h:ℤ)≤(q:ℤ)*h := by exact_mod_cast qh
  have hz : (0:ℤ)<h := by exact_mod_cast hh
  refine ⟨?_,?_,?_,?_,?_⟩
  · rintro ⟨r,hr⟩
    apply irrational_sqrt_two
    refine ⟨((3/2:ℚ)+6*q*h-r)/(6*d),?_⟩
    push_cast
    apply (div_eq_iff (by positivity : (6:ℝ)*d≠0)).mpr
    unfold t at hr
    linarith
  · push_cast
    linear_combination 36*eq
  all_goals rw [abs_le]; constructor <;> linarith

/-- At positions one and two all three fractional parts already have ones. -/
theorem initial {q h d : ℕ} (hq : 64≤q) (hh : 0<h) (hd : 0<d)
    (e : q^2*h^2+h=2*d^2) (m : ℕ) (hm : m=1 ∨ m=3 ∨ m=5) :
    let w := (m:ℝ)*(1/2-t q h d)
    dg w 1=1 ∧ dg w 2=1 := by
  obtain ⟨pos,_,err,_⟩ := near (q:=q) (by omega) hh hd e
  have qr : (64:ℝ)≤q := by exact_mod_cast hq
  have small : t q h d < 1/64 := by
    have : 1/(q:ℝ)≤1/64 := by gcongr
    linarith
  let z := t q h d
  have core (u : ℝ) (k : ℤ) (hu : (3:ℝ)/8≤u) (hv : u<1/2) :
      dg (u+k) 1=1 ∧ dg (u+k) 2=1 := by
    have f1 := dg_eq_floor (u+k) 1
    have f2 := dg_eq_floor (u+k) 2
    norm_num only [pow_one, Nat.reducePow, Nat.cast_ofNat] at f1 f2
    have a : (2:ℝ)*(u+k)=2*u+((2*k:ℤ):ℝ) := by push_cast; ring
    have b : (4:ℝ)*(u+k)=(4*u-1)+((4*k+1:ℤ):ℝ) := by push_cast; ring
    rw [a,Int.fract_add_intCast,Int.fract_eq_self.mpr ⟨by linarith,by linarith⟩,
      show ⌊2*(2*u)⌋=(1:ℤ) from Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)] at f1
    rw [b,Int.fract_add_intCast,Int.fract_eq_self.mpr ⟨by linarith,by linarith⟩,
      show ⌊2*(4*u-1)⌋=(1:ℤ) from
        Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)] at f2
    exact ⟨by exact_mod_cast f1,by exact_mod_cast f2⟩
  dsimp only
  have branch (k : ℕ) (hk : m=2*k+1) (bound : m≤5) :
      dg ((m:ℝ)*(1/2-z)) 1=1 ∧ dg ((m:ℝ)*(1/2-z)) 2=1 := by
    have mr : (m:ℝ)=2*k+1 := by exact_mod_cast hk
    have m5 : (m:ℝ)≤5 := by exact_mod_cast bound
    have posm : 0<(m:ℝ)*z := mul_pos (by linarith [Nat.cast_nonneg (α:=ℝ) k]) pos
    have lt := mul_le_mul_of_nonneg_right m5 pos.le
    have eq : (m:ℝ)*(1/2-z)=(1/2-m*z)+((k:ℤ):ℝ) := by push_cast; linarith
    rw [eq]
    apply core
    · dsimp [z] at *; linarith
    · linarith
  rcases hm with H|H|H
  · exact branch 0 (by omega) (by omega)
  · exact branch 1 (by omega) (by omega)
  · exact branch 2 (by omega) (by omega)

/-- At each requested start the three streams from one affine transform of sqrt 2
have a common all-zero window up to the joint height bound, within eight positions. -/
theorem delayed (N : ℕ) (hN : 6≤N) : ∃ h d : ℕ, 0<h ∧ 0<d ∧
    let q := 2^N
    let H := 128*q*h
    let x := 1/2-t q h d
    q^2*h^2+h=2*d^2 ∧ Irrational (3*x) ∧
    (∀ m : ℕ, m=1 ∨ m=3 ∨ m=5 → dg ((m:ℝ)*x) 1=1 ∧ dg ((m:ℝ)*x) 2=1) ∧
    (∀ m : ℕ, m ≤ 5 → ∀ j, N≤j → j+9≤2*N+Nat.log 2 H → dg ((m:ℝ)*x) j=0) := by
  obtain ⟨h,d,hh,hd,e⟩ := pell N
  refine ⟨h,d,hh,hd,?_⟩
  let q := 2^N
  let H := 128*q*h
  have qlo : 4≤q := by
    exact (by decide : 4≤2^2).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have q64 : 64≤q := (by decide : 64≤2^6).trans (Nat.pow_le_pow_right (by decide) hN)
  refine ⟨e,(height qlo hh hd e).1,initial q64 hh hd e,?_⟩
  intro m hm j hj budget
  change j+9≤2*N+Nat.log 2 H at budget
  apply zero (by omega) hj hm hh hd e
  have p := Nat.pow_le_pow_right (by decide : 0<2) budget
  have l := Nat.pow_log_le_self 2 (show H≠0 by dsimp [H,q]; positivity)
  have c := Nat.mul_le_mul_left (q^2) l
  rw [pow_add, pow_add, mul_comm 2 N, pow_mul] at p
  change 2^j*512≤q^2*2^Nat.log 2 H at p
  change 5*2^(j+1) ≤ 4*q*h*q^2
  rw [pow_succ]
  have both := p.trans c
  dsimp [H] at both
  nlinarith only [both, Nat.zero_le (2^j)]

/-- For every smaller slope and any additive constant, a window fails even
inside this one quadratic field, with the coefficient of log-height fixed at one.
The witness may be placed beyond any prescribed starting position. -/
theorem smaller_slope {α β : ℝ} (hα : α<2) (start : ℕ) :
    ∃ N h d : ℕ, start ≤ N ∧ 6 ≤ N ∧ 0<h ∧ 0<d ∧
      let q := 2^N
      let H := 128*q*h
      let x := 1/2-t q h d
      q^2*h^2+h=2*d^2 ∧ Irrational (3*x) ∧
      (∀ m : ℕ, m=1 ∨ m=3 ∨ m=5 → dg ((m:ℝ)*x) 1=1 ∧ dg ((m:ℝ)*x) 2=1) ∧
      (∀ (i : ℕ), N ≤ i → (i : ℝ) < α * N + Nat.log 2 H + β →
        ∀ (m : ℕ), m ≤ 5 → dg ((m : ℝ) * x) i = 0) := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((β+9)/(2-α))
  let N := max n (max start 6)
  have ns : n≤N := le_max_left _ _
  have lo : max start 6≤N := le_max_right _ _
  have six : 6≤N := (le_max_right _ _).trans lo
  obtain ⟨h,d,hh,hd,e,irr,early,gap⟩ := delayed N six
  refine ⟨N,h,d,(le_max_left _ _).trans lo,six,hh,hd,e,irr,early,?_⟩
  intro i iN iend m hm
  apply gap m hm i iN
  let L := Nat.log 2 (128*2^N*h)
  change (i:ℝ)<α*N+(L:ℝ)+β at iend
  change i+9≤2*N+L
  have hn' := (div_lt_iff₀ (show 0<2-α by linarith)).mp hn
  have nr : (n:ℝ)≤N := by exact_mod_cast ns
  have bigger := mul_le_mul_of_nonneg_right nr (show 0≤2-α by linarith)
  have bound : (i:ℝ)+9 ≤ 2*(N:ℝ)+L := by linarith
  exact_mod_cast bound

end NormalNumbers.SqrtTwoRoutes.FixedFieldGap
