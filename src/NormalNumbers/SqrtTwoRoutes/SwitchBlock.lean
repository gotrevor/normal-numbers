/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.PairWindowNorm
import NormalNumbers.SqrtTwoRoutes.TripleWindow

/-!
# A missed sharp pair window is a generalized Ramanujan–Nagell equation

Read `../../../MAZE.md` and `docs/sqrt-two-routes/pair-checker.md` (design and status).

`tail_bound` and `pairAt` are public for `ExponentClosure`.  If √2 − 1 and 3(√2 − 1) both avoid
`11` on `[N, 2N + 2)`, then the middle
block of `3x` has at most one set bit (`dyadic_block`), and with `u = N + 1` some `e < u` and an
integer `b` satisfy `b² + offset e = 2^(2u+1)` with `offset e = ⌊(2√2/3)(2^e + 1)⌋`
(`failed_witness`, `failed_implies_offset`).  `small_offset_filter` (unconditional, modulo 192)
and the named literature hypotheses `BeukersSmall`, `BeukersBound` (Beukers) and `BauerBennett`
(Bauer–Bennett, Cor. 1.4, `y = 2`, multipliers `s = 1, 3`) confine a failure to the band
`107u < 200e`, `293e < 186u` (`numeric_band`); `triple_bauer_window` is the triple window with
slope 293/200.  Weight: the band is still open; the literature inputs are hypotheses, never axioms.
-/

namespace NormalNumbers.SqrtTwoRoutes.SwitchBlock
open NormalNumbers NormalNumbers.SqrtTwoRoutes
open MultiImageRigidity TriplePin RigidRatio

private def noPair (x : ℝ) (i : ℕ) := ¬(dg x i = 1 ∧ dg x (i+1) = 1)

private theorem stays_one {x : ℝ} {i : ℕ} (h : noPair x i) (hc : c3 x i = 1) :
    c3 x (i+1) = 1 ∧ dg (3*x) i = 0 := by
  unfold noPair at h
  have := col_three x i
  have := c3_bounds x (i+1)
  have := dg_le x i
  have := dg_le x (i+1)
  omega

/-- Once an interior digit of 3x is one, every later digit through the
window's right edge is zero. -/
theorem single_spike {x : ℝ} {N v i : ℕ} (hi : N < i) (hone : dg (3*x) i = 1)
    (avoid : ∀ k, N ≤ k → k < v →
      ¬ (OccursAt 2 x [1,1] k ∨ OccursAt 2 (3*x) [1,1] k)) :
    ∀ j, i < j → j < v → dg (3*x) j = 0 := by
  intro j hj hv
  obtain ⟨a,rfl⟩ : ∃ a, i=a+1 := ⟨i-1, by omega⟩
  have hx (p : ℕ) (hp : N ≤ p) (hv' : p < v) : noPair x p :=
    fun h => avoid p hp hv' (Or.inl ((occursAt_pair_iff _ _ _ _).2 h))
  have hy (p : ℕ) (hp : N ≤ p) (hv' : p < v) : noPair (3*x) p :=
    fun h => avoid p hp hv' (Or.inr ((occursAt_pair_iff _ _ _ _).2 h))
  have y0 := hy a (by omega) (by omega)
  have y2 := hy (a+1) (by omega) (by omega)
  unfold noPair at y0 y2
  have ca : c3 x (a+1) = 0 := by
    have imp := stays_one (hx (a+1) (by omega) (by omega))
    have := c3_bounds x (a+1)
    omega
  have cb : c3 x (a+1+1) = 1 := by
    have c0 := col_three x a
    have c1 := col_three x (a+1)
    have c2 := col_three x (a+1+1)
    have ha := hx a (by omega) (by omega)
    unfold noPair at ha
    have := dg_le x a
    have := dg_le x (a+1)
    have := dg_le (3*x) a
    have := dg_le (3*x) (a+1+1)
    have := c3_bounds x (a+1+1)
    have := (c3_bounds x (a+1+1+1)).1
    omega
  have later : ∀ t ≥ a+1+1, t < v → c3 x t = 1 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => cb
    | succ t ht ih =>
      intro ht'
      exact (stays_one (hx t (by omega) (by omega)) (ih (by omega))).1
  exact (stays_one (hx j (by omega) hv) (later j (by omega) hv)).2

private noncomputable def pref (y : ℝ) (u : ℕ) : ℤ := ⌊y*2^u⌋

private theorem step (y : ℝ) (u : ℕ) : pref y (u+1) = 2 * pref y u + dg y u := by
  have h := dg_eq y u
  unfold Adder.rdigit at h
  unfold pref
  omega

private theorem run {y : ℝ} (a k : ℕ)
    (hz : ∀ j, a ≤ j → j < a+k → dg y j = 0) :
    pref y (a+k) = 2^k*pref y a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, step, hz (a+k) (by omega) (by omega), ih (by
      intro j hj h; exact hz j hj (by omega)), pow_succ]
    ring

/-- A pair-free window forces the entire binary block of 3x in [N+1,v)
to be either zero or a single power of two. -/
theorem dyadic_block {x : ℝ} {N v : ℕ} (hle : N+1 ≤ v)
    (avoid : ∀ k, N ≤ k → k < v →
      ¬ (OccursAt 2 x [1,1] k ∨ OccursAt 2 (3*x) [1,1] k)) :
    let u := N+1
    let B := ⌊(3*x)*2^v⌋ - 2^(v-u)*⌊(3*x)*2^u⌋
    B = 0 ∨ ∃ e < v-u, B = 2^e := by
  change pref (3*x) v - 2^(v-(N+1))*pref (3*x) (N+1) = 0 ∨ _
  by_cases hex : ∃ i, N < i ∧ i < v ∧ dg (3*x) i = 1
  · obtain ⟨i,hi,hv,hd⟩ := hex
    have left := run (y := 3*x) (N+1) (i-(N+1)) (by
      intro j hj hj'
      have h : dg (3*x) j ≠ 1 := by
        intro h
        have := single_spike (N := N) (i := j) (by omega) h avoid i (by omega) hv
        omega
      have := dg_le (3*x) j
      omega)
    have right := run (y := 3*x) (i+1) (v-(i+1)) (by
      intro j hj hj'; exact single_spike hi hd avoid j (by omega) (by omega))
    rw [show N+1+(i-(N+1))=i by omega] at left
    rw [show i+1+(v-(i+1))=v by omega, step, left, hd] at right
    refine Or.inr ⟨v-(i+1),by omega,?_⟩
    change pref (3*x) v - 2^(v-(N+1))*pref (3*x) (N+1) = _
    rw [right, show v-(N+1) = (v-(i+1))+1+(i-(N+1)) by omega, pow_add, pow_succ]
    push_cast
    ring
  · have h := run (y := 3*x) (N+1) (v-(N+1)) (by
      intro j hj hj'
      have hn : dg (3*x) j ≠ 1 := fun h => hex ⟨j,by omega,by omega,h⟩
      have := dg_le (3*x) j
      omega)
    rw [show N+1+(v-(N+1))=v by omega] at h
    exact Or.inl (sub_eq_zero.mpr h)


/-- Integer square root of 18·4^n. -/
def cut (n : ℕ) := (18 * (2^n)^2).sqrt

private theorem cut_eq (n : ℕ) : ⌊(3*Real.sqrt 2)*2^n⌋ = (cut n : ℤ) := by
  have eq : (3*Real.sqrt 2)*2^n = Real.sqrt ((2*(3*2^n)^2 : ℕ) : ℝ) := by
    push_cast
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
    ring
  rw [eq, Real.floor_real_sqrt_eq_nat_sqrt, cut, show 18*(2^n)^2 = 2*(3*2^n)^2 by ring]

/-- At the sharp slope-two endpoint a failed pair window makes the low
u bits of the binary truncation at 2u a single power of two or zero. -/
theorem sqrtTwo_sparse_middle {N : ℕ}
    (avoid : ∀ k, N ≤ k → k < 2*N+2 →
      ¬ (OccursAt 2 (Real.sqrt 2) [1,1] k ∨ OccursAt 2 (3*Real.sqrt 2) [1,1] k)) :
    let u := N+1
    let low := (cut (2*u):ℤ) % 2^u
    low = 0 ∨ ∃ e < u, low = 2^e := by
  let u := N+1
  have h := dyadic_block (by omega : N+1 ≤ 2*N+2) avoid
  dsimp only at h
  rw [cut_eq, cut_eq, show 2*N+2 = 2*u by dsimp [u]; omega,
    show 2*u-(N+1)=u by dsimp [u]; omega] at h
  have modEq : ((cut (2*u):ℤ) - 2^u * cut (N+1)) % 2^u = (cut (2*u):ℤ) % 2^u := by
    simp [Int.sub_emod]
  rcases h with h | ⟨e,he,h⟩
  · rw [h] at modEq
    exact Or.inl (by simpa using modEq.symm)
  · rw [h, Int.emod_eq_of_lt (by positivity) (pow_lt_pow_right₀ (by norm_num) he)] at modEq
    exact Or.inr ⟨e,he,modEq.symm⟩


/-- The integer offset depends only on the position e of the nonzero bit. -/
def offset (e : ℕ) : ℤ := (((8*(2^e+1)^2 : ℕ).sqrt : ℤ) / 3)

private theorem offset_eq (e : ℕ) : offset e = ⌊2*Real.sqrt 2*(2^e+1)/3⌋ := by
  rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Int.floor_div_natCast, offset]
  have eq : 2*Real.sqrt 2*((2:ℝ)^e+1) = Real.sqrt ((8*(2^e+1)^2 : ℕ):ℝ) := by
    push_cast
    rw [show (8:ℝ)*(2^e+1)^2 = 2*(2*(2^e+1))^2 by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
    ring
  rw [eq,Real.floor_real_sqrt_eq_nat_sqrt]
  norm_num

private theorem pin_offset (e : ℕ) (q b : ℤ) (hq : 8 ≤ q)
    (hs : 2*(2:ℤ)^e ≤ q)
    (lo : (2:ℝ)^e ≤ 3*(q:ℝ)*((q:ℝ)*Real.sqrt 2-b))
    (hi : 3*(q:ℝ)*((q:ℝ)*Real.sqrt 2-b) < (2:ℝ)^e+1) :
    2*q^2-b^2 = offset e := by
  let d : ℝ := (q:ℝ)*Real.sqrt 2 - b
  let E : ℤ := 2*q^2-b^2
  change (2:ℝ)^e ≤ 3*q*d at lo
  change 3*(q:ℝ)*d < (2:ℝ)^e+1 at hi
  have hqr : (8:ℝ) ≤ q := by exact_mod_cast hq
  have hsr : 2*(2:ℝ)^e ≤ q := by exact_mod_cast hs
  have qpos : (0:ℝ)<q := by linarith
  have spos : (0:ℝ)<2^e := by positivity
  have dpos : 0 < d := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos (show (0:ℝ) ≤ 3*q by positivity) h
    linarith
  have dsmall : d < 2/9 := by
    by_contra! h
    have := mul_le_mul_of_nonneg_left h qpos.le
    linarith
  have rs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have rpos : (0:ℝ) < Real.sqrt 2 := by positivity
  have rsmall : Real.sqrt 2 < 17/12 := by nlinarith
  have rel : (E:ℝ) = 2*Real.sqrt 2*(q:ℝ)*d - d^2 := by
    dsimp [E,d]
    push_cast
    linear_combination -((q:ℝ)^2)*rs
  rw [offset_eq]
  symm
  apply Int.floor_eq_iff.mpr
  change (E:ℝ) ≤ _ ∧ _ < (E:ℝ)+1
  have hm1 := mul_le_mul_of_nonneg_left lo rpos.le
  have hm2 := mul_lt_mul_of_pos_left hi rpos
  have ds := mul_pos (sub_pos.mpr dsmall) (show (0:ℝ)<2/9+d by positivity)
  constructor <;> nlinarith only [hm1,hm2,rel,sq_nonneg d,ds,rsmall]

private theorem nonzero_block (u : ℕ) (hu : 2 ≤ u) :
    0 < pref (3*Real.sqrt 2) (2*u) - 2^u * pref (3*Real.sqrt 2) u := by
  let q : ℤ := 2^u
  let r : ℝ := (3*Real.sqrt 2)*q
  let a : ℤ := ⌊r⌋
  have qpos : 0 < q := by dsimp [q]; positivity
  have hir : Irrational r := by
    have h := irrational_sqrt_two.intCast_mul (m := 3*q) (by positivity)
    convert h using 1
    dsimp [r]
    push_cast
    ring
  have lt : (a:ℝ) < r := lt_of_le_of_ne (Int.floor_le r) (hir.ne_int a).symm
  have an : (0:ℝ) ≤ a := by exact_mod_cast Int.floor_nonneg.mpr (by dsimp [r]; positivity : 0 ≤ r)
  have rs : r^2 = 18*(q:ℝ)^2 := by
    dsimp [r]; rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; ring
  let D := 18*q^2-a^2
  have pos : 0 < D := by
    have H : (a:ℝ)^2 < 18*(q:ℝ)^2 := by
      nlinarith [mul_pos (sub_pos.mpr lt) (show 0<r+(a:ℝ) by linarith)]
    exact sub_pos.mpr (by exact_mod_cast H)
  have q4 : q = 4*(2:ℤ)^(u-2) := by
    dsimp [q]
    conv_lhs => rw [show u=(u-2)+2 by omega, pow_add]
    ring
  have eD : D = 144*(2*((2:ℤ)^(u-2))^2)-a^2 := by dsimp [D]; rw [q4]; ring
  have tab : ∀ t : Fin 144, (t.val:ℤ)^2 % 144 ≤ 121 := by decide +kernel
  have h0 := Int.emod_nonneg a (by decide : (144:ℤ) ≠ 0)
  have h1 := Int.emod_lt_of_pos a (by decide : (0:ℤ) < 144)
  have hh := tab ⟨(a%144).toNat, by omega⟩
  simp only [Int.toNat_of_nonneg h0] at hh
  have ee : a^2%144=(a%144)^2%144 := by
    conv_lhs => rw [pow_two,Int.mul_emod]
    rw [pow_two]
  rw [← ee] at hh
  have gap : (23:ℝ) ≤ D := by exact_mod_cast (by omega : 23 ≤ D)
  have sqrtlt : Real.sqrt 2 < 3/2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have rlt : r < (9/2)*(q:ℝ) := by
    have H := mul_lt_mul_of_pos_left sqrtlt (show (0:ℝ)<q by exact_mod_cast qpos)
    dsimp [r]; linarith
  have H := mul_lt_mul_of_pos_left (show r+(a:ℝ)<9*q by linarith) (sub_pos.mpr lt)
  have Dcast : (D:ℝ) = 18*(q:ℝ)^2-(a:ℝ)^2 := by simp [D]
  have one : (q:ℝ)*(a:ℝ)+1 ≤ r*q := by nlinarith only [H,gap,Dcast,rs]
  have fl : q*a+1 ≤ ⌊r*(q:ℝ)⌋ := Int.le_floor.mpr (by simpa using one)
  have reach : pref (3*Real.sqrt 2) (2*u) = ⌊r*(q:ℝ)⌋ := by
    simp only [pref,r,q,Int.cast_pow,Int.cast_ofNat,two_mul,pow_add,mul_assoc]
  have start : pref (3*Real.sqrt 2) u = a := by simp only [pref,a,r,q,Int.cast_pow,Int.cast_ofNat]
  rw [reach,start]
  change 0 < ⌊r*(q:ℝ)⌋ - q*a
  omega

private theorem two_initial_zeros (x : ℝ) (N v : ℕ) (hsize : N+2 < v)
    (avoid : ∀ k, N ≤ k → k < v → ¬(OccursAt 2 x [1,1] k ∨ OccursAt 2 (3*x) [1,1] k))
    (hc : c3 x (N+1) = 0) : dg x (N+1)=0 ∧ dg x (N+2)=0 := by
  have vanish (j : ℕ) (hj : N ≤ j) (hv : j+1 < v) (cz : c3 x (j+1) = 0) :
      dg x (j+1) = 0 := by
    have c1 := col_three x j
    have c2 := col_three x (j+1)
    have h1 : ¬(dg x j=1 ∧ dg x (j+1)=1) :=
      fun h => avoid j hj (by omega) (Or.inl ((occursAt_pair_iff _ _ _ _).2 h))
    have h2 : ¬(dg (3*x) j=1 ∧ dg (3*x) (j+1)=1) :=
      fun h => avoid j hj (by omega) (Or.inr ((occursAt_pair_iff _ _ _ _).2 h))
    have := c3_bounds x j
    have := (c3_bounds x (j+1+1)).1
    have := dg_le x j
    have := dg_le x (j+1)
    have := dg_le (3*x) j
    have := dg_le (3*x) (j+1)
    omega
  refine ⟨vanish N (by omega) (by omega) hc, ?_⟩
  by_cases h : c3 x (N+2) = 0
  · exact vanish (N+1) (by omega) hsize h
  · have c := col_three x (N+1)
    have := c3_bounds x (N+1+1)
    have := dg_le (3*x) (N+1)
    change c3 x (N+1+1) ≠ 0 at h
    change dg x (N+1+1) = 0
    omega

/-- A missed sharp pair window entails an exponential Diophantine equation
whose offset depends only on the bit position e, not on the starting scale. -/
theorem failed_witness {N : ℕ} (hN : 2 ≤ N)
    (avoid : ∀ k, N ≤ k → k < 2*N+2 →
      ¬ (OccursAt 2 (Real.sqrt 2) [1,1] k ∨ OccursAt 2 (3*Real.sqrt 2) [1,1] k)) :
    ∃ e < N+1, ∃ b : ℤ, b^2 + offset e = 2*((2:ℤ)^(N+1))^2 ∧
      ⌊(3*Real.sqrt 2)*2^(2*(N+1))⌋ = 2^(N+1)*(3*b) + 2^e := by
  let u := N+1
  let v := 2*u
  let q := (2:ℤ)^u
  let x := Real.sqrt 2
  have vEq : 2*N+2 = v := by dsimp [u,v]; omega
  rw [vEq] at avoid
  have vu : v-u=u := by dsimp [v]; omega
  have hz := nonzero_block u (by dsimp [u]; omega)
  change 0 < pref (3*x) v - q*pref (3*x) u at hz
  have cc : c3 x u = 0 := by
    by_contra bad
    have cu : c3 x u = 1 := by have := c3_bounds x u; omega
    have hx (i : ℕ) (hu : u ≤ i) (hv : i < v) : noPair x i :=
      fun h => avoid i (by dsimp [u] at hu; omega) hv (Or.inl ((occursAt_pair_iff _ _ _ _).2 h))
    have persist : ∀ i ≥ u, i < v → c3 x i=1 := by
      intro i hi
      induction i,hi using Nat.le_induction with
      | base => exact fun _ => cu
      | succ i hi ih => intro h; exact (stays_one (hx i hi (by omega)) (ih (by omega))).1
    have halt := run (y := 3*x) u (v-u) (by
      intro j hj hv
      exact (stays_one (hx j hj (by omega)) (persist j hj (by omega))).2)
    rw [show u+(v-u)=v by dsimp [v]; omega,vu] at halt
    change pref (3*x) v = q*pref (3*x) u at halt
    omega
  obtain ⟨z0,z1⟩ := two_initial_zeros x N v (by dsimp [v,u]; omega) avoid cc
  let b := ⌊(q:ℝ)*x⌋
  have qr : (2:ℝ)^u = (q:ℝ) := by simp [q]
  have zrun := PairWindowNorm.zero_run_orb x u (u+2) (by omega) (by
    intro i hi hv
    have : i=N+1 ∨ i=N+2 := by dsimp [u] at *; omega
    rcases this with rfl | rfl <;> assumption)
  have close : ((q:ℝ)*x-(b:ℝ))*4 < 1 := by
    simpa only [TwoFrequency.orb,qr,Int.fract,b,show u+2-u=2 by omega,
      show (2:ℝ)^2=4 by norm_num] using zrun
  have fl : pref (3*x) u = 3*b := by
    unfold pref; rw [qr]; apply Int.floor_eq_iff.mpr
    push_cast
    have base : (b:ℝ) ≤ (q:ℝ)*x := Int.floor_le _
    constructor <;> linarith
  have hh := dyadic_block (by dsimp [v,u]; omega : N+1 ≤ v) avoid
  change pref (3*x) v - 2^(v-u)*pref (3*x) u = 0 ∨
    ∃ e < v-u, pref (3*x) v - 2^(v-u)*pref (3*x) u = 2^e at hh
  rw [vu] at hh
  obtain ⟨e,he,hval⟩ := hh.resolve_left (by exact ne_of_gt hz)
  rw [fl] at hval
  have heq : pref (3*x) v = q*(3*b)+2^e := by
    change pref (3*x) v - q*(3*b) = 2^e at hval
    omega
  have hlow := Int.floor_le ((3*x)*2^v)
  have hhigh := Int.lt_floor_add_one ((3*x)*2^v)
  change (pref (3*x) v : ℝ) ≤ _ at hlow
  change _ < (pref (3*x) v : ℝ)+1 at hhigh
  have pq : (2:ℝ)^v = (q:ℝ)^2 := by dsimp [v]; rw [two_mul,pow_add,qr]; ring
  rw [heq,pq] at hlow hhigh
  push_cast at hlow hhigh
  have hq : 8 ≤ q := by
    change (2:ℤ)^3 ≤ 2^u
    apply pow_le_pow_right₀ (by norm_num); dsimp [u]; omega
  have hs : 2*(2:ℤ)^e ≤ q := by
    rw [mul_comm, ← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) (by omega : e+1 ≤ u)
  have E := pin_offset e q b hq hs (by change _ ≤ 3*(q:ℝ)*((q:ℝ)*x-b); linarith only [hlow])
    (by change 3*(q:ℝ)*((q:ℝ)*x-b) < _; linarith only [hhigh])
  exact ⟨e,he,b,by change b^2+offset e=2*q^2; omega,heq⟩

theorem failed_implies_offset {N : ℕ} (hN : 2 ≤ N)
    (avoid : ∀ k, N ≤ k → k < 2*N+2 →
      ¬ (OccursAt 2 (Real.sqrt 2) [1,1] k ∨ OccursAt 2 (3*Real.sqrt 2) [1,1] k)) :
    ∃ e < N+1, ∃ b : ℤ, b^2 + offset e = 2*((2:ℤ)^(N+1))^2 := by
  obtain ⟨e,he,b,h,_⟩ := failed_witness hN avoid
  exact ⟨e,he,b,h⟩


private theorem offset_bounds (e : ℕ) : 0 < offset e ∧ offset e ≤ (2:ℤ)^e := by
  rw [offset_eq]
  have hs : (1:ℝ) ≤ 2^e := one_le_pow₀ (by norm_num)
  have hr := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have rlo : 1 ≤ Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have rhi : 2*Real.sqrt 2 < 3 := by nlinarith
  constructor
  · have : (1:ℤ) ≤ ⌊2*Real.sqrt 2*(2^e+1)/3⌋ := Int.le_floor.mpr (by
      push_cast; nlinarith [mul_nonneg (sub_nonneg.mpr hs) (Real.sqrt_nonneg 2)])
    omega
  · apply Int.lt_add_one_iff.mp
    apply Int.floor_lt.mpr
    push_cast
    nlinarith [mul_lt_mul_of_pos_right rhi (by positivity : (0:ℝ) < 2^e+1)]

/-- An executable congruence screen for all starts u≥3. -/
theorem residue192 {u e : ℕ} {b : ℤ} (hu : 3 ≤ u)
    (h : b^2 + offset e = 2*((2:ℤ)^u)^2) :
    (b^2 + offset e) % 192 = 128 := by
  rw [h]
  clear h
  induction u,hu using Nat.le_induction with
  | base => norm_num
  | succ u hu ih =>
    have step : 2*((2:ℤ)^(u+1))^2 = (2*(2^u)^2)*4 := by rw [pow_succ]; ring
    rw [step,Int.mul_emod,ih]
    decide

private def earlyOffsets : List ℤ := [1,2,4,8,16,31,61,121,242,483,966,1931,3862,7724,
  15447,30894,61788,123576,247152,494304]

private theorem offset_from_squares (e n : ℕ) (lo : n^2 ≤ 8*(2^e+1)^2)
    (hi : 8*(2^e+1)^2 < (n+1)^2) : offset e = (n:ℤ)/3 := by
  unfold offset
  have root : n = Nat.sqrt (8*(2^e+1)^2) := Nat.eq_sqrt'.mpr ⟨lo,hi⟩
  rw [← root]

private theorem early_exact (e : Fin 20) : offset e = earlyOffsets[e.val]! := by
  fin_cases e
  · exact (offset_from_squares 0 5 (by decide) (by decide)).trans (by decide)
  · exact (offset_from_squares 1 8 (by decide) (by decide)).trans (by decide)
  · exact (offset_from_squares 2 14 (by decide) (by decide)).trans (by decide)
  · exact (offset_from_squares 3 25 (by decide) (by decide)).trans (by decide)
  · exact (offset_from_squares 4 48 (by decide) (by decide)).trans (by decide)
  · exact (offset_from_squares 5 93 (by decide) (by decide)).trans (by decide)
  · exact (offset_from_squares 6 183 (by decide) (by decide)).trans (by decide)
  · exact (offset_from_squares 7 364 (by decide) (by decide)).trans (by decide)
  · exact (offset_from_squares 8 726 (by decide) (by decide)).trans (by decide)
  · exact (offset_from_squares 9 1450 (by decide) (by decide)).trans (by decide)
  · exact (offset_from_squares 10 2899 (by decide) (by decide)).trans (by decide)
  · exact (offset_from_squares 11 5795 (by decide) (by decide)).trans (by decide)
  · exact (offset_from_squares 12 11588 (by decide) (by decide)).trans (by decide)
  · exact (offset_from_squares 13 23173 (by decide) (by decide)).trans (by decide)
  · exact (offset_from_squares 14 46343 (by decide) (by decide)).trans (by decide)
  · exact (offset_from_squares 15 92684 (by decide) (by decide)).trans (by decide)
  · exact (offset_from_squares 16 185366 (by decide) (by decide)).trans (by decide)
  · exact (offset_from_squares 17 370730 (by decide) (by decide)).trans (by decide)
  · exact (offset_from_squares 18 741458 (by decide) (by decide)).trans (by decide)
  · exact (offset_from_squares 19 1482913 (by decide) (by decide)).trans (by decide)

/-- Among e < 20, congruences leave just the offset 31 (e = 5). -/
theorem small_offset_filter {u e : ℕ} {b : ℤ} (hu : 3 ≤ u) (he : e < 20)
    (h : b^2 + offset e = 2*((2:ℤ)^u)^2) : e=5 := by
  have tab : ∀ j : Fin 20, ∀ r : Fin 192,
      (((r.val:ℤ)^2 + earlyOffsets[j.val]!) % 192 = 128) → j.val=5 := by decide +kernel
  have hh := residue192 hu h
  have h0 := Int.emod_nonneg b (by decide : (192:ℤ) ≠ 0)
  have h1 := Int.emod_lt_of_pos b (by decide : (0:ℤ) < 192)
  apply tab ⟨e,he⟩ ⟨(b%192).toNat,by omega⟩
  simp only [Int.toNat_of_nonneg h0]
  rw [← early_exact ⟨e,he⟩,Int.add_emod, pow_two, ← Int.mul_emod]
  rw [← Int.add_emod, ← pow_two]
  exact hh

abbrev pairAt (i : ℕ) := OccursAt 2 (Real.sqrt 2) [1,1] i ∨
  OccursAt 2 (3*Real.sqrt 2) [1,1] i

private theorem hit_from_square (c i w : ℕ) (lo : w^2 ≤ 2*(c*2^(i+2))^2)
    (hi : 2*(c*2^(i+2))^2 < (w+1)^2) (hm : (w:ℤ)%4=3) :
    OccursAt 2 ((c:ℝ)*Real.sqrt 2) [1,1] i := by
  rw [SharpPair.pair_floor]
  have root := (Nat.eq_sqrt'.mpr ⟨lo,hi⟩ : w=(2*(c*2^(i+2))^2).sqrt)
  have eq : (c:ℝ)*Real.sqrt 2*2^(i+2) = Real.sqrt ((2*(c*2^(i+2))^2 : ℕ):ℝ) := by
    push_cast; rw [Real.sqrt_mul (by norm_num),Real.sqrt_sq (by positivity)]; ring
  rw [eq,Real.floor_real_sqrt_eq_nat_sqrt,← root]
  exact hm

private theorem small_windows {N : ℕ} (hN : N ≤ 104) :
    ∃ i, N ≤ i ∧ i < 2*N+2 ∧ pairAt i := by
  by_cases h1 : N ≤ 1
  · refine ⟨1,h1,by omega,Or.inl ?_⟩
    simpa using hit_from_square 1 1 11 (by decide) (by decide) (by decide)
  by_cases h5 : N ≤ 5
  · refine ⟨5,h5,by omega,Or.inr ?_⟩
    simpa using hit_from_square 3 5 543 (by decide) (by decide) (by decide)
  by_cases h12 : N ≤ 12
  · refine ⟨12,h12,by omega,Or.inr ?_⟩
    simpa using hit_from_square 3 12 69511 (by decide) (by decide) (by decide)
  by_cases h26 : N ≤ 26
  · refine ⟨26,h26,by omega,Or.inr ?_⟩
    simpa using hit_from_square 3 26 1138875187 (by decide) (by decide) (by decide)
  by_cases h54 : N ≤ 54
  · refine ⟨54,h54,by omega,Or.inr ?_⟩
    simpa using hit_from_square 3 54 305714480281237083 (by decide) (by decide) (by decide)
  by_cases h104 : N ≤ 104
  · refine ⟨104,h104,by omega,Or.inr ?_⟩
    simpa using hit_from_square 3 104 344203904869086043660689028469503 (by decide) (by decide) (by decide)

  omega

/-- Integer weakening of Beukers, Corollary 2 to Theorem 1, specialized
to a positive offset below 2^96.  The paper gives n < 18+2 log₂ D. -/
def BeukersSmall : Prop := ∀ (D b : ℤ) (n : ℕ), 0 < D → D < 2^96 →
  b^2+D=2^n → n < 210

theorem large_offset_of_beukers (lit : BeukersSmall) {N : ℕ} (hN : 2 ≤ N)
    (avoid : ∀ k, N ≤ k → k < 2*N+2 → ¬pairAt k) :
    ∃ e < N+1, 96 ≤ e ∧ ∃ b : ℤ, b^2 + offset e = 2*((2:ℤ)^(N+1))^2 := by
  obtain ⟨e,he,b,eq⟩ := failed_implies_offset hN avoid
  refine ⟨e,he,?_,b,eq⟩
  by_contra! small
  have bounds := offset_bounds e
  have lt96 := bounds.2.trans_lt (pow_lt_pow_right₀ (by norm_num : (1:ℤ)<2) small)
  have power : 2*((2:ℤ)^(N+1))^2 = 2^(2*(N+1)+1) := by
    rw [pow_succ (2:ℤ) (2*(N+1)), ← pow_mul, Nat.mul_comm (N+1) 2, mul_comm]
  have cap := lit (offset e) b _ bounds.1 lt96 (eq.trans power)
  obtain ⟨i,hi,hv,H⟩ := small_windows (by omega : N ≤ 104)
  exact avoid i hi hv H


/-- Integer consequence of Beukers, Theorem 1, Corollary 1. -/
def BeukersBound : Prop := ∀ (D b : ℤ) (n m : ℕ), 0 < D → D ≤ 2^m →
  b^2 + D = 2^n → n < 435+10*m

/-- The effective lower bound of Bennett–Bugeaud, Theorem 1.2, in base 2
for y, with the multiplicative constant weakened to 2^(-A). -/
def DyadicLower (y τ : ℝ) (A : ℕ) : Prop := ∀ (k : ℕ) (w : ℤ),
  (2:ℝ)^(-((1-τ)*k+A)) ≤ |y*2^k-w|

/-- Trailing e zeros force an approximation at the denominator 2^(n-e). -/
theorem tail_bound {y τ : ℝ} {A n e : ℕ} {w : ℤ}
    (lit : (2:ℝ)^(-((1-τ)*(n-e:ℕ)+A)) ≤ |y*2^(n-e)-w|)
    (he : e ≤ n) (hw : ⌊y*2^n⌋ = 2^e * w) :
    (e:ℝ) < (1-τ)*(n-e:ℕ)+A := by
  have hn : (2:ℝ)^n = 2^(n-e)*2^e := by rw [← pow_add, Nat.sub_add_cancel he]
  have h0 := Int.floor_le (y*2^n)
  have h1 := Int.lt_floor_add_one (y*2^n)
  rw [hw] at h0 h1
  push_cast at h0 h1
  rw [hn] at h0 h1
  have hp : (0:ℝ)<2^e := by positivity
  have pos : 0 ≤ y*2^(n-e)-(w:ℝ) := by
    by_contra! hh
    nlinarith only [h0,mul_neg_of_neg_of_pos hh hp]
  rw [abs_of_nonneg pos] at lit
  have upper : (2:ℝ)^(-((1-τ)*(n-e:ℕ)+A))*2^e < 1 := by
    have bound := mul_le_mul_of_nonneg_right lit hp.le
    linarith only [bound,h1]
  rw [← Real.rpow_natCast 2 e, ← Real.rpow_add (by norm_num : (0:ℝ)<2)] at upper
  by_contra! hn
  have := Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) (show 0 ≤ -((1-τ)*(n-e:ℕ)+A)+(e:ℝ) by linarith)
  linarith

/-- Bounds at the two ends apply to one and the same exponent.  Both
published inputs are hypotheses; the remaining middle band is unrestricted. -/
theorem two_sided_band (beukers : BeukersBound) {τ : ℝ} {A : ℕ}
    (bb : DyadicLower (3*Real.sqrt 2) τ A) {N : ℕ} (hN : 2 ≤ N)
    (avoid : ∀ k, N ≤ k → k < 2*N+2 → ¬pairAt k) :
    let u := N+1
    ∃ e < u, ∃ b : ℤ, b^2 + offset e = 2*((2:ℤ)^u)^2 ∧
      2*u+1 < 435+10*e ∧ (2-τ)*(e:ℝ) < 2*(1-τ)*u + A := by
  let u := N+1
  obtain ⟨e,he,b,eq,hw⟩ := failed_witness hN avoid
  have power : 2*((2:ℤ)^u)^2 = 2^(2*u+1) := by
    rw [pow_succ (2:ℤ) (2*u), ← pow_mul, Nat.mul_comm u 2, mul_comm]
  have hb := beukers _ _ _ _ (offset_bounds e).1 (offset_bounds e).2 (eq.trans power)
  have split : (2:ℤ)^u = 2^e*2^(u-e) := by rw [← pow_add, Nat.add_sub_of_le (by omega : e≤u)]
  have floorEq : ⌊(3*Real.sqrt 2)*2^(2*u)⌋ = 2^e*(2^(u-e)*(3*b)+1) := by
    change ⌊(3*Real.sqrt 2)*2^(2*u)⌋ = 2^u*(3*b) + 2^e at hw
    rw [hw,split]
    ring
  have le2 : e ≤ 2*u := by dsimp [u]; omega
  have upper := tail_bound (bb _ _) le2 floorEq
  rw [Nat.cast_sub le2] at upper
  push_cast at upper
  exact ⟨e,he,b,eq,hb,by linarith only [upper]⟩


/-- Bauer–Bennett, Corollary 1.4, y=2 and a fixed additional denominator s.
The published theorem supplies an effective threshold K(s). -/
def BauerBennett (s K : ℕ) : Prop := ∀ (u : ℕ), K ≤ u → ∀ p : ℤ,
  (2:ℝ)^(-(293/200:ℝ)*u) < |Real.sqrt 2 - (p:ℝ)/((s:ℝ)*2^u)|

private theorem bauer_scaled {s K u : ℕ} (hs : 1 ≤ s) (hK : K ≤ u)
    (lit : BauerBennett s K) (p : ℤ) :
    (2:ℝ)^(-(93/200:ℝ)*u) ≤ |((s:ℝ)*Real.sqrt 2)*2^u-p| := by
  let q := (2:ℝ)^u
  have hq : 0 < q := by dsimp [q]; positivity
  have hsr : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hp : 0 < (s:ℝ)*q := mul_pos (lt_of_lt_of_le zero_lt_one hsr) hq
  have h := lit u hK p
  change _ < |Real.sqrt 2 - (p:ℝ)/((s:ℝ)*q)| at h
  have prod := mul_lt_mul_of_pos_right h hq
  have cmp : q ≤ (s:ℝ)*q := by nlinarith [mul_nonneg (sub_nonneg.mpr hsr) hq.le]
  have inc := mul_le_mul_of_nonneg_left cmp (abs_nonneg (Real.sqrt 2-(p:ℝ)/((s:ℝ)*q)))
  have eq : ((s:ℝ)*Real.sqrt 2)*q-p = (Real.sqrt 2 - p/((s:ℝ)*q))*((s:ℝ)*q) := by
    field_simp
  have pw : (2:ℝ)^(-(293/200:ℝ)*u)*q = (2:ℝ)^(-(93/200:ℝ)*u) := by
    dsimp [q]
    rw [← Real.rpow_natCast 2 u, ← Real.rpow_add (by norm_num : (0:ℝ)<2)]
    congr 1
    ring
  change _ ≤ |((s:ℝ)*Real.sqrt 2)*q-p|
  rw [eq,abs_mul,abs_of_pos hp,← pw]
  exact prod.le.trans inc

/-- Once past the two literature thresholds, both bounds on e have explicit
rational slopes and no additive constants. -/
theorem numeric_band {K₁ K₃ N : ℕ} (L₁ : BauerBennett 1 K₁) (L₃ : BauerBennett 3 K₃)
    (hK₁ : K₁ ≤ N+1) (hK₃ : K₃ ≤ N+1) (hN : 2 ≤ N)
    (avoid : ∀ k, N ≤ k → k < 2*N+2 → ¬pairAt k) :
    let u := N+1
    ∃ e < u, ∃ b : ℤ, b^2+offset e=2*((2:ℤ)^u)^2 ∧
      107*u < 200*e ∧ 293*e < 186*u := by
  let u := N+1
  obtain ⟨e,he,b,eq,hw⟩ := failed_witness hN avoid
  change ⌊(3*Real.sqrt 2)*2^(2*u)⌋ = (2:ℤ)^u*(3*b)+2^e at hw
  have split : (2:ℤ)^u = 2^e*2^(u-e) := by rw [← pow_add, Nat.add_sub_of_le (by omega : e ≤ u)]
  let w := (2:ℤ)^(u-e)*(3*b)+1
  have fe : ⌊(3*Real.sqrt 2)*2^(2*u)⌋ = 2^e*w := by dsimp [w]; rw [hw,split]; ring
  have he2 : e ≤ 2*u := by dsimp [u]; omega
  have L := bauer_scaled (by decide : 1 ≤ 3) (show K₃ ≤ 2*u-e by dsimp [u]; omega) L₃ w
  have tail := tail_bound (τ := 107/200) (A := 0) (by convert L using 1 <;> push_cast <;> ring_nf)
    he2 fe
  rw [Nat.cast_sub he2] at tail
  push_cast at tail
  have upper : (293:ℝ)*e < 186*u := by linarith only [tail]

  let q := (2:ℝ)^u
  let d := Real.sqrt 2*q-b
  have hq : 0 < q := by dsimp [q]; positivity
  have hlow := Int.floor_le ((3*Real.sqrt 2)*2^(2*u))
  have hhigh := Int.lt_floor_add_one ((3*Real.sqrt 2)*2^(2*u))
  rw [hw] at hlow hhigh
  push_cast at hlow hhigh
  have qp : (2:ℝ)^(2*u)=q*q := by rw [two_mul,pow_add]
  rw [qp] at hlow hhigh
  change q*(3*b)+(2:ℝ)^e ≤ _ at hlow
  change _ < q*(3*b)+(2:ℝ)^e+1 at hhigh
  have a : (2:ℝ)^e ≤ 3*q*d := by dsimp [d]; linarith only [hlow]
  have bnd : 3*q*d < (2:ℝ)^e+1 := by dsimp [d]; linarith only [hhigh]
  have es : (1:ℝ) ≤ 2^e := one_le_pow₀ (by norm_num)
  have pos : 0 ≤ d := by
    by_contra! neg
    nlinarith only [a,es,mul_neg_of_pos_of_neg hq neg]
  have LL := bauer_scaled (by decide : 1 ≤ 1) hK₁ L₁ b
  have val : (2:ℝ)^(-(93/200:ℝ)*u) ≤ d := by
    simp only [Nat.cast_one,one_mul] at LL
    change (2:ℝ)^(-(93/200:ℝ)*u) ≤ |d| at LL
    rwa [abs_of_nonneg pos] at LL
  have power : (2:ℝ)^(-(93/200:ℝ)*u)*q = (2:ℝ)^((107/200:ℝ)*u) := by
    dsimp [q]
    rw [← Real.rpow_natCast 2 u, ← Real.rpow_add (by norm_num : (0:ℝ)<2)]
    congr 1
    ring
  have tmp := mul_le_mul_of_nonneg_right val hq.le
  rw [power] at tmp
  have pp : (2:ℝ)^((107/200:ℝ)*u) < (2:ℝ)^e := by linarith only [tmp,bnd,es]
  rw [← Real.rpow_natCast 2 e,Real.rpow_lt_rpow_left_iff (by norm_num : (1:ℝ)<2)] at pp
  have lower : (107:ℝ)*u < 200*e := by linarith only [pp]
  exact ⟨e,he,b,eq,by exact_mod_cast lower,by exact_mod_cast upper⟩

/-- For the three streams the published exponent 1.465 bounds the entire window. -/
theorem triple_bauer_window {K N v : ℕ} (L : BauerBennett 3 K) (hK : K ≤ N+1)
    (hlen : 293*(N+1) ≤ 200*(v-2)) :
    ∃ i, N ≤ i ∧ i < v ∧ TripleWindow.tripleHit i := by
  by_contra! ha
  have avoid : ∀ i, N ≤ i → i < v → ¬TripleWindow.tripleHit i := by
    intro i h1 h2
    have h := ha i h1 h2
    unfold TripleWindow.tripleHit
    tauto
  let u := N+1
  let n := v-2
  have leu : u ≤ n := by dsimp [u,n]; omega
  have hz := TripleWindow.triple_free_zero_run (Real.sqrt 2) N v avoid
  have fl := run (y := 3*Real.sqrt 2) u (n-u) (by
    intro j hj h
    exact hz j hj (by dsimp [n] at *; omega))
  rw [Nat.add_sub_of_le leu] at fl
  have ee : n-u ≤ n := by omega
  have ne : n-(n-u)=u := by omega
  have lit := bauer_scaled (by decide : 1 ≤ 3) hK L (pref (3*Real.sqrt 2) u)
  change (2:ℝ)^(-(93/200:ℝ)*u) ≤ |(3*Real.sqrt 2)*2^u - (pref (3*Real.sqrt 2) u:ℝ)| at lit
  have tail := tail_bound (τ := 107/200) (A := 0) (by
    rw [ne]
    convert lit using 1
    push_cast
    ring_nf) ee fl
  rw [ne,Nat.cast_sub leu] at tail
  push_cast at tail
  have less : 200*(n:ℝ) < 293*u := by linarith only [tail]
  have H : 200*n < 293*u := by exact_mod_cast less
  exact (not_lt_of_ge hlen) H

end NormalNumbers.SqrtTwoRoutes.SwitchBlock
