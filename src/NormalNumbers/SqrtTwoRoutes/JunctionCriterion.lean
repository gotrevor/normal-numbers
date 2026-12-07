/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.PairSqrtCount
import NormalNumbers.SqrtTwoRoutes.PairWindowNorm
import NormalNumbers.SqrtTwoRoutes.HoleEntropyWall

/-!
# Which third multiplier kills the junction of the pair `x, 3x`

Read `../../../MAZE.md`, `PairWindow.lean` (`window_structure`) and `TripleWindow.lean`.

An `11`-free window of the pair `x, 3x` is a zero run of `x` followed by a zero run of `3x`.  At
the junction `x` reads `0^k (01)^j`, `fract (2^n x)` lies just to the RIGHT of `1/6`, and `3x`
has a single one.  A third multiplier `m` reads `11` there exactly when `crosses m`.

* `crosses m`: some `h` has `3 D ≤ 4 (m mod D)` for `D = 6 · 2^h`.
* **`local_forcing`** (any real `x`): if `crosses m` holds at `h`, `m ≤ 2^t`, and none of `x`,
  `3x`, `m x` has `11` in `[a, b)`, then every digit `n` of `3x` with `a + h + 1 ≤ n` and
  `n + t + 1 < b` is zero.  Log-size margins for every crossing `m`.
* **`iff_crosses`**: `blocksJunction m` (a fixed margin `W` forces every interior digit of `3x`
  to vanish, for every real `x`) iff `crosses m`.  The converse uses the rational `x = 1/(6 · 2^W)`.
* **`binary_test`**: `crosses m ↔ m % 6 = 5 ∨` the integer `⌊m/3⌋` has two adjacent one bits.
  `five_mod_six`: every `m ≡ 5 (mod 6)` blocks the junction.

**Weight.**  An exact classification of THIS zero-run mechanism over all multipliers.  It does not
exclude a slope-two theorem by another mechanism, and it does not say which stream holds `11`.
-/

namespace NormalNumbers.SqrtTwoRoutes.JunctionCriterion
open NormalNumbers PairSqrtCount TriplePin TwoFrequency

/-- Every digit, including integer bits, matters in the binary expansion of m/3. -/
def crosses (m : ℕ) : Prop := ∃ h : ℕ, 3*(6*2^h) ≤ 4*(m%(6*2^h))

/-- A fixed margin on each side suffices for joint avoidance to force the middle digit to zero. -/
def blocksJunction (m : ℕ) : Prop := ∃ W : ℕ, ∀ (x : ℝ) (a n b : ℕ),
  a+W ≤ n → n+W < b → (∀ i, a ≤ i → i < b → ¬Hit x i) →
  (∀ i, a ≤ i → i < b → ¬(dg ((m:ℝ)*x) i = 1 ∧ dg ((m:ℝ)*x) (i+1) = 1)) →
  dg (3*x) n = 0

private theorem legal {x : ℝ} {n : ℕ} (h : ¬ Hit x n) :
    cell x n < 9 ∧ cell x n % 4 ≠ 3 := by
  have bad := mt (cell_read x n).2 h
  omega

private theorem noSix {x : ℝ} {k : ℕ} (h : ¬ Hit x k) (h' : ¬ Hit x (k+1)) :
    cell x (k+1) ≠ 6 := by
  have := legal h
  have := legal h'
  have := cell_succ x k
  omega

private theorem below {x : ℝ} {k : ℕ} (h : ¬Hit x k) (h' : ¬Hit x (k+1))
    (endpt : cell x (k+1) ≤ 2) (six : cell x k ≠ 6) : cell x k ≤ 2 := by
  have := legal h
  have := legal h'
  have := cell_succ x k
  omega

private theorem orb_double {x : ℝ} {k : ℕ} (hc : cell x k ≤ 2) :
    orb x (k+1) = 2*orb x k := by
  have hi := (cell_bounds x k).2.1
  have c : (cell x k : ℝ) ≤ 2 := by exact_mod_cast hc
  rw [orb_succ, Int.fract_eq_self]
  have lo := Int.fract_nonneg ((2:ℝ)^k*x)
  change 0 ≤ 2*Int.fract ((2:ℝ)^k*x) ∧ 2*Int.fract ((2:ℝ)^k*x) < 1
  constructor <;> linarith

private theorem back {x : ℝ} (a h : ℕ)
    (ok : ∀ j ≤ h+1, ¬Hit x (a+j)) (hc : cell x (a+1+h) ≤ 2) :
    orb x (a+1+h) = 2^h * orb x (a+1) := by
  induction h with
  | zero => simp
  | succ h ih =>
    have pre := ok h (by omega)
    have mid := ok (h+1) (by omega)
    have post := ok (h+2) (by omega)
    have low : cell x (a+h+1) ≤ 2 :=
      below (by simpa [Nat.add_assoc] using mid) (by simpa [Nat.add_assoc] using post)
        (by convert hc using 2; omega) (noSix pre (by simpa [Nat.add_assoc] using mid))
    have earlier := ih (fun j hj => ok j (by omega)) (by convert low using 2; omega)
    rw [show a+1+(h+1) = (a+1+h)+1 by omega, orb_double (by convert low using 2; omega),earlier,
      pow_succ]
    ring

private theorem follow {x : ℝ} (n t : ℕ) (start : cell x n = 2)
    (ok : ∀ j ≤ t+1, ¬Hit x (n+j)) (hp : 0 < t) :
    cell x (n+t) = 4 ∨ cell x (n+t) = 8 := by
  cases t with
  | zero => omega
  | succ k =>
    induction k with
    | zero =>
      have s := cell_succ x n
      have u := cell_succ x (n+1)
      have l := legal (ok 1 (by omega))
      have l' := legal (ok 2 (by omega))
      change cell x (n+1) = 4 ∨ cell x (n+1) = 8
      change cell x (n+2) = _ ∨ cell x (n+2) = _ at u
      omega
    | succ k ih =>
      have prev := ih (fun j hj => ok j (by omega)) (by omega)
      have s := cell_succ x (n+(k+1))
      have u := cell_succ x (n+(k+1)+1)
      have l := legal (ok (k+2) (by omega))
      have l' := legal (ok (k+3) (by omega))
      simp only [Nat.add_assoc] at s u ⊢
      change cell x (n+(k+2)) = _ ∨ cell x (n+(k+2)) = _ at s
      change cell x (n+(k+3)) = _ ∨ cell x (n+(k+3)) = _ at u
      change cell x (n+(k+2)) = 4 ∨ cell x (n+(k+2)) = 8
      change cell x (n+(k+3)) = 2*cell x (n+(k+2))%12 ∨
        cell x (n+(k+3)) = (2*cell x (n+(k+2))+1)%12 at u
      omega

private theorem cylinder {D m : ℕ} (p : 0 < D) {z : ℝ}
    (lo : (m:ℝ) ≤ D*z) (hi : D*z < m+1) (cross : 3*D ≤ 4*(m%D)) :
    3/4 ≤ Int.fract z := by
  let q := m/D
  let r := m%D
  have split : (r:ℝ) + (D:ℝ)*q = m := by exact_mod_cast Nat.mod_add_div m D
  have rr : (r:ℝ)+1 ≤ D := by exact_mod_cast (Nat.mod_lt m p)
  have positive : (0:ℝ)<D := by exact_mod_cast p
  have rc : 3*(D:ℝ) ≤ 4*r := by exact_mod_cast cross
  have f : ⌊z⌋ = (q:ℤ) := by
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor
    · apply le_of_mul_le_mul_left (a:= (D:ℝ)) _ positive
      nlinarith only [lo,split,show (0:ℝ)≤r by positivity]
    · apply lt_of_mul_lt_mul_left (a:= (D:ℝ)) _ positive.le
      nlinarith only [hi,split,rr]
  rw [Int.fract,f]
  push_cast
  apply le_of_mul_le_mul_left (a:= (D:ℝ)) _ positive
  nlinarith only [lo,split,rc]

/-- A positive test at shift h needs h+1 digits of history and t+2 starts of lookahead. -/
theorem local_forcing {m h t : ℕ} (hit : 3*(6*2^h) ≤ 4*(m%(6*2^h))) (scale : m ≤ 2^t)
    (x : ℝ) (a n b : ℕ) (ha : a+h+1 ≤ n) (hb : n+t+1 < b)
    (ok : ∀ i, a ≤ i → i < b → ¬ Hit x i)
    (none : ∀ i, a ≤ i → i < b → ¬(dg ((m:ℝ)*x) i = 1 ∧ dg ((m:ℝ)*x) (i+1) = 1)) :
    dg (3*x) n = 0 := by
  by_contra nz
  have nt : 0 < n := by omega
  have interior : cell x n ≠ 6 := by
    have e := noSix (ok (n-1) (by omega) (by omega))
      (show ¬Hit x ((n-1)+1) by apply ok <;> omega)
    rwa [show n-1+1=n by omega] at e
  have center : cell x n = 2 := by
    have := legal (ok n (by omega) (by omega))
    have read := (cell_read x n).1
    omega
  have near := cell_bounds x n
  rw [center] at near
  change (2:ℝ) ≤ 12*orb x n ∧ 12*orb x n < 2+1 ∧ _ at near
  have initial : orb (3*x) (n+1) = 6*orb x n - 1 := by
    have eq : orb (3*x) (n+1) = Int.fract (6*orb x n) := by
      unfold orb
      rw [show (6:ℝ)=((6:ℕ):ℝ) by norm_num, fract_mul_fract]
      congr 1
      push_cast
      ring
    rw [eq,Int.fract, show ⌊6*orb x n⌋ = 1 by
      apply Int.floor_eq_iff.mpr; push_cast; constructor <;> linarith [near.1,near.2.1]]
    norm_num
  have run := PairWindowNorm.zero_run_orb (3*x) (n+1) (n+1+t) (by omega) (by
    intro i il ir
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show n ≤ i by omega)
    have cs := follow n u center (fun j hj => ok _ (by omega) (by omega)) (by omega)
    have read := (cell_read x (n+u)).1
    omega)
  rw [initial, show n+1+t-(n+1)=t by omega] at run
  have mulsmall : (6*orb x n - 1)*m < 1 := by
    have exp : (m:ℝ) ≤ 2^t := by exact_mod_cast scale
    exact (mul_le_mul_of_nonneg_left exp (by linarith [near.1])).trans_lt run
  let j := n-h
  have rel : orb x n = 2^h * orb x j := by
    have eq := back (x:=x) (j-1) h (fun i hi => ok _ (by dsimp [j]; omega) (by dsimp [j]; omega))
      (show cell x (j-1+1+h) ≤ 2 by rw [show j-1+1+h=n by dsimp [j]; omega,center])
    rwa [show j-1+1+h=n by dsimp [j]; omega,show j-1+1=j by dsimp [j]; omega] at eq
  have e : ((6*2^h : ℕ):ℝ) * (m*orb x j) = (6*orb x n)*m := by
    push_cast; rw [rel]; ring
  have nonnegative := mul_nonneg (show (0:ℝ)≤6*orb x n-1 by linarith [near.1])
    (show (0:ℝ) ≤ m by positivity)
  have good := cylinder (z:=m*orb x j) (by positivity : 0<6*2^h)
    (by rw [e]; linarith) (by rw [e]; linarith) hit
  unfold orb at good
  rw [fract_mul_fract] at good
  apply none j (by dsimp [j]; omega) (by dsimp [j]; omega)
  apply pair_of_ge
  convert good using 2; ring


/-- A finite hit on the model transition blocks it for all real inputs. -/
theorem forces {m : ℕ} (hm : crosses m) : blocksJunction m := by
  obtain ⟨h,hit⟩ := hm
  let t := Nat.log 2 m + 1
  have scale : m ≤ 2^t := (Nat.lt_pow_succ_log_self (by decide : 1<2) m).le
  refine ⟨max h t + 1,fun x a n b ha hb =>
    local_forcing hit scale x a n b (by omega) (by omega)⟩

theorem template {m : ℕ} (avoid : ¬crosses m) (k i : ℕ) :
    ¬(dg ((m:ℝ)/(6*2^k)) i = 1 ∧ dg ((m:ℝ)/(6*2^k)) (i+1) = 1) := by
  intro found
  have bound := (HoleEntropyWall.occurs11_iff _ _).1 ((occursAt_pair_iff _ _ _ _).2 found)
  rcases le_or_gt i k with hi|hi
  · obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hi
    have eq : (2:ℝ)^i*(m/(6*2^(i+s))) = m / ((6*2^s:ℕ):ℝ) := by
      push_cast; rw [pow_add]; field_simp
    rw [eq,Int.fract_div_natCast_eq_div_natCast_mod] at bound
    apply avoid
    refine ⟨s,?_⟩
    have pos : (0:ℝ)<((6*2^s:ℕ):ℝ) := by positivity
    have good := (le_div_iff₀ pos).mp bound.1
    exact_mod_cast (show (3:ℝ)*((6*2^s:ℕ):ℝ) ≤ 4*((m%(6*2^s):ℕ):ℝ) by linarith)
  · obtain ⟨s,ei⟩ := Nat.exists_eq_add_of_le (show k+1 ≤ i by omega)
    let u := 2^s*m
    have eq : (2:ℝ)^i*(m/(6*2^k)) = u / ((3:ℕ):ℝ) := by
      rw [ei,pow_add,pow_succ]; dsimp [u]; push_cast; field_simp; ring
    rw [eq,Int.fract_div_natCast_eq_div_natCast_mod] at bound
    have h : u%3 ≤ 2 := by omega
    have hh : ((u%3:ℕ):ℝ) ≤ 2 := by exact_mod_cast h
    norm_num at bound
    linarith [bound.1]

/-- The rational input 1/(6*2^k) puts the isolated one of 3x exactly at k. -/
theorem requires_hit {m : ℕ} (H : blocksJunction m) : crosses m := by
  by_contra bad
  obtain ⟨W,p⟩ := H
  let x : ℝ := 1/(6*2^W)
  have one : ¬crosses 1 := by
    rintro ⟨h,hh⟩
    have pos := Nat.two_pow_pos h
    have small : 1%(6*2^h) ≤ 1 := Nat.mod_le _ _
    omega
  have three : ¬crosses 3 := by
    rintro ⟨h,hh⟩
    have pos := Nat.two_pow_pos h
    have small : 3%(6*2^h) ≤ 3 := Nat.mod_le _ _
    omega
  have prod (c : ℕ) : (c:ℝ)*x = c/(6*2^W) := by dsimp [x]; ring
  have obs : ∀ i, ¬Hit x i := by
    intro i h
    rcases h with pair|pair
    · exact template one W i (by simpa [x] using pair)
    · apply template three W i
      convert pair using 2 <;> dsimp [x] <;> ring_nf
  have z := p x 0 W (2*W+1) (by omega) (by omega) (fun i _ _ => obs i)
    (fun i _ _ => by rw [prod]; exact template bad W i)
  have key := dg_eq_floor (3*x) W
  have v : (2:ℝ)^W*(3*x) = 1/2 := by dsimp [x]; field_simp; ring
  rw [z,v] at key
  norm_num [Int.fract] at key

theorem iff_crosses (m : ℕ) : blocksJunction m ↔ crosses m := ⟨requires_hit,forces⟩

theorem five_mod_six {m : ℕ} (h : m%6=5) : blocksJunction m := by
  apply forces
  exact ⟨0,by simp [h]⟩

/-- The last integer bit can join the first fractional bit.  Higher tests ask whether
two adjacent bits of the integer quotient m/3 are both one. -/
theorem binary_test (m : ℕ) : crosses m ↔ m%6=5 ∨ ∃ k : ℕ, 3*2^k ≤ (m/3)%(4*2^k) := by
  have step (k : ℕ) : 3*(6*2^(k+1)) ≤ 4*(m%(6*2^(k+1))) ↔ 3*2^k ≤ (m/3)%(4*2^k) := by
    rw [show 6*2^(k+1) = 3*(4*2^k) by ring, ← Nat.mod_mul_right_div_self]
    omega
  constructor
  · rintro ⟨h,hh⟩
    cases h with
    | zero => simp at hh; omega
    | succ k => exact Or.inr ⟨k,(step k).mp hh⟩
  · rintro (hh|⟨k,hh⟩)
    · exact ⟨0,by simp [hh]⟩
    · exact ⟨k+1,(step k).mpr hh⟩

end NormalNumbers.SqrtTwoRoutes.JunctionCriterion
