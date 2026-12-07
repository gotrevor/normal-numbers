/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.OneTwentyOneRanks
import NormalNumbers.SqrtTwoRoutes.HoleEntropyWall

/-!
# Transport of the doubling orbit into the cell graph

Read `OneTwentyOneRanks.lean` and `HoleEntropyWall.lean`.

* `z`, `cell`, `exists_cell`, `idx`, `index`: the cell of each fractional part `frac(2^n x)`.
* **`next_cell`**: the next orbit point lies in `[lo, hi)` of the current cell.
* **`word_iff`**: on a stable cell, `m x` has `11` starting at `n` iff the cell label is `3` mod
  `4`.

**Weight.**  The bridge from the finite graph to actual base-2 digits of every real.
-/

namespace NormalNumbers.SqrtTwoRoutes.OneTwentyOneCells
open NormalNumbers OneTwentyOneRanks

noncomputable def z (x : ℝ) (j : ℕ) := Int.fract (2^j*x)

def cell (y : ℝ) (i : ℕ) : Prop :=
    (p i:ℝ)  ≤  (D:ℝ)*y ∧ (D:ℝ)*y  <  p (i+1)

private theorem locate {t : ℝ} (a n : ℕ)
    (l : (p a:ℝ) ≤ t) (h : t  <  (p (a+n):ℝ)) :
    ∃ i, a ≤ i ∧ i < a+n ∧ (p i:ℝ) ≤ t ∧ t < (p (i+1):ℝ) := by
  induction n with
  | zero => simp only [Nat.add_zero] at h; linarith only [l,h]
  | succ n ih =>
    by_cases last : (p (a+n):ℝ) ≤ t
    · exact ⟨a+n,by omega,by omega,last,h⟩
    · obtain ⟨i,i1,i2,i3,i4⟩ := ih (lt_of_not_ge last)
      exact ⟨i,i1,by omega,i3,i4⟩

private theorem mono {a b : ℕ} (h : a ≤ b) (bk : b ≤ K) : p a ≤ p b := by
  induction b with
  | zero =>
    have e : a=0 := by omega
    rw [e]
  | succ b ih =>
    by_cases l : a ≤ b
    · exact (ih l (by omega)).trans (ok b (by omega)).1.le
    · have e : a=b+1 := by omega
      rw [e]

theorem exists_cell (x : ℝ) (n : ℕ) : ∃ i, i < K ∧ cell (z x n) i := by
  have d : (0:ℝ) < D := by exact_mod_cast bounds.2.2
  have low := mul_nonneg d.le (Int.fract_nonneg ((2:ℝ)^n*x))
  have high := mul_lt_mul_of_pos_left (Int.fract_lt_one ((2:ℝ)^n*x)) d
  obtain ⟨i,_,ik,lb,ub⟩ := locate (t:=(D:ℝ)*z x n) 0 K
    (by rw [bounds.1,Nat.cast_zero]; exact low)
    (by rw [Nat.zero_add,bounds.2.1]; simpa only [z,mul_one] using high)
  exact ⟨i,by simpa only [Nat.zero_add] using ik,lb,ub⟩

noncomputable def idx (x : ℝ) (n : ℕ) := Classical.choose (exists_cell x n)
theorem index (x : ℝ) (n : ℕ) : idx x n < K ∧ cell (z x n) (idx x n) :=
  Classical.choose_spec (exists_cell x n)

theorem next_cell (x : ℝ) (n : ℕ) :
    lo (idx x n)  ≤  idx x (n+1) ∧ idx x (n+1) < hi (idx x n) := by
  let i := idx x n
  let j := idx x (n+1)
  obtain ⟨ik,il,iu⟩ := index x n
  obtain ⟨jk,jl,ju⟩ := index x (n+1)
  change (p i:ℝ) ≤ (D:ℝ)*z x n at il
  change (D:ℝ)*z x n < (p (i+1):ℝ) at iu
  change (p j:ℝ) ≤ (D:ℝ)*z x (n+1) at jl
  change (D:ℝ)*z x (n+1) < (p (j+1):ℝ) at ju
  obtain ⟨_,lh,hk,e1,e2,_⟩ := ok i ik
  have d : (0:ℝ) < D := by exact_mod_cast bounds.2.2
  have L : 2*(p i:ℝ)=(p (lo i):ℝ)+(turn i:ℝ)*D := by exact_mod_cast e1
  have U : 2*(p (i+1):ℝ)=(p (hi i):ℝ)+(turn i:ℝ)*D := by exact_mod_cast e2
  have pk : (p (hi i):ℝ) ≤ D := by exact_mod_cast ((mono hk (le_refl _)).trans_eq bounds.2.1)
  have lp : (0:ℝ) ≤ p (lo i) := Nat.cast_nonneg _
  have low : (p (lo i):ℝ) ≤ (D:ℝ)*(2*z x n-(turn i:ℝ)) := by linarith only [L,il]
  have high : (D:ℝ)*(2*z x n-(turn i:ℝ)) < (p (hi i):ℝ) := by linarith only [U,iu]
  have a : 0 ≤ 2*z x n-(turn i:ℝ) := nonneg_of_mul_nonneg_right (lp.trans low) d
  have b : 2*z x n-(turn i:ℝ) < 1 := by
    apply (mul_lt_mul_iff_right₀ d).mp; simpa only [z,mul_one] using high.trans_le pk
  have eq : z x (n+1)=2*z x n-(turn i:ℝ) := by
    change Int.fract (2^(n+1)*x)=_
    rw [HoleEntropyWall.orb_add,pow_one]
    change Int.fract (2*z x n)=_
    rw [←Int.fract_sub_natCast (2*z x n) (turn i),Int.fract_eq_self.mpr ⟨a,b⟩]
  rw [←eq] at low high
  constructor
  · by_contra! hn
    have h : (p (j+1):ℝ) ≤ (p (lo i):ℝ) := by
      exact_mod_cast mono (show j+1 ≤ lo i from hn) (by omega : lo i ≤ K)
    linarith only [low,ju,h]
  · by_contra! hn
    have h : (p (hi i):ℝ) ≤ (p j:ℝ) := by
      exact_mod_cast mono (show hi i ≤ j from hn) (by omega : j ≤ K)
    linarith only [high,jl,h]

theorem word_iff (m : ℕ) (x : ℝ) (n : ℕ) (hm : 0 < m) (st : stable (idx x n) m) :
    OccursAt 2 ((m:ℝ)*x) [1,1] n ↔ label m (idx x n)%4=3 := by
  let i := idx x n
  let q := label m i
  let y := z x n
  have d : (0:ℝ) < D := by exact_mod_cast bounds.2.2
  have mp : (0:ℝ) < 4*(m:ℝ) := by exact_mod_cast (by omega : 0 < 4*m)
  obtain ⟨_,lo,hi⟩ := index x n
  have sl : (q:ℝ)*D ≤ 4*(m:ℝ)*p i := by exact_mod_cast st.1
  have su : 4*(m:ℝ)*(p (i+1):ℝ) ≤ ((q:ℝ)+1)*D := by exact_mod_cast st.2
  have l : (q:ℝ) ≤ 4*(m:ℝ)*y := by
    apply (mul_le_mul_iff_left₀ d).mp
    calc
      _  ≤  4*(m:ℝ)*(p i:ℝ) := sl
      _  ≤  _ := (mul_le_mul_of_nonneg_left lo mp.le).trans_eq (by dsimp [y]; ring)
  have h : 4*(m:ℝ)*y < (q:ℝ)+1 := by
    apply (mul_lt_mul_iff_left₀ d).mp
    calc
      _ = 4*(m:ℝ)*((D:ℝ)*z x n) := by dsimp [y]; ring
      _  <  _ := mul_lt_mul_of_pos_left hi mp
      _  ≤  _ := su
  have qr : ((q%4:ℕ):ℝ)+4*((q/4:ℕ):ℝ)=(q:ℝ) := by exact_mod_cast Nat.mod_add_div q 4
  have rem : ((q%4:ℕ):ℝ) ≤ 3 := by exact_mod_cast (by omega : q%4 ≤ 3)
  have nn : (0:ℝ) ≤ (q%4:ℕ) := Nat.cast_nonneg _
  have f : Int.fract ((m:ℝ)*y)=m*y-(q/4:ℕ) := by
    rw [←Int.fract_sub_natCast ((m:ℝ)*y) (q/4)]
    exact Int.fract_eq_self.mpr ⟨by linarith only [qr,l,nn],by linarith only [h,qr,rem]⟩
  have tr : (2:ℝ)^n*(m*x)=m*y+((m:ℤ)*⌊(2:ℝ)^n*x⌋:ℤ) := by
    simp only [y,z,Int.fract,Int.cast_mul,Int.cast_natCast]; ring
  rw [HoleEntropyWall.occurs11_iff,tr,Int.fract_add_intCast,f]
  change _ ↔ q%4=3
  constructor
  · rintro ⟨yes,_⟩
    by_contra! ne
    have max : ((q%4:ℕ):ℝ) ≤ 2 := by exact_mod_cast (by omega : q%4 ≤ 2)
    linarith only [yes,h,qr,max]
  · intro eq
    have ee : ((q%4:ℕ):ℝ)=3 := by exact_mod_cast eq
    constructor  <;> linarith only [ee,qr,l,h]

end NormalNumbers.SqrtTwoRoutes.OneTwentyOneCells
