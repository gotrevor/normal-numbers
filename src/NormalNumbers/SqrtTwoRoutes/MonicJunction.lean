/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.JunctionCriterion
import NormalNumbers.SqrtTwoRoutes.TrioIntercepts

/-!
# Explicit monic square roots separate `5` from `7` at every scale

Read `JunctionCriterion.lean`.

For `p = 3 · 2^k − 1` the quadratic irrational `root k = √(p² + 1)` (a root of a monic integer
polynomial, `irrational_root`) has `√(p² + 1) − p` just to the right of `1/(6 · 2^k)`, so its
multiples copy the rational junction `1/(6 · 2^k)` through position `k + s` (`shadow`).

* **`first_five`** (`k ≥ 4`): the first `11` of `5 · root k` starts exactly at `k`.
* **`seven`** (`k ≥ 3`): `root k`, `3 · root k` and `7 · root k` avoid `11` at every start
  `j < 2k − 3`, though `3 · root k` has a `1` at `k`.
* `avoid`, `signal`: both sides for general `m` with explicit margin and location when
  `m · 2^s ≤ 2^k`.  **`family_iff`**: the uniform local junction property on this one explicit
  sequence already holds exactly when `crosses m`.

**Weight.**  The examples vary the radicand with `k` and give only finite avoidance.  They rule
out a height-independent intercept at `N = 0` for this family; a constant that depends on the
polynomial (as in `TrioEleven`) is consistent with them.
-/

namespace NormalNumbers.SqrtTwoRoutes.MonicJunction
open NormalNumbers TriplePin PairSqrtCount JunctionCriterion

def base (k : ℕ) := 3*2^k-1
noncomputable def root (k : ℕ) : ℝ := Real.sqrt ((base k : ℝ)^2+1)
private noncomputable def z (k : ℕ) := root k-base k
private noncomputable def model (k : ℕ) : ℝ := 1/(6*2^k)

theorem irrational_root (k : ℕ) : Irrational (root k) := by
  have eq : root k = Real.sqrt (((base k)^2+1 : ℕ):ℝ) := by simp [root]
  rw [eq,irrational_sqrt_natCast_iff]
  rintro ⟨b,h⟩
  have p : 0 < base k := by unfold base; have := Nat.two_pow_pos k; omega
  by_cases le : b ≤ base k
  · have := Nat.mul_le_mul le le
    nlinarith only [this,h]
  · have := Nat.mul_le_mul (show base k+1 ≤ b by omega) (show base k+1 ≤ b by omega)
    nlinarith only [this,h,p]

private theorem gap (k : ℕ) :
    0 < z k ∧ 0 ≤ 6*(2:ℝ)^k*z k-1 ∧ (2:ℝ)^k*(6*2^k*z k-1) < 1 := by
  let S := (2:ℝ)^k
  have one : (1:ℝ) ≤ S := one_le_pow₀ (by norm_num)
  have p : (base k : ℝ) = 3*S-1 := by
    unfold base S; rw [Nat.cast_sub (by have := Nat.two_pow_pos k; omega)]; push_cast; ring
  have rpos : 0 ≤ root k := Real.sqrt_nonneg _
  have sq : (root k)^2 = (base k : ℝ)^2+1 := Real.sq_sqrt (by positivity)
  have lo : 0 < z k := by unfold z; nlinarith [p,sq,sq_nonneg (root k - base k)]
  have hi : z k < 1 := by unfold z; nlinarith [p,sq,sq_nonneg (root k - (base k+1))]
  have id : 6*S*z k-1 = 2*z k-(z k)^2 := by unfold z; rw [p] at sq ⊢; nlinarith only [sq]
  have pos : 0 ≤ 6*S*z k-1 := by rw [id]; nlinarith [mul_pos lo (sub_pos.mpr hi)]
  have sp : 0 < S := by linarith
  have prod := mul_nonneg (show 0≤S-1 by linarith) lo.le
  have sc : 2*S*z k < 1 := by nlinarith only [id,sq_pos_of_pos lo,prod,lo]
  refine ⟨lo,pos,?_⟩
  change S*(6*S*z k-1)<1
  rw [id]
  nlinarith only [sc,mul_nonneg sp.le (sq_nonneg (z k))]

/-- Up through digit k+s the entire family of streams c*root k, c*2^s ≤ 2^k,
reads the same bits as c/(6*2^k).  The digit numbering starts at zero. -/
theorem shadow (k s c : ℕ) (budget : c*2^s ≤ 2^k) (j : ℕ) (hj : j ≤ k+s) :
    dg ((c:ℝ)*root k) j = dg ((c:ℝ)*model k) j := by
  have ⟨zp,lo,hi⟩ := gap k
  let u := c*2^s
  let e := 6*(2:ℝ)^k*z k-1
  have ur : (u:ℝ) ≤ (2:ℝ)^k := by exact_mod_cast budget
  have small : (u:ℝ)*e < 1 := (mul_le_mul_of_nonneg_right ur lo).trans_lt hi
  have nn : (0:ℝ) ≤ u*e := mul_nonneg (by positivity) lo
  let L := k+s+1
  have model_eq : 3*((2:ℝ)^L*(c*model k))=u := by
    dsimp [L,u,model]; rw [pow_succ,pow_add]; push_cast; field_simp; ring
  have actual : 3*((2:ℝ)^L*(c*z k))=u+u*e := by
    dsimp [L,u,e]; push_cast; rw [pow_succ,pow_add]; ring
  have pl : 0 ≤ model k := by unfold model; positivity
  have num : ((u/3:ℕ):ℝ)*3 ≤ u ∧ (u:ℝ)+1 ≤ (((u/3:ℕ):ℝ)+1)*3 := by
    constructor <;> exact_mod_cast (by omega : _)
  have fl : ⌊(2:ℝ)^L*(c*z k)⌋₊ = u/3 := by
    apply Nat.floor_eq_iff (by positivity) |>.mpr
    constructor <;> linarith [num.1,num.2]
  have fm : ⌊(2:ℝ)^L*(c*model k)⌋₊ = u/3 := by
    apply Nat.floor_eq_iff (by positivity) |>.mpr
    constructor <;> linarith [num.1,num.2]
  have mid : dg ((c:ℝ)*z k) j = dg ((c:ℝ)*model k) j := by
    rw [TrioIntercepts.dg_of_floor (J:=L) (by positivity) (by dsimp [L]; omega),
      TrioIntercepts.dg_of_floor (J:=L) (by positivity) (by dsimp [L]; omega),fl,fm]
  rw [← mid]
  have eq : (2:ℝ)^j*(c*root k) = 2^j*(c*z k) + (((2:ℤ)^j*c*(base k):ℤ):ℝ) := by
    unfold z; push_cast; ring
  exact_mod_cast (show (dg ((c:ℝ)*root k) j:ℤ) = dg ((c:ℝ)*z k) j by
    rw [dg_eq_floor,dg_eq_floor,eq,Int.fract_add_intCast])

/-- All the nonsignalling multipliers within budget avoid 11 in the SAME root prefix. -/
theorem avoid {m k s : ℕ} (bad : ¬crosses m) (budget : m*2^s ≤ 2^k) :
    ∀ j < k+s, ¬(dg ((m:ℝ)*root k) j=1 ∧ dg ((m:ℝ)*root k) (j+1)=1) := by
  intro j hj
  rw [shadow k s m budget j (by omega),shadow k s m budget (j+1) (by omega)]
  have eq : (m:ℝ)*model k = m/(6*2^k) := by unfold model; ring
  rw [eq]
  exact JunctionCriterion.template bad k j

theorem impulse {k s : ℕ} (budget : 3*2^s ≤ 2^k) : dg (3*root k) k=1 := by
  have h := shadow k s 3 budget k (by omega)
  norm_num only [Nat.cast_ofNat] at h
  rw [h]
  have read := dg_eq_floor (3*model k) k
  have val : (2:ℝ)^k*(3*model k) = 1/2 := by dsimp [model]; field_simp; norm_num
  rw [val] at read
  norm_num [Int.fract] at read
  exact_mod_cast read

private theorem small_bad {c : ℕ} (h : c ≤ 3) : ¬crosses c := by
  rintro ⟨k,hh⟩
  have pos := Nat.two_pow_pos k
  have sm := Nat.mod_le c (6*2^k)
  omega

/-- Restricting the universal local implication to this fixed sequence of monic quadratic
algebraic integers gives exactly the same multiplier criterion. -/
theorem family_iff (m : ℕ) : (∃ W : ℕ, ∀ k a n b : ℕ, a+W ≤ n → n+W < b →
    (∀ i, a ≤ i → i < b → ¬Hit (root k) i) →
    (∀ i, a ≤ i → i < b → ¬(dg ((m:ℝ)*root k) i=1 ∧ dg ((m:ℝ)*root k) (i+1)=1)) →
    dg (3*root k) n = 0) ↔ crosses m := by
  constructor
  · rintro ⟨W,H⟩
    by_contra bad
    let s := W+1
    let M := max m 3
    let k := s+M
    have budget (c : ℕ) (hc : c ≤ M) : c*2^s ≤ 2^k := by
      calc
        c*2^s ≤ 2^M*2^s := Nat.mul_le_mul_right _ (hc.trans (Nat.lt_two_pow_self (n:=M)).le)
        _ = 2^k := by rw [←pow_add,show M+s=k by dsimp [k]; omega]
    have h1 := avoid (k:=k) (s:=s) (small_bad (c:=1) (by decide)) (budget 1 (by dsimp [M]; omega))
    have h3 := avoid (k:=k) (s:=s) (small_bad (c:=3) (by decide)) (budget 3 (by dsimp [M]; omega))
    have hm := avoid bad (budget m (Nat.le_max_left _ _))
    have z := H k 0 k (k+s) (by dsimp [k,s]; omega) (by dsimp [s]; omega) (by
      intro i _ hi hit
      rcases hit with one|three
      · exact h1 i hi (by simpa using one)
      · exact h3 i hi (by simpa using three)) (fun i _ hi => hm i hi)
    have one := impulse (budget 3 (by dsimp [M]; omega))
    omega
  · intro good
    obtain ⟨W,H⟩ := forces good
    exact ⟨W,fun k => H (root k)⟩

/-- An explicit family of long simultaneous 11-free prefixes for the multipliers 1,3,7. -/
theorem seven {k : ℕ} (hk : 3 ≤ k) : dg (3*root k) k = 1 ∧
    ∀ c ∈ ([1,3,7] : List ℕ), ∀ j < 2*k-3,
      ¬(dg ((c:ℝ)*root k) j=1 ∧ dg ((c:ℝ)*root k) (j+1)=1) := by
  have budget (c : ℕ) (hc : c ≤ 8) : c*2^(k-3) ≤ 2^k := by
    calc
      c*2^(k-3) ≤ 2^3*2^(k-3) := Nat.mul_le_mul_right _ hc
      _ = 2^k := by rw [←pow_add,show 3+(k-3)=k by omega]
  refine ⟨impulse (budget 3 (by decide)),?_⟩
  intro c mem j hj
  have no7 : ¬crosses 7 := by
    rw [binary_test]; push Not
    constructor
    · decide
    · intro t
      have := Nat.mod_le (7/3) (4*2^t)
      have := Nat.two_pow_pos t
      omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  have bad : ¬crosses c := by
    rcases mem with rfl|rfl|rfl <;> first | exact no7 | exact small_bad (by decide)
  have size : c ≤ 8 := by omega
  exact avoid bad (budget c size) j (by omega)

/-- A positive arithmetic test at offset h identifies the winning stream at position k-h. -/
theorem signal {m k h s : ℕ} (hit : 3*(6*2^h) ≤ 4*(m%(6*2^h)))
    (hk : h ≤ k) (space : 1 ≤ s) (budget : m*2^s ≤ 2^k) :
    dg ((m:ℝ)*root k) (k-h)=1 ∧ dg ((m:ℝ)*root k) (k-h+1)=1 := by
  rw [shadow k s m budget (k-h) (by omega),shadow k s m budget (k-h+1) (by omega)]
  apply pair_of_ge
  have eq : (2:ℝ)^(k-h)*(m*model k) = m / ((6*2^h:ℕ):ℝ) := by
    unfold model
    conv_lhs => rw [show (2:ℝ)^k=2^(k-h)*2^h by rw [←pow_add]; congr 1; omega]
    push_cast; field_simp
  rw [eq,Int.fract_div_natCast_eq_div_natCast_mod]
  apply (le_div_iff₀ (by positivity)).mpr
  have hR : (3:ℝ)*((6*2^h:ℕ):ℝ) ≤ 4*((m%(6*2^h):ℕ):ℝ) := by exact_mod_cast hit
  linarith

/-- For 5 the first 11 starts exactly at k, while 1,3,7 still avoid it until 2k-3. -/
theorem first_five {k : ℕ} (hk : 4 ≤ k) :
    (dg (5*root k) k=1 ∧ dg (5*root k) (k+1)=1) ∧
    ∀ j<k, dg (5*root k) j=0 := by
  have budget : 5*2^1 ≤ 2^k :=
    (by decide : 5*2^1 ≤ 2^4).trans (Nat.pow_le_pow_right (by decide) hk)
  have witness := signal (k:=k) (h:=0) (by decide : 3*(6*2^0) ≤ 4*(5%(6*2^0))) (by omega)
    (by decide : 1 ≤ 1) budget
  refine ⟨by simpa using witness,?_⟩
  intro j hj
  have copied := shadow k 1 5 budget j (by omega)
  norm_num only [Nat.cast_ofNat] at copied
  rw [copied]
  have scale : (2:ℝ)^j*2 ≤ 2^k := by
    rw [←pow_succ]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have pos : 0 < (2:ℝ)^k := by positivity
  have v : (2:ℝ)^j*(5*model k) < 1/2 := by
    dsimp [model]; field_simp; linarith
  have nn : 0 ≤ (2:ℝ)^j*(5*model k) := by unfold model; positivity
  have rd := dg_eq_floor (5*model k) j
  rw [Int.fract_eq_self.mpr ⟨nn,by linarith⟩,show ⌊2*((2:ℝ)^j*(5*model k))⌋=0 by
    rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith] at rd
  exact_mod_cast rd

end NormalNumbers.SqrtTwoRoutes.MonicJunction
