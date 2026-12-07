/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.CubicJunction
import NormalNumbers.SqrtTwoRoutes.HeightMenu

/-!
# The `{1, 11}` height coefficient is at least `3`

Read `CubicJunction.lean`, `HeightMenu.lean` and `RigidHeight.lean` (the upper half, which
imports this file).

For even `I = 2n + 2` and `Q = 2^I`, the rational `model n = 1/3 − 1/(21Q)` keeps both `x` and
`11x` clear of `11` at every scale.  Below scale `I` the phases of `2^j m/3` are `1/3` or `2/3` and
the correction stays small; from scale `I` on (`I` even) they run through the cycle `{1, 2, 4}/7`.

* `clearance`: for `m ∈ {1, 11}` and every `j`, `1/14 ≤ fract(2^j m · model n) ≤ 2/3`.
* `perturb`: `x n = 1/3 − root(I − 1)/7` (`CubicJunction.root`) lies below `model n` by less
  than `1/(21 Q³)`.
* `avoid`: neither `x n` nor `11 x n` has `11` at a start `j` with `j + 4 ≤ 3I`.
* `polynomial`: `y = 3 x n` is an irrational root of `49y² + (63Q − 98)y + 58 − 63Q`, height
  `H = 2^(I+7)`.
* **`obstruction`**: for `β < 3` there is no `Uniform Hit11 α β γ`, whatever `α` and `γ`.

**Weight.**  With `RigidHeight.eleven_uniform` the `{1, 11}` height coefficient is exactly `3`
(`RigidHeight.eleven_coefficient`), the same as the ratio-`3` pair.  The ratio `11` is not cheaper
in height.
-/

namespace NormalNumbers.SqrtTwoRoutes.ElevenHeightLower
open NormalNumbers PairSqrtCount TriplePin HeightMenu
def I (n : ℕ) := 2*n+2
def Q (n : ℕ) := 2^I n
noncomputable def model (n : ℕ) : ℝ := 1/3-1/(21*(Q n:ℝ))
noncomputable def x (n : ℕ) : ℝ := 1/3-CubicJunction.root (2*n+1)/7

theorem translate (a e : ℝ) (lo : 0≤Int.fract a-e) (hi : Int.fract a-e<1) :
    Int.fract (a-e)=Int.fract a-e := by
  have h : a-e=Int.fract a-e+(⌊a⌋:ℤ) := by rw [Int.fract]; ring
  rw [h,Int.fract_add_intCast,Int.fract_eq_self.mpr ⟨lo,hi⟩]

theorem three_res (j : ℕ) : 2^j%3=1 ∨ 2^j%3=2 := by
  induction j with
  | zero => decide
  | succ j ih => rw [pow_succ,Nat.mul_mod]; omega

theorem Q_res (n : ℕ) : Q n%3=1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have e : Q (n+1)=Q n*4 := by unfold Q I; rw [show 2*(n+1)+2=(2*n+2)+2 by omega,pow_add]; ring
    rw [e,Nat.mul_mod,ih]

theorem seven_res {u : ℕ} (hu : u%21=3 ∨ u%21=6 ∨ u%21=12) (j : ℕ) :
    (2^j*u)%21=3 ∨ (2^j*u)%21=6 ∨ (2^j*u)%21=12 := by
  induction j with
  | zero => simpa using hu
  | succ j ih =>
    rw [pow_succ,show 2^j*2*u=(2^j*u)*2 by ring,Nat.mul_mod]
    omega

/-- The two rational streams start on the alternating orbit and end on the
orbit {1,2,4}/7. Both stay strictly clear of the forbidden interval. -/
theorem clearance (n j m : ℕ) (hm : m=1 ∨ m=11) :
    1/14 ≤ Int.fract (2^j*((m:ℝ)*model n)) ∧ Int.fract (2^j*((m:ℝ)*model n))≤2/3 := by
  have qpos : (0:ℝ)<Q n := by unfold Q; positivity
  by_cases early : j<I n
  · let a : ℝ := (m*2^j:ℕ)/3
    let e : ℝ := (m:ℝ)*2^j/(21*Q n)
    have eq : (2:ℝ)^j*(m*model n)=a-e := by dsimp [a,e,model]; push_cast; field_simp
    have ar : Int.fract a=(((m*2^j)%3:ℕ):ℝ)/3 := by
      dsimp [a]; exact Int.fract_div_natCast_eq_div_natCast_mod
    have mr : (m*2^j)%3=1 ∨ (m*2^j)%3=2 := by
      rw [Nat.mul_mod]; have := three_res j; rcases hm with rfl|rfl <;> omega
    have aa : 1/3≤Int.fract a ∧ Int.fract a≤2/3 := by
      rw [ar]; rcases mr with h|h <;> rw [h] <;> norm_num
    have ep : 0≤e := by dsimp [e]; positivity
    have bound : m*2^j*2 ≤ 11*Q n := by
      have := Nat.pow_le_pow_right (by decide : 0<2) (show j+1≤I n by omega)
      rw [pow_succ] at this
      change m*2^j*2 ≤ 11*2^I n
      calc
        _ = m*(2^j*2) := by ring
        _ ≤ 11*(2^I n) := Nat.mul_le_mul (by omega) this
    have br : (m:ℝ)*2^j*2≤11*Q n := by exact_mod_cast bound
    have es : e≤11/42 := by dsimp [e]; apply (div_le_iff₀ (by positivity)).mpr; linarith
    rw [eq,translate a e (by linarith [aa.1]) (by linarith [aa.2])]
    constructor <;> linarith [aa.1,aa.2]
  · obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (show I n≤j by omega)
    let u := m*(7*Q n-1)
    have qp := Nat.two_pow_pos (I n)
    have hu : u%21=3 ∨ u%21=6 ∨ u%21=12 := by
      have qmod := Q_res n
      have eq : 7*Q n-1=21*(Q n/3)+6 := by omega
      dsimp [u]; rw [eq]; rcases hm with rfl|rfl <;> omega
    have eq : (2:ℝ)^(I n+s)*(m*model n)=((2^s*u:ℕ):ℝ)/21 := by
      have qone : 1≤7*Q n := by change 1≤7*2^I n; omega
      dsimp [model,u]; push_cast [Nat.cast_sub qone]; rw [pow_add]
      rw [show (2:ℝ)^I n = (Q n:ℝ) by simp [Q]]
      field_simp; ring
    rw [eq,show (21:ℝ)=((21:ℕ):ℝ) by norm_num,Int.fract_div_natCast_eq_div_natCast_mod]
    rcases seven_res hu s with h|h|h <;> rw [h] <;> norm_num

theorem perturb (n : ℕ) : 0 < model n-x n ∧ (model n-x n)*(21*(Q n:ℝ)^3)<1 := by
  obtain ⟨_,pos,small,eq⟩ := CubicJunction.properties (2*n+1)
  change CubicJunction.root (2*n+1)*(Q n)<1 at small
  change (CubicJunction.root (2*n+1))^2-3*(Q n)*(CubicJunction.root (2*n+1))+1=0 at eq
  have qp : (0:ℝ)<Q n := by unfold Q; positivity
  have d : (model n-x n)*(21*Q n)=(CubicJunction.root (2*n+1))^2 := by
    dsimp [model,x]; field_simp; linear_combination -21*eq
  have posd : 0 < model n-x n := pos_of_mul_pos_left (d ▸ sq_pos_of_pos pos) (by positivity)
  have s := mul_self_lt_mul_self (by positivity : 0≤CubicJunction.root (2*n+1)*(Q n)) small
  have dd := congrArg (fun w:ℝ => w*(Q n)^2) d
  exact ⟨posd,by nlinarith only [dd,s]⟩

theorem avoid (n j m : ℕ) (hm : m=1 ∨ m=11) (hj : j+4≤3*I n) :
    ¬OccursAt 2 ((m:ℝ)*x n) [1,1] j := by
  obtain ⟨lo,hi⟩ := clearance n j m hm
  obtain ⟨pos,small⟩ := perturb n
  let e := (2:ℝ)^j*m*(model n-x n)
  have ep : 0≤e := by dsimp [e]; positivity
  have budget : (2:ℝ)^j*16≤(Q n:ℝ)^3 := by
    have h := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hj
    rw [pow_add,show 3*I n=I n*3 by omega,pow_mul] at h
    norm_num [Q] at h ⊢
    exact h
  have m11 : (m:ℝ)≤11 := by rcases hm with rfl|rfl <;> norm_num
  have a := mul_le_mul_of_nonneg_left m11 (show (0:ℝ)≤2^j by positivity)
  have b := mul_le_mul_of_nonneg_right a pos.le
  have c := mul_le_mul_of_nonneg_right budget pos.le
  have tiny : e < 1/14 := by dsimp [e]; linarith only [b,c,small]
  have eq : (2:ℝ)^j*(m*x n)=2^j*(m*model n)-e := by dsimp [e]; ring
  rw [HoleEntropyWall.occurs11_iff,eq,translate _ _ (by linarith) (by linarith)]
  rintro ⟨a,_⟩
  linarith

def H (n : ℕ) := 2^(I n+7)

theorem polynomial (n : ℕ) :
    let y := 3*x n
    let q : ℤ := Q n
    Irrational y ∧ (49:ℝ)*y^2+((63*q-98:ℤ):ℝ)*y+((58-63*q:ℤ):ℝ)=0 ∧
    |(49:ℤ)|≤(H n:ℤ) ∧ |63*q-98|≤(H n:ℤ) ∧ |58-63*q|≤(H n:ℤ) := by
  obtain ⟨irr,_,_,eq⟩ := CubicJunction.properties (2*n+1)
  change (CubicJunction.root (2*n+1))^2-3*(Q n)*(CubicJunction.root (2*n+1))+1=0 at eq
  have q1 : 1≤Q n := Nat.one_le_two_pow
  have qz : (1:ℤ)≤Q n := by exact_mod_cast q1
  have Hq : H n = Q n*128 := by unfold H Q; rw [pow_add]; ring
  refine ⟨?_,?_,?_,?_,?_⟩
  · rintro ⟨r,hr⟩
    apply irr
    refine ⟨(1-r)*(7/3:ℚ),?_⟩
    push_cast
    change (r:ℝ)=3*(1/3-CubicJunction.root (2*n+1)/7) at hr
    linarith
  · dsimp [x]; push_cast; linear_combination 9*eq
  all_goals rw [Hq,abs_le]; push_cast; omega

theorem obstruction {α β γ : ℝ} (hb : β<3) :
    ¬Uniform (fun x i => OccursAt 2 x [1,1] i ∨ OccursAt 2 (11*x) [1,1] i) α β γ := by
  intro all
  obtain ⟨n,hn⟩ := exists_nat_gt ((7*β+γ+4)/(3-β))
  have step : (n:ℝ)≤I n := by dsimp [I]; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have f := (div_lt_iff₀ (show 0<3-β by linarith)).mp hn
  have inc := mul_le_mul_of_nonneg_right step (show 0≤3-β by linarith)
  obtain ⟨irr,eq,a,b,c⟩ := polynomial n
  obtain ⟨i,_,limit,hit⟩ := all (x n) 49 _ _ (H n) irr (by decide) eq Nat.one_le_two_pow
    (by exact_mod_cast a) (by exact_mod_cast b) (by exact_mod_cast c) 0
  have logH : Nat.log 2 (H n)=I n+7 := Nat.log_pow (by decide) _
  rw [logH] at limit
  push_cast at limit
  have rr : (i:ℝ)+4≤3*(I n:ℝ) := by linarith
  have ii : i+4≤3*I n := by exact_mod_cast rr
  rcases hit with h|h
  · exact avoid n i 1 (Or.inl rfl) ii (by simpa using h)
  · exact avoid n i 11 (Or.inr rfl) ii (by simpa using h)

end NormalNumbers.SqrtTwoRoutes.ElevenHeightLower
