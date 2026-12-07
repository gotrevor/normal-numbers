/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.JunctionCriterion
import NormalNumbers.SqrtTwoRoutes.TrioIntercepts

/-!
# The cubic-shadow family: every noncrossing multiplier pays `3 log₂ H`

Read `JunctionCriterion.lean` and `PairHeight.lean`.  The family is `PairHeight`'s small root, with
`Q = q k = 2^(k+1)`.

* `properties`, `height`: `root k` is the smaller root of `X² − 3qX + 1`.  `y = 3x` is
  irrational, with an explicit equation, coefficient bound `H k = 2^(k+5)`, and
  `log₂ (H k) = k + 5`.
* `shadow`: the first `I + s` digits of `m x` are those of `m/(3q)` while `m 2^s ≤ q²`.
* **`avoid`**: for every `m` with `¬crosses m`, `m x` avoids `11` through `3 log₂ H − O_m(1)`.  This
  holds simultaneously for every member of any finite pool of noncrossing multipliers.
* **`noncrossing_obstruction`**: for a bound `M`, `β < 3` and any `γ`, roots of large index defeat a
  start bound `β log₂ H + γ` for every noncrossing `m ≤ M` at once.
  **`all_obstruction`**: the same for `β < 1`, for all bounded multipliers.
* **`pair_vs_five`**: on the same root, `5x` first reads `11` exactly at `k`, while `x` and `3x`
  have none before `3k`.

**Weight.**  The lower half of the finite-menu height classification (`FiniteHeightMenu`): a third
multiplier lowers the height cost only if it crosses.  Varying quadratics; `√2` is untouched.
-/

namespace NormalNumbers.SqrtTwoRoutes.CubicJunction
open NormalNumbers PairSqrtCount TriplePin JunctionCriterion

/-- q=2^(k+1). The smaller root of X²−3qX+1. -/
def q (k : ℕ) := 2^(k+1)
def disc (k : ℕ) := (3*q k)^2-4
noncomputable def root (k : ℕ) : ℝ := (3*(q k:ℝ)-Real.sqrt (disc k))/2

theorem properties (k : ℕ) :
    Irrational (root k) ∧ 0<root k ∧ root k*(q k)<1 ∧
    (root k)^2-3*(q k)*(root k)+1=0 := by
  have qn : 2 ≤ q k := by unfold q; rw [pow_succ]; have := Nat.two_pow_pos k; omega
  have qr : (2:ℝ) ≤ q k := by exact_mod_cast qn
  have discNat : disc k+4=(3*q k)^2 := Nat.sub_add_cancel (by nlinarith only [qn])
  have discReal : (disc k:ℝ)+4=(3*(q k:ℝ))^2 := by exact_mod_cast discNat
  have ns : ¬ IsSquare (disc k) := by
    rintro ⟨a,ha⟩
    rw [ha] at discNat
    have hi : a < 3*q k := by
      by_contra! h
      have := Nat.mul_self_le_mul_self h
      nlinarith only [discNat,this]
    have bad := Nat.mul_self_le_mul_self (show a+1≤3*q k by omega)
    have small : a≤1 := by nlinarith only [discNat,bad]
    have smallSq := Nat.mul_self_le_mul_self small
    nlinarith only [discNat,qn,smallSq,Nat.mul_self_le_mul_self qn]
  have irr := irrational_sqrt_natCast_iff.mpr ns
  have sq := Real.sq_sqrt (show (0:ℝ) ≤ disc k by positivity)
  have nn := Real.sqrt_nonneg (disc k)
  have hi : Real.sqrt (disc k) < 3*(q k:ℝ) := by nlinarith
  have lo : 2*(q k:ℝ) < Real.sqrt (disc k) := by nlinarith [sq_nonneg ((q k:ℝ)-2)]
  have e : (root k)^2-3*(q k)*(root k)+1=0 := by unfold root; nlinarith
  have pos : 0<root k := by unfold root; linarith
  have sm : root k < q k := by unfold root; linarith
  have prod := mul_lt_mul_of_pos_right sm pos
  refine ⟨?_,pos,by nlinarith only [prod,e,pos],e⟩
  rintro ⟨r,hr⟩
  apply irr
  refine ⟨3*(q k:ℚ)-2*r,?_⟩
  push_cast
  unfold root at hr
  linarith

/-- First I+s digits of m*x are those of m/(3q), as long as m*2^s ≤ q².
For fixed m the allowable length grows as 3I, where I=k+1. -/
theorem shadow {m k s : ℕ} (budget : m*2^s ≤ (q k)^2) {j : ℕ} (hj : j<k+1+s) :
    dg ((m:ℝ)*root k) j = dg ((m:ℝ)/(6*2^k)) j := by
  obtain ⟨_,pos,sm,eq⟩ := properties k
  let L := k+1+s
  let u := m*2^s
  have uR : (u:ℝ) ≤ (q k:ℝ)^2 := by exact_mod_cast budget
  have nz : 0 ≤ (u:ℝ)*(root k)^2 := by positivity
  have tiny : (u:ℝ)*(root k)^2<1 := by
    have f := mul_le_mul_of_nonneg_right uR (sq_nonneg (root k))
    have p := mul_self_lt_mul_self (by positivity : 0≤root k*(q k)) sm
    nlinarith only [f,p]
  have model : 3*((2:ℝ)^L*(m/(6*2^k)))=u := by
    dsimp [L,u]; rw [pow_add,pow_succ]; push_cast; field_simp; ring
  have act : 3*((2:ℝ)^L*(m*root k))=u+u*(root k)^2 := by
    have h : (2:ℝ)^L*m=(u:ℝ)*q k := by
      dsimp [L,u,q]; push_cast; rw [pow_add]; ring
    have res := congrArg (fun w:ℝ => (u:ℝ)*w) eq
    linear_combination 3*root k*h-res
  have num : ((u/3:ℕ):ℝ)*3 ≤ u ∧ (u:ℝ)+1 ≤ (((u/3:ℕ):ℝ)+1)*3 := by
    constructor <;> exact_mod_cast (by omega : _)
  have fl : ⌊(2:ℝ)^L*(m*root k)⌋₊ = u/3 := by
    apply (Nat.floor_eq_iff (by positivity)).mpr; constructor <;> linarith [num.1,num.2]
  have fm : ⌊(2:ℝ)^L*(m/(6*2^k))⌋₊ = u/3 := by
    apply (Nat.floor_eq_iff (by positivity)).mpr; constructor <;> linarith [num.1,num.2]
  rw [TrioIntercepts.dg_of_floor (J:=L) (by positivity) hj,
      TrioIntercepts.dg_of_floor (J:=L) (by positivity) hj,fl,fm]

theorem avoid {m k s : ℕ} (bad : ¬crosses m) (budget : m*2^s ≤ (q k)^2)
    (j : ℕ) (hj : j+2 ≤ k+1+s) :
    ¬(dg ((m:ℝ)*root k) j=1 ∧ dg ((m:ℝ)*root k) (j+1)=1) := by
  rw [shadow budget (j:=j) (by omega),shadow budget (j:=j+1) (by omega)]
  exact template bad k j

/-- Height is bounded by a power of two, so its binary logarithm is exact. -/
def H (k : ℕ) := 2^(k+5)

theorem height (k : ℕ) :
    let y := 3*root k
    Irrational y ∧ y^2-9*(q k)*y+9=0 ∧
    (1≤H k ∧ 9*q k≤H k ∧ 9≤H k) ∧ Nat.log 2 (H k)=k+5 := by
  obtain ⟨irr,_,_,eq⟩ := properties k
  have hh : H k=16*q k := by
    unfold H q
    rw [show k+5=(k+1)+4 by omega,pow_add]
    ring
  have pos := Nat.two_pow_pos (k+1)
  change 0 < q k at pos
  refine ⟨?_,?_,by rw [hh]; omega,?_⟩
  · rintro ⟨r,hr⟩
    apply irr
    refine ⟨r/3,?_⟩
    push_cast; linarith
  · linear_combination 9*eq
  · exact Nat.log_pow (by decide) _

theorem long_prefix {m k K : ℕ} (hm : m≤2^K) (hK : K≤2*(k+1))
    (bad : ¬crosses m) {j : ℕ} (hj : j+2+K≤3*(k+1)) :
    ¬(dg ((m:ℝ)*root k) j=1 ∧ dg ((m:ℝ)*root k) (j+1)=1) := by
  let s := 2*(k+1)-K
  have budget : m*2^s≤(q k)^2 := calc
    _ ≤ 2^K*2^s := Nat.mul_le_mul_right _ hm
    _ = (q k)^2 := by
      unfold q; rw [←pow_add,←pow_mul]; congr 1; dsimp [s]; omega
  exact avoid bad budget j (by dsimp [s]; omega)

/-- Every multiplier bounded by 2^K starts with zeros up to scale k-K,
even if that multiplier can see the later rational junction. -/
theorem small_prefix {m k K j : ℕ} (hm : m≤2^K) (hj : j+K≤k) :
    dg ((m:ℝ)*root k) j=0 := by
  obtain ⟨_,pos,sm,_⟩ := properties k
  have h : 2^(j+1)*m ≤ q k := calc
    _ ≤ 2^(j+1)*2^K := Nat.mul_le_mul_left _ hm
    _ ≤ q k := by rw [←pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hr : (2:ℝ)^(j+1)*m≤q k := by exact_mod_cast h
  have v := mul_le_mul_of_nonneg_right hr pos.le
  rw [pow_succ] at v
  let z := (2:ℝ)^j*(m*root k)
  have nn : 0≤z := by dsimp [z]; positivity
  have short : 2*z<1 := by dsimp [z]; linarith only [v,sm]
  have digit := dg_eq_floor ((m:ℝ)*root k) j
  change (_:ℤ)=⌊2*Int.fract z⌋ at digit
  rw [Int.fract_eq_self.mpr ⟨nn,by linarith⟩,
    Int.floor_eq_zero_iff.mpr ⟨by positivity,short⟩] at digit
  exact_mod_cast digit

/-- At any fixed starting position, including after any prescribed finite prefix,
an additive constant and a height coefficient smaller than three fail simultaneously
for every noncrossing multiplier in any fixed bounded pool. -/
theorem noncrossing_obstruction (M N : ℕ) {β γ : ℝ} (hb : β<3) :
    ∃ k : ℕ, N≤k ∧ ∀ m≤M, ¬crosses m → ∀ j : ℕ,
      (j:ℝ)<β*Nat.log 2 (H k)+γ →
      ¬(dg ((m:ℝ)*root k) j=1 ∧ dg ((m:ℝ)*root k) (j+1)=1) := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((5*β+γ+M+2)/(3-β))
  let k := max n (max M N)
  have nk : n≤k := le_max_left _ _
  have MN : max M N≤k := le_max_right _ _
  have Mk := (le_max_left _ _).trans MN
  refine ⟨k,(le_max_right _ _).trans MN,?_⟩
  intro m hm bad j hj
  rw [(height k).2.2.2] at hj
  have lower := (div_lt_iff₀ (show 0<3-β by linarith)).mp hn
  have nr : (n:ℝ)≤k := by exact_mod_cast nk
  have inc := mul_le_mul_of_nonneg_right nr (show 0≤3-β by linarith)
  push_cast at hj
  have bound : (j:ℝ)+2+M≤3*((k:ℝ)+1) := by linarith
  apply long_prefix (K:=M) (hm.trans (Nat.lt_two_pow_self (n:=M)).le) (by omega) bad
  exact_mod_cast bound

theorem all_obstruction (M N : ℕ) {β γ : ℝ} (hb : β<1) :
    ∃ k : ℕ, N≤k ∧ ∀ m≤M, ∀ j : ℕ,
      (j:ℝ)<β*Nat.log 2 (H k)+γ → dg ((m:ℝ)*root k) j=0 := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((5*β+γ+M)/(1-β))
  let k := max n N
  have nk : n≤k := le_max_left _ _
  refine ⟨k,le_max_right _ _,?_⟩
  intro m hm j hj
  rw [(height k).2.2.2] at hj
  have lower := (div_lt_iff₀ (show 0<1-β by linarith)).mp hn
  have nr : (n:ℝ)≤k := by exact_mod_cast nk
  have inc := mul_le_mul_of_nonneg_right nr (show 0≤1-β by linarith)
  push_cast at hj
  have bound : (j:ℝ)+M≤k := by linarith
  apply small_prefix (K:=M) (hm.trans (Nat.lt_two_pow_self (n:=M)).le)
  exact_mod_cast bound

/-- On the very same root the 5-stream first hits at k, while neither of the
1- and 3-streams can hit before 3k. Positions start at zero. -/
theorem pair_vs_five {k : ℕ} (hk : 1≤k) :
    (dg (5*root k) k=1 ∧ dg (5*root k) (k+1)=1) ∧
    (∀ j<k, dg (5*root k) j=0) ∧
    ∀ m : ℕ, m=1 ∨ m=3 → ∀ j<3*k,
      ¬(dg ((m:ℝ)*root k) j=1 ∧ dg ((m:ℝ)*root k) (j+1)=1) := by
  have qlo : 4≤q k := (by decide : 4≤2^2).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have budget : 5*2^1≤(q k)^2 := by nlinarith only [Nat.mul_self_le_mul_self qlo]
  have sh (j : ℕ) (hj : j≤k+1) : dg (5*root k) j=dg (5/(6*2^k)) j := by
    simpa using shadow budget (j:=j) (by omega)
  refine ⟨?_,?_,?_⟩
  · rw [sh k (by omega),sh (k+1) le_rfl]
    apply pair_of_ge
    have eq : (2:ℝ)^k*(5/(6*2^k))=5/6 := by field_simp
    rw [eq,Int.fract_eq_self.mpr ⟨by norm_num,by norm_num⟩]
    norm_num
  · intro j hj
    rw [sh j (by omega)]
    have p : (2:ℝ)^(j+1)≤2^k := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_succ] at p
    have v : (2:ℝ)^j*(5/(6*2^k))<1/2 := by
      field_simp
      linarith only [p,show (0:ℝ)<2^j by positivity]
    have g := dg_eq_floor (5/(6*2^k)) j
    rw [Int.fract_eq_self.mpr ⟨by positivity,by linarith⟩,
      Int.floor_eq_zero_iff.mpr ⟨by positivity,by linarith⟩] at g
    exact_mod_cast g
  · intro m hm j hj
    apply long_prefix (K:=2) (by rcases hm with rfl|rfl <;> decide) (by omega) _ (by omega)
    rintro ⟨h,he⟩
    have := Nat.mod_le m (6*2^h)
    have := Nat.two_pow_pos h
    omega

end NormalNumbers.SqrtTwoRoutes.CubicJunction
