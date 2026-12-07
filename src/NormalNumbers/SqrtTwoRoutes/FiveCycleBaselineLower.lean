/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FiveCycleBaselineWords
import NormalNumbers.SqrtTwoRoutes.FiveCycleBaselineRoot
import NormalNumbers.SqrtTwoRoutes.HeightMenu

/-!
# Exponent `5` is needed for the menu `{43, 55, 67}`

Read `FiveCycleBaselineWords.lean`, `FiveCycleBaselineRoot.lean` and `HeightMenu.lean`.

* `I`, `Q`, `H`: `I = 26(n + 1)`, `Q = 2^I`, height bound `H = 2^(I + 40)`.
* `qlo`, `congruence`: `Q ≥ 100000` and `Q ≡ 1 mod 24573`.
* **`avoid`**: for `m` in the menu, `m · x(Q)` has no `11` starting at any `j` with `j + 20 ≤ 5I`
  (`shadow` against `anchor_bounds` at `L = 5I − 20`).
* `A`, `B`, `C`, `coeffs`: an integer quadratic for `3 x(Q)` with coefficients `≤ H`.
* **`obstruction`**: for `β < 5`, `HeightMenu.Uniform` fails for word `11` and menu `{43, 55, 67}`
  at every `α, γ`.

**Weight.**  A lower bound on the height exponent for this menu from a quadratic witness family
varying with `n`; no upper bound, and nothing about the individual digits of `√2`.
-/

namespace NormalNumbers.SqrtTwoRoutes.FiveCycleBaselineLower
open NormalNumbers TriplePin HeightMenu FiveCycleBaselineRoot FiveCycleBaselineWords

def I (n : ℕ) := 26*(n+1)
def Q (n : ℕ) := 2^I n
def H (n : ℕ) := 2^(I n+40)

theorem qlo (n : ℕ) : 100000≤Q n := by
  have h := Nat.pow_le_pow_right (by decide : 0<2) (show 17≤I n by unfold I; omega)
  exact le_trans (by decide : 100000≤2^17) h

theorem congruence (n : ℕ) : ∃ t, Q n=1+24573*t := by
  have h : Q n%24573=1 := by
    unfold Q I
    rw [pow_mul,Nat.pow_mod]
    norm_num
  exact ⟨Q n/24573,by have d:=Nat.mod_add_div (Q n) 24573; omega⟩

theorem avoid (n j m : ℕ) (hm : member m) (hj : j+20≤5*I n) :
    ¬OccursAt 2 ((m:ℝ)*x (Q n)) [1,1] j := by
  let q := Q n
  have qp : 100000≤q := qlo n
  obtain ⟨t,qt⟩ := congruence n
  have bounds (k : ℕ) := anchor_bounds (j:=k) (I:=I n) (q:=q) rfl qt (by omega) hm
  have pos : (0:ℝ)<q := by exact_mod_cast (by omega : 0<q)
  let v := z q-1/q-(233/214)/(q:ℝ)^3
  have vr : 0≤v ∧ v*(q:ℝ)^5≤16 := residual qp
  have id : anchor q-x q=(107/49146)*v := by
    dsimp only [v,anchor,x]; field_simp [ne_of_gt pos]; ring
  have pert : 0≤anchor q-x q ∧ (anchor q-x q)*(q:ℝ)^5≤1 := by
    rw [id]; constructor
    · exact mul_nonneg (by norm_num) vr.1
    · linarith only [vr.2]
  let L := 5*I n-20
  have i26 : 26≤I n := by unfold I; omega
  have pow : (2:ℝ)^L*1048576=(q:ℝ)^5 := by
    change _=((2^(I n):ℕ):ℝ)^5
    push_cast
    rw [←pow_mul,show I n*5=L+20 by dsimp [L]; omega,pow_add]
    norm_num
  have m0 : (0:ℝ)≤ m := Nat.cast_nonneg _
  have zbound : (2:ℝ)^L*((m:ℝ)*anchor q-m*x q)*1048576≤67 := calc
    _ = (m:ℝ)*((anchor q-x q)*(q:ℝ)^5) := by rw [←pow]; ring
    _ ≤ (m:ℝ)*1 := mul_le_mul_of_nonneg_left pert.2 m0
    _ ≤ _ := by simpa using mb hm
  have margin := (bounds L).2 (by dsimp [L]; omega)
  have dom := shadow (j:=j) (L:=L) (by dsimp [L]; omega)
    (mul_le_mul_of_nonneg_left (sub_nonneg.mp pert.1) m0)
    (by linarith only [margin,zbound])
  rw [HoleEntropyWall.occurs11_iff]
  exact fun h => (not_le.mpr (lt_of_le_of_lt dom (bounds j).1)) h.1

def A : ℤ := 233*16382^2
def B (q : ℕ) : ℤ := 214*107*(q:ℤ)*16382-2*233*8298*16382
def C (q : ℕ) : ℤ := 233*8298^2-214*107*(q:ℤ)*8298+214*107^2

private theorem coeffs (q : ℕ) (qp : (100000:ℝ)≤q) :
    |(A:ℝ)|≤2^40*(q:ℝ) ∧ |(B q:ℝ)|≤2^40*(q:ℝ) ∧ |(C q:ℝ)|≤2^40*(q:ℝ) := by
  unfold A B C; push_cast
  constructor
  · apply abs_le.mpr; constructor <;> linarith only [qp]
  · constructor <;> apply abs_le.mpr <;> constructor <;> linarith only [qp]

theorem obstruction {α β γ : ℝ} (hb : β<5) :
    ¬Uniform (fun x i => ∃ m : ℕ, member m ∧ OccursAt 2 ((m:ℝ)*x) [1,1] i) α β γ := by
  intro all
  obtain ⟨n,hn⟩ := exists_nat_gt ((40*β+γ+20)/(5-β))
  have step : (n:ℝ)≤I n := by dsimp [I]; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have f := (div_lt_iff₀ (show 0<5-β by linarith)).mp hn
  have inc := mul_le_mul_of_nonneg_right step (show 0≤5-β by linarith)
  let q := Q n
  have qp : (100000:ℝ)≤q := by exact_mod_cast qlo n
  obtain ⟨quad,irr,_⟩ := parameters (qlo n)
  change 233*(z q)^2-214*(q:ℝ)*z q+214=0 at quad
  have rootY : (A:ℝ)*(3*x q)^2+(B q:ℝ)*(3*x q)+(C q:ℝ)=0 := by
    unfold A B C x; push_cast
    linear_combination (107:ℝ)^2 * quad
  have hh : (H n:ℝ)=2^40*(q:ℝ) := by
    change ((2^(I n+40):ℕ):ℝ)=2^40*((2^(I n):ℕ):ℝ)
    push_cast; rw [pow_add,mul_comm]
  obtain ⟨ha,hb',hc⟩ := coeffs q qp
  obtain ⟨i,_,limit,m,hm,occ⟩ := all (x q) A (B q) (C q) (H n) irr
    (by decide) rootY Nat.one_le_two_pow (ha.trans hh.ge) (hb'.trans hh.ge) (hc.trans hh.ge) 0
  have logH : Nat.log 2 (H n)=I n+40 := Nat.log_pow (by decide) _
  rw [logH] at limit
  push_cast at limit
  have rr : (i:ℝ)+20≤5*(I n:ℝ) := by linarith
  exact avoid n i m hm (by exact_mod_cast rr) occ

end NormalNumbers.SqrtTwoRoutes.FiveCycleBaselineLower
