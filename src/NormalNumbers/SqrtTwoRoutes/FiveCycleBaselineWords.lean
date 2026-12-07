/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.HoleEntropyWall

/-!
# Dyadic phases of the five-cycle anchor

Read `HoleEntropyWall.lean`.

* `member`, `anchor`: the menu `{43, 55, 67}` and `anchor q = 1383/8191 − 107/(49146 q) − 233/(98292
  q³)`.
* **`shadow`**: a downward perturbation that keeps the fractional part at position `L` above the
  scaled gap keeps every earlier floor, and lowers every earlier fractional part.
* `cycle`: for `m` in the menu and numerator `1383` or `5383`, every dyadic phase of `m a/8191` lies
  in `[1/8191, 3/4)` (kernel check over the period `13`).
* **`anchor_bounds`**: for `q = 2^I ≡ 1 mod 24573`, every dyadic phase of `m · anchor q` is below
  `3/4`, and at least `1/8191` from position `3I + 2` on.
* `endpoint`: for `I = 26(n + 1)` the phase at `5I − 7` is `(16 · 5383 m mod 8191)/8191`.

**Weight.**  The exact phase bookkeeping for the quadratic baseline family; no height or root here.
-/

namespace NormalNumbers.SqrtTwoRoutes.FiveCycleBaselineWords
open NormalNumbers

def member (m : ℕ) : Prop := m=43 ∨ m=55 ∨ m=67
noncomputable def anchor (q : ℝ) :=
  1383/8191-107/(49146*q)-233/(98292*q^3)

theorem mb {m : ℕ} (h : member m) : (m:ℝ)≤67 := by rcases h with rfl|rfl|rfl <;> norm_num

/-- A downward perturbation that keeps the final dyadic floor also keeps
every earlier floor, decreasing the fractional part at each earlier position. -/
theorem shadow {x y : ℝ} {j L : ℕ} (jl : j≤L) (xy : x≤y)
    (budget : 2^L*(y-x)≤Int.fract (2^L*y)) :
    Int.fract (2^j*x)≤Int.fract (2^j*y) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le jl
  let t : ℕ := 2^k
  let Y := (2:ℝ)^j*y
  let X := (2:ℝ)^j*x
  have tp : 0<(t:ℝ) := by dsimp [t]; positivity
  have ord : X≤Y := mul_le_mul_of_nonneg_left xy (by positivity)
  have eq (u : ℝ) : (2:ℝ)^(j+k)*u=t*(2^j*u) := by dsimp [t]; push_cast; rw [pow_add]; ring
  rw [eq,eq] at budget
  have decomp : (t:ℝ)*Y=(t:ℝ)*Int.fract Y+((t:ℤ)*⌊Y⌋:ℤ) := by push_cast; unfold Int.fract; ring
  change (t:ℝ)*(2^j*(y-x))≤Int.fract ((t:ℝ)*Y) at budget
  rw [decomp,Int.fract_add_intCast] at budget
  have nn : 0≤(t:ℝ)*Int.fract Y := mul_nonneg tp.le (Int.fract_nonneg _)
  have fl : (0:ℝ)≤(⌊(t:ℝ)*Int.fract Y⌋:ℤ) := by exact_mod_cast Int.floor_nonneg.mpr nn
  have b : Y-X≤Int.fract Y := by
    apply (mul_le_mul_iff_right₀ tp).mp
    rw [show 2^j*(y-x)=Y-X by dsimp [Y,X]; ring] at budget
    unfold Int.fract at budget ⊢ fl
    linarith
  have xid : X=Int.fract Y-(Y-X)+(⌊Y⌋:ℤ) := by unfold Int.fract; ring
  change Int.fract X≤Int.fract Y
  rw [xid,Int.fract_add_intCast,
    Int.fract_eq_self.mpr ⟨by linarith,by linarith [Int.fract_lt_one Y]⟩]
  linarith

private theorem mod13 (j : ℕ) :
    (2^j:ℕ)%8191=2^(j%13)%8191 := by
  conv_lhs => rw [←Nat.mod_add_div j 13,pow_add,pow_mul,Nat.mul_mod,Nat.pow_mod (2^13)]
  norm_num

private theorem ratio (a m j D : ℕ) :
    Int.fract ((2:ℝ)^j*(m:ℝ)*(a:ℝ)/D)=(((2^j*m*a)%D:ℕ):ℝ)/D := by
  rw [←Int.fract_div_natCast_eq_div_natCast_mod]
  push_cast; rfl

theorem cycle (j m a : ℕ) (hm : member m) (ha : a=1383 ∨ a=5383) :
    1/8191≤Int.fract ((2:ℝ)^j*m*a/8191) ∧ Int.fract ((2:ℝ)^j*m*a/8191)<3/4 := by
  have chk : ∀ i : Fin 13, ∀ b : Fin 3, ∀ c : Fin 2,
      let z := (2^i.val*(![43,55,67] b)*(![1383,5383] c))%8191
      1≤z ∧ 4*z<3*8191 := by decide +kernel
  have bd : 1≤(2^(j%13)*m*a)%8191 ∧ 4*((2^(j%13)*m*a)%8191)<3*8191 := by
    let i : Fin 13 := ⟨j%13,Nat.mod_lt _ (by decide)⟩
    rcases hm with rfl|rfl|rfl <;> rcases ha with rfl|rfl
    · exact chk i 0 0
    · exact chk i 0 1
    · exact chk i 1 0
    · exact chk i 1 1
    · exact chk i 2 0
    · exact chk i 2 1
  have e : (2^j*m*a)%8191=(2^(j%13)*m*a)%8191 := by
    rw [mul_assoc,mul_assoc,Nat.mul_mod,Nat.mul_mod (2^(j%13)),mod13]
  rw [show (8191:ℝ)=((8191:ℕ):ℝ) by norm_num,ratio,e]
  obtain ⟨lo,hi⟩ := bd
  exact ⟨by exact_mod_cast (by
      linarith only [show (1:ℝ) ≤ ((2^(j%13)*m*a)%8191:ℕ) by exact_mod_cast lo] :
    (1:ℝ)/8191≤(((2^(j%13)*m*a)%8191:ℕ):ℝ)/8191),
    by have z : 4*(((2^(j%13)*m*a)%8191:ℕ):ℝ)<3*8191 := by exact_mod_cast hi
       norm_num; linarith only [z]⟩

private theorem middle (j m : ℕ) (hm : member m) :
    Int.fract ((2:ℝ)^j*m/6)<3/4 := by
  have p (k : ℕ) : (2^(k+1)*m)%6=2 ∨ (2^(k+1)*m)%6=4 := by
    induction k with
    | zero => rcases hm with rfl|rfl|rfl <;> decide
    | succ k ih =>
      rw [pow_succ,show 2^(k+1)*2*m=2^(k+1)*m*2 by ring,Nat.mul_mod]
      omega
  have bound : (2^j*m*1)%6≤4 := by
    cases j with
    | zero => rcases hm with rfl|rfl|rfl <;> decide
    | succ j => have := p j; simp only [mul_one]; omega
  have rt := ratio 1 m j 6
  norm_num at rt
  rw [rt]
  have v : (((2^j*m)%6:ℕ):ℝ)≤4 := by exact_mod_cast (by simpa using bound : (2^j*m)%6≤4)
  linarith only [v]

private theorem shift (x y : ℝ) (N k m z : ℕ) (eq : (2:ℝ)^N*x=y+z) :
    Int.fract ((2:ℝ)^(N+k)*((m:ℝ)*x))=Int.fract ((2:ℝ)^k*m*y) := by
  have id : (2:ℝ)^(N+k)*(m*x)=2^k*m*y+((2^k*m*z:ℕ):ℝ) := by
    rw [pow_add]; push_cast; linear_combination (2:ℝ)^k*m*eq
  rw [id,Int.fract_add_natCast]

private theorem phases {I q t : ℕ} (qi : q=2^I) (qt : q=1+24573*t) (qp : 2≤q) :
    let A := 4149*t
    let B := 8191*t*(q+1)
    ((2:ℝ)^I*anchor q=1/6-233/(98292*(q:ℝ)^2)+A) ∧
    ((2:ℝ)^(3*I+2)*anchor q=5383/8191+(4*q^2*A+2*B:ℕ)) := by
  intro A B
  have qr : (q:ℝ)=1+24573*(t:ℝ) := by exact_mod_cast qt
  have nz : (q:ℝ)≠0 := by exact_mod_cast (by omega : q≠0)
  have qI : (2:ℝ)^I=q := by exact_mod_cast qi.symm
  have e1 : (2:ℝ)^I*anchor q=1/6-233/(98292*(q:ℝ)^2)+A := by
    rw [qI]; dsimp [anchor,A]; push_cast
    field_simp; rw [qr]; ring
  refine ⟨e1,?_⟩
  rw [pow_add,Nat.mul_comm 3 I,pow_mul,qI]
  dsimp [anchor,A,B]; push_cast; field_simp; rw [qr]; ring

theorem anchor_bounds {I q t j m : ℕ} (qi : q=2^I) (qt : q=1+24573*t) (qp : 2≤q)
    (hm : member m) : Int.fract ((2:ℝ)^j*(m*anchor q))<3/4 ∧
    (3*I+2≤j → 1/8191≤Int.fract ((2:ℝ)^j*(m*anchor q))) := by
  let A := 4149*t
  let B := 8191*t*(q+1)
  have qI : (2:ℝ)^I=q := by exact_mod_cast qi.symm
  have qr : (q:ℝ)=1+24573*(t:ℝ) := by exact_mod_cast qt
  have q2 : (2:ℝ)^(2*I+1)=2*(q:ℝ)^2 := by rw [pow_add,Nat.mul_comm 2 I,pow_mul,qI]; ring
  have two : (2:ℝ)≤q := by exact_mod_cast qp
  have nz : (q:ℝ)≠0 := by linarith
  have m0 : (0:ℝ)≤ m := by positivity
  have mbd := mb hm
  obtain ⟨phase1,phase2⟩ := phases qi qt qp
  by_cases early : j≤I
  · have endpoint : Int.fract ((2:ℝ)^I*((m:ℝ)*(1383/8191)))=Int.fract ((m:ℝ)*1383/8191) := by
      have eq : (2:ℝ)^I*(m*(1383/8191))=(m:ℝ)*1383/8191+((m*A:ℕ):ℝ) := by
        rw [qI,qr]; dsimp [A]; push_cast; ring
      rw [eq,Int.fract_add_natCast]
    have low : (1:ℝ)/4≤Int.fract ((m:ℝ)*1383/8191) := by
      rcases hm with rfl|rfl|rfl <;> norm_num [Int.fract]
    have pert : (2:ℝ)^I*(1383/8191-anchor q) = 107/49146+233/(98292*(q:ℝ)^2) := by
      rw [qI]; unfold anchor; field_simp; ring
    have fracPos : 0≤233/(98292*(q:ℝ)^2) := by positivity
    have fracSmall : 233/(98292*(q:ℝ)^2)≤1/1000 := by
      apply (div_le_iff₀ (by positivity : 0<98292*(q:ℝ)^2)).mpr
      nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) two 2]
    have ord : (m:ℝ)*anchor q≤ m*(1383/8191) := by
      apply mul_le_mul_of_nonneg_left _ m0
      unfold anchor; have : 0≤107/(49146*(q:ℝ)) := by positivity
      have : 0≤233/(98292*(q:ℝ)^3) := by positivity
      linarith
    have bud : 2^I*(m*(1383/8191)-(m:ℝ)*anchor q)≤Int.fract ((2:ℝ)^I*(m*(1383/8191))) := by
      rw [endpoint,
        show (2:ℝ)^I*(m*(1383/8191)-(m:ℝ)*anchor q)=m*(2^I*(1383/8191-anchor q)) by ring,pert]
      nlinarith only [low,
        mul_le_mul mbd (add_le_add_left fracSmall (107/49146)) (by positivity) (by norm_num)]
    have cut := shadow early ord bud
    have top := (cycle j m 1383 hm (Or.inl rfl)).2
    rw [show (2:ℝ)^j*(m*(1383/8191))=2^j*m*1383/8191 by ring] at cut
    exact ⟨cut.trans_lt top,by omega⟩
  by_cases late : 3*I+2≤j
  · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le late
    rw [hk,shift _ _ _ k m _ phase2]
    have z := cycle k m 5383 hm (Or.inr rfl)
    rw [show (2:ℝ)^k*m*(5383/8191)=2^k*m*5383/8191 by ring]
    exact ⟨z.2,fun _ => z.1⟩
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show I≤j by omega)
  have kn : k≤2*I+1 := by omega
  rw [hk,shift _ _ _ k m _ phase1]
  let e := 233/(98292*(q:ℝ)^2)
  have pp : 0≤e := by dsimp [e]; positivity
  have ord : (m:ℝ)*(1/6-e)≤ m*(1/6) := by nlinarith only [mul_nonneg m0 pp]
  have endF : Int.fract ((2:ℝ)^(2*I+1)*(m*(1/6)))=1/3 := by
    have eq : (2:ℝ)^(2*I+1)*(m*(1/6))=(m:ℝ)/3+((m*B:ℕ):ℝ) := by
      rw [q2]; dsimp [B]; push_cast; rw [qr]; ring
    rw [eq,Int.fract_add_natCast]; rcases hm with rfl|rfl|rfl <;> norm_num [Int.fract]
  have bd : (2:ℝ)^(2*I+1)*(m*(1/6)-(m:ℝ)*(1/6-e))≤Int.fract ((2:ℝ)^(2*I+1)*(m*(1/6))) := by
    rw [endF,q2]
    have id : 2*(q:ℝ)^2*(m*(1/6)-(m:ℝ)*(1/6-e))=(2*233/98292)*(m:ℝ) := by
      dsimp [e]; field_simp; ring
    rw [id]; linarith only [mbd]
  have cut := shadow kn ord bd
  rw [show (2:ℝ)^k*(m*(1/6))=2^k*m/6 by ring] at cut
  rw [show (2:ℝ)^k*m*(1/6-233/(98292*(q:ℝ)^2))=2^k*(m*(1/6-e)) by dsimp [e]; ring]
  exact ⟨cut.trans_lt (middle k m hm),by omega⟩

theorem endpoint {I q t m n : ℕ} (hi : I=26*(n+1)) (qi : q=2^I) (qt : q=1+24573*t) (qp : 2≤q) :
    Int.fract ((2:ℝ)^(5*I-7)*(m*anchor q))=(((16*m*5383)%8191:ℕ):ℝ)/8191 := by
  let k := 2*I-9
  have hk : 5*I-7=(3*I+2)+k := by dsimp [k]; omega
  have km : k%13=4 := by dsimp [k]; omega
  obtain ⟨_,phase⟩ := phases qi qt qp
  rw [hk,shift _ _ _ k m _ phase,show (2:ℝ)^k*m*(5383/8191)=2^k*m*5383/8191 by ring]
  change Int.fract ((2:ℝ)^k*(m:ℝ)*((5383:ℕ):ℝ)/((8191:ℕ):ℝ))=_
  rw [ratio]
  have h : 2^k%8191=16 := by rw [mod13,km]; decide
  have h' : (2^k*(m*5383))%8191=(16*(m*5383))%8191 := by
    conv_lhs => rw [Nat.mul_mod,h]
    conv_rhs => rw [Nat.mul_mod]
  simp only [Nat.cast_ofNat,Nat.mul_assoc,h']

end NormalNumbers.SqrtTwoRoutes.FiveCycleBaselineWords
