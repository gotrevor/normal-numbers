/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FiveCycleMultiplierStreams
import NormalNumbers.SqrtTwoRoutes.CarryProjection

/-!
# Pumped legal output words give a safe bridge stream

Read `FiveCycleMultiplierStreams.lean` and `CarryProjection.lean`.

* `Legal`: no adjacent ones, including the seam with the preceding digit.
* **`fixed_io`**: a fixed carry over a word whose output contains a zero is `m val ys / (2^len −
  1)`, and the output value is the residue.
* `reads`: a finite legal output word fixes the low digits read by `unaryPrefix`.
* `numerator`: the carry identity after a bridge followed by `k` destination laps.
* **`safe_of_pumped`**: if `bridge ++ rep dst k` has a legal output for arbitrarily large `k`, then
  `Safe (2^len dst − 1) z prev` with the explicit numerator; no entry-time alignment of the
  destination carry is needed.

**Weight.**  Turns the graph statement (legal walks through a bridge into a cycle) into the
arithmetic `BridgeTests` fields after concrete word evaluation.
-/

namespace NormalNumbers.SqrtTwoRoutes.FiveCycleBridgeTransfer
open CarryProjection FiveCycleMultiplierStreams

/-- No adjacent ones, including the seam with the preceding digit. -/
def Legal (prev : ℕ) : List ℕ → Prop
  | [] => True
  | y::ys => prev*y=0 ∧ Legal y ys

theorem fixed_io {m c : ℕ} (ys : List ℕ) (fixed : cOut m c ys=c)
    (containsZero : 0∈dList m c ys) :
    c=m*val ys/(2^ys.length-1) ∧ val (dList m c ys)=m*val ys%(2^ys.length-1) := by
  let d := val (dList m c ys)
  let n := 2^ys.length-1
  have small := val_ne_of_zero _ (dList_bits m c ys) containsZero
  rw [dList_length] at small
  have bound : d<n := by dsimp [d,n]; omega
  have id := carry_identity m c ys
  rw [fixed] at id
  have pw : 2^ys.length=n+1 := by dsimp [n]; have := Nat.one_le_two_pow (n:=ys.length); omega
  change 2^ys.length*c+d=m*val ys+c at id
  rw [pw,Nat.add_mul,one_mul] at id
  have valEq : m*val ys=d+n*c := by omega
  change c=m*val ys/n ∧ d=m*val ys%n
  rw [valEq,Nat.add_mul_div_left _ _ (by omega),Nat.add_mul_mod_self_left,
    Nat.div_eq_of_lt bound,Nat.mod_eq_of_lt bound,zero_add]
  exact ⟨rfl,rfl⟩

/-- A finite ordinary output word determines the same low digits as unaryPrefix
whenever their numerators differ by 2^length times an arbitrary integer. -/
theorem reads {D : ℤ} (odd : D%2=1) (ys : List ℕ) (prev : ℕ) (t : ℤ)
    (bits : ∀ b∈ys, b<2) (ok : Legal prev ys) (n : ℕ) (hn : n≤ys.length) :
    unaryPrefix D n (D*(val ys:ℤ)+2^ys.length*t) prev=true := by
  induction ys generalizing prev n with
  | nil =>
    have eq : n=0 := by simpa using hn
    subst n; rfl
  | cons b ys ih =>
    cases n with
    | zero => rfl
    | succ n =>
      have bb : b<2 := bits b (by simp)
      have bits' (v : ℕ) (hv : v∈ys) := bits v (by simp [hv])
      have bound : n≤ys.length := by simpa using hn
      obtain ⟨seam,tail⟩ := ok
      let w := D*(val ys:ℤ)+2^ys.length*t
      have id : D*(val (b::ys):ℤ)+2^(b::ys).length*t = D*b+2*w := by
        simp only [val,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,List.length_cons,pow_succ]
        dsimp [w]; ring
      have bit : (D*b+2*w)%2=b := by
        rcases (by omega : b=0 ∨ b=1) with rfl|rfl <;> simp_all
      simp only [id,unaryPrefix,bit,Int.toNat_natCast,seam,beq_self_eq_true,Bool.true_and]
      have div : (D*b+2*w-D*b)/2=w := by omega
      rw [div]
      exact ih b bits' tail n bound

private theorem val_append (a b : List ℕ) : val (a++b)=val a+2^a.length*val b := by
  induction a with
  | nil => simp [val]
  | cons x xs ih => simp only [List.cons_append,val,List.length_cons,pow_succ,ih]; ring

private theorem rep_value (ys : List ℕ) (n : ℕ) :
    ((2:ℤ)^ys.length-1)*(val (rep ys n):ℤ)=((2:ℤ)^(rep ys n).length-1)*(val ys:ℤ) := by
  induction n with
  | zero => simp [rep,val]
  | succ n ih =>
    rw [rep,val_append,List.length_append,pow_add]
    push_cast
    linear_combination (2:ℤ)^ys.length*ih

/-- Numerator after the entire finite bridge followed by k whole destination laps. -/
theorem numerator (m c : ℕ) (bridge dst : List ℕ) (k : ℕ) :
    let ys := bridge++rep dst k
    let D := (2:ℤ)^dst.length-1
    D*c+(m:ℤ)*(D*(val bridge:ℤ)-2^bridge.length*(val dst:ℤ)) =
      D*(val (dList m c ys):ℤ)+2^ys.length*(D*(cOut m c ys:ℤ)-(m:ℤ)*val dst) := by
  intro ys D
  have ci := carry_identity m c ys
  have ic : (2:ℤ)^ys.length*(cOut m c ys:ℤ)+(val (dList m c ys):ℤ)=(m:ℤ)*(val ys:ℤ)+c := by
    exact_mod_cast ci
  have va : (val ys:ℤ)=(val bridge:ℤ)+2^bridge.length*(val (rep dst k):ℤ) := by
    dsimp [ys]; rw [val_append]; push_cast; rfl
  rw [va] at ic
  have ln : (2:ℤ)^ys.length=2^bridge.length*2^(rep dst k).length := by
    dsimp [ys]; rw [List.length_append,pow_add]
  rw [ln] at ic ⊢
  dsimp [D]
  linear_combination -((2:ℤ)^dst.length-1)*ic-(m:ℤ)*2^bridge.length*rep_value dst k

/-- The graph proof need only supply ordinary legal output words for arbitrarily
long pumped destination laps; the destination carry at entry can be transient. -/
theorem safe_of_pumped (m c prev : ℕ) (bridge dst : List ℕ) (dp : 0<dst.length)
    (pumped : ∀ n : ℕ, ∃ k : ℕ, n≤k ∧ Legal prev (dList m c (bridge++rep dst k))) :
    Safe ((2:ℤ)^dst.length-1)
      (((2:ℤ)^dst.length-1)*c
        +(m:ℤ)*(((2:ℤ)^dst.length-1)*(val bridge:ℤ)-2^bridge.length*(val dst:ℤ))) prev := by
  intro n
  obtain ⟨k,nk,ok⟩ := pumped n
  let ys := bridge++rep dst k
  have len (j : ℕ) : j≤(rep dst j).length := by
    induction j with
    | zero => simp [rep]
    | succ j ih => rw [rep,List.length_append]; omega
  have enough : n≤(dList m c ys).length := by
    rw [dList_length]; dsimp [ys]; rw [List.length_append]; have := len k; omega
  have odd : ((2:ℤ)^dst.length-1)%2=1 := by
    obtain ⟨v,hv⟩ := Nat.exists_eq_succ_of_ne_zero dp.ne'
    rw [hv,pow_succ]; omega
  have num := numerator m c bridge dst k
  change _ = _ + (2:ℤ)^ys.length*_ at num
  rw [num,←dList_length m c ys]
  exact reads odd _ prev _ (dList_bits m c ys) ok n enough

end NormalNumbers.SqrtTwoRoutes.FiveCycleBridgeTransfer
