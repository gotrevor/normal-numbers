/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib

/-!
# The packed four-bridge multiplier automaton

Read `FiveCycleBridges.lean`.

* `State`, `step`: four signed numerators (denominators `8191, 3, 8191, 15`) and the packed previous
  digits; one multiplier quotient bit advances all four 2-adic output streams.
* `prefixOK`, `Good`, `next`: every finite prefix of the four streams is legal.
* `seed`: the actual bridge phases at the four departures, as functions of the multiplier.
* `circleOK`, `thirteenOK`, `residueOK`: the cyclic no-`11` tests of the periodic words.
* `Row`, `rowOK`, **`positive_impossible`**, `entryOK`, **`classify`**: a finite transition table
  whose rows die on every positive input; a legal seed forces quotient `0` and residue `43`, `55` or
  `67`.

**Weight.**  The kernel machinery behind `FiveCycleMultiplierCert.only_original`; no table here.
-/

namespace NormalNumbers.SqrtTwoRoutes.FiveCycleMultiplier

structure State where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  prev : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Consume one multiplier quotient bit. Each signed numerator denotes a
remaining 2-adic digit stream with its fixed odd denominator. -/
def step (s : State) (y : ℕ) : Option State :=
  let a := s.a-833884755*(y:ℤ)
  let b := s.b-3495*(y:ℤ)
  let c := s.c-4382185*(y:ℤ)
  let d := s.d-92255565*(y:ℤ)
  let i := a%2
  let j := b%2
  let k := c%2
  let l := d%2
  let mask := i.toNat+2*j.toNat+4*k.toNat+8*l.toNat
  if s.prev &&& mask = 0 then
    some ⟨(a-8191*i)/2,(b-3*j)/2,(c-8191*k)/2,(d-15*l)/2,mask⟩
  else none

/-- Every finite prefix of the four streams is legal with the given input. -/
def prefixOK : ℕ → State → ℕ → Bool
  | 0, _, _ => true
  | n+1, s, k => ((step s (k%2)).map (fun t => prefixOK n t (k/2))).getD false

def Good (s : State) (k : ℕ) : Prop := ∀ n, prefixOK n s k=true

theorem next {s : State} {k : ℕ} (h : Good s k) :
    ∃ t, step s (k%2)=some t ∧ Good t (k/2) := by
  cases eq : step s (k%2) with
  | none => simpa [prefixOK,eq] using h 1
  | some t =>
    refine ⟨t,rfl,fun n => ?_⟩
    simpa [prefixOK,eq] using h (n+1)

/-- Actual bridge phases at the four departures. The preceding output
digit is the high bit of the source's periodic output word. -/
def seed (r : ℕ) : State :=
  ⟨-6787*(r:ℤ),
    3*((r*5383/8191:ℕ):ℤ)-2*(r:ℤ),
    8191*((r/3:ℕ):ℤ)-2766*(r:ℤ),
    15*((r*5532/8191:ℕ):ℤ)-761*(r:ℤ),
    2*(r*5383%8191/4096)+4*(r%3/2)+8*(r*5532%8191/4096)⟩

def circleOK (p x m : ℕ) : Bool :=
  let z := x*m % (2^p-1)
  z &&& ((z/2) ||| ((z%2)*2^(p-1))) == 0

def thirteenOK (s : ℕ) : Bool := circleOK 13 245 s && circleOK 13 1383 s
def residueOK (r : ℕ) : Bool := thirteenOK (r%8191) && circleOK 4 7 r

/-- A finite table lists both transitions of each state by index. A legal
last one of a finite positive input must be followed by an infinite zero tail. -/
structure Row where
  s : State
  left : ℕ
  right : ℕ
  deriving Inhabited

def atIx (rows : Array Row) (i : ℕ) : Option State :=
  if i=0 then none else (rows[i-1]?).map Row.s

def rowOK (rows : Array Row) (v : Row) : Bool :=
  decide (step v.s 0 = atIx rows v.left ∧ step v.s 1 = atIx rows v.right) &&
    match step v.s 1 with
    | none => true
    | some t => !(prefixOK 48 t 0)

theorem mem_of_at {rows : Array Row} {i : ℕ} {t : State} (eq : atIx rows i=some t) :
    ∃ v∈rows.toList, v.s=t := by
  unfold atIx at eq
  split at eq
  · contradiction
  · cases h : rows[i-1]? with
    | none => simp [h] at eq
    | some v =>
      refine ⟨v,?_,by simpa [h] using eq⟩
      exact Array.mem_toList_iff.mpr (Array.mem_of_getElem? h)

theorem positive_impossible {rows : Array Row} (ok : rows.toList.all (rowOK rows)=true)
    (k : ℕ) (kp : 0<k) (v : Row) (mem : v∈rows.toList) : ¬Good v.s k := by
  induction k using Nat.strong_induction_on generalizing v with
  | ind k ih =>
    intro good
    obtain ⟨t,eq,tail⟩ := next good
    have chk := List.all_eq_true.mp ok v mem
    unfold rowOK at chk
    have ck := Bool.and_eq_true_iff.mp chk
    have edges := of_decide_eq_true ck.1
    by_cases one : k=1
    · subst k
      change step v.s 1=some t at eq
      have bad := ck.2
      simp [eq] at bad
      exact Bool.noConfusion (bad.symm.trans (tail 48))
    · have ix : ∃ i, atIx rows i=some t := by
        rcases (by omega : k%2=0 ∨ k%2=1) with b|b
        · rw [b,edges.1] at eq; exact ⟨_,eq⟩
        · rw [b,edges.2] at eq; exact ⟨_,eq⟩
      obtain ⟨i,ii⟩ := ix
      obtain ⟨w,wm,we⟩ := mem_of_at ii
      rw [←we] at tail
      exact ih (k/2) (by omega) (by omega) w wm tail

/-- Entry - 0 is the no-transition sentinel, and surviving roots have an
explicit table index. Small zero tails discharge all non-original residues. -/
def entryOK (rows : Array Row) (r idx : ℕ) : Bool :=
  let bit := 1-r%2
  decide (step (seed r) bit=atIx rows idx) &&
    match step (seed r) bit with
    | none => true
    | some t => !(prefixOK 48 t 0) || (bit==0 && (r==43 || r==55 || r==67))

theorem classify {rows : Array Row} {r idx k : ℕ} (ok : rows.toList.all (rowOK rows)=true)
    (entry : entryOK rows r idx=true) (odd : (r+122865*k)%2=1) (good : Good (seed r) k) :
    k=0 ∧ (r=43 ∨ r=55 ∨ r=67) := by
  obtain ⟨t,eq,tail⟩ := next good
  have bp : k%2=1-r%2 := by omega
  rw [bp] at eq
  unfold entryOK at entry
  have es := Bool.and_eq_true_iff.mp entry
  have matched := of_decide_eq_true es.1
  rw [eq] at matched
  obtain ⟨v,vm,vt⟩ := mem_of_at matched.symm
  have tiny : k/2=0 := by
    by_contra! pos
    exact positive_impossible ok (k/2) (by omega) v vm (vt ▸ tail)
  have test := es.2
  simp only [eq] at test
  rw [tiny] at tail
  have zero := tail 48
  simp [zero] at test
  omega

end NormalNumbers.SqrtTwoRoutes.FiveCycleMultiplier
