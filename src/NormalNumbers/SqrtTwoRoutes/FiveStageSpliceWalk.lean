/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FiveStageExactSplice
import NormalNumbers.SqrtTwoRoutes.FiveCycleLift

/-!
# The exact splice is a legal walk for `{43, 55, 67}`

Read `FiveStageExactSplice.lean` and `FiveCycleLift.lean`.

* `bits`, `val`, `read`, `read_append`: reverse-bit values of words.
* `B1 .. B4`, `C1 .. C4`, `s1 .. s4`: the four bridge words, the four cycle words, and the four
  cycle entry states of the triple automaton.
* `edges` (kernel): each bridge and each cycle word is a legal walk between those states.
* **`legal`**: `walk a b c d` is a legal walk from zero for all lap counts.
* **`walk_value`**: its reverse-bit value is `FiveStageExactSplice.path a b c d`.

**Weight.**  Connects the automaton (which words avoid `11` in all three multiples) to the exact
polynomial value.  Fixes the entry states and connecting words.
-/

namespace NormalNumbers.SqrtTwoRoutes.FiveStageSpliceWalk
open FiveCycleTriple FiveCycleLift FiveStageExactSplice

def bits (L u : ℕ) := (List.range L).map fun i => (u / 2^i)%2

def val : List ℕ → ℕ
  | [] => 0
  | b::bs => b+2*val bs

def read (x : ℚ) (bs : List ℕ) := block bs.length (val bs) x

theorem read_append (x : ℚ) (as bs : List ℕ) :
    read x (as++bs)=read (read x as) bs := by
  have add (u v : List ℕ) : val (u++v)=val u+2^u.length*val v := by
    induction u with
    | nil => simp [val]
    | cons a u ih => simp only [List.cons_append,val,List.length_cons,ih,pow_succ]; ring
  unfold read block
  rw [List.length_append,add,pow_add]; push_cast; field_simp; ring

def B1 := bits 21 1079939
def B2 := bits 6 42
def B3 := bits 14 5532
def B4 := bits 30 1001953998
def C1 := bits 13 4218
def C2 := bits 2 2
def C3 := bits 13 2766
def C4 := bits 4 14
def s1 : TS := ⟨22,0,28,0,34,1⟩
def s2 : TS := ⟨28,1,36,1,44,1⟩
def s3 : TS := ⟨14,1,18,1,22,1⟩
def s4 : TS := ⟨40,0,51,0,62,1⟩

def FromTo (s t : TS) (bs : List ℕ) := WalkT s bs ∧ endT s bs=t
instance (s t : TS) (bs : List ℕ) : Decidable (FromTo s t bs) :=
  inferInstanceAs (Decidable (WalkT s bs ∧ endT s bs=t))

theorem edges : FromTo zeroT s1 B1 ∧ FromTo s1 s1 C1 ∧ FromTo s1 s2 B2 ∧ FromTo s2 s2 C2 ∧
    FromTo s2 s3 B3 ∧ FromTo s3 s3 C3 ∧ FromTo s3 s4 B4 ∧ FromTo s4 s4 C4 := by decide +kernel

theorem append {s t v : TS} {a b : List ℕ} (x : FromTo s t a) (y : FromTo t v b) :
    FromTo s v (a++b) := by
  refine ⟨(walkT_append _ _ _).2 ⟨x.1,?_⟩,?_⟩
  · rw [x.2]; exact y.1
  · rw [endT_append,x.2]; exact y.2

def rep (w : List ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => rep w n ++ w

theorem repeat_loop {s : TS} {b : List ℕ} (h : FromTo s s b) (n : ℕ) : FromTo s s (rep b n) := by
  induction n with
  | zero => exact ⟨trivial,rfl⟩
  | succ n ih => exact append ih h

def walk (a b c d : ℕ) := B1++rep C1 a++B2++rep C2 b++B3++rep C3 c++B4++rep C4 d

theorem legal (a b c d : ℕ) : FromTo zeroT s4 (walk a b c d) := by
  obtain ⟨p,i,q,j,r,k,s,l⟩ := edges
  exact append (append (append (append (append (append (append p (repeat_loop i a)) q)
    (repeat_loop j b)) r) (repeat_loop k c)) s) (repeat_loop l d)

theorem read_rep (x : ℚ) (w : List ℕ) (n : ℕ) :
    read x (rep w n)=laps w.length (val w) n x := by
  induction n with
  | zero => simp [rep,laps,read,val,block]
  | succ n ih => rw [rep,read_append,ih]; rfl

/-- The same walk whose value has the four crossing coefficients is legal for the three
multipliers. -/
theorem walk_value (a b c d : ℕ) : read 0 (walk a b c d)=path a b c d := by
  unfold walk path
  simp only [read_append,read_rep]
  rfl

end NormalNumbers.SqrtTwoRoutes.FiveStageSpliceWalk
