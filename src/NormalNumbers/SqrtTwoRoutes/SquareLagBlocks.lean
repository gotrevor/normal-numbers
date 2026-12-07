/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib

/-!
# Square-schedule lag counts for 21-cell blocks on the 96-grid

Kernel-checked; ported with only this header, the docstring, the
namespace and no `#print`.  Two closed 21-step walks from cell `2` on the 96-cell graph of
`y = x / 3` (`cs false`: the class-1 7-cycle three times; `cs true`: the detour), digit = top bit
`cell / 48`.

* `legal` (kernel): every cell is below 96 with `cell mod 32` in class 1 `{2,4,8,9,17,18}`, and
  every transition, across block boundaries for all four adjacent choices, is a doubling-graph
  edge.
* `table` (kernel): lag-4, lag-7, lag-8 mismatch costs of a block given its successor.
* `counts`: for an ARBITRARY Bool schedule `b`, with `marks b T` detour blocks among the first
  `T`: `lag4(21 T) = 12 T + 2 marks`, `lag7(21 T) + flag(b 0) = 14 marks + flag(b T)`,
  `lag8(21 T) = 6 T + 8 marks`.
* `square_counts`: on the schedule marking the block just before each positive square,
  `marks = floor(sqrt T)`.

Weight.  Pure combinatorics of the two block words; the realization by an irrational real and
the bridge to the actual digits are `TrioLagCounts`.  Nothing about `sqrt 2`.
-/

namespace NormalNumbers.SqrtTwoRoutes.SquareLagBlocks


def cs : Bool → List ℕ
  | false => [2,4,9,18,36,72,49,2,4,9,18,36,72,49,2,4,9,18,36,72,49]
  | true => [2,4,8,17,34,68,41,82,68,41,82,68,41,82,68,40,81,66,36,72,49]
def state (u : Bool) (i : ℕ) := (cs u)[i]?.getD 0
def bit (u : Bool) (i : ℕ) : ℕ := state u i / 48
def flag (u : Bool) : ℕ := if u then 1 else 0
def next (u v : Bool) (i : ℕ) := if i+1<21 then state u (i+1) else state v 0
def cost (u v : Bool) (p : ℕ) : ℕ := ∑ i ∈ Finset.range 21,
  if bit u i = (if i+p<21 then bit u (i+p) else bit v (i+p-21)) then 0 else 1

theorem legal : ∀ u v : Bool, ∀ i<21,
    state u i < 96 ∧ state u i % 32 ∈ ([2,4,8,9,17,18] : List ℕ) ∧
    (next u v i = 2*state u i%96 ∨ next u v i = (2*state u i+1)%96) := by decide +kernel

theorem table : ∀ u v : Bool,
    cost u v 4 = 12+2*flag u ∧ cost u v 7 = 13*flag u+flag v ∧
    cost u v 8 = 6+8*flag u := by decide +kernel

def digits (b : ℕ → Bool) (n : ℕ) := bit (b (n/21)) (n%21)
def different (b : ℕ → Bool) (p n : ℕ) : ℕ := if digits b n = digits b (n+p) then 0 else 1
def lag (b : ℕ → Bool) (p N : ℕ) := ∑ n ∈ Finset.range N, different b p n

theorem block (b : ℕ → Bool) (p t : ℕ) (hp : p ≤ 21) :
    lag b p (21*(t+1)) = lag b p (21*t) + cost (b t) (b (t+1)) p := by
  rw [Nat.mul_succ, lag, Finset.sum_range_add]
  apply congrArg (fun n => lag b p (21*t) + n)
  unfold cost
  apply Finset.sum_congr rfl
  intro i hi
  have h := Finset.mem_range.mp hi
  have h0 : (21*t+i)/21=t := by omega
  have h1 : (21*t+i)%21=i := by omega
  let comp (v w : ℕ) : ℕ := if v=w then 0 else 1
  change comp (digits b (21*t+i)) (digits b (21*t+i+p)) = comp (bit (b t) i) _
  have left : digits b (21*t+i) = bit (b t) i := by unfold digits; rw [h0,h1]
  apply congrArg₂ comp left
  unfold digits
  by_cases H : i+p<21
  · have q : (21*t+i+p)/21=t := by omega
    have r : (21*t+i+p)%21=i+p := by omega
    rw [q,r,if_pos H]
  · have q : (21*t+i+p)/21=t+1 := by omega
    have r : (21*t+i+p)%21=i+p-21 := by omega
    rw [q,r,if_neg H]

def marks (b : ℕ → Bool) (T : ℕ) := ∑ t ∈ Finset.range T, flag (b t)

theorem counts (b : ℕ → Bool) (T : ℕ) :
    lag b 4 (21*T) = 12*T + 2*marks b T ∧
    lag b 7 (21*T) + flag (b 0) = 14*marks b T + flag (b T) ∧
    lag b 8 (21*T) = 6*T + 8*marks b T := by
  induction T with
  | zero => simp [lag,marks]
  | succ t ih =>
    obtain ⟨h4,h7,h8⟩ := table (b t) (b (t+1))
    have H4 := block b 4 t (by decide)
    have H7 := block b 7 t (by decide)
    have H8 := block b 8 t (by decide)
    have hM : marks b (t+1) = marks b t + flag (b t) := Finset.sum_range_succ _ _
    omega

/-- Choose the second block just before each positive square block boundary. -/
def squares (j : ℕ) : Bool := decide (j.sqrt < (j+1).sqrt)

theorem square_marks (T : ℕ) : marks squares T = T.sqrt := by
  induction T with
  | zero => simp [marks]
  | succ t ih =>
    have h : marks squares (t+1) = marks squares t + flag (squares t) := Finset.sum_range_succ _ _
    have hl := Nat.sqrt_le_sqrt (n := t+1) (Nat.le_succ t)
    have hu := Nat.sqrt_succ_le_succ_sqrt t
    change (t+1).sqrt ≤ t.sqrt+1 at hu
    rw [h,ih]
    change t.sqrt + flag (squares t) = (t+1).sqrt
    by_cases he : t.sqrt < (t+1).sqrt
    · simp [flag,squares,he]; omega
    · simp [flag,squares,he]; omega

theorem square_counts (T : ℕ) :
    lag squares 4 (21*T) = 12*T+2*T.sqrt ∧
    lag squares 7 (21*T)+1 = 14*T.sqrt+flag (squares T) ∧
    lag squares 8 (21*T) = 6*T+8*T.sqrt := by
  have h := counts squares T
  rw [square_marks] at h
  exact h

end NormalNumbers.SqrtTwoRoutes.SquareLagBlocks
