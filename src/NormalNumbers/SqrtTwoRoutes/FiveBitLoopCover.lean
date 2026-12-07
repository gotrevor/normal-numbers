/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib

namespace NormalNumbers.SqrtTwoRoutes.FiveBitLoopCover

def step (j d : ℕ) : ℕ := (2*j+d)%3360

def code (j m : ℕ) : ℕ := (m*j/105)%32

/-- Includes the source and the final vertex. -/
def states (j : ℕ) (ds : List ℕ) : List ℕ := ds.scanl step j

def AvoidsOnLoop (w j : ℕ) (ds : List ℕ) : Prop :=
  ds.foldl step j = j ∧ (∀ d ∈ ds, d < 2) ∧
    ∀ s ∈ states j ds, ∀ m ∈ [1,3,5,7], code s m ≠ w

instance (w j : ℕ) (ds : List ℕ) : Decidable (AvoidsOnLoop w j ds) := by
  unfold AvoidsOnLoop; infer_instance

structure Loops where
  start : ℕ
  first : List ℕ
  second : List ℕ

def Loops.good (s : Loops) (w : ℕ) : Prop :=
  s.start < 3360 ∧ 0 < s.first.length ∧ s.first.length = s.second.length ∧
    s.first.head? ≠ s.second.head? ∧
    AvoidsOnLoop w s.start s.first ∧ AvoidsOnLoop w s.start s.second

instance (s : Loops) (w : ℕ) : Decidable (s.good w) := by unfold Loops.good; infer_instance

/-- Concatenating two return loops in either order produces equal-length alternatives. -/
def alternatives (j : ℕ) (a b : List ℕ) : Loops := ⟨j,a++b,b++a⟩

def witness : Fin 3 → Loops
  | 0 => alternatives 0 [0] [1,1,0,1,0,0,1,0,0,0,0,0]
  | 1 => alternatives 3359 [1] [0,0,1,0,1,1,0,1,1,1,1,1]
  | 2 => alternatives 959 [0,0,0,0,1,1,1,1,1,1] [1,1,1]

/-- Three predetermined pairs of closed walks cover all 32 possible missing codes. -/
theorem five_bit_loops : ∀ w : Fin 32, ∃ i : Fin 3, (witness i).good w := by
  decide +kernel

/-- The first two pairs alone leave four particular words uncovered. -/
theorem first_two_residual : ∀ w : Fin 32,
    (¬ (witness 0).good w ∧ ¬ (witness 1).good w) ↔ w.val ∈ [3,7,24,28] := by
  decide +kernel

end NormalNumbers.SqrtTwoRoutes.FiveBitLoopCover
