/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.OneTwentyOneCells

/-!
# Eventual forcing: `{25, 31, 49}` clear forever makes `121` eventually clear

Read `OneTwentyOneCells.lean`.

* `clear`, `digit`, `count`: triple avoidance at a start, the `121` hit indicator, hit counts.
* **`finite_bound`**: on any window whose starts are all clear for the triple, `121 x` has at most
  `10` starts of `11`.
* **`infinite_bound`**: if the triple stays clear forever from `N`, at most `7`.
* **`eventual`**: then `121 x` eventually avoids `11`.

**Weight.**  The exact sense in which `121` is forced: same-position forcing fails
(`OneTwentyOneSeparator`) but eventual forcing holds, with uniform bounds `10` and `7`, both
attained (`OneTwentyOneSharp`).  Every real, no normality assumption.
-/

namespace NormalNumbers.SqrtTwoRoutes.OneTwentyOneForcing
open NormalNumbers OneTwentyOneCells OneTwentyOneRanks

def clear (x : ℝ) (n : ℕ) : Prop := ¬OccursAt 2 (25*x) [1,1] n ∧
    ¬OccursAt 2 (31*x) [1,1] n ∧ ¬OccursAt 2 (49*x) [1,1] n

noncomputable def digit (x : ℝ) (n : ℕ) : ℕ := by
  classical
  exact if OccursAt 2 (121*x) [1,1] n then 1 else 0

noncomputable def count (x : ℝ) (N : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => count x N t + digit x (N+t)

private theorem data_at (x : ℝ) (n : ℕ) :
    (clear x n → safe (idx x n)) ∧ digit x n=hit (idx x n) ∧
    (safe (idx x n) →
      hit (idx x n)+full (idx x (n+1)) ≤ full (idx x n) ∧
      (life (idx x n) ≠ 255 → life (idx x (n+1)) < life (idx x n)) ∧
      (life (idx x (n+1))=255 → life (idx x n)=255 →
        hit (idx x n)+future (idx x (n+1)) ≤ future (idx x n))) := by
  let i := idx x n
  let j := idx x (n+1)
  obtain ⟨_,_,_,_,_,_,_,s1,s2,s3,s4,edges⟩ := ok i (index x n).1
  have a := word_iff 25 x n (by decide) s1
  have b := word_iff 31 x n (by decide) s2
  have c := word_iff 49 x n (by decide) s3
  have d := word_iff 121 x n (by decide) s4
  norm_num only [Nat.cast_ofNat] at a b c d
  have r := next_cell x n
  obtain ⟨t,eq⟩ := Nat.exists_eq_add_of_le r.1
  refine ⟨fun h => ⟨fun z => h.1 (a.mpr z),fun z => h.2.1 (b.mpr z),fun z => h.2.2 (c.mpr z)⟩,?_,?_⟩
  · classical
    unfold digit hit; simp only [d]
  · have h := edges ⟨t,by dsimp [i]; omega⟩
    change step i (lo i+t) at h
    rw [←eq] at h
    exact h

/-- At most ten starting positions for 121 can be hits on any finite interval
whose corresponding starts are all clear for the triple. -/
theorem finite_bound (x : ℝ) (N t : ℕ) (hc : ∀ k < t, clear x (N+k)) :
    count x N t ≤ 10 := by
  have telescope (u : ℕ) (hu : u ≤ t) :
      count x N u+full (idx x (N+u)) ≤ full (idx x N) := by
    induction u with
    | zero => simp [count]
    | succ k ih =>
      have prev := ih (by omega)
      obtain ⟨a,b,c⟩ := data_at x (N+k)
      have s := (c (a (hc k (by omega)))).1
      rw [count,b,←Nat.add_assoc]
      omega
  have h := telescope t (le_refl _)
  obtain ⟨_,_,_,_,_,bound,_⟩ := ok _ (index x N).1
  omega

private theorem lives (x : ℝ) (N : ℕ) (hc : ∀ k ≥ N, clear x k) :
    ∀ n ≥ N, life (idx x n)=255 := by
  classical
  by_contra! bad
  obtain ⟨n,hn,ne⟩ := bad
  let P := fun v : ℕ => ∃ n ≥ N, life (idx x n)=v ∧ v ≠ 255
  have has : ∃ v, P v := ⟨_,n,hn,rfl,ne⟩
  obtain ⟨j,hj,eq,diff⟩ := Nat.find_spec has
  obtain ⟨a,_,c⟩ := data_at x j
  have small := (c (a (hc j hj))).2.1 (eq ▸ diff)
  have cap : life (idx x j) < 256 := Nat.mod_lt _ (by decide : 0 < 2^8)
  have later : P (life (idx x (j+1))) := ⟨j+1,by omega,rfl,by omega⟩
  have min := Nat.find_min' has later
  omega

/-- With an infinite clear continuation, at most seven hits of 121 can occur. -/
theorem infinite_bound (x : ℝ) (N : ℕ) (hc : ∀ k ≥ N, clear x k) (t : ℕ) :
    count x N t ≤ 7 := by
  have life_at := lives x N hc
  have telescope (u : ℕ) : count x N u+future (idx x (N+u)) ≤ future (idx x N) := by
    induction u with
    | zero => simp [count]
    | succ k ih =>
      obtain ⟨a,b,c⟩ := data_at x (N+k)
      have s := (c (a (hc _ (by omega)))).2.2 (life_at _ (by omega)) (life_at _ (by omega))
      rw [count,b,←Nat.add_assoc]
      omega
  obtain ⟨_,_,_,_,_,_,bound,_⟩ := ok _ (index x N).1
  have h := telescope t
  omega

theorem eventual (x : ℝ) (N : ℕ) (hc : ∀ k ≥ N, clear x k) :
    ∃ M ≥ N, ∀ j ≥ M, ¬OccursAt 2 (121*x) [1,1] j := by
  classical
  let P := fun v : ℕ => ∃ j ≥ N, future (idx x j)=v
  have has : ∃ v, P v := ⟨_,N,le_refl _,rfl⟩
  obtain ⟨M,hM,min⟩ := Nat.find_spec has
  have life_at := lives x N hc
  have dec (j : ℕ) (hj : N ≤ j) : digit x j+future (idx x (j+1)) ≤ future (idx x j) := by
    obtain ⟨a,b,c⟩ := data_at x j
    rw [b]; exact (c (a (hc _ hj))).2.2 (life_at _ (by omega)) (life_at _ hj)
  refine ⟨M,hM,?_⟩
  intro j hj
  have mono : future (idx x j) ≤ future (idx x M) := by
    induction j, hj using Nat.le_induction with
    | base => exact le_refl _
    | succ k hk ih =>
      have h := dec k (by omega)
      exact (Nat.le_add_left _ _).trans (h.trans ih)
  intro occ
  have low := Nat.find_min' has (show P (future (idx x (j+1))) from ⟨_,by omega,rfl⟩)
  have h := dec j (by omega)
  rw [digit,if_pos occ] at h
  omega

end NormalNumbers.SqrtTwoRoutes.OneTwentyOneForcing
