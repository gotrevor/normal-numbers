/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.SquareLagBlocks
import NormalNumbers.SqrtTwoRoutes.TrioLagSharp
import NormalNumbers.SqrtTwoRoutes.TripleParity

/-!
# Exact lag counts of the irrational class-1 stream `TrioLagSharp.y`

The schedule
of `TrioLagSharp.y` marks block `k` iff `k` is a perfect square, INCLUDING `0`;
`SquareLagBlocks.squares` marks `k` iff `k + 1` is a positive square, so they differ by one
block (`marker_next`), and the detour count is `detours (t + 1) = 1 + floor(sqrt t)`.

* `real_digits`: `dg y n = SquareLagBlocks.digits marker n` for every `n` (actual digits of `y`).
* `real_count`: `TripleParity.lagc (dg y) p N = SquareLagBlocks.lag marker p N`.
* **`exact_counts`**: at `N = 21 T`, `lag4 = 12 T + 2 detours T`,
  `lag7 + 1 = 14 detours T + flag (marker T)`, `lag8 = 6 T + 8 detours T`.
* `excess_succ`: `7 lag4(21 (t + 1)) = 4 (21 (t + 1)) + 14 (1 + floor(sqrt t))`, the
  lag-4 excess over the trio-failure floor `4/7` exactly, of order `sqrt N`.

Conjunction (`SharpLagRealization.misses_eight`): with `x = 3 y`, each of `3 y, 9 y, 15 y` has at
most seven recurring quints, via `EightQuints.seven_iff` and `TrioLagSharp.class_quints`.  Not
duplicated here.

Weight.  A sharpness control for the lag-4 endpoint: no path argument, with or without the
`sqrt N` lag-7 floor, raises the floor `4/7`.  The stream is not claimed algebraic; nothing about
`sqrt 2`.
-/

namespace NormalNumbers.SqrtTwoRoutes.SharpLagRealization


open NormalNumbers TriplePin TripleParity TrioLagSharp
open SquareLagBlocks

def marker (k : ℕ) : Bool := decide (k.sqrt*k.sqrt=k)

theorem marker_iff (k : ℕ) : marker k = true ↔ IsSq k := by
  rw [show IsSq k ↔ k.sqrt*k.sqrt=k from Nat.exists_mul_self k]
  simp [marker]

theorem marker_next (k : ℕ) : marker (k+1) = squares k := by
  apply Bool.eq_iff_iff.mpr
  rw [marker_iff]
  simp only [squares,decide_eq_true_eq]
  constructor
  · rintro ⟨u,hu⟩
    have h : k.sqrt < u := Nat.sqrt_lt.mpr (by omega)
    simpa [← hu] using h
  · intro h
    have l := Nat.sqrt_lt.mp h
    have u := Nat.sqrt_le (k+1)
    exact ⟨(k+1).sqrt,by omega⟩

def detours : ℕ → ℕ
  | 0 => 0
  | t+1 => 1+t.sqrt

theorem detours_eq (T : ℕ) : marks marker T = detours T := by
  cases T with
  | zero => simp [marks,detours]
  | succ t =>
    rw [marks,Finset.sum_range_succ']
    simp only [marker_next]
    change marks squares t + 1 = 1+t.sqrt
    rw [square_marks]; omega

theorem read_table : ∀ u : Bool, ∀ i < 21, bit u i =
    PowThreeCells.walkQ 96 2 21 (if u then UB else UA) i / 48 := by decide +kernel

theorem real_digits (n : ℕ) : dg y n = digits marker n := by
  let k := n/21
  let i := n%21
  have hi : i < 21 := Nat.mod_lt _ (by decide)
  have hn : n=21*k+i := (Nat.div_add_mod n 21).symm
  have hb : B k = (if marker k then UB else UA) := by
    classical
    unfold B DiophantineControl.sel
    by_cases he : IsSq k
    · rw [if_pos he,(marker_iff k).mpr he]; rfl
    · have hf : marker k=false := by cases h : marker k <;> simp_all [marker_iff]
      rw [if_neg he,hf]; rfl
  rw [dg_y, show PowThreeBridge.cellQ 96 y n = PowThreeBridge.cellQ 96 y (21*k+i) by rw [← hn],
    cell_y k i hi.le, hb]
  exact (read_table (marker k) i hi).symm

theorem real_count (p N : ℕ) : lagc (dg y) p N = lag marker p N := by
  rw [lagc,Finset.card_filter]
  unfold lag
  apply Finset.sum_congr rfl
  intro n _
  unfold different
  rw [real_digits,real_digits]
  split_ifs <;> simp_all

theorem exact_counts (T : ℕ) :
    lagc (dg y) 4 (21*T) = 12*T+2*detours T ∧
    lagc (dg y) 7 (21*T)+1 = 14*detours T+flag (marker T) ∧
    lagc (dg y) 8 (21*T) = 6*T+8*detours T := by
  simpa only [real_count,detours_eq,show flag (marker 0)=1 from rfl] using counts marker T

/-- **The lag-4 excess of `y` over the trio-failure floor**, exactly. -/
theorem excess_succ (t : ℕ) :
    7 * lagc (dg y) 4 (21 * (t + 1)) = 4 * (21 * (t + 1)) + 14 * (1 + t.sqrt) := by
  rw [(exact_counts (t + 1)).1]
  simp only [detours]
  ring

end NormalNumbers.SqrtTwoRoutes.SharpLagRealization
