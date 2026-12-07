/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.Converse700

/-!
# All-ones cell cycles are realized by no real number

The second exceptional family of the converse census (`experiments/trio_components/
converse_census.py`): besides the exact-doubling cycles `{40, 80}`, `{24, 48, 72, 96}` (rational
phases, `Converse700.doubling_rational`), the finite-type maximal sets have simple cycles whose every
edge carries bit `1`: `{23, 47, 95, 71}` and `{39, 79}`.

* `err_ghost`: on a bit-one edge the cell error `e = 120 fract (2^n x) - cell x n` maps to `2 e - 1`.
* **`ghost_impossible`** (every real `x`): the cell cannot take a bit-one step at every `n ≥ n₀`.
  Proof: `1 - e ∈ (0, 1]` doubles at each step.
* Control: `ghost_cycles` (both cycles are closed under the bit-one step, so the lemma is not vacuous
  on the census cycles).

**Weight.**  A small dynamical lemma for the generic converse; nothing about `√2`.
-/

namespace NormalNumbers.SqrtTwoRoutes.CellGhost

open NormalNumbers TriplePin DepthOneKeys

theorem err_ghost {x : ℝ} {n : ℕ} (h : cell x (n + 1) = (2 * cell x n + 1) % 120) :
    120 * Int.fract (2 ^ (n + 1) * x) - cell x (n + 1) =
      2 * (120 * Int.fract (2 ^ n * x) - cell x n) - 1 := by
  set y := Int.fract (2 ^ n * x)
  set c := cell x n
  have hc : c < 120 := (cell_bounds x n).2.2
  have hy : Int.fract (2 ^ (n + 1) * x) = Int.fract (2 * y) := by
    rw [MenuCoverEleven.fract_two_mul_fract, show (2 : ℝ) ^ (n + 1) * x = 2 * (2 ^ n * x) by ring]
  have hfl : (⌊2 * y⌋ : ℝ) = ((c / 60 : ℕ) : ℝ) := by
    have h1 := PairSqrtCount.dg_eq_floor x n
    rw [DepthOneKeys.dg_cell] at h1
    rw [← h1]; push_cast; rfl
  have hmod : (2 * c + 1) % 120 + 120 * (c / 60) = 2 * c + 1 := by omega
  have hmodR : (((2 * c + 1) % 120 : ℕ) : ℝ) = 2 * c + 1 - 120 * ((c / 60 : ℕ) : ℝ) := by
    have := congrArg (fun t : ℕ => (t : ℝ)) hmod
    push_cast at this ⊢
    linarith
  rw [hy, h, hmodR, Int.fract, hfl]
  ring

/-- **No real orbit takes a bit-one cell step forever.** -/
theorem ghost_impossible {x : ℝ} {n₀ : ℕ}
    (h : ∀ k, cell x (n₀ + k + 1) = (2 * cell x (n₀ + k) + 1) % 120) : False := by
  set g : ℕ → ℝ := fun k => 1 - (120 * Int.fract (2 ^ (n₀ + k) * x) - cell x (n₀ + k))
  have hg : ∀ k, g k = 2 ^ k * g 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hd := err_ghost (h k)
      simp only [g] at ih ⊢
      rw [show n₀ + (k + 1) = n₀ + k + 1 by ring, hd, pow_succ]
      linear_combination 2 * ih
  have hb : ∀ k, 0 < g k ∧ g k ≤ 1 := by
    intro k
    obtain ⟨a1, a2, -⟩ := cell_bounds x (n₀ + k)
    exact ⟨by simp only [g]; linarith, by simp only [g]; linarith⟩
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / g 0) (by norm_num : (1 : ℝ) < 2)
  have := (hb k).2
  rw [hg k] at this
  rw [div_lt_iff₀ (hb 0).1] at hk
  linarith

/-- Control: the two all-ones cycles of the census are closed under the bit-one step. -/
theorem ghost_cycles :
    [23, 47, 95, 71].all (fun c => [23, 47, 95, 71].contains ((2 * c + 1) % 120)) = true ∧
      [39, 79].all (fun c => [39, 79].contains ((2 * c + 1) % 120)) = true := by decide

end NormalNumbers.SqrtTwoRoutes.CellGhost
