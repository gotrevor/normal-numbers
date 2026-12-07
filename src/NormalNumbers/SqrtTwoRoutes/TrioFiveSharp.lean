/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FourCounts
import NormalNumbers.SqrtTwoRoutes.TripleWindowEndpoint

/-!
# The trio `x, 3x, 5x`: the sharp junction lemma

Read `../../../MAZE.md`, `JunctionCriterion.lean` and `TripleWindow.lean`.

`JunctionCriterion.local_forcing` with `m = 5` (`h = 0`, `t = 3`) zeroes the digits of `3x` on
`[a + 1, b − 4)`.  Six bans suffice for the sharper interval `[a + 1, b − 2)`, the one
`TripleWindow.triple_free_zero_run` gives for `9`: no `11` in `x` at `j + 1, j + 3`, in `3x` at
`j, j + 1`, in `5x` at `j, j + 1` (a minimal set; `experiments/.../middle_zero_min.py`).

* `five_table` (kernel, `960` paths): on the 120-cell orbit of `DepthOneKeys` (`c' = 2c + b mod 120`), a cell
  path `c₀ c₁ c₂ c₃` avoiding the six bans has digit `0` of `3x` at `j + 1`.  Without the two `5x`
  bans the table fails (`50` bad paths, `experiments/.../five_cells.py`).
* **`middle_zero_five`** (any real `x`): the six bans force `dg (3x) (j + 1) = 0`.
* **`five_free_zero_run`**: no `11` in `x, 3x, 5x` on `[N, v)` gives `dg (3x) = 0` on
  `[N + 1, v − 2)`.
* **`sqrtTwo_five_window`**: every `[N, 2N + 2)` has `11` in one of `√2`, `3√2`, `5√2`, through
  `TripleWindowEndpoint.endpoint`; **`sharp_five`**: the intercept `2` is sharp (`5√2 = 7.07…` reads `00`
  at `0`).
* `control`: the table with the two `5x` bans dropped is false (the `{1, 3}` junction).

**Weight.**  The `{1, 3, 9}` theorem with `9` replaced by `5`, at the same sharp intercept; the
uniform statement over all crossing multipliers and degrees is `TrioEleven`.  A three-way
disjunction: `√2` alone stays open.
-/

namespace NormalNumbers.SqrtTwoRoutes.TrioFiveSharp

open NormalNumbers NormalNumbers.SqrtTwoRoutes TriplePin DepthOneKeys TripleWindow
open TripleWindowEndpoint

/-- The pair `11` read from a cell code at its start. -/
def P (m c : ℕ) : Prop := code m c / 4 % 2 = 1 ∧ code m c / 2 % 2 = 1

/-- The pair test as a Boolean. -/
def pb (m c : ℕ) : Bool := code m c / 4 % 2 == 1 && code m c / 2 % 2 == 1

/-- One path of the table: some ban fails, or the digit of `3x` at `j + 1` is `0`. -/
def ok (c0 b1 b2 b3 : ℕ) : Bool :=
  let c1 := (2 * c0 + b1) % 120
  let c3 := (2 * ((2 * c1 + b2) % 120) + b3) % 120
  pb 1 c1 || pb 1 c3 || pb 3 c0 || pb 3 c1 || pb 5 c0 || pb 5 c1 || code 3 c1 / 4 % 2 == 0

/-- The table without the two `5x` bans. -/
def okNoFive (c0 b1 b2 b3 : ℕ) : Bool :=
  let c1 := (2 * c0 + b1) % 120
  let c3 := (2 * ((2 * c1 + b2) % 120) + b3) % 120
  pb 1 c1 || pb 1 c3 || pb 3 c0 || pb 3 c1 || code 3 c1 / 4 % 2 == 0

/-- **Control**: without the `5x` bans the table fails. -/
theorem control : (List.range 120).all (fun c0 => (List.range 2).all fun b1 =>
    (List.range 2).all fun b2 => (List.range 2).all fun b3 => okNoFive c0 b1 b2 b3) = false := by
  decide

/-- **The kernel table** over all `960` paths. -/
theorem five_table : (List.range 120).all (fun c0 => (List.range 2).all fun b1 =>
    (List.range 2).all fun b2 => (List.range 2).all fun b3 => ok c0 b1 b2 b3) = true := by
  decide

private theorem table_at {c0 b1 b2 b3 : ℕ} (h0 : c0 < 120) (h1 : b1 < 2) (h2 : b2 < 2)
    (h3 : b3 < 2) : ok c0 b1 b2 b3 = true := by
  have t := five_table
  simp only [List.all_eq_true, List.mem_range] at t
  exact t c0 h0 b1 h1 b2 h2 b3 h3

private theorem pb_false {m c : ℕ} (h : ¬P m c) : pb m c = false := by
  unfold P at h; unfold pb; simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]; omega

private theorem step (x : ℝ) (n : ℕ) : ∃ b < 2, cell x (n + 1) = (2 * cell x n + b) % 120 := by
  rcases cell_succ x n with h | h
  · exact ⟨0, by norm_num, by simpa using h⟩
  · exact ⟨1, by norm_num, h⟩

private theorem read {m : ℕ} (hm : m = 1 ∨ m = 3 ∨ m = 5) (x : ℝ) (n : ℕ)
    (h : ¬(dg ((m : ℝ) * x) n = 1 ∧ dg ((m : ℝ) * x) (n + 1) = 1)) : ¬P m (cell x n) := by
  obtain ⟨e1, e2⟩ := FourCounts.dg_code hm x n
  rw [e1, e2] at h
  exact h

/-- **The sharp junction lemma for `5`.** -/
theorem middle_zero_five (x : ℝ) (j : ℕ)
    (hx1 : ¬(dg x (j+1) = 1 ∧ dg x (j+2) = 1)) (hx3 : ¬(dg x (j+3) = 1 ∧ dg x (j+4) = 1))
    (hy0 : ¬(dg (3*x) j = 1 ∧ dg (3*x) (j+1) = 1))
    (hy1 : ¬(dg (3*x) (j+1) = 1 ∧ dg (3*x) (j+2) = 1))
    (hz0 : ¬(dg (5*x) j = 1 ∧ dg (5*x) (j+1) = 1))
    (hz1 : ¬(dg (5*x) (j+1) = 1 ∧ dg (5*x) (j+2) = 1)) : dg (3*x) (j+1) = 0 := by
  obtain ⟨b1, hb1, e1⟩ := step x j
  obtain ⟨b2, hb2, e2⟩ := step x (j+1)
  obtain ⟨b3, hb3, e3⟩ := step x (j+2)
  have r1 := read (m := 1) (Or.inl rfl) x (j+1) (by simpa using hx1)
  have r3 := read (m := 1) (Or.inl rfl) x (j+3) (by simpa using hx3)
  have s0 := read (m := 3) (Or.inr (Or.inl rfl)) x j (by simpa using hy0)
  have s1 := read (m := 3) (Or.inr (Or.inl rfl)) x (j+1) (by simpa using hy1)
  have t0 := read (m := 5) (Or.inr (Or.inr rfl)) x j (by simpa using hz0)
  have t1 := read (m := 5) (Or.inr (Or.inr rfl)) x (j+1) (by simpa using hz1)
  rw [e3, e2, e1] at r3
  rw [e1] at r1 s1 t1
  have key := table_at (cell_bounds x j).2.2 hb1 hb2 hb3
  simp only [ok, pb_false r1, pb_false r3, pb_false s0, pb_false s1, pb_false t0, pb_false t1,
    Bool.false_or, beq_iff_eq] at key
  have d3 := (FourCounts.dg_code (m := 3) (Or.inr (Or.inl rfl)) x (j+1)).1
  simp only [Nat.cast_ofNat] at d3
  rw [d3, e1]
  exact key

/-- **One zero run of `3x`.**  No `11` in `x`, `3x`, `5x` at starts in `[N, v)` gives
`dg (3x) i = 0` for `N + 1 ≤ i < v − 2`. -/
theorem five_free_zero_run (x : ℝ) (N v : ℕ)
    (h : ∀ i, N ≤ i → i < v →
      ¬ (OccursAt 2 x [1,1] i ∨ OccursAt 2 (3*x) [1,1] i ∨ OccursAt 2 (5*x) [1,1] i)) :
    ∀ i, N+1 ≤ i → i < v-2 → dg (3*x) i = 0 := by
  intro i hi hv
  obtain ⟨j, rfl⟩ : ∃ j, i = j+1 := ⟨i-1, by omega⟩
  have ban (y : ℝ) (k : ℕ) (hk1 : N ≤ k) (hk2 : k < v)
      (hy : OccursAt 2 y [1,1] k → OccursAt 2 x [1,1] k ∨ OccursAt 2 (3*x) [1,1] k ∨
        OccursAt 2 (5*x) [1,1] k) : ¬(dg y k = 1 ∧ dg y (k+1) = 1) :=
    fun H => h k hk1 hk2 (hy ((occursAt_pair_iff _ _ _ _).2 H))
  exact middle_zero_five x j
    (ban x (j+1) (by omega) (by omega) Or.inl) (ban x (j+3) (by omega) (by omega) Or.inl)
    (ban (3*x) j (by omega) (by omega) (fun H => Or.inr (Or.inl H)))
    (ban (3*x) (j+1) (by omega) (by omega) (fun H => Or.inr (Or.inl H)))
    (ban (5*x) j (by omega) (by omega) (fun H => Or.inr (Or.inr H)))
    (ban (5*x) (j+1) (by omega) (by omega) (fun H => Or.inr (Or.inr H)))

/-- `11` at `i` in one of `√2`, `3√2`, `5√2`. -/
abbrev fiveHit (i : ℕ) := OccursAt 2 (Real.sqrt 2) [1,1] i ∨
  OccursAt 2 (3*Real.sqrt 2) [1,1] i ∨ OccursAt 2 (5*Real.sqrt 2) [1,1] i

/-- **Sharp window of slope two on `√2, 3√2, 5√2`.** -/
theorem sqrtTwo_five_window (N : ℕ) : ∃ i, N ≤ i ∧ i < 2*N+2 ∧ fiveHit i := by
  by_cases hsmall : N ≤ 1
  · refine ⟨1, hsmall, by omega, Or.inl ?_⟩
    simpa using (digit_test 1 1).2 (by
      rw [checked_sqrt (2*(1*2^(1+2))^2) 11 (by decide) (by decide)]
      decide)
  by_contra! hn
  have absent : ∀ i, N ≤ i → i < 2*N+2 → ¬fiveHit i := by
    intro i h1 h2
    have h := hn i h1 h2
    unfold fiveHit
    tauto
  exact endpoint N (by omega) (fun i h1 h2 H => absent i h1 h2 (Or.inl H))
    (five_free_zero_run (Real.sqrt 2) N (2*N+2) absent)

theorem no_initial_five : ¬fiveHit 0 := by
  have first := (digit_test 1 0).not.mpr (by
    rw [checked_sqrt (2*(1*2^(0+2))^2) 5 (by decide) (by decide)]
    decide)
  have second := (digit_test 3 0).not.mpr (by
    rw [checked_sqrt (2*(3*2^(0+2))^2) 16 (by decide) (by decide)]
    decide)
  have third := (digit_test 5 0).not.mpr (by
    rw [checked_sqrt (2*(5*2^(0+2))^2) 28 (by decide) (by decide)]
    decide)
  norm_num only [Nat.cast_ofNat, Nat.cast_one, one_mul] at first second third
  unfold fiveHit
  tauto

/-- **The intercept `2` is sharp.** -/
theorem sharp_five (C : ℕ) : (∀ N : ℕ, ∃ i, N ≤ i ∧ i < 2*N+C ∧ fiveHit i) ↔ 2 ≤ C := by
  constructor
  · intro H
    obtain ⟨i, _, hi, hh⟩ := H 0
    by_contra! h
    exact no_initial_five ((by omega : i = 0) ▸ hh)
  · intro h N
    obtain ⟨i, h1, h2, h3⟩ := sqrtTwo_five_window N
    exact ⟨i, h1, by omega, h3⟩

end NormalNumbers.SqrtTwoRoutes.TrioFiveSharp
