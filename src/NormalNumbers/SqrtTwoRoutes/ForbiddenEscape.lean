/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.UniversalEscapeWord

/-!
# Visible forbidden words: a word of `x` alone that no path of a cell set can read forces escape

`readFrom C c u`: some path of cells inside
the mask `C`, starting at `c` (edges `c → 2c, 2c + 1 mod 120`), reads the binary word `u`
(digit of a cell `= c / 60`).  `readable C u`: from some start cell.

* `read_of_trapped`: if the orbit of `x` stays in `C` from `N` on, every word occurring in `x` at
  `n ≥ N` is readable inside `C`.
* **`escape_of_forbidden`**: if `u` is not readable inside `C` and occurs in `x` at arbitrarily
  late positions, then `x` escapes `C`.  Every real `x`.
* The maximal set `c700` (witness key `(7, 0, 0)`, 41 cells, `c700_mem`): its minimal forbidden
  words are `111, 1011, 1101, 00000, 000010` (`forb700_ok`: none readable; `forb700_minimal`:
  both maximal proper factors of each are readable).  **`escape700`**: recurrence in `x` of any
  of the five gives `Escapes c700 x`.

**Weight.**  The sufficient direction only, for one of the 42 sets.  It turns the escape of this
set into a five-way word-recurrence disjunction in the single stream `x`.  For `√2` none of the
five is known to recur.
-/

namespace NormalNumbers.SqrtTwoRoutes.ForbiddenEscape

open NormalNumbers TriplePin DepthOneKeys TrioMaximalComponents UniversalEscapeWord

/-- Some path inside `C` from `c` reads `u`. -/
def readFrom (C : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | c, d :: rest => C.testBit c && c / 60 == d &&
      (rest.isEmpty || readFrom C (2 * c % 120) rest || readFrom C ((2 * c + 1) % 120) rest)

/-- Some path inside `C` reads `u`. -/
def readable (C : ℕ) (u : List ℕ) : Bool := (List.range 120).any fun c => readFrom C c u

theorem read_of_trapped {x : ℝ} {C N : ℕ} (H : ∀ n, N ≤ n → C.testBit (cell x n) = true) :
    ∀ (u : List ℕ) (n : ℕ), N ≤ n → OccursAt 2 x u n → readFrom C (cell x n) u = true := by
  intro u
  induction u with
  | nil => intro n _ _; rfl
  | cons d rest ih =>
    intro n hn ho
    have hd : cell x n / 60 = d := by
      rw [← dg_cell]
      show digitOf 2 (Int.fract x) n = d
      have h0 := ho 0 (by simp)
      simp only [add_zero, List.getElem_cons_zero] at h0
      exact h0
    simp only [readFrom, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
    refine ⟨⟨H n hn, hd⟩, ?_⟩
    rcases rest with _ | ⟨e, rest'⟩
    · left; left; rfl
    · have hdrop : OccursAt 2 x (e :: rest') (n + 1) := by
        have := occurs_drop ho 1
        simpa using this
      have hr := ih (n + 1) (by omega) hdrop
      rcases cell_succ x n with h | h
      · left; right; rw [← h]; exact hr
      · right; rw [← h]; exact hr

/-- **A recurring word that `C` cannot read forces escape from `C`.** -/
theorem escape_of_forbidden {x : ℝ} {C : ℕ} {u : List ℕ} (hu : readable C u = false)
    (hrec : ∀ N, ∃ n, N ≤ n ∧ OccursAt 2 x u n) : Escapes C x := by
  intro N
  by_contra hno
  push Not at hno
  have H : ∀ n, N ≤ n → C.testBit (cell x n) = true := fun n hn => by
    simpa using hno n hn
  obtain ⟨n, hn, ho⟩ := hrec N
  have hr := read_of_trapped H u n hn ho
  have : readable C u = true :=
    List.any_eq_true.2 ⟨cell x n, List.mem_range.2 (cell_bounds x n).2.2, hr⟩
  rw [hu] at this
  exact absurd this (by decide)

/-- The maximal set of the witness key `(7, 0, 0)`. -/
def c700 : ℕ := 76753457045957775873989905312

theorem c700_mem : ((7, 0, 0), c700) ∈ maxima := by decide

/-- Its minimal forbidden words. -/
def forb700 : List (List ℕ) := [[1, 1, 1], [1, 0, 1, 1], [1, 1, 0, 1], [0, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, 0]]

theorem forb700_ok : forb700.all (fun u => !readable c700 u) = true := by decide +kernel

/-- Minimality: dropping the first or the last letter gives a readable word. -/
theorem forb700_minimal :
    forb700.all (fun u => readable c700 u.tail && readable c700 u.dropLast) = true := by
  decide +kernel

/-- **Escape of the `(7, 0, 0)` maximal set from any of five recurring words of `x`.** -/
theorem escape700 {x : ℝ} (h : ∃ u ∈ forb700, ∀ N, ∃ n, N ≤ n ∧ OccursAt 2 x u n) :
    Escapes c700 x := by
  obtain ⟨u, hu, hrec⟩ := h
  have := List.all_eq_true.1 forb700_ok u hu
  exact escape_of_forbidden (by simpa using this) hrec

end NormalNumbers.SqrtTwoRoutes.ForbiddenEscape
