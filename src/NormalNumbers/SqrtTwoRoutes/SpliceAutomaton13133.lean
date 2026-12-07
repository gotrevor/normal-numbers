/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.SpliceWalk13133
import NormalNumbers.SqrtTwoRoutes.SpliceAutomaton
import NormalNumbers.SqrtTwoRoutes.FourStageCompatibility

/-!
# The {1, 31, 33} walk avoids `11` in every menu multiple

Read `SpliceAutomaton.lean` (whose automaton `runM` and semantics `runM_no11` this file reuses).

The walk is `walk = (K + 2/3) / 2^n` with `K = natLSB` of the reversed word (`scaled`): the deepest
cycle contributes the periodic tail `(10)^∞`.  So `m · walk · 2^n = (m K + c_m) + f_m` with
`c_m = ⌊2m/3⌋` and `f_m = 2m/3 − c_m ∈ {0, 2/3}`, whose binary digits `(10)^∞` or `0` contain no
`11`.  The automaton therefore starts at `(c_m, d_m)`, `d_m` the top digit of `f_m`:
`(0, 1)`, `(20, 1)`, `(22, 0)` for `m = 1, 31, 33`.

* `chain1`, `chain31`, `chain33` (`decide`): from the start state the connectors link the entry
  states and every stage word closes its cycle; the run ends at `(0, 0)` (no carry out).
* **`no11`**: for all lap counts and `m ∈ {1, 31, 33}`, `m K + c_m` has no adjacent `1`s below
  `2^n`, and its lowest digit is `0` (`low_zero`), so it does not join a `1` of `f_m` across the
  binary point.  With `scaled` and the tail digits, the digits of `m · walk` from position `1` on
  contain no `11`.
* `control`: the same word fails for `m = 3, 5, 7`.
-/

namespace NormalNumbers.SqrtTwoRoutes.SpliceAutomaton13133

open NormalNumbers.SqrtTwoRoutes.SpliceWalk888 (bval bval_append rep length_rep bval_rep')
open NormalNumbers.SqrtTwoRoutes.SpliceAutomaton (stepM runM runM_append runM_rep reverse_rep
  natLSB runM_no11 natLSB_append bval_natLSB)
open NormalNumbers.SqrtTwoRoutes.SpliceWalk13133

/-- The walk word with arbitrary lap counts `r₃, r₂, r₁`. -/
def wordGen (r3 r2 r1 : ℕ) : List ℕ :=
  rep r3 u3 ++ c2 ++ rep r2 u2 ++ c1 ++ rep r1 u1 ++ c0

theorem word_eq (p : ℕ) : word p = wordGen (20 * p) (4 * p) (4 * p) := rfl

/-- The walk is `(K + 2/3) / 2^n`. -/
theorem scaled (p : ℕ) :
    walk p * 2 ^ (word p).length = natLSB (word p).reverse + 2 / 3 := by
  rw [← bval_natLSB, walk, add_mul, div_mul_cancel₀ _ (by positivity)]

theorem chain1 :
    runM 1 (0, 1) c0.reverse = some (0, 0) ∧ runM 1 (0, 0) u1.reverse = some (0, 0) ∧
    runM 1 (0, 0) c1.reverse = some (0, 0) ∧ runM 1 (0, 0) u2.reverse = some (0, 0) ∧
    runM 1 (0, 0) c2.reverse = some (0, 0) ∧ runM 1 (0, 0) u3.reverse = some (0, 0) := by
  decide

theorem chain31 :
    runM 31 (20, 1) c0.reverse = some (10, 0) ∧ runM 31 (10, 0) u1.reverse = some (10, 0) ∧
    runM 31 (10, 0) c1.reverse = some (8, 0) ∧ runM 31 (8, 0) u2.reverse = some (8, 0) ∧
    runM 31 (8, 0) c2.reverse = some (0, 0) ∧ runM 31 (0, 0) u3.reverse = some (0, 0) := by
  decide

theorem chain33 :
    runM 33 (22, 0) c0.reverse = some (10, 1) ∧ runM 33 (10, 1) u1.reverse = some (10, 1) ∧
    runM 33 (10, 1) c1.reverse = some (8, 1) ∧ runM 33 (8, 1) u2.reverse = some (8, 1) ∧
    runM 33 (8, 1) c2.reverse = some (0, 0) ∧ runM 33 (0, 0) u3.reverse = some (0, 0) := by
  decide

/-- The start state `(⌊2m/3⌋, top digit of frac(2m/3))`. -/
def start (m : ℕ) : ℕ × ℕ := ((2 * m) / 3, if (2 * m) % 3 = 0 then 0 else 1)

theorem start1 : start 1 = (0, 1) := by decide
theorem start31 : start 31 = (20, 1) := by decide
theorem start33 : start 33 = (22, 0) := by decide

theorem legal (m : ℕ) (hm : m = 1 ∨ m = 31 ∨ m = 33) (r3 r2 r1 : ℕ) :
    runM m (start m) (wordGen r3 r2 r1).reverse = some (0, 0) := by
  rcases hm with rfl | rfl | rfl
  · obtain ⟨h0, h1, h2, h3, h4, h5⟩ := chain1
    rw [start1]
    simp only [wordGen, List.reverse_append, reverse_rep, runM_append, h0, h2, h4,
      runM_rep _ _ _ h1, runM_rep _ _ _ h3, runM_rep _ _ _ h5, Option.bind_some]
  · obtain ⟨h0, h1, h2, h3, h4, h5⟩ := chain31
    rw [start31]
    simp only [wordGen, List.reverse_append, reverse_rep, runM_append, h0, h2, h4,
      runM_rep _ _ _ h1, runM_rep _ _ _ h3, runM_rep _ _ _ h5, Option.bind_some]
  · obtain ⟨h0, h1, h2, h3, h4, h5⟩ := chain33
    rw [start33]
    simp only [wordGen, List.reverse_append, reverse_rep, runM_append, h0, h2, h4,
      runM_rep _ _ _ h1, runM_rep _ _ _ h3, runM_rep _ _ _ h5, Option.bind_some]

/-- **The walk avoids `11` in every menu multiple**: `m K + ⌊2m/3⌋` has no two adjacent `1` bits
below `2^n`, for every lap count and `m ∈ {1, 31, 33}`. -/
theorem no11 (r3 r2 r1 : ℕ) (m : ℕ) (hm : m = 1 ∨ m = 31 ∨ m = 33) :
    ∀ i, i + 1 < (wordGen r3 r2 r1).length →
      ¬ ((m * natLSB (wordGen r3 r2 r1).reverse + (2 * m) / 3).testBit i = true ∧
        (m * natLSB (wordGen r3 r2 r1).reverse + (2 * m) / 3).testBit (i + 1) = true) := by
  intro i hi
  have hs := legal m hm r3 r2 r1
  have := runM_no11 m _ ((2 * m) / 3) (start m).2 (0, 0) hs i (by rwa [List.length_reverse])
  simpa using this

/-- The lowest digit of `m K + ⌊2m/3⌋` is `0`: no `11` across the binary point. -/
theorem low_zero (r3 r2 r1 : ℕ) (m : ℕ) (hm : m = 1 ∨ m = 31 ∨ m = 33) :
    (m * natLSB (wordGen r3 r2 r1).reverse + (2 * m) / 3) % 2 = 0 := by
  have e : (wordGen r3 r2 r1).reverse = c0.reverse ++
      (rep r3 u3 ++ c2 ++ rep r2 u2 ++ c1 ++ rep r1 u1).reverse := by
    simp [wordGen, List.reverse_append]
  rw [e, natLSB_append]
  have h0 : natLSB c0.reverse = 20 := by decide
  have hl : c0.reverse.length = 6 := by decide
  rw [h0, hl]
  rcases hm with rfl | rfl | rfl <;> omega

/-- **The walk value for every dwell vector.**  With `a = 2^r₃`, `b = 2^(5 r₂)`, `c = 2^(5 r₁)`:
`y = 1/(124 a) + 1/(15872 a b) + 1/(3047424 a b c)` (the word, then the tail `(10)^∞`). -/
theorem gen_value (r3 r2 r1 : ℕ) :
    bval (wordGen r3 r2 r1) + (2 / 3) / 2 ^ (wordGen r3 r2 r1).length =
      1 / (124 * 2 ^ r3) + 1 / (15872 * 2 ^ r3 * 2 ^ (5 * r2)) +
        1 / (3047424 * 2 ^ r3 * 2 ^ (5 * r2) * 2 ^ (5 * r1)) := by
  have l3 : (2 : ℝ) ^ (rep r3 u3).length = 2 ^ r3 := by rw [length_rep]; simp [u3]
  have l2 : (2 : ℝ) ^ (rep r2 u2).length = 2 ^ (5 * r2) := by
    rw [length_rep, show u2.length * r2 = 5 * r2 by simp [u2]]
  have l1 : (2 : ℝ) ^ (rep r1 u1).length = 2 ^ (5 * r1) := by
    rw [length_rep, show u1.length * r1 = 5 * r1 by simp [u1]]
  have e3 : bval (rep r3 u3) = 0 := by
    rw [bval_rep' _ _ (by simp [u3])]; simp [u3, bval]
  have e2 : bval (rep r2 u2) =
      bval u2 * 2 ^ 5 * (2 ^ (5 * r2) - 1) / ((2 ^ 5 - 1) * 2 ^ (5 * r2)) := by
    rw [bval_rep' _ _ (by simp [u2]), ← pow_mul, ← length_rep, l2]; simp [u2]
  have e1 : bval (rep r1 u1) =
      bval u1 * 2 ^ 5 * (2 ^ (5 * r1) - 1) / ((2 ^ 5 - 1) * 2 ^ (5 * r1)) := by
    rw [bval_rep' _ _ (by simp [u1]), ← pow_mul, ← length_rep, l1]; simp [u1]
  simp only [wordGen, bval_append, List.length_append, pow_add, l3, l2, l1, e3, e2, e1]
  simp only [u1, u2, c0, c1, c2, bval, List.length_cons, List.length_nil]
  field_simp
  ring

/-- The same value is `FourStageCompatibility.splice` at `S = 2^r₃`,
`T = 32 · 2^(5 r₂)`, `U = 2^(5 r₁)`: the automaton-checked word is that splice. -/
theorem gen_value_splice (r3 r2 r1 : ℕ) :
    bval (wordGen r3 r2 r1) + (2 / 3) / 2 ^ (wordGen r3 r2 r1).length =
      ((FourStageCompatibility.splice (2 ^ r3) (32 * 2 ^ (5 * r2)) (2 ^ (5 * r1)) : ℚ) : ℝ) := by
  rw [FourStageCompatibility.splice_formula _ _ _ (by positivity) (by positivity) (by positivity),
    gen_value]
  push_cast
  field_simp
  ring

/-- Controls: the same word fails for `m = 3, 5, 7`. -/
theorem control : runM 3 (start 3) (wordGen 1 1 1).reverse = none ∧
    runM 5 (start 5) (wordGen 1 1 1).reverse = none ∧
    runM 7 (start 7) (wordGen 1 1 1).reverse = none := by
  decide

end NormalNumbers.SqrtTwoRoutes.SpliceAutomaton13133
