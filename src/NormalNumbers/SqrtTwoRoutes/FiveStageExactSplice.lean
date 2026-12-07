/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib

/-!
# The four crossing coefficients of the five-stage path, exactly

* `block`, `block_bit`: a packed block of `L` bits updates the reverse binary fraction by `(u +
  x)/2^L`.
* `laps`, `laps_eq`: `n` laps of a cycle with fixed point `r` give `r + (x − r) 2^(−Ln)`.
* `path`: the four connecting words (lengths `21, 6, 14, 30`) interleaved with `a, b, c, d` full
  laps of the cycles of lengths `13, 2, 13, 4` (tails `4218/8191, 2/3, 2766/8191, 14/15`).
* **`path_eq`**: for all lap counts, `path a b c d` is `14/15` plus `(−6150371/2^18, −535/2^43,
  −1165/2^46, −101805/2^71)/(15 · 8191)` times the cumulative scales `2^(−4d)`, `2^(−4d−13c)`,
  `2^(−4d−13c−2b)`, `2^(−4d−13c−2b−13a)`.

**Weight.**  Replaces the fitted crossing numerators (`exact_splice.py`) by an exact identity. Fixed
connecting words; nothing about other legal choices of walks.
-/

namespace NormalNumbers.SqrtTwoRoutes.FiveStageExactSplice

/-- In graph order a bit b updates the reverse binary fraction by (x+b)/2.
For a block of length L the first bit occupies the units place of its packed value. -/
def block (L u : ℕ) (x : ℚ) := ((u:ℚ)+x)/2^L

theorem block_bit (L u b : ℕ) (x : ℚ) :
    block 1 b (block L u x)=block (L+1) (u+2^L*b) x := by
  unfold block; push_cast; rw [pow_succ]; field_simp; ring

def laps (L u : ℕ) : ℕ → ℚ → ℚ
  | 0,x => x
  | n+1,x => block L u (laps L u n x)

theorem laps_eq (L u n : ℕ) (x r : ℚ) (fixed : block L u r=r) :
    laps L u n x=r+(x-r)*((1:ℚ)/2^L)^n := by
  induction n with
  | zero => simp [laps]
  | succ n ih =>
    rw [laps,ih,pow_succ]
    calc
      _ = block L u r + (x-r)*(1/2^L)^n*(1/2^L) := by unfold block; ring
      _ = _ := by rw [fixed]; ring

/-- Four specified connecting words interleaved with full laps of the destination cycles.
The starting one-bit cycle is the zero tail. -/
def path (a b c d : ℕ) : ℚ :=
  let x1 := laps 13 4218 a (block 21 1079939 0)
  let x2 := laps 2 2 b (block 6 42 x1)
  let x3 := laps 13 2766 c (block 14 5532 x2)
  laps 4 14 d (block 30 1001953998 x3)

def scale (L n : ℕ) : ℚ := ((1:ℚ)/2^L)^n

/-- The four crossing coefficients follow from the packed words at arbitrary dwell counts. -/
theorem path_eq (a b c d : ℕ) :
    path a b c d=14/15+(
        (-6150371/2^18)*scale 4 d
        +(-535/2^43)*scale 4 d*scale 13 c
        +(-1165/2^46)*scale 4 d*scale 13 c*scale 2 b
        +(-101805/2^71)*scale 4 d*scale 13 c*scale 2 b*scale 13 a)/(15*8191) := by
  unfold path
  rw [laps_eq 4 14 _ _ (14/15) (by norm_num [block]),
      laps_eq 13 2766 _ _ (2766/8191) (by norm_num [block]),
      laps_eq 2 2 _ _ (2/3) (by norm_num [block]),
      laps_eq 13 4218 _ _ (4218/8191) (by norm_num [block])]
  unfold block scale
  ring

end NormalNumbers.SqrtTwoRoutes.FiveStageExactSplice
