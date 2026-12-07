/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.PowThreeCells

/-!
# Eleven powers of three do not force `00011`: an explicit irrational escape

Read `docs/sqrt-two-routes/windowed-blocks.md` ("One power of three").

`FurstenbergWord.exists_bound` gives, for each binary word `W`, a bound `M(W)` such that every
irrational `x` has one `m ≤ M(W)` with `W` in `3^m x` arbitrarily late.  No value is identified
there.  This file proves the lower bound `M(00011) ≥ 11`.

`floor_00011`: an irrational `x` such that none of `x, 3x, 9x, ..., 3^10 x` ever shows `00011`.
`not_forced_ten` restates it against the `exists_bound` quantifier.  `floor_11100` and
`not_forced_ten_11100` are the complement.

Witness (two-loop data, checked independently): modulus `Q = 32 · 3^10 = 1889568`, start cell `678306`, loops
`A = 011101100010` and `B = 1000100010011010001000010110100111100010` return to the start, and every
visited cell `j` has `⌊j / 3^(10 − i)⌋ mod 32 ≠ 3` for all `i ≤ 10`.  The 52-bit blocks `AB`, `BA`
with `BA` at the powers of two give `x = (678306 + t)/Q` (`PowThreeCells.escape_of_walksQ`).

Numerics (not kernel): the exact cell graph has no branching strongly connected component at
`M = 11`, so `M(00011) = 11` is expected; the matching upper bound is not proved here.

Scope.  A statement about the finite family `{3^i : i ≤ 10}` and one constructed `x`.  Nothing here
is about `√2`.
-/

namespace NormalNumbers.SqrtTwoRoutes.PowThreeFloor

open NormalNumbers PowThreeCells

/-- The 52-bit block `AB`. -/
def blkAB : ℕ := 2078663677929954

/-- The 52-bit block `BA`. -/
def blkBA : ℕ := 2403129070856034

/-- Both blocks return to cell `678306` modulo `32 · 3^10` and avoid code `3 = 00011` for every
`3^i`, `i ≤ 10`. -/
theorem walks_00011 :
    walkOKQ (32 * 3 ^ 10) 10 678306 52 blkAB 3 = true ∧
      walkOKQ (32 * 3 ^ 10) 10 678306 52 blkBA 3 = true := by
  decide +kernel

/-- Teeth: the same check fails for the code `11` that the start cell itself shows for `i = 0`. -/
theorem walks_teeth : walkOKQ (32 * 3 ^ 10) 10 678306 52 blkAB 11 = false := by
  decide +kernel

/-- **Escape for `00011`**: an irrational `x` such that no `3^i x`, `i ≤ 10`, ever shows
`00011`. -/
theorem floor_00011 : ∃ x : ℝ, Irrational x ∧
    ∀ i ≤ 10, ∀ n, ¬ OccursAt 2 ((3 : ℝ) ^ i * x) [0, 0, 0, 1, 1] n :=
  @escape_of_walksQ 10 678306 52 blkAB blkBA (by norm_num) (by norm_num) (by norm_num [blkAB, blkBA])
    (by norm_num [blkAB]) (by norm_num [blkBA]) 0 0 0 1 1 3 (by norm_num) walks_00011.1 walks_00011.2

/-- **`{3^i : i ≤ 10}` does not force `00011`** in the sense of `FurstenbergWord.exists_bound`. -/
theorem not_forced_ten : ¬ ∀ x : ℝ, Irrational x →
    ∃ m ≤ 10, ∀ N, ∃ n ≥ N, OccursAt 2 ((3 : ℝ) ^ m * x) [0, 0, 0, 1, 1] n := by
  intro h
  obtain ⟨x, hx, hav⟩ := floor_00011
  obtain ⟨m, hm, hfreq⟩ := h x hx
  obtain ⟨n, -, hocc⟩ := hfreq 0
  exact hav m hm n hocc

/-- The reflected 52-bit block `AB` (bitwise complement). -/
def blkAB' : ℕ := 2424935949440541

/-- The reflected 52-bit block `BA`. -/
def blkBA' : ℕ := 2100470556514461

/-- Reflection `j ↦ Q − 1 − j`: the complemented blocks return to `1211261` and avoid code
`28 = 11100`. -/
theorem walks_11100 :
    walkOKQ (32 * 3 ^ 10) 10 1211261 52 blkAB' 28 = true ∧
      walkOKQ (32 * 3 ^ 10) 10 1211261 52 blkBA' 28 = true := by
  decide +kernel

/-- **Escape for `11100`.** -/
theorem floor_11100 : ∃ x : ℝ, Irrational x ∧
    ∀ i ≤ 10, ∀ n, ¬ OccursAt 2 ((3 : ℝ) ^ i * x) [1, 1, 1, 0, 0] n :=
  @escape_of_walksQ 10 1211261 52 blkAB' blkBA' (by norm_num) (by norm_num)
    (by norm_num [blkAB', blkBA']) (by norm_num [blkAB']) (by norm_num [blkBA']) 1 1 1 0 0 28 (by norm_num)
    walks_11100.1 walks_11100.2

/-- **`{3^i : i ≤ 10}` does not force `11100`.** -/
theorem not_forced_ten_11100 : ¬ ∀ x : ℝ, Irrational x →
    ∃ m ≤ 10, ∀ N, ∃ n ≥ N, OccursAt 2 ((3 : ℝ) ^ m * x) [1, 1, 1, 0, 0] n := by
  intro h
  obtain ⟨x, hx, hav⟩ := floor_11100
  obtain ⟨m, hm, hfreq⟩ := h x hx
  obtain ⟨n, -, hocc⟩ := hfreq 0
  exact hav m hm n hocc

end NormalNumbers.SqrtTwoRoutes.PowThreeFloor
