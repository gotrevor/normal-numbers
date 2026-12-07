/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.WordAvoidCodes
import Mathlib.Analysis.Real.Sqrt

/-!
# The square-root label is the low part of an integer square root

Read `../../../MAZE.md` (row "Density-one square roots").

The main lemma is `sqrt_label_mod`,
`Nat.sqrt (n (2^(k t))^2) % 2^(k t) = label (√n) k t`, the same fact as `SqrtDensity.digit_sqrt`.
-/

namespace NormalNumbers.SqrtTwoRoutes.WordAvoidCodes

/-- The integer square root contains both parts of the prefix.  The remainder
is the label of the fractional bits, including when the radicand is a square. -/
theorem sqrt_label_mod (n k t : ℕ) :
    (n * (2^(k*t))^2).sqrt % 2^(k*t) = label (Real.sqrt n) k t := by
  let B : ℕ := 2^(k*t)
  let x := Real.sqrt (n:ℝ)
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hf : 0 ≤ Int.fract x * (B:ℝ) := mul_nonneg (Int.fract_nonneg _) (by positivity)
  have he : Real.sqrt (↑(n*B^2) : ℝ) = x*(B:ℝ) := by
    push_cast
    rw [Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)]
  have hs : x*(B:ℝ) = Int.fract x*(B:ℝ) + ((B*⌊x⌋₊:ℕ):ℝ) := by
    push_cast
    rw [natCast_floor_eq_intCast_floor hx, ← Int.self_sub_floor]
    ring
  have hb : ⌊Int.fract x*(B:ℝ)⌋₊ < B := by
    apply (Nat.floor_lt hf).mpr
    have hB : 0 < (B:ℝ) := by dsimp [B]; positivity
    simpa using mul_lt_mul_of_pos_right (Int.fract_lt_one x) hB
  change (n*B^2).sqrt % B = _
  rw [← Real.nat_floor_real_sqrt_eq_nat_sqrt, he, hs, Nat.floor_add_natCast hf,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
  simp [label, B, x]

end NormalNumbers.SqrtTwoRoutes.WordAvoidCodes
