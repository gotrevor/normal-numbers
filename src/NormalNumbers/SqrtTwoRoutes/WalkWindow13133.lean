/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.WalkExponent13133
import NormalNumbers.SqrtTwoRoutes.FourStageShells

/-!
# Exponent 5 inside the open four-stage regime, on the equal-dwell ray

Read `WalkExponent13133.lean` and `FourStageSeven.lean`
(2026-11-27).

The four-stage upper bound for `{1, 31, 33}` proves agreement length `E ≤ C H^5` in the
regimes `U ≥ 8H` (resonance), `U^4 ≤ H` (short final), `T ≥ 1024 H U` (dominant middle) and bounded
boxes, but only `E ≤ C H^7` (`H^6` for `U^2 ≤ H`) in the open region
`U* = {H^(1/4) < U < H, T < H U}` (log scales).  The equal-dwell walk at `I = 20 p` sits at
`S = 2^I`, `T = 32 · 2^I`, `U = 2^I` (`walk_fullQ`), so every height `2^I < H < 2^(4I)` puts it
inside `U*`.

* **`walk_fullQ`**: `124 · walk p = fullQ S T U` with those scales.
* **`agreement_five`**: for every `B ≥ 0` there are `K > 0`, `p₀` such that at every `p ≥ p₀` and
  for every irreducible integer quadratic of height `H ≥ 2^(I/2)` with a root `α` (`|α| ≤ B`),
  an agreement length `E` with `E · |walk p − α| ≤ 1` satisfies `E ≤ K H^5`.

So exponent `5` holds throughout `U*` along this ray.  Scope: one ray (constants depend on it);
uniformity across rays is open.  `experiments/menu_1_31_33/grid_ff/landscape_ff.txt` (the FF
first-minimum upper profile on all 144 shapes, maximum `→ 5` at the Siegel height, never above)
is the numerical evidence that every ray behaves the same way.
-/

namespace NormalNumbers.SqrtTwoRoutes.WalkWindow13133

open NormalNumbers.SqrtTwoRoutes.SpliceWalk13133

/-- The walk in the four-stage normalization: `124 · walk = fullQ (2^I) (32 · 2^I) (2^I)`. -/
theorem walk_fullQ (p : ℕ) :
    124 * walk p = FourStageShells.fullQ (2 ^ (20 * p)) (32 * 2 ^ (20 * p)) (2 ^ (20 * p)) := by
  have h := SpliceAutomaton13133.gen_value (20 * p) (4 * p) (4 * p)
  have e : walk p = SpliceWalk888.bval (SpliceAutomaton13133.wordGen (20 * p) (4 * p) (4 * p)) +
      (2 / 3) / 2 ^ (SpliceAutomaton13133.wordGen (20 * p) (4 * p) (4 * p)).length := rfl
  rw [e, h]
  have e4 : (2 : ℝ) ^ (5 * (4 * p)) = 2 ^ (20 * p) := by ring_nf
  rw [e4]
  unfold FourStageShells.fullQ FourStageShells.midQ FourStageShells.firstQ
  field_simp
  ring

/-- **Exponent 5 for the agreement length** on the equal-dwell ray, every height `H ≥ 2^(I/2)`. -/
theorem agreement_five (B : ℝ) (hB : 0 ≤ B) :
    ∃ K > 0, ∃ p₀ : ℕ, ∀ p ≥ p₀, ∀ a b c : ℤ, ¬ IsSquare (b ^ 2 - 4 * a * c) → ∀ α H E : ℝ,
      (a : ℝ) * α ^ 2 + b * α + c = 0 → |(a : ℝ)| ≤ H → |(b : ℝ)| ≤ H → |(c : ℝ)| ≤ H →
      |walk p| ≤ B → |α| ≤ B → (2 : ℝ) ^ (10 * p) ≤ H → 0 ≤ E → E * |walk p - α| ≤ 1 →
      E ≤ K * H ^ 5 := by
  obtain ⟨C, C0, p₀, h⟩ := WalkExponent13133.exponent_five_walk B hB
  refine ⟨1 / C, by positivity, p₀, fun p hp a b c hd α H E hα ha hb hc hy hαB hH hE hEd => ?_⟩
  have hd5 := h p hp a b c hd α H hα ha hb hc hy hαB hH
  have H0 : 0 < H := lt_of_lt_of_le (by positivity) hH
  have hH5 : 0 < H ^ 5 := pow_pos H0 5
  have hpos : 0 < |walk p - α| := lt_of_lt_of_le (div_pos C0 hH5) hd5
  have key : E * (C / H ^ 5) ≤ 1 := (mul_le_mul_of_nonneg_left hd5 hE).trans hEd
  rw [mul_div_assoc', div_le_one hH5] at key
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ C0]
  linarith [mul_comm (H ^ 5) C]

end NormalNumbers.SqrtTwoRoutes.WalkWindow13133
