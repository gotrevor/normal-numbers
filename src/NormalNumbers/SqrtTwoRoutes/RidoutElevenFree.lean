/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.SUnitTree

/-!
# An `11`-free irrational obeying a Ridout-strength `{2,3}` lower bound

**`sunit_elevenFree`**: some irrational `x` has no `11` at any position, and for all `a, c` and
`P : ℤ`,
`|x - P/(2^a 3^c)| ≥ C / (2^a 3^c (a + c + 2)^12)`, with `C = 1/(8 · 64^3)`.
In particular `|x - P/2^a| ≥ 2^(-a(1+ε))` for every `ε > 0` once `a` is large: the conclusion
of Ridout's theorem for the denominators `2^a 3^c`, with only a log-power loss.

Construction: the two-block tree `SUnitTree.exists_sunit_grid_lower` at `p = 3` with blocks
`000` (`U = 0`) and `010` (`U' = 2`).  Every digit at a position `≡ 0` or `2 (mod 3)` is `0`, so
no two adjacent digits are both `1`.

**Weight: a scoped wall.**  An argument whose only arithmetic input about `√2` is a Ridout-type
lower bound for `{2,3}`-unit denominators (the `S`-adic Roth conclusion, with exponent `1 + ε`)
is satisfied by an `11`-avoider.  Such an argument cannot prove `11` in `√2`, nor a menu cover at
the `MenuCoverEleven` rate.  This complements `BadElevenFree` (all denominators, exponent `2`).
It does not address inputs that use `x² = 2` itself, the Pell structure, or Subspace-theorem
statements about several linear forms at once.
-/

namespace NormalNumbers.SqrtTwoRoutes.RidoutElevenFree

open NormalNumbers PeriodicSound TriplePin

/-- Digits of a `000`/`010` block real: only positions `≡ 1 (mod 3)` can be `1`. -/
theorem dg_zero_of_mod (f : ℕ → Bool) (i : ℕ) (hi : i % 3 ≠ 1) :
    dg (BlockTreeGeometry.val 3 0 2 f) i = 0 := by
  have hB : ∀ k, BlockTreeGeometry.blk 0 2 f k + 2 ≤ 2 ^ 3 := fun k => by
    unfold BlockTreeGeometry.blk; split_ifs <;> norm_num
  have h := dg_blockReal (p := 3) (B := BlockTreeGeometry.blk 0 2 f) (by norm_num) hB (i / 3)
    (i % 3) (Nat.mod_lt _ (by norm_num))
  rw [Nat.div_add_mod] at h
  unfold BlockTreeGeometry.val
  rw [h]
  unfold BlockTreeGeometry.blk
  have : i % 3 = 0 ∨ i % 3 = 2 := by omega
  rcases this with h0 | h0 <;> rw [h0] <;> split_ifs <;> norm_num

theorem no11 (f : ℕ → Bool) (n : ℕ) :
    ¬ OccursAt 2 ((0 + BlockTreeGeometry.val 3 0 2 f) / 1) [1, 1] n := by
  intro h
  have h0 : dg (BlockTreeGeometry.val 3 0 2 f) n = 1 := by
    have := h 0 (by simp); simpa [dg] using this
  have h1 : dg (BlockTreeGeometry.val 3 0 2 f) (n + 1) = 1 := by
    have := h 1 (by simp); simpa [dg] using this
  by_cases hn : n % 3 = 1
  · rw [dg_zero_of_mod f (n + 1) (by omega)] at h1; exact absurd h1 (by norm_num)
  · rw [dg_zero_of_mod f n hn] at h0; exact absurd h0 (by norm_num)

/-- **An `11`-free irrational with a Ridout-strength `{2,3}`-grid lower bound.** -/
theorem sunit_elevenFree : ∃ x : ℝ, Irrational x ∧ (∀ n, ¬ OccursAt 2 x [1, 1] n) ∧
    ∀ a c : ℕ, ∀ P : ℤ,
      (1 / (8 * 64 ^ 3) : ℝ) / ((2 ^ a * 3 ^ c : ℝ) * ((a + c + 2 : ℝ)) ^ (4 * 3)) ≤
        |x - P / (2 ^ a * 3 ^ c)| := by
  obtain ⟨f, hirr, hlow⟩ := SUnitTree.exists_sunit_grid_lower (p := 3) (U := 0) (U' := 2)
    (Q := 1) (j₀ := 0) le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨_, hirr, fun n => by simpa using no11 f n, ?_⟩
  exact hlow

end NormalNumbers.SqrtTwoRoutes.RidoutElevenFree
