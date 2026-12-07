/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.BadEscape
import NormalNumbers.SqrtTwoRoutes.HoleEntropyWall
import NormalNumbers.SqrtTwoRoutes.MenuCoverEleven

/-!
# A badly approximable real with no `11` anywhere

**`bad_elevenFree`**: some `x ∈ Bad` (badly approximable: `|x - p/q| ≥ c/q²` for every `q`) has
no `11` at any position.  The real is `goldReal e` (base-`4` digits `0` or `2`, binary blocks
`00`/`10`) for the threat-avoiding choice sequence `e` of `BadEscape` at `b = 4`.  Then
`goldReal e = (2/3) · zpt 4` (`goldReal_threat`), and bad approximability passes through the
rational affine map (`bad_affine`).

**Weight: a scoped wall.**  Every argument that uses only `√2 ∈ Bad`, or any consequence of it
for all rationals `p/q` (the quadratic Liouville bound, `QuarterReturn`-type return bounds), is
satisfied by an `11`-avoider.  Such an argument therefore cannot prove `11` in `√2`, and by
`MenuCoverEleven.eleven_of_menu_cover` it cannot produce a menu cover at the rate
`F(k+2) · Σ m < 2^k`.  A rate cover for `√2` needs arithmetic beyond bad approximability, such
as `x² = 2` or the Pell structure.  Does not address Ridout/Subspace (`S`-unit, exponent
`1 + ε`) inputs, which bad approximability does not imply.
-/

namespace NormalNumbers.SqrtTwoRoutes.BadElevenFree

open NormalNumbers SchmidtGames DiophantineControl PeriodicSound
open NormalNumbers.SqrtTwoRoutes.BadEscape NormalNumbers.SqrtTwoRoutes.HoleEntropyWall

open Classical in
/-- The threat-avoiding choices at `b = 4`. -/
noncomputable def e (k : ℕ) : Bool := decide (Threat 4 k (lo 4 k))

/-- **The `11`-free real is `(2/3) zpt 4`.** -/
theorem goldReal_threat : goldReal e = 2 / 3 * zpt 4 := by
  classical
  have hterm : ∀ i, ((gold e i : ℕ) : ℝ) / (2 ^ 2 : ℝ) ^ (i + 1) = 2 / 3 * inc 4 i := by
    intro i
    rw [inc_eq]
    simp only [gold, e, decide_eq_true_eq]
    split_ifs <;> (push_cast; norm_num; try field_simp; try ring)
  unfold goldReal blockReal zpt
  rw [tsum_congr hterm, tsum_mul_left]

/-- **A badly approximable real with no `11` anywhere.** -/
theorem bad_elevenFree : ∃ x : ℝ, x ∈ Bad ∧ Irrational x ∧ ∀ n, ¬ OccursAt 2 x [1, 1] n := by
  have hz := zpt_bad (b := 4) le_rfl
  have hx : goldReal e ∈ Bad := by
    rw [goldReal_threat]
    have := bad_affine hz 0 2 (by norm_num) (E := 3) (by norm_num)
    convert this using 1
    push_cast; ring
  exact ⟨goldReal e, hx, irrational_of_bad hx, goldReal_no11 e⟩

end NormalNumbers.SqrtTwoRoutes.BadElevenFree
