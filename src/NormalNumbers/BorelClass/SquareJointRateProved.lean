/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.CubeBlock
import NormalNumbers.BorelClass.SquareRate

/-!
# `CubeBlock.SquareJointRate` is a theorem

Lane E, lap 5.  This file only links the registered
object `CubeBlock.jointRes` to `SquareRate.J` (the two definitions unfold to the same filter) and
states the node.  The mathematics is in `SquareTile.lean` and `SquareRate.lean`.

* `jointRes_eq_J : jointRes k = SquareRate.J k`.
* `jointRes_card_le : 2^k · #(jointRes k) ≤ 12 (2^20 + 138) · 3^k`.
* `squareJointRate : SquareJointRate`.

**What it gives** (as recorded at the node): for `c ∈ [2^(L/2), 2^(2L/3))` an exception of the
pencil `x² - 2^L x + c` has `c mod 2^k ∈ jointRes k`, so there are `O(c^0.585)` of them below
`c`, against about `c^0.694` in the characteristic-2 sibling.  It does not move `ExceptionCount`.
-/

namespace NormalNumbers.BorelClass.CubeBlock

open NormalNumbers.BorelClass

theorem jointRes_eq_J (k : ℕ) : jointRes k = SquareRate.J k := rfl

/-- `#{r < 2^k : r, r² mod 2^k both 11-free} ≤ 12 (2^20 + 138) (3/2)^k`. -/
@[blueprint (title := "jointRes: r < 2^k with r, r^2 mod 2^k both 11-free number at most 12 (2^20 + 138) (3/2)^k")]
theorem jointRes_card_le (k : ℕ) : 2 ^ k * (jointRes k).card ≤ 12 * (2 ^ 20 + 138) * 3 ^ k := by
  rw [jointRes_eq_J]
  exact SquareRate.J_card_le k

/-- **The joint square rate** (`SquareJointRate`, an open node since lap 3) holds. -/
@[blueprint (title := "SquareJointRate holds: the joint square rate is at most 3/2")]
theorem squareJointRate : SquareJointRate :=
  ⟨12 * (2 ^ 20 + 138), jointRes_card_le⟩

end NormalNumbers.BorelClass.CubeBlock
