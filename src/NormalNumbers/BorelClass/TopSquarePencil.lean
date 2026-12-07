/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.TopSquare
import NormalNumbers.BorelClass.Amplify
import NormalNumbers.SqrtTwoRoutes.QuadHeight

/-!
# The whole pencil `x² - 2^L x + c`: link to the ruler's exceptions

Read `TopSquare.lean`.  This file only restates `TopSquare.pencil_mem_topJ` for
`Amplify.IsException` (no `11` read through `OccursAt`).

* `exception_pencil_mem_topJ`: an exception (any height) that is a root of `x² - 2^L x + c` has
  `c ∈ TopJ L`.
* `pencil_exceptions_ncard_le`: under `TopJointRate`, `O((3/2)^L)` values of `c` give an exception.
-/

namespace NormalNumbers.BorelClass.TopSquare

open NormalNumbers NormalNumbers.BorelClass

/-- No `11` in `x ≥ 0` (through `OccursAt`) gives the floor form used in `TopSquare`. -/
theorem natFloor_mod_four_ne {x : ℝ} (hx0 : 0 ≤ x) (hfree : ∀ n, ¬ OccursAt 2 x [1, 1] n)
    (n : ℕ) : ⌊(2 : ℝ) ^ (n + 2) * x⌋₊ % 4 ≠ 3 := by
  intro h
  apply hfree n
  rw [SqrtTwoRoutes.QuadHeight.occurs_iff_floor]
  have h0 : (0 : ℝ) ≤ 2 ^ (n + 2) * x := by positivity
  rw [← Int.natCast_floor_eq_floor h0]
  omega

/-- **An exception of the pencil `x² - 2^L x + c` has `c ∈ TopJ L`**, for every `c`. -/
@[blueprint (title := "An exception that is a root of x^2 - 2^L x + c has c in TopJ L")]
theorem exception_pencil_mem_topJ {H L c : ℕ} {x : ℝ} (hx : Amplify.IsException H x)
    (hroot : x ^ 2 - 2 ^ L * x + c = 0) : c ∈ TopJ L := by
  obtain ⟨-, hx0, hx1, hfree, -⟩ := hx
  exact pencil_mem_topJ hx0 hx1 hroot (natFloor_mod_four_ne hx0.le hfree)

/-- The `c` for which the pencil `x² - 2^L x + c` has an exception. -/
def pencilExceptions (L : ℕ) : Set ℕ :=
  {c | ∃ (H : ℕ) (x : ℝ), Amplify.IsException H x ∧ x ^ 2 - 2 ^ L * x + c = 0}

theorem pencilExceptions_subset (L : ℕ) : pencilExceptions L ⊆ ↑(TopJ L) := by
  rintro c ⟨H, x, hx, hroot⟩
  exact Finset.mem_coe.2 (exception_pencil_mem_topJ hx hroot)

/-- **Conditional count over the whole pencil.**  Under `TopJointRate`, at most `C (3/2)^L` values
of `c` give an exception of `x² - 2^L x + c`. -/
@[blueprint (title := "Under TopJointRate the pencil x^2 - 2^L x + c has O((3/2)^L) exceptions")]
theorem pencil_exceptions_ncard_le (h : TopJointRate) :
    ∃ C : ℕ, ∀ L, 2 ^ L * (pencilExceptions L).ncard ≤ C * 3 ^ L := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun L => le_trans (Nat.mul_le_mul_left _ ?_) (hC L)⟩
  calc (pencilExceptions L).ncard ≤ (↑(TopJ L) : Set ℕ).ncard :=
        Set.ncard_le_ncard (pencilExceptions_subset L) (Finset.finite_toSet _)
    _ = (TopJ L).card := Set.ncard_coe_finset _

end NormalNumbers.BorelClass.TopSquare
