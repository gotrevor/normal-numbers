/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunMenuDeadline

/-!
# Run-budget certificates need at least one run: slope two is the certificate formula's floor

In every valid menu grid the first cell `0` is a fixed point of the
doubling graph (`A 0 = 0`) and every multiplier labels it `000` (`zero_cell`).  So with every
multiplier omitting the triple `111`, the constant path at cell `0` is allowed on every window,
and its digits are one periodic run: **no grid has a run-budget certificate with `r = 0`**
(`not_paths_zero`).  Since `RunMenuDeadline.deadline` gives slope `2 ^ r`, the deadline
formula of this certificate method has slope at least two for every menu, and the eighteen-menu
run-budget-one target attains that floor.  **Scope:** this is a floor for the current certificate
formula only.  It is not a lower bound on the actual waiting times for any multiple of `sqrt 2`
(which may be far shorter), and it says nothing about the digits of `sqrt 2`.
-/

namespace NormalNumbers.SqrtTwoRoutes.RunBudgetFloor

open MenuCert RunBudgetSegments RunMenuDeadline

/-- Cell `0` is a doubling fixed point labelled `0` by every multiplier. -/
theorem zero_cell (d : Data) (hg : d.globalOK = true) :
    d.A 0 = 0 ∧ 0 < d.B 0 ∧ ∀ k < d.menu.length, d.lab k 0 = 0 := by
  obtain ⟨h0, hPK, hK, _, _, hcells⟩ := MenuGridWalk.globalOK_spec d hg
  -- breakpoints strictly increase
  have mono : ∀ j, j < d.K → d.P 0 < d.P (j + 1) := by
    intro j hj
    induction j with
    | zero => exact (MenuGridWalk.cellOK_spec d (hcells 0 hK)).1
    | succ j ih =>
      exact (ih (by omega)).trans (MenuGridWalk.cellOK_spec d (hcells (j + 1) hj)).1
  have hDpos : 0 < d.D := by
    have := mono (d.K - 1) (by omega)
    rw [show d.K - 1 + 1 = d.K by omega, hPK, h0] at this
    exact this
  obtain ⟨hlt, hlab, hhalf, hA, -, hAB, hBK⟩ := MenuGridWalk.cellOK_spec d (hcells 0 hK)
  simp only [Nat.zero_add] at hlt hhalf hA
  have hD : 2 * d.P 1 ≤ d.D := by
    by_contra h
    exact hhalf ⟨by rw [h0]; omega, by omega⟩
  rw [if_pos hD, h0, Nat.mul_zero, Nat.sub_zero] at hA
  have hA0 : d.A 0 = 0 := by
    by_contra hne
    have := mono (d.A 0 - 1) (by omega)
    rw [show d.A 0 - 1 + 1 = d.A 0 by omega, hA, h0] at this
    exact lt_irrefl _ this
  refine ⟨hA0, by omega, fun k hk => ?_⟩
  rw [(hlab k hk).2, h0]
  simp

/-- **No run-budget certificate with zero runs**: the constant path at the fixed cell `0`
avoids `111` for every multiplier on every window.  (A floor for the certificate formula, not
a lower bound on actual waiting times.) -/
theorem not_paths_zero (d : Data) (hg : d.globalOK = true) (P G : ℕ) : ¬ Paths d P G 0 := by
  intro h
  obtain ⟨hA, hB, hlab⟩ := zero_cell d hg
  have hK := (MenuGridWalk.globalOK_spec d hg).2.2.1
  have hseg := h (fun _ => ⟨7, by decide⟩) (fun _ => 0) (fun _ => 0) 0 (G + 1) (by omega)
    (fun i _ _ => ⟨hK, fun k => by rw [hlab k k.isLt]; decide⟩)
    (fun i _ _ => ⟨by rw [hA], hB⟩)
  cases hseg with
  | short hb => omega

end NormalNumbers.SqrtTwoRoutes.RunBudgetFloor
