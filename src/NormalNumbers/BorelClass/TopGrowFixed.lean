/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.TopGrowCert

/-!
# Robust choices: no fixed block length serves every box

Lane E, laps 10 and 11; see `TopGrowCert.lean`.

The certificate `TopGrow.cert` chooses the block length `s` per box.  That freedom is needed:
`fixed_block_fails` says that for **every** fixed block length `2 ≤ s ≤ 15` (the whole range of the
checker at its finest precision `p = 18`) some box of the target `[1/64, 20/64)` at precision `18`
has fewer than two good blocks of that length.  This is the Lean record of the refuted mechanism
"robust choice with a fixed block length" (lap 10, `experiments/ruler_zero/probe10_robust.js`;
witnesses from `experiments/ruler_zero/probe11_fixedblock.js`).

Scope: the target interval, the prefix `P` and the precision of `TopGrowCert`.  The probe's wider
finding (no invariant *set* of boxes for a fixed block length `s ≤ 14`, even with one child
required) is finite evidence and is not stated here.
-/

namespace NormalNumbers.BorelClass.TopGrow

/-- **No fixed block length serves every box**: for each `2 ≤ s ≤ 15` a box `a` at precision `18`
inside the target `[1/64, 20/64)` has fewer than two good blocks of length `s`
(`tryS a 18 s = false`).  By contrast `cert` shows that every box has *some* good length. -/
theorem fixed_block_fails : ∀ s, 2 ≤ s → s ≤ 15 →
    ∃ a, 16 * 2 ^ 8 ≤ a ∧ a < 320 * 2 ^ 8 ∧ tryS a 18 s = false := by
  intro s h2 h15
  interval_cases s
  · exact ⟨4096, by decide +kernel⟩
  · exact ⟨8917, by decide +kernel⟩
  · exact ⟨4458, by decide +kernel⟩
  · exact ⟨5167, by decide +kernel⟩
  · exact ⟨5376, by decide +kernel⟩
  · exact ⟨4570, by decide +kernel⟩
  · exact ⟨6656, by decide +kernel⟩
  · exact ⟨4365, by decide +kernel⟩
  · exact ⟨9552, by decide +kernel⟩
  · exact ⟨7422, by decide +kernel⟩
  · exact ⟨8538, by decide +kernel⟩
  · exact ⟨10031, by decide +kernel⟩
  · exact ⟨5581, by decide +kernel⟩
  · exact ⟨4794, by decide +kernel⟩

end NormalNumbers.BorelClass.TopGrow
