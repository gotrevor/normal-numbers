/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjecturePoolRigidity
import NormalNumbers.ConjecturePoolStripTransfer

namespace NormalNumbers.ConjecturePoolDigits

/-- Under Rudolph's cylinder rigidity input, exponential decay of the most frequent
ternary site word is equivalent to normality of the concatenated ternary powers of two. -/
@[blueprint (title := "Most-frequent-word criterion for normality of concatenated powers of two")]
theorem rudolphWordCriterion : RudolphWordCriterion :=
  rudolphWordCriterion_of_rigidityBridge ternaryRigidityBridge

/-- The same ternary word counts test normality of the senary concatenation. -/
theorem siteWordDecay_iff_senary_normal (hR : RudolphCylinderRigidity) :
    SiteWordDecay ↔ IsNormal 6 (concatenation 2 6) :=
  (rudolphWordCriterion hR).trans (concatenationNormalityEquivalence 2 3 (by decide) (by decide))

/-- Word decay on one region covering the triangle at a dilated cutoff suffices
for normality in both bases.  Any positive fractional bottom or top strip qualifies. -/
theorem normal_of_regionWordDecay (hR : RudolphCylinderRigidity)
    {R : StripTransfer.Region} {D : ℕ} (hD : 1 ≤ D) (h : StripTransfer.CoversAt R D)
    (hw : StripTransfer.WordDecay R) :
    IsNormal 3 (concatenation 2 3) ∧ IsNormal 6 (concatenation 2 6) := by
  have hfull := StripTransfer.siteWordDecay_of_region hD h hw
  exact ⟨(rudolphWordCriterion hR).mp hfull, (siteWordDecay_iff_senary_normal hR).mp hfull⟩

end NormalNumbers.ConjecturePoolDigits
