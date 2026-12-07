/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjecturePoolDigitDictionary
import NormalNumbers.ConjecturePoolNormality
import NormalNumbers.ConjecturePoolDiagonal
import NormalNumbers.ConjecturePoolWord

namespace NormalNumbers.ConjecturePoolDigits

/-- Normality of concatenated powers is equivalent to the quadratic interval
bound on all rational intervals in the digit-site triangle. -/
theorem siteNormalityDictionary : SiteNormalityDictionary := by
  apply siteNormalityDictionary_of_rowPrefixEstimate
  intro a b ha hb N k m hm
  exact abs_visitCount_prefix_sub_sites_card_le ha hb N k m hm

/-- Changing the base from b to ab preserves normality of the concatenated
positive powers of a. -/
@[blueprint (title := "Base transfer for the normality of concatenated powers")]
theorem concatenationNormalityEquivalence : ConcatenationNormalityEquivalence :=
  concatenationNormalityEquivalence_of_dictionary siteNormalityDictionary

theorem concatenation_normal_iff_pow_mul {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (t : ℕ) :
    IsNormal b (concatenation a b) ↔ IsNormal (a^t*b) (concatenation a (a^t*b)) :=
  normal_iff_pow_mul_of_dictionary siteNormalityDictionary ha hb t

theorem rudolphWordCriterion_of_rigidityBridge (h : TernaryRigidityBridge) :
    RudolphWordCriterion := rudolphWordCriterion_of_bridges siteNormalityDictionary h

/-- Binary normality of the concatenated powers of three implies eventual
exclusion of exponentially close approaches of (3/2)^k to an integer from below. -/
theorem eventually_no_mahler_near_miss_of_normal (h : IsNormal 2 (concatenation 3 2)) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ m : ℕ, 0 < (m : ℚ) - (3/2 : ℚ)^k →
      (3/4 : ℚ)^k < (m : ℚ) - (3/2 : ℚ)^k :=
  eventually_no_mahler_near_miss ((siteNormalityDictionary 3 2 (by decide) (by decide)).mp h)

end NormalNumbers.ConjecturePoolDigits
