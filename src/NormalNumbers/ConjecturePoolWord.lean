/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjecturePoolTransfer
import NormalNumbers.ConjecturePoolGrowth

namespace NormalNumbers.ConjecturePoolDigits

open Filter

/-- The rational interval upper bound gives most-frequent-word decay at rate
1/3.  The normalization is the exact number of ternary sites. -/
theorem siteWordDecay_of_siteIntervalUpper (h : SiteIntervalUpper 2 3) : SiteWordDecay := by
  obtain ⟨C,hC⟩ := h
  refine ⟨64*((C : ℝ)+1), 1/3, by positivity, by norm_num, by norm_num, ?_⟩
  intro k m hm
  have hp : (0 : ℚ) < 3^k := by positivity
  have hu : ((m : ℚ)+1)/3^k ≤ 1 := by
    apply (div_le_iff₀ hp).2
    simpa using (show (m : ℚ)+1 ≤ 3^k by exact_mod_cast Nat.succ_le_of_lt hm)
  have hcell := hC ((m : ℚ)/3^k) (((m : ℚ)+1)/3^k) (by positivity)
    ((div_lt_div_iff_of_pos_right hp).2 (by linarith)) hu
  filter_upwards [hcell, eventually_ge_atTop 4] with N hN h4
  have hmass : (N : ℚ)^2 ≤ 64*((sites 2 3 N Set.univ).card : ℚ) := by
    exact_mod_cast ternary_sq_le_mass h4
  rw [← sub_div, add_sub_cancel_left] at hN
  have hbound := hN.trans (mul_le_mul_of_nonneg_left hmass
    (show 0 ≤ (C : ℚ)*(1/3^k) by positivity))
  have hreal : ((sites 2 3 N (Set.Ico ((m : ℚ)/3^k) (((m : ℚ)+1)/3^k))).card : ℝ) ≤
      (C : ℝ)*(1/3^k)*(64*((sites 2 3 N Set.univ).card : ℝ)) := by
    simpa only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_pow,
      Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).2 hbound
  rw [div_pow, one_pow]
  exact hreal.trans (by
    have : 0 ≤ (1 / (3 : ℝ)^k)*((sites 2 3 N Set.univ).card : ℝ) := by positivity
    nlinarith only [this])

/-- The remaining measure-theoretic implication can be proved before the
single-base dictionary is available. -/
def TernaryRigidityBridge : Prop :=
  RudolphCylinderRigidity → SiteWordDecay → SiteIntervalUpper 2 3

theorem rudolphWordCriterion_of_bridges (hd : SiteNormalityDictionary)
    (hr : TernaryRigidityBridge) : RudolphWordCriterion := by
  intro hR
  have hiff := hd 2 3 (by decide) (by decide)
  exact ⟨fun hw => hiff.mpr (hr hR hw),
    fun hn => siteWordDecay_of_siteIntervalUpper (hiff.mp hn)⟩

end NormalNumbers.ConjecturePoolDigits
