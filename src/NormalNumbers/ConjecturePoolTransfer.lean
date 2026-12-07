/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjecturePoolDigits

namespace NormalNumbers.ConjecturePoolDigits

open Filter

/-- One constant bounds the site counts of every positive-length rational interval.
The eventual exponent cutoff may depend on the interval. -/
def SiteIntervalUpper (a b : ℕ) : Prop :=
  ∃ C : ℕ, ∀ l u : ℚ, 0 ≤ l → l < u → u ≤ 1 → ∀ᶠ N : ℕ in atTop,
    ((sites a b N (Set.Ico l u)).card : ℚ) ≤ C * (u-l) * (N : ℚ)^2

private theorem siteIntervalUpper_of_le {a b c D : ℕ} (hD : 1 ≤ D)
    (hcount : ∀ N E, (sites a b N E).card ≤ (sites a c (D*N) E).card)
    (h : SiteIntervalUpper a c) : SiteIntervalUpper a b := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C*D^2, fun l u hl hlu hu => ?_⟩
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.1 (hC l u hl hlu hu)
  refine eventually_atTop.2 ⟨N₀, fun N hN => ?_⟩
  have hcut : N₀ ≤ D*N := hN.trans (by simpa using Nat.mul_le_mul_right N hD)
  calc
    _ ≤ ((sites a c (D*N) (Set.Ico l u)).card : ℚ) := by exact_mod_cast hcount N _
    _ ≤ _ := hN₀ (D*N) hcut
    _ = _ := by push_cast; ring

/-- Transfer the interval bound in either direction, allowing a fixed dilation
of the exponent cutoff. -/
theorem siteIntervalUpper_iff_mul {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    SiteIntervalUpper a b ↔ SiteIntervalUpper a (a*b) := by
  have hk : a ≤ b^a := (Nat.lt_two_pow_self (n := a)).le.trans (Nat.pow_le_pow_left hb a)
  constructor
  · apply siteIntervalUpper_of_le (D := 1) (by decide)
    intro N E
    simpa using (site_count_shear ha hb a hk N E).1
  · apply siteIntervalUpper_of_le (D := 1+a) (by omega)
    exact fun N E => (site_count_shear ha hb a hk N E).2

/-- Single-base bridge proved by `siteNormalityDictionary`.  Forward uses Wall and the row dictionary.
Backward uses the dictionary, quadratic prefix growth and the hot-spot lemma. -/
def SiteNormalityDictionary : Prop :=
  ∀ a b : ℕ, 2 ≤ a → 2 ≤ b →
    (IsNormal b (concatenation a b) ↔ SiteIntervalUpper a b)

/-- Repeatedly changing the base by the row multiplier preserves all interval bounds. -/
theorem siteIntervalUpper_iff_pow_mul {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (t : ℕ) :
    SiteIntervalUpper a b ↔ SiteIntervalUpper a (a^t*b) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hbase : 2 ≤ a^t*b := hb.trans (Nat.le_mul_of_pos_left _ (pow_pos (by omega) _))
    simpa only [pow_succ', Nat.mul_assoc] using ih.trans (siteIntervalUpper_iff_mul ha hbase)

theorem normal_iff_pow_mul_of_dictionary (h : SiteNormalityDictionary)
    {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (t : ℕ) :
    IsNormal b (concatenation a b) ↔ IsNormal (a^t*b) (concatenation a (a^t*b)) := by
  have hbase : 2 ≤ a^t*b := hb.trans (Nat.le_mul_of_pos_left _ (pow_pos (by omega) _))
  exact (h a b ha hb).trans ((siteIntervalUpper_iff_pow_mul ha hb t).trans
    (h a (a^t*b) ha hbase).symm)

theorem concatenationNormalityEquivalence_of_dictionary (h : SiteNormalityDictionary) :
    ConcatenationNormalityEquivalence := by
  intro a b ha hb
  exact (h a b ha hb).trans ((siteIntervalUpper_iff_mul ha hb).trans
    (h a (a*b) ha (by nlinarith)).symm)

/-- The Haar-rigidity corollary of Rudolph (1990, p. 395) used here.
Joint ergodic decomposition and the generating ternary partition give this
form for general invariant probabilities.  It makes no reference to powers
of two or their concatenation. -/
def RudolphCylinderRigidity : Prop :=
  ∀ μ : MeasureTheory.Measure UnitAddCircle, MeasureTheory.IsProbabilityMeasure μ →
    MeasureTheory.MeasurePreserving (fun x : UnitAddCircle => 2 • x) μ μ →
    MeasureTheory.MeasurePreserving (fun x : UnitAddCircle => 3 • x) μ μ →
    (∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ k m : ℕ, m < 3^k →
      μ.real ((fun x : ℝ => (x : UnitAddCircle)) ''
        Set.Ico ((m : ℝ)/3^k) (((m : ℝ)+1)/3^k)) ≤ C*ρ^k) →
    μ = MeasureTheory.volume

/-- Exponential decay of the most frequent word, on the finite sites.  The
constant can absorb slack in passing from a limsup to an eventual bound. -/
def SiteWordDecay : Prop :=
  ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ k m : ℕ, m < 3^k → ∀ᶠ N : ℕ in atTop,
    ((sites 2 3 N (Set.Ico ((m : ℚ)/3^k) (((m : ℚ)+1)/3^k))).card : ℝ) ≤
      C*ρ^k*(sites 2 3 N Set.univ).card

/-- Paper implication to be discharged by passing the finite site counts to
jointly invariant circle limits and applying the stated rigidity hypothesis. -/
def RudolphWordCriterion : Prop :=
  RudolphCylinderRigidity → (SiteWordDecay ↔ IsNormal 3 (concatenation 2 3))

end NormalNumbers.ConjecturePoolDigits
