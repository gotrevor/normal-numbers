/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjecturePoolTwistAmplifySharp

/-!
# Question (e), quantitatively: is `α* = 1/(2 - ρ₁)`?

Companion to `docs/conjecture-pool/strips.md`, E7.4, Question (e).  Two families of statements:

* `TwistShareLe α`: every unit twist has, at a fine enough scale, eventual near share `≤ α + ε`.
  `HalfAtom` is `TwistShareLe (1/2)` (`halfAtom_iff`).
* `IntTwistShareLe β`: the same for every integer twist `q`, `3 ∤ q`, with `β`.
  `NatTwistNoAtom` is `IntTwistShareLe 0` (`natTwistNoAtom_iff`).

Proved here: **`TwistShareLe α → IntTwistShareLe (2 - 1/α)`** for `1/2 ≤ α ≤ 1`
(`intTwistShareLe_of_twistShareLe`), from the sharp amplification; at `α = 1/2` it is lap 2's
`HalfAtom → NatTwistNoAtom`.  The converse family is the named Prop `AmplificationOptimal`:
`IntTwistShareLe β → TwistShareLe (1/(2 - β))`.  Together they would say that the best atom over
all twists is exactly `1/(2 - ρ₁)`, where `ρ₁` is the best atom over integer twists.
`AmplificationOptimal` implies `AmplificationConverse` (`amplificationConverse_of_optimal`).

Caution (`TwistShift`): a reset twist's near count is history + strip + copy; the amplification
lower bound drops the history (rows before the reset).  `AmplificationOptimal` asserts in
particular that history cannot add to the atom.
-/

namespace NormalNumbers.ConjecturePoolDigits.TwistQuestionE

open TwistReset TwistZones TwistAmplify TwistAmplifySharp Filter

/-- Every unit twist has eventual near share at most `α + ε` at some fine scale. -/
def TwistShareLe (α : ℝ) : Prop :=
  ∀ d : ℕ → Fin 3, d 0 ≠ 0 → ∀ ε : ℝ, 0 < ε → ∃ r, 1 ≤ r ∧ ∀ᶠ N in atTop,
    ((nearSites (digitsVal d (height N)) N r).card : ℝ) ≤ (α + ε) * (sites 2 3 N Set.univ).card

/-- Every integer twist `q`, `3 ∤ q`, has eventual near share at most `β + ε` at some fine scale. -/
def IntTwistShareLe (β : ℝ) : Prop :=
  ∀ q : ℕ, ¬ 3 ∣ q → ∀ ε : ℝ, 0 < ε → ∃ r, 1 ≤ r ∧ ∀ᶠ N in atTop,
    ((nearSites q N r).card : ℝ) ≤ (β + ε) * (sites 2 3 N Set.univ).card

theorem halfAtom_iff : HalfAtom ↔ TwistShareLe (1/2) := Iff.rfl

theorem natTwistNoAtom_iff : NatTwistNoAtom ↔ IntTwistShareLe 0 := by
  constructor
  · intro h q hq ε hε
    obtain ⟨r, hr, hev⟩ := h q hq ε hε
    refine ⟨r, hr, hev.mono fun N hN => ?_⟩
    rw [digitsVal_natDigits, nearSites_mod] at hN
    simpa using hN
  · intro h q hq ε hε
    obtain ⟨r, hr, hev⟩ := h q hq ε hε
    refine ⟨r, hr, hev.mono fun N hN => ?_⟩
    rw [digitsVal_natDigits, nearSites_mod]
    simpa using hN

/-- **Question (e), quantitative form** (named Prop, open): the amplification is optimal.  If
every integer twist has atom at most `β`, every twist has atom at most `1/(2 - β)`. -/
def AmplificationOptimal : Prop :=
  ∀ β : ℝ, 0 ≤ β → β ≤ 1 → IntTwistShareLe β → TwistShareLe (1 / (2 - β))

/-- **The proved direction**: a bound `α` on the atoms of all twists bounds the atoms of all integer
twists by `2 - 1/α`, the inverse of `β ↦ 1/(2 - β)`. -/
@[blueprint (title := "A bound α on all twist atoms bounds integer-twist atoms by 2 - 1/α")]
theorem intTwistShareLe_of_twistShareLe {α : ℝ} (hα0 : 1/2 ≤ α) (hα1 : α ≤ 1)
    (h : TwistShareLe α) : IntTwistShareLe (2 - 1/α) := by
  intro q hq ε hε
  have hαpos : 0 < α := by linarith
  have hβ0 : 0 ≤ 2 - 1/α := by
    have : 1/α ≤ 2 := by rw [div_le_iff₀ hαpos]; linarith
    linarith
  -- if `β + ε ≥ 1` the bound is trivial
  by_cases hbig : 1 ≤ (2 - 1/α) + ε
  · refine ⟨1, le_refl 1, Eventually.of_forall fun N => ?_⟩
    have hsub : (nearSites q N 1).card ≤ (sites 2 3 N Set.univ).card := by
      apply Finset.card_le_card
      intro p hp
      simp only [nearSites, nearZero, nearOne, Finset.mem_union, Finset.mem_filter] at hp
      rcases hp with hp | hp <;> exact hp.1
    have hS : (0:ℝ) ≤ (sites 2 3 N Set.univ).card := Nat.cast_nonneg _
    have hsub' : ((nearSites q N 1).card : ℝ) ≤ (sites 2 3 N Set.univ).card := by
      exact_mod_cast hsub
    nlinarith
  push_neg at hbig
  set β' := (2 - 1/α) + ε with hβ'
  have hβ'0 : 0 ≤ β' := by linarith
  have hβ'1 : β' ≤ 1 := hbig.le
  -- `1/(2 - β') > α`
  have h2β : 0 < 2 - β' := by linarith
  have hgap : α < 1 / (2 - β') := by
    rw [lt_div_iff₀ h2β]
    have : α * (2 - β') = 1 - α * ε := by
      rw [hβ']
      field_simp
      ring
    nlinarith
  set γ := 1 / (2 - β') - α with hγ
  have hγpos : 0 < γ := by linarith
  by_contra hne
  have hfreq : ∀ r, 1 ≤ r → ∃ᶠ N in atTop,
      β' * ((sites 2 3 N Set.univ).card : ℝ) < ((nearSites q N r).card : ℝ) := by
    intro r hr
    by_contra hfr
    apply hne
    exact ⟨r, hr, (Filter.not_frequently.mp hfr).mono fun N hN => not_lt.mp hN⟩
  obtain ⟨d, hd0, hd⟩ := exists_twist_of_nat_atom_sharp hq hβ'0 hβ'1 (by linarith : 0 < γ/3) hfreq
  obtain ⟨r, hr, hev⟩ := h d hd0 (γ/3) (by linarith)
  obtain ⟨N, h1, h2⟩ := ((hd r hr).and_eventually hev).exists
  have hS : (0:ℝ) ≤ (sites 2 3 N Set.univ).card := Nat.cast_nonneg _
  have : (α + γ/3) * ((sites 2 3 N Set.univ).card : ℝ) ≤
      (1 / (2 - β') - γ/3) * ((sites 2 3 N Set.univ).card : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) hS
  linarith

/-- `AmplificationOptimal` implies the qualitative Question (e). -/
theorem amplificationConverse_of_optimal (h : AmplificationOptimal) : AmplificationConverse := by
  intro hN
  have h0 := h 0 (le_refl 0) (by norm_num) (natTwistNoAtom_iff.mp hN)
  rw [halfAtom_iff]
  have e : (1:ℝ) / (2 - 0) = 1/2 := by norm_num
  rw [e] at h0
  exact h0

end NormalNumbers.ConjecturePoolDigits.TwistQuestionE
