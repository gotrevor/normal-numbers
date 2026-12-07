/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjecturePoolTwistRowCount
import NormalNumbers.ConjecturePoolTwistStripRigidity

/-!
# How far counting twists can go: lifts, the non-unit configuration, set-level Half-Atom

`TwistRowCount.card_twists_share_le` counts residues modulo `3^height N` whose triangle has near
share `β`: at most `3^((1 - β/2 + η) height N)`.  This file records what limits any bound of that
kind, which counts residues and not one twist.

* `lowSites c N r b`: the near sites in the columns `j ≤ b`.  They depend on `c` modulo `3^b` only
  (`lowSites_congr`), so every residue modulo `3^B` lying over `c₀` modulo `3^b` has at least
  `#lowSites c₀` near sites (`card_twists_ge_of_lowSites`, `card_units_ge_of_lowSites`).
* `lowSites_zero`: for the non-unit residue `0` every site of a column `j ≤ b` is near.  Hence the
  `3^(B - b)` multiples of `3^b` below `3^B` all carry the whole low region
  (`card_twists_ge_lowRegion`).  With `b = u·height N` the low region holds a share `2u - u²` of the
  triangle (its complement embeds in a smaller triangle, `card_highRegion_le`), so among all residues
  at least `3^((1-u) height N)` have share `≈ 2u - u²` (`TwistCountLower.card_twists_share_ge_all`):
  in exponent form, `√(1 - β)` at share `β`.
  This is the configuration that attains the several-row union bound
  (`TwistCountSharp.card_twists_share_le_sharp`): a counting
  argument that does not use the unit condition cannot beat it.
* `SetHalfAtom` (open, a named Prop): the *unit* residues with near share `≥ 1/2 - δ` are at most
  `3^(η height N)`, for `δ` small in terms of `η`.  The reset family shows `δ` must be `O(η²)`.
* `LowShareBounded` (open, a named Prop): no unit residue modulo `3^b`, `b ≤ (1-η) height N`, has
  low near sites making up a share `1/2 - δ` of the whole triangle.  This is a statement about one
  residue at a time: under the one-run ceiling of `TwistRuns` the low columns carry at most about
  `1/2 - η²`, so exceeding it needs stacked runs in the low columns beyond the depth budget of
  their column (stacked runs within the budget exist: `TwistDualReset.exists_twist_stacked`).
* `lowShareBounded_of_setHalfAtom`: the set-level statement implies the single-residue one, by the
  lifting count.  So counting twists does not average the stacked-run question away.

Every theorem of this file is proved; the open content is the two named Props.
-/

namespace NormalNumbers.ConjecturePoolDigits.TwistSpectrum

open TwistReset TwistZones TwistAmplify TwistShift TwistStripRigidity Filter

/-- The near sites in the columns `j ≤ b`. -/
noncomputable def lowSites (c N r b : ℕ) : Finset (ℕ × ℕ) :=
  (nearSites c N r).filter fun p => p.2 ≤ b

/-- The sites of the triangle in the columns `j ≤ b`. -/
noncomputable def lowRegion (N b : ℕ) : Finset (ℕ × ℕ) :=
  (sites 2 3 N Set.univ).filter fun p => p.2 ≤ b

theorem mem_lowSites_congr {c c' N r b : ℕ} (h : c ≡ c' [MOD 3^b]) (p : ℕ × ℕ) :
    p ∈ lowSites c N r b ↔ p ∈ lowSites c' N r b := by
  obtain ⟨n, j⟩ := p
  simp only [lowSites, Finset.mem_filter]
  constructor
  · rintro ⟨hp, hj⟩
    refine ⟨?_, hj⟩
    have hmod : (c*2^n) % 3^j = (c'*2^n) % 3^j :=
      ((h.of_dvd (pow_dvd_pow 3 hj)).mul_right (2^n))
    rw [mem_nearSites_iff] at hp ⊢
    rwa [← hmod]
  · rintro ⟨hp, hj⟩
    refine ⟨?_, hj⟩
    have hmod : (c*2^n) % 3^j = (c'*2^n) % 3^j :=
      ((h.of_dvd (pow_dvd_pow 3 hj)).mul_right (2^n))
    rw [mem_nearSites_iff] at hp ⊢
    rwa [hmod]

/-- The low near sites depend on the twist modulo `3^b` only. -/
theorem lowSites_congr {c c' N r b : ℕ} (h : c ≡ c' [MOD 3^b]) :
    lowSites c N r b = lowSites c' N r b :=
  Finset.ext (mem_lowSites_congr h)

theorem lowSites_subset (c N r b : ℕ) : lowSites c N r b ⊆ nearSites c N r :=
  Finset.filter_subset _ _

/-- The residues modulo `3^B` lying over `c₀` modulo `3^b` number `3^(B - b)`. -/
theorem card_lifts {b B c₀ : ℕ} (hbB : b ≤ B) (hc₀ : c₀ < 3^b) :
    ((Finset.range (3^B)).filter fun c => c % 3^b = c₀).card = 3^(B-b) := by
  have hpos : 0 < 3^b := by positivity
  have hset : ((Finset.range (3^B)).filter fun c => c % 3^b = c₀) =
      (Finset.range (3^(B-b))).image fun t => c₀ + 3^b * t := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hc, hmod⟩
      refine ⟨c / 3^b, ?_, ?_⟩
      · rw [Nat.div_lt_iff_lt_mul hpos, ← pow_add, Nat.sub_add_cancel hbB]
        exact hc
      · rw [← hmod]
        exact Nat.mod_add_div c (3^b)
    · rintro ⟨t, ht, rfl⟩
      constructor
      · calc c₀ + 3^b * t < 3^b + 3^b * t := by omega
          _ = 3^b * (t+1) := by ring
          _ ≤ 3^b * 3^(B-b) := Nat.mul_le_mul_left _ ht
          _ = 3^B := by rw [← pow_add, Nat.add_sub_cancel' hbB]
      · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc₀]
  rw [hset, Finset.card_image_of_injective, Finset.card_range]
  intro t t' htt
  have h1 : 3^b * t = 3^b * t' := Nat.add_left_cancel htt
  exact Nat.eq_of_mul_eq_mul_left hpos h1

/-- **Lifting**: every residue modulo `3^B` over `c₀` modulo `3^b` has at least the low near sites
of `c₀`, so at least `3^(B - b)` residues modulo `3^B` have `M` near sites when `c₀` has `M` in the
columns `j ≤ b`. -/
theorem card_twists_ge_of_lowSites {b B N r M c₀ : ℕ} (hbB : b ≤ B) (hc₀ : c₀ < 3^b)
    (hM : M ≤ (lowSites c₀ N r b).card) :
    3^(B-b) ≤ ((Finset.range (3^B)).filter fun c => M ≤ (nearSites c N r).card).card := by
  rw [← card_lifts hbB hc₀]
  apply Finset.card_le_card
  intro c hc
  simp only [Finset.mem_filter, Finset.mem_range] at hc ⊢
  refine ⟨hc.1, ?_⟩
  have hcong : c ≡ c₀ [MOD 3^b] := by
    show c % 3^b = c₀ % 3^b
    rw [hc.2, Nat.mod_eq_of_lt hc₀]
  calc M ≤ (lowSites c₀ N r b).card := hM
    _ = (lowSites c N r b).card := by rw [lowSites_congr hcong]
    _ ≤ (nearSites c N r).card := Finset.card_le_card (lowSites_subset c N r b)

/-- The unit version: the lifts of a unit residue (`b ≥ 1`) are units. -/
theorem card_units_ge_of_lowSites {b B N r : ℕ} {c₀ : ℕ} {x : ℝ} (hb : 1 ≤ b) (hbB : b ≤ B)
    (hc₀ : c₀ < 3^b) (hunit : c₀ % 3 ≠ 0) (hx : x ≤ (lowSites c₀ N r b).card) :
    3^(B-b) ≤ ((Finset.range (3^B)).filter fun c =>
      c % 3 ≠ 0 ∧ x ≤ ((nearSites c N r).card : ℝ)).card := by
  rw [← card_lifts hbB hc₀]
  apply Finset.card_le_card
  intro c hc
  simp only [Finset.mem_filter, Finset.mem_range] at hc ⊢
  refine ⟨hc.1, ?_, ?_⟩
  · have h3 : (3:ℕ) ∣ 3^b := dvd_pow_self 3 (by omega)
    rw [← Nat.mod_mod_of_dvd c h3, hc.2]
    exact hunit
  · have hcong : c ≡ c₀ [MOD 3^b] := by
      show c % 3^b = c₀ % 3^b
      rw [hc.2, Nat.mod_eq_of_lt hc₀]
    calc x ≤ (lowSites c₀ N r b).card := hx
      _ = (lowSites c N r b).card := by rw [lowSites_congr hcong]
      _ ≤ (nearSites c N r).card := by
          exact_mod_cast Finset.card_le_card (lowSites_subset c N r b)

/-- For the non-unit residue `0` every site of a low column is near. -/
theorem lowSites_zero (N r b : ℕ) : lowSites 0 N r b = lowRegion N b := by
  simp only [lowSites, lowRegion, nearSites_zero_twist]

/-- **The non-unit configuration**: the `3^(B-b)` multiples of `3^b` below `3^B` all carry the whole
low region as near sites. -/
theorem card_twists_ge_lowRegion {b B N r : ℕ} (hbB : b ≤ B) :
    3^(B-b) ≤ ((Finset.range (3^B)).filter fun c =>
      (lowRegion N b).card ≤ (nearSites c N r).card).card :=
  card_twists_ge_of_lowSites hbB (by positivity) (by rw [lowSites_zero])

/-- The sites above column `b` embed in a smaller triangle: if `3^b > 2^(m-1)` then
`(n, j) ↦ (n + 1 - m, j - b)` maps them injectively into the triangle through row `N + 1 - m`. -/
theorem card_highRegion_le {N b m : ℕ} (hm : 2^m < 2 * 3^b) :
    ((sites 2 3 N Set.univ).filter fun p => b < p.2).card ≤
      (sites 2 3 (N + 1 - m) Set.univ).card := by
  apply Finset.card_le_card_of_injOn (fun p => (p.1 + 1 - m, p.2 - b))
  · rintro ⟨n, j⟩ hp
    rw [Finset.mem_coe, Finset.mem_filter, mem_sites (by decide : 2 ≤ 3)] at hp
    obtain ⟨⟨h1, h2, h3, h4, -⟩, hbj⟩ := hp
    show (n + 1 - m, j - b) ∈ ((sites 2 3 (N + 1 - m) Set.univ : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))
    rw [Finset.mem_coe, mem_sites (by decide : 2 ≤ 3)]
    -- `3^j ≤ 2^n` and `2^m < 2·3^b` give `m ≤ n` and `3^(j-b) ≤ 2^(n+1-m)`.
    have hjb : j = b + (j - b) := by omega
    have hmn : m ≤ n := by
      by_contra hlt
      push_neg at hlt
      have : 2^n < 2^m := Nat.pow_lt_pow_right (by norm_num) hlt
      have h5 : 3^b * 3 ≤ 3^j := by
        rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) hbj
      have h6 : 2^m ≤ 2^n := by
        have : 2 * 3^b ≤ 3^j := by
          calc 2 * 3^b ≤ 3^b * 3 := by ring_nf; omega
            _ ≤ 3^j := h5
        omega
      omega
    have hkey : 3^(j-b) ≤ 2^(n+1-m) := by
      have h7 : 3^b * 3^(j-b) ≤ 2^n := by rw [← pow_add, ← hjb]; exact h4
      have h8 : 2^m * 3^(j-b) < 2 * 3^b * 3^(j-b) := Nat.mul_lt_mul_of_pos_right hm (by positivity)
      have h9 : 2^m * 3^(j-b) < 2 * 2^n := by
        calc 2^m * 3^(j-b) < 2 * 3^b * 3^(j-b) := h8
          _ = 2 * (3^b * 3^(j-b)) := by ring
          _ ≤ 2 * 2^n := Nat.mul_le_mul_left _ h7
      have h10 : 2 * 2^n = 2^m * 2^(n+1-m) := by
        rw [← pow_succ', ← pow_add]; congr 1; omega
      rw [h10] at h9
      exact (Nat.lt_of_mul_lt_mul_left h9).le
    exact ⟨by omega, by omega, by omega, hkey, Set.mem_univ _⟩
  · rintro ⟨n, j⟩ hp ⟨n', j'⟩ hp' heq
    rw [Finset.coe_filter] at hp hp'
    simp only [Set.mem_ofPred_eq, mem_sites (by decide : 2 ≤ 3)] at hp hp'
    simp only [Prod.mk.injEq] at heq ⊢
    obtain ⟨⟨h1, -, -, h4, -⟩, hbj⟩ := hp
    obtain ⟨⟨h1', -, -, h4', -⟩, hbj'⟩ := hp'
    -- both rows are at least `m`, by the first part of the proof
    have hmn : ∀ {n j : ℕ}, 3^j ≤ 2^n → b < j → m ≤ n := by
      intro n j h4 hbj
      by_contra hlt
      push_neg at hlt
      have : 2^n < 2^m := Nat.pow_lt_pow_right (by norm_num) hlt
      have h5 : 3^b * 3 ≤ 3^j := by
        rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) hbj
      omega
    have e1 := hmn h4 hbj
    have e2 := hmn h4' hbj'
    omega

/-- The triangle splits into the low region and the sites above column `b`. -/
theorem card_lowRegion_add (N b : ℕ) :
    (lowRegion N b).card + ((sites 2 3 N Set.univ).filter fun p => b < p.2).card =
      (sites 2 3 N Set.univ).card := by
  rw [lowRegion]
  have := Finset.card_filter_add_card_filter_not (s := sites 2 3 N Set.univ) (p := fun p => p.2 ≤ b)
  simpa only [not_le] using this

/-- **Set-level Half-Atom** (open; a named Prop, not asserted).  For every `η > 0` there are `δ > 0`
and a scale `r` such that, for all large `N`, the *unit* residues modulo `3^height N` whose triangle
has near share at least `1/2 - δ` number at most `3^(η height N)`.

Evidence: the paid-zone budget (a zone of length `ℓ` costs `ℓ` digits and yields
`ℓ²/(2 log₃ 2)` near sites) puts share `1/2` at a cost of all `height N` digits.  The reset family
(a reset at `k = N/2` to depth `Y height N`) has share `1/2 - (1-Y)²` with `(1-Y) height N` digits free,
so `δ ≤ η²` (`TwistCountLower.card_twists_share_ge`, `TwistCountLower.setHalfAtom_delta_le`).
The unit condition matters: over all residues the statement is false, since the multiples of `3^b`
carry the whole low region (`card_twists_ge_lowRegion`).  Difficulty: it implies the single-residue
statement `LowShareBounded` (`lowShareBounded_of_setHalfAtom`), so counting alone cannot prove it.
It is not implied by `TwistZones.HalfAtom` (that bounds the share above `1/2`, not the number of
twists near `1/2`) and does not imply it. -/
def SetHalfAtom : Prop :=
  ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∃ r : ℕ, 1 ≤ r ∧ ∀ᶠ N in atTop,
    (((Finset.range (3^height N)).filter fun c =>
        c % 3 ≠ 0 ∧ (1/2 - δ) * ((sites 2 3 N Set.univ).card : ℝ) ≤ (nearSites c N r).card).card
        : ℝ) ≤ (3:ℝ)^(η * (height N : ℝ))

/-- **Low columns carry less than half** (open; a named Prop, not asserted).  For every `η > 0` there
are `δ > 0` and a scale `r` such that, for all large `N`, no unit residue modulo `3^b` with
`b ≤ (1 - η) height N` has near sites in the columns `j ≤ b` making up a share `1/2 - δ` of the whole
triangle through row `N`.

A statement about one residue at a time.  Under the one-run ceiling (`TwistRuns.mainSites_card_le`
counts one run per column) the columns `j ≤ (1-η) height N` hold at most about `1/2 - η²` of the
triangle, so a counterexample needs stacked runs in the low columns whose depths add up to more
than the column allows; stacked runs within that budget exist (`TwistDualReset.exists_twist_stacked`,
which refutes `TwistRuns.RunExcessVanishes`).  No mechanism is known.  The non-unit residue `0` violates the
unit-free form (`lowSites_zero`). -/
def LowShareBounded : Prop :=
  ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∃ r : ℕ, 1 ≤ r ∧ ∀ᶠ N in atTop, ∀ b : ℕ,
    (b : ℝ) ≤ (1 - η) * (height N : ℝ) → ∀ c₀ < 3^b, c₀ % 3 ≠ 0 →
      ((lowSites c₀ N r b).card : ℝ) < (1/2 - δ) * ((sites 2 3 N Set.univ).card : ℝ)

/-- **The set-level statement implies the single-residue one**: by lifting, one unit residue
modulo `3^b` whose low columns carry share `1/2 - δ` gives `3^(height N - b) ≥ 3^(η height N)` unit
residues modulo `3^height N` with that share. -/
theorem lowShareBounded_of_setHalfAtom (h : SetHalfAtom) : LowShareBounded := by
  intro η hη
  obtain ⟨δ, hδ, r, hr, hev⟩ := h (η/2) (by positivity)
  refine ⟨δ, hδ, r, hr, ?_⟩
  have hheight : ∀ᶠ N in atTop, 1 ≤ height N := by
    filter_upwards [eventually_ge_atTop 2] with N hN
    have : height 2 ≤ height N :=
      Nat.log_mono_right (Nat.pow_le_pow_right (by norm_num) hN)
    have h2 : height 2 = 1 := by
      unfold height; norm_num [Nat.log]
    omega
  filter_upwards [hev, hheight] with N hN hN1 b hb c₀ hc₀ hunit
  by_contra hcon
  push_neg at hcon
  have hb1 : 1 ≤ b := by
    rcases Nat.eq_zero_or_pos b with h0 | h0
    · subst h0
      have : c₀ = 0 := by simpa using hc₀
      subst this
      simp at hunit
    · exact h0
  have hhN : (0:ℝ) < height N := by exact_mod_cast hN1
  have hbh : b ≤ height N := by
    have : (b:ℝ) ≤ height N := by nlinarith
    exact_mod_cast this
  have hlift := card_units_ge_of_lowSites (N := N) (r := r) hb1 hbh hc₀ hunit hcon
  have hlow : (3:ℝ)^(η * (height N : ℝ)) ≤ (3:ℝ)^((height N - b : ℕ) : ℝ) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [Nat.cast_sub hbh]
    linarith
  have hstrict : (3:ℝ)^(η/2 * (height N : ℝ)) < (3:ℝ)^(η * (height N : ℝ)) := by
    apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
    nlinarith
  have hcast : (3:ℝ)^((height N - b : ℕ) : ℝ) = ((3^(height N - b) : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]; push_cast; ring
  have hle : ((3^(height N - b) : ℕ) : ℝ) ≤
      (((Finset.range (3^height N)).filter fun c =>
        c % 3 ≠ 0 ∧ (1/2 - δ) * ((sites 2 3 N Set.univ).card : ℝ) ≤
          ((nearSites c N r).card : ℝ)).card : ℝ) := by
    exact_mod_cast hlift
  linarith

end NormalNumbers.ConjecturePoolDigits.TwistSpectrum
