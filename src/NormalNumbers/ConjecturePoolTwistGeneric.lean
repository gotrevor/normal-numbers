/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjecturePoolWeylArrays
import NormalNumbers.ConjecturePoolTwistStripRigidity
import NormalNumbers.ConjecturePoolTwistLongRat
import NormalNumbers.ConjecturePoolTwistConcentration
import NormalNumbers.ConjecturePoolBaseTransfer
import Mathlib.Topology.Baire.Lemmas

/-!
# The generic twist: no atom almost everywhere, share `1/2` on a residual set

Three edges between the twist lane's open Props and the rest of the conjecture pool.  Each was a
sentence in the docs (`docs/notes/twist-zones.md`, section 1 and the table of section 6;
`docs/conjecture-pool/collatz-fourier.md`, section 2; `strips.md`, the obstruction paragraph after
Theorem M) and had no Lean statement.

* **Measure.**  `ae_zoneWeight`: for Haar-almost every unit twist `d`, `ZoneWeight d` holds (the
  near share at scale `r` tends to `2·3^(-r)`).  This is Theorem M
  (`Twist.ae_twist_equidistributed`, with the proved `Twist.weylCriterionArrays`) read on the two
  arcs at `0`.  Unconditional.
* **Category.**  `residual_limsup_half`: for a residual set of digit sequences, every unit twist in
  it has near share above `1/2 - δ` infinitely often, at every scale and every `δ`; so
  `residual_not_zoneWeight`: `ZoneWeight` fails on a residual set of unit twists.  Baire on
  `ℕ → Fin 3`; the dense open sets come from one reset step
  (`TwistAmplifySharp.reset_step_shape` at `q = 1`), which extends any unit prefix.  With
  `TwistStripRigidity.not_twistShareLe_of_lt_half` this says the constant `1/2` of `HalfAtom` is
  the generic `limsup`, while the generic (Haar) limit is `0`.  `zoneWeight_null_meagre` states
  the dichotomy.
* **Normality.**  `noRationalConcentration_of_isNormal`: normality of the ternary concatenation of
  the powers of two (`IsNormal 3 (concatenation 2 3)`) implies the pool's `NoRationalConcentration`,
  hence `NatTwistNoAtom` (`TwistConcentration.natTwistNoAtom_iff_noRationalConcentration`) and
  `ZoneWeight (natDigits 1)` (`zoneWeight_one_of_isNormal`).  The last needs only exponential decay of
  the two constant site words `0^r`, `2^r` (`zoneWeight_one_of_siteWordDecay`).  Through the proved
  `siteNormalityDictionary`, an interval bound on the site counts covers the `d` arcs of
  `‖d x‖ ≤ η` by `2d` intervals of total length `3η`.

What this does not say: nothing here bears on whether `c = 1` (or any explicit twist) is generic.
The crux stays the open Props `HalfAtom` and `ZoneWeight (natDigits 1)`; the measure statement
says that the exceptional twists form a null set, the category statement that they are not
rare in the sense of Baire, so no argument that treats all twists alike can decide `c = 1`.
-/

namespace NormalNumbers.ConjecturePoolDigits.TwistGeneric

open Filter Topology TwistReset TwistZones TwistAmplify TwistAmplifySharp

/-! ## Digits of `digitsVal` -/

theorem digitsVal_lt (d : ℕ → Fin 3) (B : ℕ) : digitsVal d B < 3^B :=
  Twist.digitVal_lt d B

theorem digitsVal_mod_pow (d : ℕ → Fin 3) {B B' : ℕ} (h : B ≤ B') :
    digitsVal d B' % 3^B = digitsVal d B := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction t with
  | zero => simpa using Nat.mod_eq_of_lt (digitsVal_lt d B)
  | succ t ih =>
    have hs : digitsVal d (B + (t+1)) = digitsVal d (B + t) + (d (B+t) : ℕ) * 3^(B+t) := by
      unfold digitsVal
      rw [← add_assoc, Finset.sum_range_succ]
    rw [hs, pow_add, show (d (B+t) : ℕ) * (3^B * 3^t) = ((d (B+t) : ℕ) * 3^t) * 3^B by ring,
      Nat.add_mul_mod_self_right]
    exact ih

/-- The digits of `digitsVal d B` are those of `d`. -/
theorem digitsVal_digit (d : ℕ → Fin 3) {B i : ℕ} (hi : i < B) :
    digitsVal d B / 3^i % 3 = d i := by
  have hmod : digitsVal d B ≡ digitsVal d (i+1) [MOD 3^(i+1)] := by
    show digitsVal d B % 3^(i+1) = digitsVal d (i+1) % 3^(i+1)
    rw [digitsVal_mod_pow d (by omega : i+1 ≤ B), Nat.mod_eq_of_lt (digitsVal_lt d (i+1))]
  rw [digit_congr' hmod (Nat.lt_succ_self i)]
  have hs : digitsVal d (i+1) = digitsVal d i + (d i : ℕ) * 3^i := by
    unfold digitsVal
    rw [Finset.sum_range_succ]
  rw [hs, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (digitsVal_lt d i),
    zero_add]
  exact Nat.mod_eq_of_lt (d i).isLt

/-! ## The size of the triangle -/

/-- The triangle through row `N` has at least `N²/8` sites once `N ≥ 6`. -/
theorem sq_le_eight_mul_card_sites {N : ℕ} (hN : 6 ≤ N) :
    N^2 ≤ 8 * (sites 2 3 N Set.univ).card := by
  have hk := le_two_mul_card_sites N
  have ht : N / 2 ≤ height N := by
    apply Nat.le_log_of_pow_le (by decide)
    calc 3^(N/2) ≤ 4^(N/2) := Nat.pow_le_pow_left (by norm_num) _
      _ = 2^(2*(N/2)) := by rw [pow_mul]; norm_num
      _ ≤ 2^N := Nat.pow_le_pow_right (by norm_num) (Nat.mul_div_le N 2)
  have h2 : N ≤ 2 * (N/2) + 1 := by omega
  set S := (sites 2 3 N Set.univ).card
  set t := N / 2
  have h3 : (N+1) * t ≤ 2 * S + (N+1) := le_trans (Nat.mul_le_mul_left _ ht) hk
  nlinarith [Nat.mul_le_mul_left (N+1) h2, Nat.mul_le_mul_right N hN]

/-! ## Near sites are the sites of two arcs -/

theorem twistPoint_lt_of_nearZero {c n j r : ℕ} (h : 3^r * ((c * 2^n) % 3^j) < 3^j) :
    Twist.twistPoint c n j < 1 / 3^r := by
  unfold Twist.twistPoint
  generalize c * 2^n % 3^j = x at h ⊢
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have h' : ((3^r * x : ℕ) : ℚ) < ((3^j : ℕ) : ℚ) := by exact_mod_cast h
  push_cast at h'
  nlinarith

theorem twistPoint_ge_of_nearOne {c n j r : ℕ} (h : 3^r * (3^j - (c * 2^n) % 3^j) ≤ 3^j) :
    1 - 1 / 3^r ≤ Twist.twistPoint c n j := by
  unfold Twist.twistPoint
  have hlt : c * 2^n % 3^j < 3^j := Nat.mod_lt _ (by positivity)
  generalize c * 2^n % 3^j = x at h hlt ⊢
  have hR : (0:ℚ) < 3^r := by positivity
  have hM : (0:ℚ) < 3^j := by positivity
  have h' : (3:ℚ)^r * (3^j - x) ≤ 3^j := by
    have h'' : ((3^r * (3^j - x) : ℕ) : ℚ) ≤ ((3^j : ℕ) : ℚ) := by exact_mod_cast h
    rw [Nat.cast_mul, Nat.cast_sub hlt.le] at h''
    push_cast at h''
    exact h''
  rw [le_div_iff₀ hM]
  have h1 : (3:ℚ)^j - x ≤ 3^j / 3^r := by
    rw [le_div_iff₀ hR, mul_comm]
    exact h'
  have h2 : (1 - 1 / (3:ℚ)^r) * 3^j = 3^j - 3^j / 3^r := by ring
  linarith

/-- The near sites of a twist lie in the two arcs `[0, 3^(-r))` and `[1 - 3^(-r), 1)`. -/
theorem nearSites_subset (c N r : ℕ) :
    nearSites c N r ⊆
      ((sites 2 3 N Set.univ).filter fun p =>
          Twist.twistPoint c p.1 p.2 ∈ Set.Ico (0:ℚ) (1/3^r)) ∪
      ((sites 2 3 N Set.univ).filter fun p =>
          Twist.twistPoint c p.1 p.2 ∈ Set.Ico (1 - 1/3^r : ℚ) 1) := by
  intro p hp
  unfold nearSites at hp
  rcases Finset.mem_union.1 hp with h | h
  · unfold nearZero at h
    obtain ⟨hs, hc⟩ := Finset.mem_filter.1 h
    exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hs,
      (Twist.twistPoint_nonneg_lt_one c p.1 p.2).1, twistPoint_lt_of_nearZero hc⟩)
  · unfold nearOne at h
    obtain ⟨hs, hc⟩ := Finset.mem_filter.1 h
    exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hs,
      twistPoint_ge_of_nearOne hc, (Twist.twistPoint_nonneg_lt_one c p.1 p.2).2⟩)

/-- On the triangle through row `N`, the twist read to `height N` digits and the twist read to
`N` digits (Theorem M's convention) give the same points. -/
theorem twistPoint_digitsVal (d : ℕ → Fin 3) {N : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ sites 2 3 N Set.univ) :
    Twist.twistPoint (digitsVal d (height N)) p.1 p.2 =
      Twist.twistPoint (Twist.digitVal d N) p.1 p.2 := by
  obtain ⟨n, j⟩ := p
  obtain ⟨-, hnN, -, hpow, -⟩ := (mem_sites (by decide : 2 ≤ 3)).1 hp
  have hj : j ≤ height N := by
    apply Nat.le_log_of_pow_le (by decide)
    exact hpow.trans (Nat.pow_le_pow_right (by norm_num) hnN)
  have h1 : digitsVal d (height N) = Twist.digitVal d N % 3^(height N) :=
    (digitsVal_mod_pow d (height_le N)).symm
  rw [h1, Twist.twistPoint_mod hj]

theorem nearSites_digitsVal_subset (d : ℕ → Fin 3) (N r : ℕ) :
    nearSites (digitsVal d (height N)) N r ⊆
      ((sites 2 3 N Set.univ).filter fun p =>
          Twist.twistPoint (Twist.digitVal d N) p.1 p.2 ∈ Set.Ico (0:ℚ) (1/3^r)) ∪
      ((sites 2 3 N Set.univ).filter fun p =>
          Twist.twistPoint (Twist.digitVal d N) p.1 p.2 ∈ Set.Ico (1 - 1/3^r : ℚ) 1) := by
  intro p hp
  have h := nearSites_subset _ N r hp
  rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at h ⊢
  rcases h with ⟨hs, hx⟩ | ⟨hs, hx⟩
  · exact Or.inl ⟨hs, by rwa [← twistPoint_digitsVal d hs]⟩
  · exact Or.inr ⟨hs, by rwa [← twistPoint_digitsVal d hs]⟩

/-! ## Almost every twist: no atom at `0` -/

/-- The whole triangle as a region of `StripTransfer`. -/
def whole : StripTransfer.Region := fun _ _ => True

theorem regionSites_whole (N : ℕ) (E : Set ℚ) :
    StripTransfer.regionSites whole N E = sites 2 3 N E := by
  ext p
  simp [StripTransfer.regionSites, whole]

/-- **No atom at `0` for almost every twist** (unconditional).  For Haar-almost every 3-adic unit
`d`, `ZoneWeight d` holds.  Theorem M on the two arcs at `0`. -/
@[blueprint (title := "Almost every 3-adic unit twist has no atom at zero (ZoneWeight a.e.)")]
theorem ae_zoneWeight :
    ∀ᵐ d ∂Twist.digitMeasure, (d 0 : ℕ) ≠ 0 → ZoneWeight d := by
  have hR : ∀ᶠ N : ℕ in atTop, (1/8 : ℝ) * (N : ℝ)^2 ≤
      ((StripTransfer.regionSites whole N Set.univ).card : ℝ) := by
    filter_upwards [eventually_ge_atTop 6] with N hN
    rw [regionSites_whole]
    have h := sq_le_eight_mul_card_sites hN
    have h' : ((N^2 : ℕ) : ℝ) ≤ ((8 * (sites 2 3 N Set.univ).card : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast at h'
    linarith
  filter_upwards [Twist.ae_twist_equidistributed Twist.weylCriterionArrays whole
    (by norm_num) hR] with d hd hd0
  have hE := hd hd0
  intro ε hε
  obtain ⟨r, hr⟩ : ∃ r : ℕ, 4 / ε < (3:ℝ)^r := pow_unbounded_of_one_lt _ (by norm_num)
  refine ⟨r + 1, by omega, ?_⟩
  set a : ℚ := 1 / 3^(r+1) with ha
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 / 3 := by
    rw [ha]
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    calc (3:ℚ) = 3^1 := by norm_num
      _ ≤ 3^(r+1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hA := hE 0 a le_rfl ha0 (by linarith)
  have hB := hE (1 - a) 1 (by linarith) (by linarith) le_rfl
  rw [sub_zero] at hA
  rw [sub_sub_cancel] at hB
  filter_upwards [hA.eventually_lt_const (show a < 2*a by linarith),
    hB.eventually_lt_const (show a < 2*a by linarith), eventually_ge_atTop 6]
    with N hNA hNB hN6
  rw [regionSites_whole] at hNA hNB
  set S := (sites 2 3 N Set.univ).card with hSdef
  have hSpos : (0:ℚ) < S := by
    have h := sq_le_eight_mul_card_sites hN6
    have hN2 : 0 < N^2 := by positivity
    exact_mod_cast (show 0 < S by omega)
  have hA' := (div_lt_iff₀ hSpos).1 hNA
  have hB' := (div_lt_iff₀ hSpos).1 hNB
  have hcard := (Finset.card_le_card (nearSites_digitsVal_subset d N (r+1))).trans
    (Finset.card_union_le _ _)
  rw [← ha] at hcard
  have hfin : ((nearSites (digitsVal d (height N)) N (r+1)).card : ℚ) < 4 * a * S := by
    have hc := (Nat.cast_le (α := ℚ)).2 hcard
    push_cast at hc
    linarith
  have hfinR : ((nearSites (digitsVal d (height N)) N (r+1)).card : ℝ) <
      4 * (1 / 3^(r+1)) * S := by
    have h := (Rat.cast_lt (K := ℝ)).2 hfin
    rw [ha] at h
    push_cast at h
    exact h
  have h4 : 4 * (1 / (3:ℝ)^(r+1)) ≤ ε := by
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    have h1 := (div_lt_iff₀ hε).1 hr
    rw [pow_succ]
    nlinarith [pow_pos (show (0:ℝ) < 3 by norm_num) r]
  exact le_of_lt (lt_of_lt_of_le hfinR (mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg _)))

/-- The clause of `HalfAtom` holds for almost every unit twist. -/
theorem ae_halfAtom_clause :
    ∀ᵐ d ∂Twist.digitMeasure, d 0 ≠ 0 → ∀ ε : ℝ, 0 < ε → ∃ r, 1 ≤ r ∧ ∀ᶠ N in atTop,
      ((nearSites (digitsVal d (height N)) N r).card : ℝ) ≤
        (1/2 + ε) * (sites 2 3 N Set.univ).card := by
  filter_upwards [ae_zoneWeight] with d hd hd0 ε hε
  have hd0' : (d 0 : ℕ) ≠ 0 := fun h => hd0 (Fin.ext h)
  obtain ⟨r, hr, hev⟩ := hd hd0' ε hε
  refine ⟨r, hr, hev.mono fun N hN => le_trans hN ?_⟩
  exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

/-! ## A residual set of twists: share `1/2` infinitely often -/

theorem continuous_digitsVal (B : ℕ) : Continuous fun d : ℕ → Fin 3 => digitsVal d B := by
  have h : (fun d : ℕ → Fin 3 => digitsVal d B) =
      (fun y : Fin B → Fin 3 => ∑ i : Fin B, (y i : ℕ) * 3^(i:ℕ)) ∘
        (fun d (i : Fin B) => d (i : ℕ)) := by
    funext d
    simp only [digitsVal, Function.comp]
    exact Finset.sum_range (fun i => (d i : ℕ) * 3^i)
  rw [h]
  exact continuous_of_discreteTopology.comp (continuous_pi fun i => continuous_apply _)

/-- One extension step: any finite prefix of a unit twist extends to a twist whose triangle
through some row `N ≥ K` has near share above `1/2 - 1/(m+1)` at scale `r + 1`. -/
theorem exists_extension_share {x : ℕ → Fin 3} (hx : (x 0 : ℕ) ≠ 0) (B K r m : ℕ) :
    ∃ y : ℕ → Fin 3, (∀ i < B, y i = x i) ∧ ∃ N, K ≤ N ∧
      (1/2 - 1/((m:ℝ)+1)) * ((sites 2 3 N Set.univ).card : ℝ) <
        ((nearSites (digitsVal y (height N)) N (r+1)).card : ℝ) := by
  set B' := B + K + 1 with hB'
  set c₀ := digitsVal x B' with hc₀
  have hc₀3 : ¬ 3 ∣ c₀ := by
    rw [Nat.dvd_iff_mod_eq_zero, hc₀, TwistLongRat.digitsVal_mod_three x (by omega)]
    exact hx
  obtain ⟨k₀, -, -, hk₀⟩ := TwistUniform.exists_pow_two_modEq (a := c₀) (Q := 1) (B := B')
    hc₀3 (by decide) (by omega)
  have hfreq : ∀ r, 1 ≤ r → ∃ᶠ N in atTop,
      (0:ℝ) * ((sites 2 3 N Set.univ).card : ℝ) < ((nearSites 1 N r).card : ℝ) := by
    intro r _
    obtain ⟨N₀, hN₀⟩ := TwistStripRigidity.exists_nearSite_one r
    apply Eventually.frequently
    apply eventually_atTop.mpr
    refine ⟨N₀, fun N hN => ?_⟩
    rw [zero_mul]
    exact_mod_cast Finset.card_pos.mpr (hN₀ N hN)
  have hδ : (0:ℝ) < 1/((m:ℝ)+1) := by positivity
  obtain ⟨k, T, c, h1, h2, -, h4, h5⟩ := reset_step_shape (q := 1) (le_refl (0:ℝ)) hδ
    (le_refl 1) (le_refl 1) hfreq (r := r+1) (by omega) k₀ c₀ B' hk₀
  refine ⟨natDigits c, fun i hi => ?_, k + T, ?_, ?_⟩
  · apply Fin.ext
    show c / 3^i % 3 = (x i : ℕ)
    rw [digit_congr' h2 (by omega : i < B'), hc₀, digitsVal_digit x (by omega : i < B')]
  · have := height_le (k+T)
    omega
  · rw [digitsVal_natDigits, Nat.mod_eq_of_lt h4]
    refine lt_of_le_of_lt (le_of_eq ?_) h5
    norm_num

/-- The open sets of the Baire argument. -/
def V (r m K : ℕ) : Set (ℕ → Fin 3) :=
  {d | (d 0 : ℕ) = 0 ∨ ∃ N, K ≤ N ∧
    (1/2 - 1/((m:ℝ)+1)) * ((sites 2 3 N Set.univ).card : ℝ) <
      ((nearSites (digitsVal d (height N)) N (r+1)).card : ℝ)}

theorem isOpen_V (r m K : ℕ) : IsOpen (V r m K) := by
  have h0 : IsOpen {d : ℕ → Fin 3 | (d 0 : ℕ) = 0} :=
    (continuous_of_discreteTopology.comp (continuous_apply 0) :
      Continuous fun d : ℕ → Fin 3 => ((d 0 : Fin 3) : ℕ)).isOpen_preimage {0} (isOpen_discrete _)
  have h1 : ∀ N, IsOpen {d : ℕ → Fin 3 | K ≤ N ∧
      (1/2 - 1/((m:ℝ)+1)) * ((sites 2 3 N Set.univ).card : ℝ) <
        ((nearSites (digitsVal d (height N)) N (r+1)).card : ℝ)} := fun N =>
    (continuous_digitsVal (height N)).isOpen_preimage {c | K ≤ N ∧
      (1/2 - 1/((m:ℝ)+1)) * ((sites 2 3 N Set.univ).card : ℝ) <
        ((nearSites c N (r+1)).card : ℝ)} (isOpen_discrete _)
  have hV : V r m K = {d : ℕ → Fin 3 | (d 0 : ℕ) = 0} ∪ ⋃ N, {d : ℕ → Fin 3 | K ≤ N ∧
      (1/2 - 1/((m:ℝ)+1)) * ((sites 2 3 N Set.univ).card : ℝ) <
        ((nearSites (digitsVal d (height N)) N (r+1)).card : ℝ)} := by
    ext d
    simp only [V, Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion]
  rw [hV]
  exact h0.union (isOpen_iUnion h1)

theorem dense_V (r m K : ℕ) : Dense (V r m K) := by
  have hstep : ∀ (x : ℕ → Fin 3) (B : ℕ), ∃ y : ℕ → Fin 3, (∀ i < B, y i = x i) ∧
      y ∈ V r m K := by
    intro x B
    by_cases hx : (x 0 : ℕ) = 0
    · exact ⟨x, fun _ _ => rfl, Or.inl hx⟩
    · obtain ⟨y, hy, N, hKN, hN⟩ := exists_extension_share hx B K r m
      exact ⟨y, hy, Or.inr ⟨N, hKN, hN⟩⟩
  intro x
  choose f hf using hstep x
  apply mem_closure_of_tendsto (f := f) (b := atTop)
  · rw [tendsto_pi_nhds]
    intro i
    exact tendsto_const_nhds.congr' (by
      filter_upwards [eventually_gt_atTop i] with B hB
      exact ((hf B).1 i hB).symm)
  · exact Eventually.of_forall fun B => (hf B).2

/-- **Share `1/2` is generic in the sense of Baire** (unconditional).  For a residual set of digit
sequences, every unit twist in it has near share above `1/2 - δ` infinitely often, at every scale
`r ≥ 1` and every `δ > 0`.  With `TwistStripRigidity.not_twistShareLe_of_lt_half`, `1/2` is the
generic `limsup` of the near share. -/
@[blueprint (title := "A residual set of 3-adic unit twists has near share 1/2 infinitely often at every scale")]
theorem residual_limsup_half :
    ∀ᶠ d in residual (ℕ → Fin 3), (d 0 : ℕ) ≠ 0 → ∀ r, 1 ≤ r → ∀ δ : ℝ, 0 < δ →
      ∃ᶠ N in atTop, (1/2 - δ) * ((sites 2 3 N Set.univ).card : ℝ) <
        ((nearSites (digitsVal d (height N)) N r).card : ℝ) := by
  have hall : ∀ᶠ d in residual (ℕ → Fin 3), ∀ r m K : ℕ, d ∈ V r m K := by
    rw [eventually_countable_forall]
    intro r
    rw [eventually_countable_forall]
    intro m
    rw [eventually_countable_forall]
    intro K
    exact residual_of_dense_open (isOpen_V r m K) (dense_V r m K)
  filter_upwards [hall] with d hd hd0 r hr δ hδ
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 1/δ < m := exists_nat_gt _
  have hmδ : 1/((m:ℝ)+1) ≤ δ := by
    rw [div_le_iff₀ (by positivity)]
    have h1 := (div_lt_iff₀ hδ).1 hm
    nlinarith
  rw [frequently_atTop]
  intro K
  rcases hd (r-1) m K with h0 | ⟨N, hKN, hN⟩
  · exact absurd h0 hd0
  · refine ⟨N, hKN, ?_⟩
    have hr' : r - 1 + 1 = r := by omega
    rw [hr'] at hN
    have hS : (0:ℝ) ≤ (sites 2 3 N Set.univ).card := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right hmδ hS]

/-- `ZoneWeight` fails on a residual set of unit twists. -/
theorem residual_not_zoneWeight :
    ∀ᶠ d in residual (ℕ → Fin 3), (d 0 : ℕ) ≠ 0 → ¬ ZoneWeight d := by
  filter_upwards [residual_limsup_half] with d hd hd0 hZ
  obtain ⟨r, hr, hev⟩ := hZ (1/4) (by norm_num)
  obtain ⟨N, h1, h2⟩ := ((hd hd0 r hr (1/4) (by norm_num)).and_eventually hev).exists
  have hS : (0:ℝ) ≤ (sites 2 3 N Set.univ).card := Nat.cast_nonneg _
  linarith

/-- **Measure and category disagree on the atom at `0`** (unconditional).  `ZoneWeight` holds for
Haar-almost every unit twist and fails for a residual set of them. -/
@[blueprint (title := "ZoneWeight holds for almost every unit twist and fails on a residual set")]
theorem zoneWeight_null_meagre :
    (∀ᵐ d ∂Twist.digitMeasure, (d 0 : ℕ) ≠ 0 → ZoneWeight d) ∧
      (∀ᶠ d in residual (ℕ → Fin 3), (d 0 : ℕ) ≠ 0 → ¬ ZoneWeight d) :=
  ⟨ae_zoneWeight, residual_not_zoneWeight⟩

/-! ## Normality of `C₃` gives no rational concentration -/

/-- The points within `η` of the rationals `i/d` lie in `2d` intervals of total length `3η`. -/
theorem sites_subset_cover {d : ℕ} (hd : 1 ≤ d) {η : ℚ} (hη0 : 0 < η) (N : ℕ) :
    sites 2 3 N {x : ℚ | min (Int.fract ((d:ℚ)*x)) (1 - Int.fract ((d:ℚ)*x)) ≤ η} ⊆
      (Finset.range d).biUnion fun i =>
        sites 2 3 N (Set.Ico ((i:ℚ)/d) (((i:ℚ) + 2*η)/d)) ∪
          sites 2 3 N (Set.Ico (((i:ℚ) + 1 - η)/d) (((i:ℚ) + 1)/d)) := by
  intro p hp
  obtain ⟨n, j⟩ := p
  obtain ⟨hn, hnN, hj, hpow, hE⟩ := (mem_sites (by decide : 2 ≤ 3)).1 hp
  have hx0 : 0 ≤ point 2 3 n j := Int.fract_nonneg _
  have hx1 : point 2 3 n j < 1 := Int.fract_lt_one _
  obtain ⟨x, hxdef⟩ : ∃ x, x = point 2 3 n j := ⟨_, rfl⟩
  rw [← hxdef] at hx0 hx1 hE
  have hdpos : (0:ℚ) < d := by exact_mod_cast hd
  have hfl : ((⌊(d:ℚ) * x⌋ : ℤ) : ℚ) ≤ d * x := Int.floor_le _
  have hlt : (d:ℚ) * x < ⌊(d:ℚ) * x⌋ + 1 := Int.lt_floor_add_one _
  have hfr : Int.fract ((d:ℚ) * x) = d * x - ⌊(d:ℚ) * x⌋ := rfl
  have hi0 : 0 ≤ ⌊(d:ℚ) * x⌋ := Int.floor_nonneg.2 (by positivity)
  have hid : ⌊(d:ℚ) * x⌋ < d := by
    rw [Int.floor_lt]
    push_cast
    nlinarith
  set i := ⌊(d:ℚ) * x⌋ with hidef
  have hit : ((i.toNat : ℕ) : ℚ) = (i : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hi0
  have hxd : x * (d:ℚ) = d * x := mul_comm _ _
  rw [Finset.mem_biUnion]
  refine ⟨i.toNat, Finset.mem_range.2 (by omega), ?_⟩
  rw [Set.mem_ofPred_eq] at hE
  rcases min_le_iff.1 hE with h | h
  · refine Finset.mem_union_left _ ((mem_sites (by decide : 2 ≤ 3)).2
      ⟨hn, hnN, hj, hpow, ?_, ?_⟩)
    · rw [← hxdef, hit, div_le_iff₀ hdpos]
      linarith
    · rw [← hxdef, hit, lt_div_iff₀ hdpos]
      linarith
  · refine Finset.mem_union_right _ ((mem_sites (by decide : 2 ≤ 3)).2
      ⟨hn, hnN, hj, hpow, ?_, ?_⟩)
    · rw [← hxdef, hit, div_le_iff₀ hdpos]
      linarith
    · rw [← hxdef, hit, lt_div_iff₀ hdpos]
      linarith

/-- **An interval bound on the site counts excludes rational concentration.** -/
theorem noRationalConcentration_of_siteIntervalUpper (h : SiteIntervalUpper 2 3) :
    NoRationalConcentration := by
  obtain ⟨C, hC⟩ := h
  intro d hd ε hε
  set η : ℚ := min (1/2) (ε / (24 * ((C:ℚ) + 1))) with hηdef
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη2 : η ≤ 1/2 := min_le_left _ _
  have hηε : η ≤ ε / (24 * ((C:ℚ) + 1)) := min_le_right _ _
  have hdpos : (0:ℚ) < d := by exact_mod_cast hd
  have hC0 : (0:ℚ) ≤ C := Nat.cast_nonneg _
  refine ⟨η, hη0, ?_⟩
  have hA : ∀ i ∈ Finset.range d, ∀ᶠ N : ℕ in atTop,
      ((sites 2 3 N (Set.Ico ((i:ℚ)/d) (((i:ℚ) + 2*η)/d))).card : ℚ) ≤
        C * ((((i:ℚ) + 2*η)/d) - (i:ℚ)/d) * (N:ℚ)^2 := by
    intro i hi
    have hid : (i:ℚ) + 1 ≤ d := by exact_mod_cast Finset.mem_range.1 hi
    have hi0 : (0:ℚ) ≤ i := Nat.cast_nonneg i
    apply hC
    · positivity
    · apply div_lt_div_of_pos_right _ hdpos
      linarith
    · rw [div_le_one hdpos]
      linarith
  have hB : ∀ i ∈ Finset.range d, ∀ᶠ N : ℕ in atTop,
      ((sites 2 3 N (Set.Ico (((i:ℚ) + 1 - η)/d) (((i:ℚ) + 1)/d))).card : ℚ) ≤
        C * ((((i:ℚ) + 1)/d) - ((i:ℚ) + 1 - η)/d) * (N:ℚ)^2 := by
    intro i hi
    have hid : (i:ℚ) + 1 ≤ d := by exact_mod_cast Finset.mem_range.1 hi
    have hi0 : (0:ℚ) ≤ i := Nat.cast_nonneg i
    apply hC
    · apply div_nonneg _ hdpos.le
      linarith
    · apply div_lt_div_of_pos_right _ hdpos
      linarith
    · rw [div_le_one hdpos]
      linarith
  filter_upwards [(Filter.eventually_all_finset _).2 hA, (Filter.eventually_all_finset _).2 hB,
    eventually_ge_atTop 6] with N hNA hNB hN6
  have hsq : ((N:ℚ))^2 ≤ 8 * ((sites 2 3 N Set.univ).card : ℚ) := by
    exact_mod_cast sq_le_eight_mul_card_sites hN6
  have hcov := Finset.card_le_card (sites_subset_cover hd hη0 N)
  have hsum : ((sites 2 3 N
      {x : ℚ | min (Int.fract ((d:ℚ)*x)) (1 - Int.fract ((d:ℚ)*x)) ≤ η}).card : ℚ) ≤
      ∑ _i ∈ Finset.range d, (C * (2*η/d) * (N:ℚ)^2 + C * (η/d) * (N:ℚ)^2) := by
    calc ((sites 2 3 N
          {x : ℚ | min (Int.fract ((d:ℚ)*x)) (1 - Int.fract ((d:ℚ)*x)) ≤ η}).card : ℚ)
        ≤ (((Finset.range d).biUnion fun i =>
            sites 2 3 N (Set.Ico ((i:ℚ)/d) (((i:ℚ) + 2*η)/d)) ∪
              sites 2 3 N (Set.Ico (((i:ℚ) + 1 - η)/d) (((i:ℚ) + 1)/d))).card : ℚ) := by
          exact_mod_cast hcov
      _ ≤ ∑ i ∈ Finset.range d,
            (((sites 2 3 N (Set.Ico ((i:ℚ)/d) (((i:ℚ) + 2*η)/d))).card : ℚ) +
              ((sites 2 3 N (Set.Ico (((i:ℚ) + 1 - η)/d) (((i:ℚ) + 1)/d))).card : ℚ)) := by
          exact_mod_cast Finset.card_biUnion_le.trans
            (Finset.sum_le_sum fun i _ => Finset.card_union_le _ _)
      _ ≤ _ := Finset.sum_le_sum fun i hi => by
          have h1 := hNA i hi
          have h2 := hNB i hi
          have e1 : ((i:ℚ) + 2*η)/d - (i:ℚ)/d = 2*η/d := by ring
          have e2 : ((i:ℚ) + 1)/d - ((i:ℚ) + 1 - η)/d = η/d := by ring
          rw [e1] at h1
          rw [e2] at h2
          linarith
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hsimp : (d:ℚ) * (C * (2*η/d) * (N:ℚ)^2 + C * (η/d) * (N:ℚ)^2) = 3 * C * η * (N:ℚ)^2 := by
    field_simp
    ring
  rw [hsimp] at hsum
  have hk : η * (24 * ((C:ℚ) + 1)) ≤ ε := (le_div_iff₀ (by positivity)).1 hηε
  have h3 : 3 * C * η ≤ ε / 8 := by nlinarith
  have hN2 : (0:ℚ) ≤ (N:ℚ)^2 := by positivity
  calc _ ≤ 3 * C * η * (N:ℚ)^2 := hsum
    _ ≤ ε / 8 * (N:ℚ)^2 := mul_le_mul_of_nonneg_right h3 hN2
    _ ≤ ε / 8 * (8 * ((sites 2 3 N Set.univ).card : ℚ)) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = ε * (sites 2 3 N Set.univ).card := by ring

/-- **Normality of `C₃` implies `NoRationalConcentration`.** -/
@[blueprint (title := "Normality of the ternary concatenation of the powers of two excludes rational concentration")]
theorem noRationalConcentration_of_isNormal (h : IsNormal 3 (concatenation 2 3)) :
    NoRationalConcentration :=
  noRationalConcentration_of_siteIntervalUpper
    ((siteNormalityDictionary 2 3 (by norm_num) (by norm_num)).1 h)

/-- Normality of `C₃` gives no atom at `0` for every integer twist. -/
theorem natTwistNoAtom_of_isNormal (h : IsNormal 3 (concatenation 2 3)) : NatTwistNoAtom :=
  TwistConcentration.natTwistNoAtom_iff_noRationalConcentration.2
    (noRationalConcentration_of_isNormal h)

/-- **Normality of `C₃` implies `ZoneWeight (natDigits 1)`**: the lane's crux at `c = 1` sits
below normality of the ternary concatenation of the powers of two. -/
@[blueprint (title := "Normality of C3 implies no atom at zero for the powers of two")]
theorem zoneWeight_one_of_isNormal (h : IsNormal 3 (concatenation 2 3)) :
    ZoneWeight (natDigits 1) :=
  natTwistNoAtom_of_isNormal h 1 (by norm_num)


/-! ## Word decay gives the crux at `c = 1` -/

/-- For `c = 1` the twisted points are the site points, so a filter of the triangle by the
twisted point is a site set. -/
theorem filter_twistPoint_one (N : ℕ) (l u : ℚ) :
    ((sites 2 3 N Set.univ).filter fun p => Twist.twistPoint 1 p.1 p.2 ∈ Set.Ico l u) =
      sites 2 3 N (Set.Ico l u) := by
  ext ⟨n, j⟩
  rw [Finset.mem_filter, mem_sites (by decide : 2 ≤ 3), mem_sites (by decide : 2 ≤ 3),
    Twist.twistPoint_one]
  simp only [Set.mem_univ, and_true]
  tauto

/-- The near sites of the powers of two are the sites of the two constant words of length `r`. -/
theorem nearSites_one_subset (N r : ℕ) :
    nearSites 1 N r ⊆ sites 2 3 N (Set.Ico (0:ℚ) (1/3^r)) ∪ sites 2 3 N (Set.Ico (1 - 1/3^r : ℚ) 1) := by
  have h := nearSites_subset 1 N r
  rwa [filter_twistPoint_one, filter_twistPoint_one] at h

/-- **Exponential decay of the site words implies no atom at `0` for the powers of two.**  Only the
two constant words `0^r` and `2^r` are used.  With `siteWordDecay_of_siteIntervalUpper`, this
contains `zoneWeight_one_of_isNormal`. -/
@[blueprint (title := "Exponential decay of the site words implies no atom at zero for the powers of two")]
theorem zoneWeight_one_of_siteWordDecay (h : SiteWordDecay) : ZoneWeight (natDigits 1) := by
  obtain ⟨C, ρ, hC, hρ0, hρ1, hw⟩ := h
  intro ε hε
  obtain ⟨r, hr⟩ : ∃ r : ℕ, ρ^r < ε / (2*C) := exists_pow_lt_of_lt_one (by positivity) hρ1
  refine ⟨r + 1, by omega, ?_⟩
  have hk1 : 1 ≤ 3^(r+1) := Nat.one_le_pow _ _ (by norm_num)
  have h0 := hw (r+1) 0 (by positivity)
  have h1 := hw (r+1) (3^(r+1) - 1) (by omega)
  filter_upwards [h0, h1] with N hN0 hN1
  have hcast : (((3^(r+1) - 1 : ℕ) : ℚ)) = (3:ℚ)^(r+1) - 1 := by
    rw [Nat.cast_sub hk1, Nat.cast_pow]
    norm_num
  have e1 : ((3:ℚ)^(r+1) - 1) / 3^(r+1) = 1 - 1/3^(r+1) := by field_simp
  have e2 : ((3:ℚ)^(r+1) - 1 + 1) / 3^(r+1) = 1 := by
    rw [sub_add_cancel, div_self (by positivity)]
  simp only [Nat.cast_zero, zero_div, zero_add] at hN0
  rw [hcast, e1, e2] at hN1
  rw [digitsVal_natDigits, nearSites_mod]
  have hcard := (Finset.card_le_card (nearSites_one_subset N (r+1))).trans
    (Finset.card_union_le _ _)
  have hc : ((nearSites 1 N (r+1)).card : ℝ) ≤
      ((sites 2 3 N (Set.Ico (0:ℚ) (1/3^(r+1)))).card : ℝ) +
        ((sites 2 3 N (Set.Ico (1 - 1/3^(r+1) : ℚ) 1)).card : ℝ) := by exact_mod_cast hcard
  have hS : (0:ℝ) ≤ (sites 2 3 N Set.univ).card := Nat.cast_nonneg _
  have hρr : ρ^(r+1) ≤ ρ^r := pow_le_pow_of_le_one hρ0.le hρ1.le (by omega)
  have h2 : 2 * C * ρ^(r+1) ≤ ε := by
    have := (lt_div_iff₀ (by positivity)).1 hr
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h2 hS]

end NormalNumbers.ConjecturePoolDigits.TwistGeneric
