/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Architect
import NormalNumbers.ConjecturePoolRidoutTop

/-!
# Ridout's input from the textbook S-adic Roth theorem (word decay, faithfulness)

The lane's reduction `siteWordDecay_iff_middleZeroRuns_of_ridout` cites
`Literature.RidoutTwoThreeC`, a `λ, μ` form of Ridout's 1957 theorem transcribed from memory,
not yet checked against the verbatim source.  This file removes the need
for that transcription: the instance follows from the standard S-adic Roth theorem over `ℚ`
(Ridout 1958 for `ℚ`, Lang in general; a special case of Schlickewei's p-adic Subspace theorem),
stated here for `S = {∞, 2, 3}` and rational targets:

* `Literature.RidoutSAdicTwoThree`: for rational `α_∞, α_2, α_3` and `ε > 0`, only finitely many
  `β ∈ ℚ` have `min(1,|β − α_∞|)·min(1,|β − α_2|_2)·min(1,|β − α_3|_3) < H(β)^(-(2+ε))`,
  `H(β) = max(|num β|, den β)`.
* `ridoutTwoThreeC_of_sAdic`: it implies `Literature.RidoutTwoThreeC`.  The point
  `β = b2^a/(b2^a + q)` (`q = Q·3^j`, `gcd(b2^a, q) = 1`) is `|X − Y|/(2(X+Y))` from `1/2` at `∞`,
  `≤ 2^(-a)` from `0` at `2`, `≤ 3^(-j)` from `1` at `3`, and has height `X + Y`; the product is
  `≲ |1 − X/Y|·Q/Y²`, so `|1 − X/Y| < Y^(-κ)`, `Q ≤ Y^μ` give `< H^(-(2+(κ−μ)/2))` for large `Y`.
* `ridoutTwoThree_of_sAdic`, `siteWordDecay_iff_middleZeroRuns_of_sAdic`,
  `eventually_twistRunSites_linear_eq_empty_of_sAdic`: the lane's Ridout consequences re-based.

Faithfulness, not crux progress: the input is still ineffective and sees only runs of linear length.
-/

namespace NormalNumbers.ConjecturePoolDigits

open Filter

/-- Naive height of a rational, `max(|num|, den)`. -/
noncomputable def ratHeight (β : ℚ) : ℝ := max |((β.num : ℤ) : ℝ)| ((β.den : ℕ) : ℝ)

/-- **S-adic Roth theorem over `ℚ`, `S = {∞, 2, 3}`, rational targets (literature hypothesis).**
D. Ridout, "The p-adic generalization of the Thue–Siegel–Roth theorem", Mathematika 5 (1958),
40–48 (places of `ℚ`); S. Lang's extension to number fields; textbook form e.g. Bombieri–Gubler, *Heights in Diophantine
Geometry* (chapter on Roth's theorem; exact theorem number not checked).  General statement: for a finite set `S` of places of `ℚ` containing `∞`, algebraic
`α_v` algebraic over `ℚ` in `ℚ_v` (`v ∈ S`) and `ε > 0`, only finitely many `β ∈ ℚ` satisfy
`∏_{v∈S} min(1, |β − α_v|_v) < H(β)^(-2-ε)`, `H(p/q) = max(|p|, |q|)` in lowest terms, standard
absolute values.  Instance: `S = {∞, 2, 3}`, all `α_v ∈ ℚ` (weaker: rational targets only).
Rational targets are admitted (algebraic of degree 1); with more than one place the statement is
not Liouville-trivial (it contains `|2^a − 3^j| > 3^(j(1−ε))`).  Transcribed from memory of the
textbook form; the steps an expert should check are the exponent `2 + ε` with this
(unnormalized) height and these absolute values over `ℚ`, and the `min(1, ·)` convention.
Ineffective.

Faithfulness check (2026-12-05, review lap 13, search-snippet level, primary not opened):
P. Vojta, *Roth's theorem over arithmetic function fields*, Algebra & Number Theory 15 (2021),
arXiv:1806.10737, Theorem 0.1, quotes Lang's formulation: `k` a number field, `S` a finite set of
places, `α_v` algebraic over `k`, `ε > 0`; then `∏_{v∈S} min{1, ‖ξ − α_v‖_v} ≤ H(ξ)^(-(2+ε))` has
only finitely many solutions `ξ ∈ k`, the case `k = ℚ` being Ridout's.  At `k = ℚ` the normalized
`‖·‖_v` are the standard absolute values (`padicNorm p p = 1/p`) and `H(p/q) = max(|p|, |q|)`, so
this Prop is that statement with `<` in place of `≤` (weaker) and rational `α_v` (weaker).
Remaining expert step: none beyond reading Theorem 0.1 itself. -/
def Literature.RidoutSAdicTwoThree : Prop :=
  ∀ (α₀ α₂ α₃ : ℚ) (ε : ℝ), 0 < ε →
    {β : ℚ | min 1 |((β - α₀ : ℚ) : ℝ)| * min 1 ((padicNorm 2 (β - α₂) : ℚ) : ℝ) *
        min 1 ((padicNorm 3 (β - α₃) : ℚ) : ℝ) < ratHeight β ^ (-(2 + ε))}.Finite

/-- The rational `x / (x + y)`: the point at which the three places see `2^a ≈ q`. -/
def ridoutPoint (x y : ℕ) : ℚ := (x : ℚ) / ((x + y : ℕ) : ℚ)

theorem ridoutPoint_num_den {x y : ℕ} (hcop : Nat.Coprime x y) (hy : 0 < y) :
    (ridoutPoint x y).num = x ∧ ((ridoutPoint x y).den : ℤ) = ((x + y : ℕ) : ℤ) := by
  have hc : Nat.Coprime ((x : ℤ).natAbs) (((x + y : ℕ) : ℤ).natAbs) := by
    simp only [Int.natAbs_natCast]
    exact Nat.coprime_self_add_right.mpr hcop
  have hpos : (0:ℤ) < ((x + y : ℕ) : ℤ) := by exact_mod_cast (by omega : 0 < x + y)
  have he : ridoutPoint x y = (((x:ℤ):ℚ) / (((x + y : ℕ) : ℤ) : ℚ)) := by
    simp [ridoutPoint]
  rw [he]
  exact ⟨Rat.num_div_eq_of_coprime hpos hc, Rat.den_div_eq_of_coprime hpos hc⟩

theorem ratHeight_ridoutPoint {x y : ℕ} (hcop : Nat.Coprime x y) (hy : 0 < y) :
    ratHeight (ridoutPoint x y) = ((x + y : ℕ) : ℝ) := by
  have hc : Nat.Coprime ((x : ℤ).natAbs) (((x + y : ℕ) : ℤ).natAbs) := by
    simp only [Int.natAbs_natCast]
    exact Nat.coprime_self_add_right.mpr hcop
  have hpos : (0:ℤ) < ((x + y : ℕ) : ℤ) := by exact_mod_cast (by omega : 0 < x + y)
  have he : ridoutPoint x y = (((x:ℤ):ℚ) / (((x + y : ℕ) : ℤ) : ℚ)) := by
    simp [ridoutPoint]
  have hnum := Rat.num_div_eq_of_coprime hpos hc
  have hden := Rat.den_div_eq_of_coprime hpos hc
  rw [← he] at hnum hden
  unfold ratHeight
  rw [hnum]
  have hden' : ((ridoutPoint x y).den : ℝ) = ((x + y : ℕ) : ℝ) := by
    have : ((ridoutPoint x y).den : ℤ) = ((x + y : ℕ) : ℤ) := hden
    exact_mod_cast this
  rw [hden']
  have : |(((x:ℤ)) : ℝ)| ≤ ((x + y : ℕ) : ℝ) := by
    push_cast
    rw [abs_of_nonneg (by positivity)]
    linarith [(Nat.cast_nonneg y : (0:ℝ) ≤ y)]
  exact max_eq_right this

theorem ridoutPoint_sub_half (x y : ℕ) (hs : 0 < x + y) :
    min 1 |((ridoutPoint x y - 1/2 : ℚ) : ℝ)| ≤ |(x:ℝ) - y| / (2 * ((x:ℝ) + y)) := by
  refine (min_le_right _ _).trans (le_of_eq ?_)
  have hs' : (0:ℝ) < (x:ℝ) + y := by exact_mod_cast hs
  have : ((ridoutPoint x y - 1/2 : ℚ) : ℝ) = ((x:ℝ) - y) / (2 * ((x:ℝ) + y)) := by
    unfold ridoutPoint
    push_cast
    field_simp
    ring
  rw [this, abs_div, abs_of_pos (by linarith : (0:ℝ) < 2 * ((x:ℝ) + y))]

theorem min_padicNorm_two_le {b a y : ℕ} (hcop : Nat.Coprime (b * 2^a) y) :
    min 1 ((padicNorm 2 (ridoutPoint (b * 2^a) y - 0) : ℚ) : ℝ) ≤ ((2:ℝ)^a)⁻¹ := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  refine (min_le_right _ _).trans ?_
  have h2x : 2 ∣ b * 2^a := Dvd.dvd.mul_left (dvd_pow_self 2 ha.ne') b
  have hy : ¬ 2 ∣ y := fun h => by
    have h1 := Nat.dvd_gcd h2x h
    rw [Nat.Coprime.gcd_eq_one hcop] at h1
    omega
  have hs : ¬ 2 ∣ b * 2^a + y := fun h => hy ((Nat.dvd_add_right h2x).mp h)
  have hns : padicNorm 2 ((b * 2^a + y : ℕ) : ℚ) = 1 := (padicNorm.nat_eq_one_iff _).2 hs
  have hdvd : ((2^a : ℕ) : ℤ) ∣ ((b * 2^a : ℕ) : ℤ) := by
    exact_mod_cast Dvd.intro_left b rfl
  have hle := (padicNorm.dvd_iff_norm_le (p := 2)).1 hdvd
  rw [sub_zero, ridoutPoint, padicNorm.div, hns, div_one]
  have hle' : padicNorm 2 ((b * 2^a : ℕ) : ℚ) ≤ ((2:ℚ)^a)⁻¹ := by
    have := hle
    simp only [Int.cast_natCast, zpow_neg, zpow_natCast] at this
    exact_mod_cast this
  exact (Rat.cast_le.mpr hle').trans_eq (by push_cast; ring)

theorem min_padicNorm_three_le {x y Q j : ℕ} (hy : y = Q * 3^j) (hcop : Nat.Coprime x y) :
    min 1 ((padicNorm 3 (ridoutPoint x y - 1) : ℚ) : ℝ) ≤ ((3:ℝ)^j)⁻¹ := by
  subst hy
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  refine (min_le_right _ _).trans ?_
  have h3y : 3 ∣ Q * 3^j := Dvd.dvd.mul_left (dvd_pow_self 3 hj.ne') Q
  have hx : ¬ 3 ∣ x := fun h => by
    have h1 := Nat.dvd_gcd h h3y
    rw [Nat.Coprime.gcd_eq_one hcop] at h1
    omega
  have hs : ¬ 3 ∣ x + Q * 3^j := fun h => hx ((Nat.dvd_add_left h3y).mp h)
  have hns : padicNorm 3 ((x + Q * 3^j : ℕ) : ℚ) = 1 := (padicNorm.nat_eq_one_iff _).2 hs
  have hspos : ((x + Q * 3^j : ℕ) : ℚ) ≠ 0 := by
    intro h0
    rw [h0] at hns
    simp at hns
  have heq : ridoutPoint x (Q * 3^j) - 1 = -(((Q * 3^j : ℕ) : ℚ) / ((x + Q * 3^j : ℕ) : ℚ)) := by
    unfold ridoutPoint
    field_simp
    push_cast
    ring
  have hdvd : ((3^j : ℕ) : ℤ) ∣ ((Q * 3^j : ℕ) : ℤ) := by
    exact_mod_cast Dvd.intro_left Q rfl
  have hle := (padicNorm.dvd_iff_norm_le (p := 3)).1 hdvd
  rw [heq, padicNorm.neg, padicNorm.div, hns, div_one]
  have hle' : padicNorm 3 ((Q * 3^j : ℕ) : ℚ) ≤ ((3:ℚ)^j)⁻¹ := by
    have := hle
    simp only [Int.cast_natCast, zpow_neg, zpow_natCast] at this
    exact_mod_cast this
  exact (Rat.cast_le.mpr hle').trans_eq (by push_cast; ring)

/-- The real inequality behind the reduction: with `X = b·2^a`, `Y = q = Q·3^j`, `u = |X − Y|`,
`t2 = 2^(-a) ≤ c/X`, `t3 = 3^(-j) ≤ Y^μ/Y`, the three-place product is `< (X+Y)^(-(2+ε))`,
`ε = (κ − μ)/2`, once `c·3^(2+ε) ≤ Y^ε`. -/
theorem ridout_main_ineq {X Y u c t2 t3 μ κ : ℝ} (hY : 0 < Y) (hX2 : Y / 2 ≤ X)
    (hXY : X + Y ≤ 3 * Y) (hu0 : 0 ≤ u) (hu : u < Y * Y ^ (-κ)) (hc : 0 < c)
    (_ht2 : 0 ≤ t2) (ht2' : t2 ≤ c / X) (ht3 : 0 ≤ t3) (ht3' : t3 ≤ Y ^ μ / Y)
    (hμκ : μ < κ) (hthr : c * 3 ^ (2 + (κ - μ) / 2) ≤ Y ^ ((κ - μ) / 2)) :
    u / (2 * (X + Y)) * t2 * t3 < (X + Y) ^ (-(2 + (κ - μ) / 2)) := by
  set ε := (κ - μ) / 2 with hεdef
  have hX : 0 < X := by linarith
  have hS : 0 < X + Y := by linarith
  have hA : 0 < Y ^ (-ε) := Real.rpow_pos_of_pos hY _
  have hYμ : 0 < Y ^ μ := Real.rpow_pos_of_pos hY _
  -- step 1
  have h1 : u / (2 * (X + Y)) * t2 * t3 ≤ u / (2 * (X + Y)) * (c / X) * (Y ^ μ / Y) := by
    have hu' : 0 ≤ u / (2 * (X + Y)) := by positivity
    gcongr
  have h2 : u / (2 * (X + Y)) * (c / X) * (Y ^ μ / Y) ≤ u * c * Y ^ μ / Y ^ 3 := by
    rw [div_mul_div_comm, div_mul_div_comm]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith [mul_le_mul hX2 (le_refl Y) hY.le hX.le, mul_pos hX hY]
  have h3 : u * c * Y ^ μ / Y ^ 3 < Y * Y ^ (-κ) * c * Y ^ μ / Y ^ 3 := by
    apply div_lt_div_of_pos_right _ (by positivity)
    apply mul_lt_mul_of_pos_right _ hYμ
    exact mul_lt_mul_of_pos_right hu hc
  -- rewrite Y^(-κ) * Y^μ = (Y^(-ε))^2
  have hk : Y ^ (-κ) * Y ^ μ = Y ^ (-ε) * Y ^ (-ε) := by
    rw [← Real.rpow_add hY, ← Real.rpow_add hY]
    congr 1
    rw [hεdef]; ring
  have h4 : Y * Y ^ (-κ) * c * Y ^ μ / Y ^ 3 = c * (Y ^ (-ε) * Y ^ (-ε)) / Y ^ 2 := by
    rw [← hk]
    field_simp
  -- the target lower bound
  have hε : 0 < ε := by rw [hεdef]; linarith
  have h5 : (3 * Y) ^ (-(2 + ε)) ≤ (X + Y) ^ (-(2 + ε)) :=
    Real.rpow_le_rpow_of_nonpos hS hXY (by linarith)
  have hT : 0 < (3:ℝ) ^ (2 + ε) := Real.rpow_pos_of_pos (by norm_num) _
  have h6 : (3 * Y) ^ (-(2 + ε)) = ((3:ℝ) ^ (2 + ε))⁻¹ * (Y ^ (-ε) / Y ^ 2) := by
    rw [Real.mul_rpow (by norm_num) hY.le, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 3)]
    congr 1
    have e2 : Y ^ (-(2:ℝ)) = (Y ^ 2)⁻¹ := by
      rw [Real.rpow_neg hY.le]; norm_cast
    rw [show -(2 + ε) = (-ε) + (-(2:ℝ)) by ring, Real.rpow_add hY, e2, div_eq_mul_inv]
  have hAinv : Y ^ ε = (Y ^ (-ε))⁻¹ := by rw [Real.rpow_neg hY.le, inv_inv]
  rw [hAinv] at hthr
  set A := Y ^ (-ε)
  set T := (3:ℝ) ^ (2 + ε)
  have hcTA : c * T * A ≤ 1 := by
    calc c * T * A ≤ A⁻¹ * A := mul_le_mul_of_nonneg_right hthr hA.le
      _ = 1 := inv_mul_cancel₀ hA.ne'
  have h7 : c * (A * A) / Y ^ 2 ≤ T⁻¹ * (A / Y ^ 2) := by
    rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
    rw [le_inv_mul_iff₀ hT]
    nlinarith [mul_le_mul_of_nonneg_right hcTA hA.le]
  calc u / (2 * (X + Y)) * t2 * t3 < c * (A * A) / Y ^ 2 := by
        rw [← h4]; exact lt_of_le_of_lt (h1.trans h2) h3
    _ ≤ T⁻¹ * (A / Y ^ 2) := h7
    _ = (3 * Y) ^ (-(2 + ε)) := h6.symm
    _ ≤ (X + Y) ^ (-(2 + ε)) := h5


/-- **The Ridout instance of the lane is the textbook S-adic Roth theorem.**  The `λ, μ` form
`Literature.RidoutTwoThreeC` (transcribed from memory) follows from three-place Roth–Ridout at
rational targets `1/2` (at `∞`), `0` (at `2`), `1` (at `3`), evaluated at `β = b2^a/(b2^a + q)`. -/
@[blueprint (title := "The lane's Ridout input follows from the S-adic Roth theorem at places ∞, 2, 3")]
theorem ridoutTwoThreeC_of_sAdic (hR : Literature.RidoutSAdicTwoThree) : Literature.RidoutTwoThreeC := by
  intro c μ κ hμ0 hμ1 hμκ
  set ε := (κ - μ) / 2 with hεdef
  have hε : 0 < ε := by rw [hεdef]; linarith
  have hκ : 0 < κ := by linarith
  have hfin := hR (1/2) 0 1 ε hε
  have hev : ∀ᶠ y : ℕ in atTop, (y:ℝ) ^ (-κ) ≤ 1/2 ∧ (c:ℝ) * 3 ^ (2 + ε) ≤ (y:ℝ) ^ ε ∧ 1 ≤ y := by
    have t1 := (tendsto_rpow_neg_atTop hκ).comp tendsto_natCast_atTop_atTop
    have t2 := (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
    filter_upwards [t1.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
      t2.eventually (eventually_ge_atTop ((c:ℝ) * 3 ^ (2 + ε))), eventually_ge_atTop 1]
      with y h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨M, hM⟩ := eventually_atTop.1 hev
  set S := {x : ℕ × ℕ × ℕ | 1 ≤ x.1 ∧ x.1 ≤ c ∧ ∃ Q j : ℕ, x.2.2 = Q * 3^j ∧
      Nat.Coprime (x.1 * 2^x.2.1) x.2.2 ∧ (Q : ℝ) ≤ (x.2.2 : ℝ)^μ ∧
      |1 - ((x.1 * 2^x.2.1 : ℕ) : ℝ) / x.2.2| < (x.2.2 : ℝ)^(-κ)} with hSdef
  -- every member has `q ≥ 1` and `b 2^a < 2 q`
  have hbasic : ∀ x ∈ S, 1 ≤ x.2.2 ∧ x.1 * 2^x.2.1 < 2 * x.2.2 := by
    rintro ⟨b, a, q⟩ ⟨hb1, hbc, Q, j, hq, hcop, hQ, habs⟩
    simp only at hb1 hbc hq hcop hQ habs ⊢
    have hq1 : 1 ≤ q := by
      rcases Nat.eq_zero_or_pos q with h0 | h0
      · subst h0
        simp only [Nat.cast_zero, div_zero, sub_zero, abs_one] at habs
        rw [Real.zero_rpow (by linarith)] at habs
        linarith
      · exact h0
    refine ⟨hq1, ?_⟩
    have hY : (1:ℝ) ≤ q := by exact_mod_cast hq1
    have hle1 : (q:ℝ) ^ (-κ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hY (by linarith)
    have h2 : ((b * 2^a : ℕ) : ℝ) / q < 2 := by
      have := (abs_lt.1 (habs.trans_le hle1)).1
      linarith
    rw [div_lt_iff₀ (by linarith)] at h2
    exact_mod_cast h2
  -- the small part
  have hsmall : {x ∈ S | x.2.2 < M}.Finite := by
    refine (Set.Finite.subset (Finset.finite_toSet
      (Finset.range (c+1) ×ˢ Finset.range (2*M+1) ×ˢ Finset.range (M+1))) ?_)
    rintro ⟨b, a, q⟩ ⟨hx, hqM⟩
    have hB := hbasic _ hx
    obtain ⟨hb1, hbc, -⟩ := hx
    simp only at hb1 hbc hqM hB ⊢
    have ha : a < 2^a := Nat.lt_two_pow_self
    have hb2 : 2^a ≤ b * 2^a := Nat.le_mul_of_pos_left _ hb1
    simp only [Finset.coe_product, Set.mem_prod, Finset.coe_range, Set.mem_Iio]
    omega
  -- the large part, one `b` at a time
  have hlarge : ∀ b ∈ Finset.Icc 1 c, {p : ℕ × ℕ | (b, p.1, p.2) ∈ S ∧ M ≤ p.2}.Finite := by
    intro b hbmem
    refine Set.Finite.of_finite_image (f := fun p : ℕ × ℕ => ridoutPoint (b * 2^p.1) p.2)
      (hfin.subset ?_) ?_
    · rintro _ ⟨⟨a, q⟩, ⟨hx, hqM⟩, rfl⟩
      have hB := hbasic _ hx
      obtain ⟨hb1, hbc, Q, j, hq, hcop, hQ, habs⟩ := hx
      simp only at hb1 hbc hq hcop hQ habs hqM hB ⊢
      obtain ⟨hMk, hMc, hM1⟩ := hM q hqM
      have hYpos : (0:ℝ) < q := by exact_mod_cast hM1
      set X : ℝ := ((b * 2^a : ℕ) : ℝ) with hXdef
      set Y : ℝ := (q : ℝ) with hYdef
      have hu : |X - Y| < Y * Y ^ (-κ) := by
        have e : |X - Y| = Y * |1 - X / Y| := by
          rw [← abs_of_pos hYpos, ← abs_mul, abs_of_pos hYpos, abs_sub_comm]
          congr 1
          field_simp
        rw [e]
        exact mul_lt_mul_of_pos_left habs hYpos
      have hu2 : Y * Y ^ (-κ) ≤ Y / 2 := by nlinarith
      have hXlo : Y / 2 ≤ X := by
        have := neg_abs_le (X - Y)
        linarith
      have hXhi : X + Y ≤ 3 * Y := by
        have := le_abs_self (X - Y)
        linarith
      have hc0 : (0:ℝ) < c := by exact_mod_cast (by omega : 0 < c)
      have hXpos : 0 < X := by linarith
      have ht2 : ((2:ℝ)^a)⁻¹ ≤ (c:ℝ) / X := by
        rw [hXdef, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast
        have : (b:ℝ) ≤ c := by exact_mod_cast hbc
        nlinarith [pow_pos (two_pos : (0:ℝ) < 2) a]
      have hQ0 : Q ≠ 0 := by
        rintro rfl; simp at hq; omega
      have ht3 : ((3:ℝ)^j)⁻¹ ≤ Y ^ μ / Y := by
        have e : ((3:ℝ)^j)⁻¹ = (Q:ℝ) / Y := by
          rw [hYdef, hq]; push_cast
          field_simp
        rw [e]
        exact div_le_div_of_nonneg_right hQ (by positivity)
      have hmain := ridout_main_ineq (u := |X - Y|) hYpos hXlo hXhi (abs_nonneg _) hu hc0
        (by positivity) ht2 (by positivity) ht3 hμκ hMc
      have hcop' : Nat.Coprime (b * 2^a) q := hcop
      show min 1 |((ridoutPoint (b * 2^a) q - 1/2 : ℚ) : ℝ)| *
          min 1 ((padicNorm 2 (ridoutPoint (b * 2^a) q - 0) : ℚ) : ℝ) *
          min 1 ((padicNorm 3 (ridoutPoint (b * 2^a) q - 1) : ℚ) : ℝ) <
          ratHeight (ridoutPoint (b * 2^a) q) ^ (-(2 + ε))
      rw [ratHeight_ridoutPoint hcop' (by omega)]
      have hcast : ((b * 2^a + q : ℕ) : ℝ) = X + Y := by rw [hXdef, hYdef]; push_cast; ring
      rw [hcast]
      refine lt_of_le_of_lt ?_ hmain
      have hA := ridoutPoint_sub_half (b * 2^a) q (by omega)
      have hB2 := min_padicNorm_two_le (b := b) (a := a) hcop'
      have hB3 := min_padicNorm_three_le (x := b * 2^a) hq hcop'
      have hXY' : |(((b * 2^a : ℕ)) : ℝ) - (q:ℝ)| / (2 * (((b * 2^a : ℕ) : ℝ) + q)) =
          |X - Y| / (2 * (X + Y)) := rfl
      rw [hXY'] at hA
      have n1 : 0 ≤ min 1 |((ridoutPoint (b * 2^a) q - 1/2 : ℚ) : ℝ)| :=
        le_min zero_le_one (abs_nonneg _)
      have n2 : 0 ≤ min 1 ((padicNorm 2 (ridoutPoint (b * 2^a) q - 0) : ℚ) : ℝ) :=
        le_min zero_le_one (by exact_mod_cast padicNorm.nonneg _)
      have n3 : 0 ≤ min 1 ((padicNorm 3 (ridoutPoint (b * 2^a) q - 1) : ℚ) : ℝ) :=
        le_min zero_le_one (by exact_mod_cast padicNorm.nonneg _)
      have n4 : 0 ≤ |X - Y| / (2 * (X + Y)) := by positivity
      exact mul_le_mul (mul_le_mul hA hB2 n2 n4) hB3 n3 (by positivity)
    · rintro ⟨a1, q1⟩ ⟨hx1, hq1M⟩ ⟨a2, q2⟩ ⟨hx2, hq2M⟩ heq
      simp only at heq hq1M hq2M
      obtain ⟨hb1, -, -, -, -, hcop1, -⟩ := hx1
      obtain ⟨-, -, -, -, -, hcop2, -⟩ := hx2
      simp only at hb1 hcop1 hcop2
      have hM1 := (hM q1 hq1M).2.2
      have hM2 := (hM q2 hq2M).2.2
      obtain ⟨hn1, hd1⟩ := ridoutPoint_num_den hcop1 (by omega)
      obtain ⟨hn2, hd2⟩ := ridoutPoint_num_den hcop2 (by omega)
      rw [heq] at hn1 hd1
      have hx : b * 2^a1 = b * 2^a2 := by
        have := hn1.symm.trans hn2; exact_mod_cast this
      have ha : a1 = a2 :=
        Nat.pow_right_injective le_rfl (Nat.eq_of_mul_eq_mul_left (by omega) hx)
      have hy : b * 2^a1 + q1 = b * 2^a2 + q2 := by
        have := hd1.symm.trans hd2; exact_mod_cast this
      subst ha
      simp only [Prod.mk.injEq, true_and]
      omega
  have hbig : (⋃ b ∈ Finset.Icc 1 c, (fun p : ℕ × ℕ => (b, p.1, p.2)) ''
      {p : ℕ × ℕ | (b, p.1, p.2) ∈ S ∧ M ≤ p.2}).Finite :=
    Set.Finite.biUnion (Finset.finite_toSet _) fun b hb => (hlarge b hb).image _
  refine (hsmall.union hbig).subset ?_
  rintro ⟨b, a, q⟩ hx
  by_cases hqM : q < M
  · exact Or.inl ⟨hx, hqM⟩
  · right
    have hb1 := hx.1
    have hbc := hx.2.1
    refine Set.mem_biUnion (x := b) (Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨hb1, hbc⟩)) ?_
    exact ⟨(a, q), ⟨hx, by omega⟩, rfl⟩

/-- The `d = 1` instance `Literature.RidoutTwoThree` from the S-adic statement. -/
theorem ridoutTwoThree_of_sAdic (hR : Literature.RidoutSAdicTwoThree) :
    Literature.RidoutTwoThree :=
  ridoutTwoThree_of_C (ridoutTwoThreeC_of_sAdic hR)

/-- No runs of linear length in the triangle of `2^n`, from the S-adic statement. -/
theorem eventually_twistRunSites_linear_eq_empty_of_sAdic (hR : Literature.RidoutSAdicTwoThree)
    (k : ℕ) (hk : 1 ≤ k) :
    ∀ᶠ N : ℕ in atTop, ∀ r : ℕ, N ≤ r * k → twistRunSites 1 N r = ∅ :=
  eventually_twistRunSites_linear_eq_empty_of_ridout (ridoutTwoThree_of_sAdic hR) k hk

/-- **The lane's end-cut reduction under A2 and the textbook S-adic Roth theorem.** -/
@[blueprint (title := "Under A2 and S-adic Roth (places ∞, 2, 3), ternary word decay for powers of two is decay of the middle runs of d·2^n")]
theorem siteWordDecay_iff_middleZeroRuns_of_sAdic (hF : FurstenbergAtomlessRigidity)
    (hR : Literature.RidoutSAdicTwoThree) :
    SiteWordDecay ↔ ∀ d : ℕ, 1 ≤ d → Nat.Coprime d 6 → MiddleZeroRunsD d (logCut 2) (logCut 1) :=
  siteWordDecay_iff_middleZeroRuns_of_ridout hF (ridoutTwoThreeC_of_sAdic hR)

end NormalNumbers.ConjecturePoolDigits
