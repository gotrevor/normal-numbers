/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.FareyLower

/-!
# The sharp exponent of `11`-free prefixes of `√D`

`FareyCell.prefixFree_card_le_farey` and `FareyLower.prefixFree_card_ge_half` bound
`#{D < X : the first ℓ binary digits of √D contain no 11}` above and below by the random-model
count `F X / 2^ℓ` (`F = fib (ℓ+2) ≈ φ^ℓ`), up to `(ℓ+1)²`.  The earlier exponent statements
(`deepPrefix_two_sided_ninety_nine`, `deepPrefix_one_seven_tenths`) were evaluated at single
depths with numeric certificates.  This module states the general form: at depth
`ℓ = ⌊A log₂ X⌋`, `1/2 < A ≤ 1`, the count is `X^(1 - A σ + o(1))` from above, where
`σ = 1 - log₂ φ ≈ 0.3058`; the matching lower bound is proved for `1/2 < A < 1`.
-/

namespace NormalNumbers.BorelClass.SharpExponent

open Finset Real NormalNumbers NormalNumbers.BorelClass.SqrtBlock
  NormalNumbers.BorelClass.FibbinaryGeom NormalNumbers.BorelClass.FareyCell
  NormalNumbers.BorelClass.FareyLower

set_option maxHeartbeats 1000000

/-- The entropy deficit of the `11`-free words: `σ = 1 - log₂ φ`. -/
noncomputable def σ : ℝ := 1 - Real.logb 2 goldenRatio

lemma logb_goldenRatio_pos : 0 < Real.logb 2 goldenRatio :=
  Real.logb_pos (by norm_num) one_lt_goldenRatio

lemma logb_goldenRatio_lt_one : Real.logb 2 goldenRatio < 1 := by
  have := Real.logb_lt_logb (b := 2) (by norm_num) goldenRatio_pos goldenRatio_lt_two
  rwa [Real.logb_self_eq_one (by norm_num)] at this

lemma σ_pos : 0 < σ := by unfold σ; linarith [logb_goldenRatio_lt_one]

lemma σ_lt_one : σ < 1 := by unfold σ; linarith [logb_goldenRatio_pos]

/-- `φ / 2 = 2^(-σ)`. -/
lemma half_goldenRatio_eq : goldenRatio / 2 = (2 : ℝ) ^ (-σ) := by
  unfold σ
  rw [neg_sub, Real.rpow_sub (by norm_num), Real.rpow_logb (by norm_num) (by norm_num)
    goldenRatio_pos, Real.rpow_one]

/-- `(φ/2)^ℓ = 2^(-σ ℓ)`. -/
lemma half_goldenRatio_pow (ℓ : ℕ) : (goldenRatio / 2) ^ ℓ = (2 : ℝ) ^ (-σ * ℓ) := by
  rw [half_goldenRatio_eq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]

/-- The nat-division depth is at least `A L - 1`. -/
lemma depth_ge (L a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / b * L - 1 ≤ ((L * a / b : ℕ) : ℝ) := by
  have h1 := Nat.div_add_mod (L * a) b
  have h2 := Nat.mod_lt (L * a) hb
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hq : ((L * a : ℕ) : ℝ) < ((L * a / b : ℕ) + 1 : ℝ) * b := by
    have : L * a < (L * a / b + 1) * b := by nlinarith
    exact_mod_cast this
  rw [div_mul_eq_mul_div, div_sub_one hb'.ne', div_le_iff₀ hb']
  push_cast at hq
  nlinarith

/-- **Upper bound at the sharp exponent.**  For `1/2 < a/b ≤ 1` and every `θ > 1 - (a/b) σ`,
all but `O(X^θ)` of the non-square `D < X` have `11` in the first `⌊(a/b) log₂ X⌋` binary digits
of `√D`.  The random model predicts the count `X^(1 - (a/b) σ)`. -/
@[blueprint (title := "Sharp upper exponent for 11-free prefixes of sqrt D at every depth A log2 X, 1/2 < A <= 1")]
theorem deepPrefixNonsquare_sharp (a b : ℕ) (hab : b < 2 * a) (hab' : a ≤ b) {θ : ℝ}
    (hθ : 1 - (a : ℝ) / b * σ < θ) :
    DeepPrefixNonsquare (fun X => Nat.log 2 X * a / b) θ := by
  classical
  have hb : 0 < b := by omega
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  set A : ℝ := (a : ℝ) / b with hA
  have hA0 : 0 ≤ A := by positivity
  have hA1 : A ≤ 1 := by rw [hA, div_le_one hbR]; exact_mod_cast hab'
  have hσ0 := σ_pos
  have hσ1 := σ_lt_one
  have hexp0 : 0 ≤ 1 - A * σ := by nlinarith
  set ε : ℝ := θ - (1 - A * σ) with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  have hθ0 : 0 ≤ θ := by linarith
  obtain ⟨Cf, hCf0, hCf⟩ := prefixFree_card_le_farey
  set r : ℝ := (2 : ℝ) ^ ε with hr
  have hr1 : 1 < r := Real.one_lt_rpow (by norm_num) hε0
  obtain ⟨K, hK⟩ := sq_le_const_mul_pow r hr1
  have hK0 : 0 ≤ K := by
    have := hK 0; simp at this; linarith
  have hφ0 : 0 < goldenRatio := goldenRatio_pos
  set C₁ : ℝ := 8 * Cf * K * goldenRatio * (2 : ℝ) ^ σ with hC₁
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁]; positivity
  set L₀ : ℕ := 8 * b + 8 with hL₀
  set B₀ : ℝ := (2 : ℝ) ^ L₀ with hB₀
  refine ⟨C₁ + B₀, fun X => ?_⟩
  by_cases hX0 : X = 0
  · subst hX0
    simp only [Finset.range_zero, Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
    rcases hθ0.lt_or_eq with h | h
    · rw [Real.zero_rpow h.ne', mul_zero]
    · rw [← h, Real.rpow_zero, mul_one]; positivity
  have hX1 : 1 ≤ X := Nat.one_le_iff_ne_zero.mpr hX0
  have hXR : (1 : ℝ) ≤ X := by exact_mod_cast hX1
  have hXθ : (1 : ℝ) ≤ (X : ℝ) ^ θ := Real.one_le_rpow hXR hθ0
  obtain ⟨L, hL⟩ : ∃ L, L = Nat.log 2 X := ⟨_, rfl⟩
  simp only [← hL]
  have hpl : 2 ^ L ≤ X := by rw [hL]; exact Nat.pow_log_le_self 2 hX0
  have hpu : X < 2 ^ (L + 1) := by rw [hL]; exact Nat.lt_pow_succ_log_self (by norm_num) X
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = L * a / b := ⟨_, rfl⟩
  simp only [← hℓ]
  set cnt : ℝ := (((Finset.range X).filter fun D : ℕ =>
      ¬ IsSquare D ∧ PrefixFree ℓ (Real.sqrt D)).card : ℝ) with hcnt
  have hcntX : cnt ≤ X := by
    rw [hcnt]
    exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_range X).le
  by_cases hsmall : L < L₀
  · -- small `X`: the trivial bound
    have hXB : (X : ℝ) ≤ B₀ := by
      have : X < 2 ^ L₀ := hpu.trans_le (Nat.pow_le_pow_right (by norm_num) hsmall)
      rw [hB₀]; exact_mod_cast this.le
    have hB0 : 0 ≤ B₀ := by positivity
    calc cnt ≤ X := hcntX
      _ ≤ B₀ := hXB
      _ ≤ B₀ * (X : ℝ) ^ θ := le_mul_of_one_le_right hB0 hXθ
      _ ≤ (C₁ + B₀) * (X : ℝ) ^ θ := by
        gcongr; linarith
  push Not at hsmall
  -- the block parameters
  obtain ⟨M, hM⟩ : ∃ M, M = 2 ^ ((L + 2) / 2) := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by rw [hM]; exact Nat.one_le_two_pow
  have hMsq : M ^ 2 = 2 ^ (2 * ((L + 2) / 2)) := by rw [hM, ← pow_mul, mul_comm]
  have hXM : X ≤ M ^ 2 := by
    rw [hMsq]
    exact hpu.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hM4 : M ^ 2 ≤ 4 * 2 ^ L := by
    rw [hMsq, show 4 * 2 ^ L = 2 ^ (L + 2) by ring]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hℓL : ℓ ≤ L := by
    rw [hℓ]
    calc L * a / b ≤ L * b / b := Nat.div_le_div_right (Nat.mul_le_mul_left L hab')
      _ = L := Nat.mul_div_cancel L hb
  have h8 : 8 * M ≤ 2 ^ ℓ := by
    have hdeep : (L + 2) / 2 + 3 ≤ ℓ := by
      rw [hℓ, Nat.le_div_iff_mul_le hb]
      have h2 : 2 * ((L + 2) / 2) ≤ L + 2 := Nat.mul_div_le (L + 2) 2
      nlinarith
    rw [hM, show 8 * 2 ^ ((L + 2) / 2) = 2 ^ ((L + 2) / 2 + 3) by ring]
    exact Nat.pow_le_pow_right (by norm_num) hdeep
  have hcount := hCf ℓ M hM1 h8
  have hsub : ((Finset.range X).filter fun D : ℕ =>
        ¬ IsSquare D ∧ PrefixFree ℓ (Real.sqrt D)) ⊆
      (Finset.range (M ^ 2)).filter fun D : ℕ => PrefixFree ℓ (Real.sqrt D) := by
    intro D hD
    simp only [Finset.mem_filter, Finset.mem_range] at hD ⊢
    exact ⟨hD.1.trans_le hXM, hD.2.2⟩
  have hc1 : cnt ≤ Cf * Nat.fib (ℓ + 2) * (ℓ + 1) ^ 2 * ((M : ℝ) ^ 2 / 2 ^ ℓ + 1) :=
    (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hcount
  -- estimate each factor
  have hF : (Nat.fib (ℓ + 2) : ℝ) ≤ goldenRatio ^ (ℓ + 1) := fib_succ_le_goldenRatio_pow (ℓ + 1)
  have hE : ((ℓ : ℝ) + 1) ^ 2 ≤ K * r ^ L := by
    calc ((ℓ : ℝ) + 1) ^ 2 ≤ ((L : ℝ) + 1) ^ 2 := by
          gcongr
      _ ≤ K * r ^ L := hK L
  have h2ℓ : (0 : ℝ) < 2 ^ ℓ := by positivity
  have hMR : (M : ℝ) ^ 2 ≤ 4 * 2 ^ L := by exact_mod_cast hM4
  have hone : (1 : ℝ) ≤ (M : ℝ) ^ 2 / 2 ^ ℓ := by
    rw [one_le_div h2ℓ]
    have : 2 ^ ℓ ≤ M ^ 2 := (Nat.pow_le_pow_right (by norm_num) hℓL).trans (hpl.trans hXM)
    exact_mod_cast this
  have hW : (M : ℝ) ^ 2 / 2 ^ ℓ + 1 ≤ 8 * 2 ^ L / 2 ^ ℓ := by
    have : (M : ℝ) ^ 2 / 2 ^ ℓ ≤ 4 * 2 ^ L / 2 ^ ℓ := by gcongr
    have e : 8 * (2 : ℝ) ^ L / 2 ^ ℓ = 2 * (4 * 2 ^ L / 2 ^ ℓ) := by ring
    rw [e]; linarith
  -- `(φ/2)^ℓ ≤ 2^σ 2^(-σ A L)`
  have hdepth := depth_ge L a b hb
  rw [← hℓ] at hdepth
  have hhalf : (goldenRatio / 2) ^ ℓ ≤ (2 : ℝ) ^ σ * (2 : ℝ) ^ (-σ * (A * L)) := by
    rw [half_goldenRatio_pow, ← Real.rpow_add (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [← hA] at hdepth
    nlinarith
  -- `2^L 2^(-σAL) r^L ≤ X^θ`
  have hpow : (2 : ℝ) ^ L * (2 : ℝ) ^ (-σ * (A * L)) * r ^ L ≤ (X : ℝ) ^ θ := by
    have e1 : (2 : ℝ) ^ L * (2 : ℝ) ^ (-σ * (A * L)) * r ^ L =
        ((2 : ℝ) ^ L) ^ (1 - A * σ) * ((2 : ℝ) ^ L) ^ ε := by
      rw [hr, ← Real.rpow_natCast, ← Real.rpow_natCast (2 ^ ε), ← Real.rpow_mul (by norm_num),
        ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num),
        ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
      congr 1; ring
    have hXL : ((2 : ℝ) ^ L) ≤ X := by exact_mod_cast hpl
    have h2L : (0 : ℝ) ≤ 2 ^ L := by positivity
    rw [e1]
    calc ((2 : ℝ) ^ L) ^ (1 - A * σ) * ((2 : ℝ) ^ L) ^ ε
        ≤ (X : ℝ) ^ (1 - A * σ) * (X : ℝ) ^ ε := by
          gcongr
      _ = (X : ℝ) ^ θ := by
          rw [← Real.rpow_add (by linarith)]; congr 1; rw [hε]; ring
  -- assemble
  have hφpow : goldenRatio ^ (ℓ + 1) * (8 * 2 ^ L / 2 ^ ℓ) =
      8 * goldenRatio * (goldenRatio / 2) ^ ℓ * 2 ^ L := by
    have key : ∀ x : ℝ, x ^ (ℓ + 1) * (8 * 2 ^ L / 2 ^ ℓ) = 8 * x * (x / 2) ^ ℓ * 2 ^ L := by
      intro x; rw [div_pow, pow_succ]; field_simp
    exact key _
  have hr0 : 0 ≤ r ^ L := by positivity
  calc cnt ≤ Cf * Nat.fib (ℓ + 2) * (ℓ + 1) ^ 2 * ((M : ℝ) ^ 2 / 2 ^ ℓ + 1) := hc1
    _ ≤ Cf * goldenRatio ^ (ℓ + 1) * (K * r ^ L) * (8 * 2 ^ L / 2 ^ ℓ) := by
        gcongr
    _ = 8 * Cf * K * goldenRatio * ((goldenRatio / 2) ^ ℓ * 2 ^ L * r ^ L) := by
        rw [show Cf * goldenRatio ^ (ℓ + 1) * (K * r ^ L) * (8 * 2 ^ L / 2 ^ ℓ) =
          Cf * K * r ^ L * (goldenRatio ^ (ℓ + 1) * (8 * 2 ^ L / 2 ^ ℓ)) by ring, hφpow]
        ring
    _ ≤ 8 * Cf * K * goldenRatio *
          ((2 : ℝ) ^ σ * (2 : ℝ) ^ (-σ * (A * L)) * 2 ^ L * r ^ L) := by
        gcongr
    _ = C₁ * ((2 : ℝ) ^ L * (2 : ℝ) ^ (-σ * (A * L)) * r ^ L) := by rw [hC₁]; ring
    _ ≤ C₁ * (X : ℝ) ^ θ := by gcongr
    _ ≤ (C₁ + B₀) * (X : ℝ) ^ θ := by
        gcongr; rw [hB₀]; linarith [show (0 : ℝ) ≤ 2 ^ L₀ by positivity]

/-- `log₂ φ > 1/2`, i.e. `φ² > 2`. -/
lemma half_lt_logb_goldenRatio : (1 : ℝ) / 2 < Real.logb 2 goldenRatio := by
  rw [Real.lt_logb_iff_rpow_lt (by norm_num) goldenRatio_pos, ← Real.sqrt_eq_rpow]
  rw [Real.sqrt_lt' goldenRatio_pos]
  rw [goldenRatio_sq]; linarith [one_lt_goldenRatio]

lemma σ_lt_half : σ < 1 / 2 := by unfold σ; linarith [half_lt_logb_goldenRatio]

/-- **Lower bound at the exact exponent.**  For `1/2 < a/b < 1`, at least `c X^(1 - (a/b) σ)`
of the non-square `D < X` have no `11` in the first `⌊(a/b) log₂ X⌋` binary digits of `√D`,
for all large `X`.  No `X^ε` loss: the lower count is half the random model. -/
@[blueprint (title := "Exact lower exponent for 11-free prefixes of sqrt D at every depth A log2 X, 1/2 < A < 1")]
theorem deepPrefixLower_sharp (a b : ℕ) (hab : b < 2 * a) (hab' : a < b) :
    FareyLower.DeepPrefixLower (fun X => Nat.log 2 X * a / b) (1 - (a : ℝ) / b * σ) := by
  classical
  have hb : 0 < b := by omega
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  set A : ℝ := (a : ℝ) / b with hA
  have hA0 : 0 ≤ A := by positivity
  have hA1 : A ≤ 1 := by rw [hA, div_le_one hbR]; exact_mod_cast hab'.le
  have hσ0 := σ_pos
  have hσh := σ_lt_half
  set κ : ℝ := 1 - A * σ with hκ
  have hκh : 1 / 2 < κ := by rw [hκ]; nlinarith
  have hφ0 : 0 < goldenRatio := goldenRatio_pos
  have hφ1 := one_lt_goldenRatio
  obtain ⟨K, hK0, hK⟩ := prefixFree_card_ge_half
  -- the gap rate `r = φ^((b-a)/(2b))`
  set δ : ℝ := ((b : ℝ) - a) / (2 * b) with hδ
  have hδ0 : 0 < δ := by
    rw [hδ]; apply div_pos _ (by positivity)
    have : (a : ℝ) < b := by exact_mod_cast hab'
    linarith
  set r : ℝ := goldenRatio ^ δ with hr
  have hr1 : 1 < r := Real.one_lt_rpow hφ1 hδ0
  obtain ⟨K', hK'⟩ := sq_le_const_mul_pow r hr1
  have hK'0 : 0 ≤ K' := by have := hK' 0; simp at this; linarith
  obtain ⟨N₁, hN₁⟩ := pow_unbounded_of_one_lt (K * K' * goldenRatio) hr1
  -- the square-root rate `s = 2^(κ - 1/2)`
  set s : ℝ := (2 : ℝ) ^ (κ - 1 / 2) with hs
  have hs1 : 1 < s := Real.one_lt_rpow (by norm_num) (by linarith)
  obtain ⟨N₂, hN₂⟩ := pow_unbounded_of_one_lt (64 * (2 : ℝ) ^ κ) hs1
  set L₀ : ℕ := N₁ + N₂ + 4 * b + 4 with hL₀
  refine ⟨1 / (32 * (2 : ℝ) ^ κ), by positivity, 2 ^ L₀, fun X hX => ?_⟩
  have hX0 : X ≠ 0 := by
    have : 0 < 2 ^ L₀ := by positivity
    omega
  have hXR : (0 : ℝ) < X := by exact_mod_cast Nat.pos_of_ne_zero hX0
  obtain ⟨L, hL⟩ : ∃ L, L = Nat.log 2 X := ⟨_, rfl⟩
  simp only [← hL]
  have hpl : 2 ^ L ≤ X := by rw [hL]; exact Nat.pow_log_le_self 2 hX0
  have hpu : X < 2 ^ (L + 1) := by rw [hL]; exact Nat.lt_pow_succ_log_self (by norm_num) X
  have hLL₀ : L₀ ≤ L := by rw [hL]; exact Nat.le_log_of_pow_le (by norm_num) hX
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = L * a / b := ⟨_, rfl⟩
  simp only [← hℓ]
  obtain ⟨p, hp⟩ : ∃ p, p = L / 2 - 1 := ⟨_, rfl⟩
  have hbℓ : b * ℓ ≤ L * a := by rw [hℓ, mul_comm]; exact Nat.div_mul_le_self (L * a) b
  have hbℓ' : L * a < b * (ℓ + 1) := by
    rw [hℓ]; have := Nat.lt_div_mul_add (a := L * a) hb; nlinarith
  have hℓ2 : ℓ + 2 ≤ 2 * (L / 2) := by
    have h2 : L ≤ 2 * (L / 2) + 1 := by omega
    have h1 : L * (a + 1) ≤ L * b := Nat.mul_le_mul_left L hab'
    by_contra hcon
    push Not at hcon
    have h4 : b * (L - 2) ≤ b * ℓ := Nat.mul_le_mul_left b (by omega)
    have h5 : b * (L - 2) + 2 * b = b * L := by
      rw [mul_comm 2 b, ← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    nlinarith
  have hpℓ : p + 2 ≤ ℓ := by
    have h2p : 2 * p + 2 ≤ L := by omega
    have h1 : L * (b + 1) ≤ L * (2 * a) := Nat.mul_le_mul_left L hab
    by_contra hcon
    push Not at hcon
    have h4 : b * (ℓ + 1) ≤ b * (p + 2) := Nat.mul_le_mul_left b (by omega)
    have h5 : b * (2 * p + 2) ≤ b * L := Nat.mul_le_mul_left b h2p
    have h6 : b * (4 * b + 4) ≤ b * L := Nat.mul_le_mul_left b (by omega)
    nlinarith
  obtain ⟨g, hg⟩ : ∃ g, g = 2 * p + 2 - ℓ := ⟨_, rfl⟩
  have hg' : ℓ + g = 2 * p + 2 := by omega
  -- the gap beats the logs
  have hcond : K * ((ℓ : ℝ) + 1) ^ 2 ≤ goldenRatio ^ g := by
    have hgL : (2 * δ) * L - 1 ≤ (g : ℝ) := by
      have h1 : (L : ℝ) - 1 ≤ ((2 * (L / 2) : ℕ) : ℝ) := by
        have : L ≤ 2 * (L / 2) + 1 := by omega
        have : (L : ℝ) ≤ ((2 * (L / 2) : ℕ) : ℝ) + 1 := by exact_mod_cast this
        linarith
      have hgN : g = 2 * (L / 2) - ℓ := by omega
      have h2 : ((g : ℕ) : ℝ) = ((2 * (L / 2) : ℕ) : ℝ) - ℓ := by
        rw [hgN]; push_cast [Nat.cast_sub (show ℓ ≤ 2 * (L / 2) by omega)]; ring
      have h3 : (b : ℝ) * ℓ ≤ L * a := by exact_mod_cast hbℓ
      have h4 : (2 * δ) * L = L - L * a / b := by rw [hδ]; field_simp
      have h5 : (ℓ : ℝ) ≤ L * a / b := by rw [le_div_iff₀ hbR]; linarith
      rw [h4, h2]; linarith
    have hφg : goldenRatio ^ ((2 * δ) * L - 1) ≤ goldenRatio ^ g := by
      rw [← Real.rpow_natCast goldenRatio g]
      exact Real.rpow_le_rpow_of_exponent_le hφ1.le hgL
    have hr2 : goldenRatio ^ ((2 * δ) * L - 1) = r ^ L * r ^ L / goldenRatio := by
      rw [Real.rpow_sub hφ0, Real.rpow_one, hr, ← Real.rpow_natCast, ← Real.rpow_mul hφ0.le,
        ← Real.rpow_add hφ0]
      congr 2; ring
    have hrL : K * K' * goldenRatio ≤ r ^ L :=
      hN₁.le.trans (pow_le_pow_right₀ hr1.le (by omega))
    have hE : ((ℓ : ℝ) + 1) ^ 2 ≤ K' * r ^ L := by
      calc ((ℓ : ℝ) + 1) ^ 2 ≤ ((L : ℝ) + 1) ^ 2 := by
            gcongr
            have : ℓ ≤ L := by
              have : 2 * (L / 2) ≤ L := Nat.mul_div_le L 2
              omega
            exact_mod_cast this
        _ ≤ K' * r ^ L := hK' L
    have hr0 : 0 < r ^ L := by positivity
    calc K * ((ℓ : ℝ) + 1) ^ 2 ≤ K * (K' * r ^ L) := by gcongr
      _ = (K * K' * goldenRatio) * r ^ L / goldenRatio := by field_simp
      _ ≤ r ^ L * r ^ L / goldenRatio := by gcongr
      _ = goldenRatio ^ ((2 * δ) * L - 1) := hr2.symm
      _ ≤ goldenRatio ^ g := hφg
  have hmain := hK ℓ g p hg' hpℓ hcond
  -- the main term is at least `X^κ / (16 2^κ)`
  have hmainX : (X : ℝ) ^ κ / (16 * (2 : ℝ) ^ κ) ≤
      (Nat.fib (ℓ + 2) : ℝ) * 4 ^ p / (2 * 2 ^ ℓ) := by
    have hF : goldenRatio ^ ℓ ≤ (Nat.fib (ℓ + 2) : ℝ) := goldenRatio_pow_le_fib ℓ
    have h4p : (2 : ℝ) ^ L ≤ 8 * 4 ^ p := by
      have : 2 ^ L ≤ 8 * 4 ^ p := by
        rw [show (4 : ℕ) ^ p = 2 ^ (2 * p) by rw [pow_mul]; norm_num,
          show 8 * 2 ^ (2 * p) = 2 ^ (2 * p + 3) by ring]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast this
    have hℓA : (ℓ : ℝ) ≤ A * L := by
      have h3 : (b : ℝ) * ℓ ≤ L * a := by exact_mod_cast hbℓ
      rw [hA, div_mul_eq_mul_div, le_div_iff₀ hbR]; linarith
    have hhalf : (2 : ℝ) ^ (-σ * (A * L)) ≤ (goldenRatio / 2) ^ ℓ := by
      rw [half_goldenRatio_pow]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      nlinarith
    have hXκ : (X : ℝ) ^ κ ≤ (2 : ℝ) ^ κ * ((2 : ℝ) ^ L) ^ κ := by
      rw [← Real.mul_rpow (by norm_num) (by positivity)]
      apply Real.rpow_le_rpow hXR.le _ (by linarith)
      have : X ≤ 2 * 2 ^ L := by rw [← pow_succ']; exact hpu.le
      exact_mod_cast this
    have hLκ : ((2 : ℝ) ^ L) ^ κ = (2 : ℝ) ^ L * (2 : ℝ) ^ (-σ * (A * L)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
      congr 1; rw [hκ]; ring
    have h2κ : (0 : ℝ) < 2 ^ κ := by positivity
    have h2ℓ : (0 : ℝ) < 2 ^ ℓ := by positivity
    calc (X : ℝ) ^ κ / (16 * (2 : ℝ) ^ κ)
        ≤ (2 : ℝ) ^ κ * ((2 : ℝ) ^ L * (2 : ℝ) ^ (-σ * (A * L))) / (16 * (2 : ℝ) ^ κ) := by
          rw [← hLκ]; gcongr
      _ = (2 : ℝ) ^ L * (2 : ℝ) ^ (-σ * (A * L)) / 16 := by field_simp
      _ ≤ (8 * 4 ^ p) * (goldenRatio / 2) ^ ℓ / 16 := by gcongr
      _ = goldenRatio ^ ℓ * 4 ^ p / (2 * 2 ^ ℓ) := by rw [div_pow]; field_simp; ring
      _ ≤ (Nat.fib (ℓ + 2) : ℝ) * 4 ^ p / (2 * 2 ^ ℓ) := by gcongr
  -- monotonicity in the range and removal of the squares
  have hrange : 4 ^ (p + 1) ≤ X := by
    have : 4 ^ (p + 1) = 2 ^ (2 * (p + 1)) := by rw [pow_mul]; norm_num
    rw [this]; exact (Nat.pow_le_pow_right (by norm_num) (by omega)).trans hpl
  have hmono : (((range (4 ^ (p + 1))).filter fun D : ℕ => PrefixFree ℓ (Real.sqrt D)).card : ℝ) ≤
      (((range X).filter fun D : ℕ => PrefixFree ℓ (Real.sqrt D)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_subset_range.mpr hrange))
  have hsq := card_prefixFree_le_nonsquare_add X ℓ
  have hsqR : (((range X).filter fun D : ℕ => PrefixFree ℓ (Real.sqrt D)).card : ℝ) ≤
      (((range X).filter fun D : ℕ => ¬ IsSquare D ∧ PrefixFree ℓ (Real.sqrt D)).card : ℝ) +
        ((Nat.sqrt X : ℝ) + 1) := by exact_mod_cast hsq
  -- `√X + 1 ≤ X^κ / (32 2^κ)`
  have hroot : (Nat.sqrt X : ℝ) + 1 ≤ (X : ℝ) ^ κ / (32 * (2 : ℝ) ^ κ) := by
    have hs1' : (Nat.sqrt X : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow]; exact Real.nat_sqrt_le_real_sqrt
    have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hX0
    have hone : (1 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := Real.one_le_rpow hX1 (by norm_num)
    have hsL : 64 * (2 : ℝ) ^ κ ≤ (X : ℝ) ^ (κ - 1 / 2) := by
      have h1 : 64 * (2 : ℝ) ^ κ ≤ s ^ L := hN₂.le.trans (pow_le_pow_right₀ hs1.le (by omega))
      have h2 : s ^ L = ((2 : ℝ) ^ L) ^ (κ - 1 / 2) := by
        rw [hs, ← Real.rpow_natCast, ← Real.rpow_natCast (2 : ℝ) L, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_mul (by norm_num), mul_comm]
      have h3 : ((2 : ℝ) ^ L) ^ (κ - 1 / 2) ≤ (X : ℝ) ^ (κ - 1 / 2) :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast hpl) (by linarith)
      linarith
    have hsplit : (X : ℝ) ^ κ = (X : ℝ) ^ (κ - 1 / 2) * (X : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add hXR]; congr 1; ring
    have h2κ : (0 : ℝ) < 2 ^ κ := by positivity
    rw [hsplit, le_div_iff₀ (by positivity)]
    set Y : ℝ := (X : ℝ) ^ ((1 : ℝ) / 2)
    set Z : ℝ := (X : ℝ) ^ (κ - 1 / 2)
    calc ((Nat.sqrt X : ℝ) + 1) * (32 * (2 : ℝ) ^ κ) ≤ (Y + Y) * (32 * (2 : ℝ) ^ κ) := by
          gcongr
      _ = Y * (64 * (2 : ℝ) ^ κ) := by ring
      _ ≤ Y * Z := by gcongr
      _ = Z * Y := by ring
  have hc : 1 / (32 * (2 : ℝ) ^ κ) * (X : ℝ) ^ κ = (X : ℝ) ^ κ / (32 * (2 : ℝ) ^ κ) := by ring
  have hhalf2 : (X : ℝ) ^ κ / (16 * (2 : ℝ) ^ κ) =
      (X : ℝ) ^ κ / (32 * (2 : ℝ) ^ κ) + (X : ℝ) ^ κ / (32 * (2 : ℝ) ^ κ) := by
    field_simp; ring
  rw [hc]
  linarith

/-- **The exponent of the `11`-free prefix count is `1 - A σ` at every depth `A log₂ X`,
`1/2 < A < 1`.**  At least `c X^(1 - Aσ)` and, for every `θ > 1 - Aσ`, at most `C X^θ` of the
non-square `D < X` have no `11` in the first `⌊A log₂ X⌋` binary digits of `√D`
(`A = a/b`, `σ = 1 - log₂ φ`).  This is the random-model exponent. -/
@[blueprint (title := "The 11-free prefix count of sqrt D has the random-model exponent 1 - A(1 - log2 phi) at every depth 1/2 < A < 1")]
theorem deepPrefix_sharp_two_sided (a b : ℕ) (hab : b < 2 * a) (hab' : a < b) {θ : ℝ}
    (hθ : 1 - (a : ℝ) / b * σ < θ) :
    FareyLower.DeepPrefixLower (fun X => Nat.log 2 X * a / b) (1 - (a : ℝ) / b * σ) ∧
      DeepPrefixNonsquare (fun X => Nat.log 2 X * a / b) θ :=
  ⟨deepPrefixLower_sharp a b hab hab', deepPrefixNonsquare_sharp a b hab hab'.le hθ⟩

/-! ### Wide cells: depths `A < 1/2` -/

open BlockDiscrepancy CellSieve in
/-- **Every wide cell is full.**  The `D < M²` whose depth-`log₂ Q` cell index lies in `S` number
at least `|S| (M(M-1)/Q - M)`: the fibre of `n = mQ + k` has `⌈(n+1)²/Q²⌉ - ⌈n²/Q²⌉ ≥ 2m/Q - 1`
elements. -/
theorem card_cells_ge (Q M : ℕ) (hQ : 0 < Q) (S : Finset ℕ) (hS : S ⊆ range Q) :
    (S.card : ℝ) * ((M : ℝ) * (M - 1) / Q - M) ≤
      (((range (M ^ 2)).filter fun D => Nat.sqrt (D * Q ^ 2) % Q ∈ S).card : ℝ) := by
  classical
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  set A := (range (M ^ 2)).filter fun D => Nat.sqrt (D * Q ^ 2) % Q ∈ S
  set T := (range (M * Q)).filter fun n => n % Q ∈ S
  have hmaps : ∀ D ∈ A, Nat.sqrt (D * Q ^ 2) ∈ T := by
    intro D hD
    obtain ⟨hDM, hDS⟩ := Finset.mem_filter.mp hD
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hDS⟩
    rw [Nat.sqrt_lt']
    have := Finset.mem_range.mp hDM
    calc D * Q ^ 2 < M ^ 2 * Q ^ 2 := Nat.mul_lt_mul_of_pos_right this (by positivity)
      _ = (M * Q) ^ 2 := by ring
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ n ∈ T, ((2 * (n : ℝ) + 2 - (Q : ℝ) ^ 2) / (Q : ℝ) ^ 2) ≤
      ((A.filter fun D => Nat.sqrt (D * Q ^ 2) = n).card : ℝ) := by
    intro n hn
    obtain ⟨hnM, hnS⟩ := Finset.mem_filter.mp hn
    have hA : (A.filter fun D => Nat.sqrt (D * Q ^ 2) = n) =
        (range (M ^ 2)).filter fun D => Nat.sqrt (D * Q ^ 2) = n := by
      ext D
      simp only [A, Finset.mem_filter]
      constructor
      · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by rw [h2]; exact hnS⟩, h2⟩
    rw [hA]
    have hc := card_fibre Q M n hQ (Finset.mem_range.mp hnM)
    have hc' : (((range (M ^ 2)).filter fun D => Nat.sqrt (D * Q ^ 2) = n).card : ℝ) =
        ((2 * n + 1) + rho Q (n + 1) - rho Q n) / (Q : ℝ) ^ 2 := by
      rw [← fibre_real Q n hQ]; exact_mod_cast hc
    rw [hc']
    have hQ2 : (0 : ℤ) < (Q : ℤ) ^ 2 := by positivity
    have hr1 : 0 ≤ rho Q (n + 1) := by
      unfold rho; exact_mod_cast Int.emod_nonneg _ hQ2.ne'
    have hr0 : rho Q n ≤ (Q : ℝ) ^ 2 - 1 := by
      unfold rho
      have := Int.emod_lt_of_pos (-((n : ℤ) ^ 2)) hQ2
      have : (-((n : ℤ) ^ 2)) % ((Q : ℤ) ^ 2) ≤ (Q : ℤ) ^ 2 - 1 := by omega
      exact_mod_cast this
    rw [div_le_div_iff_of_pos_right (by positivity)]
    linarith
  push_cast
  refine le_trans ?_ (Finset.sum_le_sum hfib)
  -- reindex `n = k + Q m`
  have hre : ∀ g : ℕ → ℝ, ∑ n ∈ T, g n = ∑ k ∈ S, ∑ m ∈ range M, g (k + Q * m) := by
    intro g
    rw [Finset.sum_filter, mul_comm M Q, sum_range_mul_eq Q M]
    rw [← Finset.sum_filter_add_sum_filter_not (range Q) (· ∈ S)]
    have h1 : (range Q).filter (· ∈ S) = S := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨fun h => h.2, fun h => ⟨Finset.mem_range.mp (hS h), h⟩⟩
    rw [h1]
    have h2 : ∑ r ∈ (range Q).filter (fun r => ¬ r ∈ S),
        ∑ j ∈ range M, (if (r + Q * j) % Q ∈ S then g (r + Q * j) else 0) = 0 := by
      refine Finset.sum_eq_zero fun r hr => Finset.sum_eq_zero fun j _ => ?_
      obtain ⟨hr1, hr2⟩ := Finset.mem_filter.mp hr
      rw [if_neg]
      rwa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Finset.mem_range.mp hr1)]
    rw [h2, add_zero]
    refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun j _ => ?_
    rw [if_pos]
    rwa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Finset.mem_range.mp (hS hk))]
  rw [hre]
  have hterm : ∀ k ∈ S, ∑ m ∈ range M, (2 * (m : ℝ) / Q - 1) ≤
      ∑ m ∈ range M, (2 * ((k + Q * m : ℕ) : ℝ) + 2 - (Q : ℝ) ^ 2) / (Q : ℝ) ^ 2 := by
    intro k _
    refine Finset.sum_le_sum fun m _ => ?_
    rw [le_div_iff₀ (by positivity)]
    push_cast
    have hk0 : (0 : ℝ) ≤ k := by positivity
    have e : (2 * (m : ℝ) / Q - 1) * (Q : ℝ) ^ 2 = 2 * Q * m - (Q : ℝ) ^ 2 := by
      field_simp
    rw [e]; nlinarith
  have hsumm : ∑ m ∈ range M, (2 * (m : ℝ) / Q - 1) = (M : ℝ) * (M - 1) / Q - M := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum]
    have h := Finset.sum_range_id_mul_two M
    have h' : (∑ i ∈ range M, (i : ℝ)) * 2 = (M : ℝ) * (M - 1) := by
      rcases Nat.eq_zero_or_pos M with hM | hM
      · subst hM; simp
      · have : ((∑ i ∈ range M, i) * 2 : ℕ) = M * (M - 1) := h
        have hM1 : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
          rw [Nat.cast_sub hM]; simp
        have h2 : ((∑ i ∈ range M, i : ℕ) : ℝ) * 2 = (M : ℝ) * ((M - 1 : ℕ) : ℝ) := by
          exact_mod_cast this
        rw [Nat.cast_sum] at h2
        rw [← hM1]; exact h2
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [← h']; ring
  calc (S.card : ℝ) * ((M : ℝ) * (M - 1) / Q - M)
      = ∑ k ∈ S, ∑ m ∈ range M, (2 * (m : ℝ) / Q - 1) := by
        rw [hsumm, Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum hterm

open Classical BlockDiscrepancy in
/-- The prefix count from below, at any depth: `fib(ℓ+2) (M(M-1)/2^ℓ - M) ≤ #{D < M² : …}`. -/
theorem prefixFree_card_ge_wide (ℓ M : ℕ) :
    (Nat.fib (ℓ + 2) : ℝ) * ((M : ℝ) * (M - 1) / 2 ^ ℓ - M) ≤
      (((range (M ^ 2)).filter fun D : ℕ => PrefixFree ℓ (Real.sqrt D)).card : ℝ) := by
  classical
  have hset : ((range (M ^ 2)).filter fun D : ℕ => PrefixFree ℓ (Real.sqrt D)) =
      (range (M ^ 2)).filter fun D => Nat.sqrt (D * (2 ^ ℓ) ^ 2) % 2 ^ ℓ ∈ freeWords ℓ := by
    refine Finset.filter_congr fun D _ => ?_
    rw [prefixFree_iff_word, show (2 ^ ℓ) ^ 2 = 4 ^ ℓ by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
    simp only [freeWords, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => ⟨Nat.mod_lt _ (by positivity), h⟩, fun h => h.2⟩
  have hcard : (freeWords ℓ).card = Nat.fib (ℓ + 2) := by
    unfold freeWords; convert card_free_words ℓ
  rw [hset]
  have := card_cells_ge (2 ^ ℓ) M (by positivity) (freeWords ℓ) (Finset.filter_subset _ _)
  rw [hcard] at this
  push_cast at this
  exact this

/-- **Upper bound at the sharp exponent, shallow depths.**  For `a/b ≤ 1/2` and every
`θ > 1 - (a/b) σ`, at most `C X^θ` of the non-square `D < X` have no `11` in the first
`⌊(a/b) log₂ X⌋` binary digits of `√D`. -/
@[blueprint (title := "Sharp upper exponent for 11-free prefixes of sqrt D at shallow depths A log2 X, A <= 1/2")]
theorem deepPrefixNonsquare_sharp_shallow (a b : ℕ) (hb : 0 < b) (hab : 2 * a ≤ b) {θ : ℝ}
    (hθ : 1 - (a : ℝ) / b * σ < θ) :
    DeepPrefixNonsquare (fun X => Nat.log 2 X * a / b) θ := by
  classical
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  set A : ℝ := (a : ℝ) / b with hA
  have hA0 : 0 ≤ A := by positivity
  have hAh : A ≤ 1 / 2 := by
    rw [hA, div_le_iff₀ hbR]
    have : (2 * a : ℝ) ≤ b := by exact_mod_cast hab
    linarith
  have hσ0 := σ_pos
  have hσh := σ_lt_half
  set ε : ℝ := θ - (1 - A * σ) with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  have hθh : 1 / 2 + ε ≤ θ := by rw [hε]; nlinarith
  have hκθ : 1 - A * σ ≤ θ := by linarith
  have hθ0 : 0 ≤ θ := by nlinarith
  set r : ℝ := (2 : ℝ) ^ ε with hr
  have hr1 : 1 < r := Real.one_lt_rpow (by norm_num) hε0
  obtain ⟨K, hK⟩ := sq_le_const_mul_pow r hr1
  have hK0 : 0 ≤ K := by have := hK 0; simp at this; linarith
  have hφ0 : 0 < goldenRatio := goldenRatio_pos
  set C₁ : ℝ := 8 * goldenRatio * (2 : ℝ) ^ σ + 8 * K * r with hC₁
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁]; positivity
  refine ⟨C₁, fun X => ?_⟩
  by_cases hX0 : X = 0
  · subst hX0
    simp only [Finset.range_zero, Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
    rcases hθ0.lt_or_eq with h | h
    · rw [Real.zero_rpow h.ne', mul_zero]
    · rw [← h, Real.rpow_zero, mul_one]; positivity
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hX0
  have hXR : (0 : ℝ) < X := by linarith
  obtain ⟨L, hL⟩ : ∃ L, L = Nat.log 2 X := ⟨_, rfl⟩
  simp only [← hL]
  have hpl : 2 ^ L ≤ X := by rw [hL]; exact Nat.pow_log_le_self 2 hX0
  have hpu : X < 2 ^ (L + 1) := by rw [hL]; exact Nat.lt_pow_succ_log_self (by norm_num) X
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = L * a / b := ⟨_, rfl⟩
  simp only [← hℓ]
  have hbℓ : b * ℓ ≤ L * a := by rw [hℓ, mul_comm]; exact Nat.div_mul_le_self (L * a) b
  have h2ℓ : 2 * ℓ ≤ L := by
    have h1 : L * (2 * a) ≤ L * b := Nat.mul_le_mul_left L hab
    by_contra hcon
    push Not at hcon
    have : b * (L + 1) ≤ b * (2 * ℓ) := Nat.mul_le_mul_left b hcon
    nlinarith
  obtain ⟨M, hM⟩ : ∃ M, M = 2 ^ ((L + 2) / 2) := ⟨_, rfl⟩
  have hMsq : M ^ 2 = 2 ^ (2 * ((L + 2) / 2)) := by rw [hM, ← pow_mul, mul_comm]
  have hXM : X ≤ M ^ 2 := by
    rw [hMsq]; exact hpu.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hM4 : M ^ 2 ≤ 4 * 2 ^ L := by
    rw [hMsq, show 4 * 2 ^ L = 2 ^ (L + 2) by ring]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hQM : 2 ^ ℓ ≤ M := by rw [hM]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hcount := BlockDiscrepancy.prefixFree_card_le ℓ M
  have hsub : ((Finset.range X).filter fun D : ℕ =>
        ¬ IsSquare D ∧ PrefixFree ℓ (Real.sqrt D)) ⊆
      (Finset.range (M ^ 2)).filter fun D : ℕ => PrefixFree ℓ (Real.sqrt D) := by
    intro D hD
    simp only [Finset.mem_filter, Finset.mem_range] at hD ⊢
    exact ⟨hD.1.trans_le hXM, hD.2.2⟩
  have hc1 := (Nat.cast_le (α := ℝ).mpr (Finset.card_le_card hsub)).trans hcount
  -- the real sizes
  have hMR4 : (M : ℝ) ^ 2 ≤ 4 * 2 ^ L := by exact_mod_cast hM4
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (Nat.one_le_two_pow.trans hQM)
  have hQMR : (2 : ℝ) ^ ℓ ≤ M := by exact_mod_cast hQM
  have hMsqrt : (M : ℝ) ≤ 2 * ((2 : ℝ) ^ L) ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow]
    have h1 : |(M : ℝ) / 2| ≤ Real.sqrt ((2 : ℝ) ^ L) := Real.abs_le_sqrt (by nlinarith)
    have h2 := le_abs_self ((M : ℝ) / 2)
    linarith
  have hXL : ((2 : ℝ) ^ L) ≤ X := by exact_mod_cast hpl
  have h2L0 : (0 : ℝ) ≤ 2 ^ L := by positivity
  -- main term
  have hdepth := depth_ge L a b hb
  rw [← hℓ, ← hA] at hdepth
  have hhalf : (goldenRatio / 2) ^ ℓ ≤ (2 : ℝ) ^ σ * (2 : ℝ) ^ (-σ * (A * L)) := by
    rw [half_goldenRatio_pow, ← Real.rpow_add (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    nlinarith
  have hLκ : (2 : ℝ) ^ L * (2 : ℝ) ^ (-σ * (A * L)) = ((2 : ℝ) ^ L) ^ (1 - A * σ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 1; ring
  have hmain : (Nat.fib (ℓ + 2) : ℝ) * M * (M + 1) / 2 ^ ℓ ≤
      8 * goldenRatio * (2 : ℝ) ^ σ * (X : ℝ) ^ θ := by
    have hF : (Nat.fib (ℓ + 2) : ℝ) ≤ goldenRatio ^ (ℓ + 1) := fib_succ_le_goldenRatio_pow (ℓ + 1)
    have hMM : (M : ℝ) * (M + 1) ≤ 8 * 2 ^ L := by nlinarith
    have key : ∀ x : ℝ, x ^ (ℓ + 1) * (8 * 2 ^ L) / 2 ^ ℓ = 8 * x * (x / 2) ^ ℓ * 2 ^ L := by
      intro x; rw [div_pow, pow_succ]; field_simp
    have hpow : ((2 : ℝ) ^ L) ^ (1 - A * σ) ≤ (X : ℝ) ^ θ :=
      (Real.rpow_le_rpow h2L0 hXL (by nlinarith)).trans (Real.rpow_le_rpow_of_exponent_le hX1 hκθ)
    calc (Nat.fib (ℓ + 2) : ℝ) * M * (M + 1) / 2 ^ ℓ
        = (Nat.fib (ℓ + 2) : ℝ) * ((M : ℝ) * (M + 1)) / 2 ^ ℓ := by ring
      _ ≤ goldenRatio ^ (ℓ + 1) * (8 * 2 ^ L) / 2 ^ ℓ := by gcongr
      _ = 8 * goldenRatio * (goldenRatio / 2) ^ ℓ * 2 ^ L := key _
      _ ≤ 8 * goldenRatio * ((2 : ℝ) ^ σ * (2 : ℝ) ^ (-σ * (A * L))) * 2 ^ L := by gcongr
      _ = 8 * goldenRatio * (2 : ℝ) ^ σ * ((2 : ℝ) ^ L * (2 : ℝ) ^ (-σ * (A * L))) := by ring
      _ ≤ 8 * goldenRatio * (2 : ℝ) ^ σ * (X : ℝ) ^ θ := by rw [hLκ]; gcongr
  -- error term
  have herr : 2 * (((M : ℝ) + 2 ^ ℓ) * ((ℓ : ℝ) + 2) ^ 2) ≤ 8 * K * r * (X : ℝ) ^ θ := by
    have hE : ((ℓ : ℝ) + 2) ^ 2 ≤ K * r ^ L * r := by
      have h := hK (ℓ + 1)
      push_cast at h
      calc ((ℓ : ℝ) + 2) ^ 2 = ((ℓ : ℝ) + 1 + 1) ^ 2 := by ring
        _ ≤ K * r ^ (ℓ + 1) := h
        _ ≤ K * (r ^ L * r) := mul_le_mul_of_nonneg_left
            (by rw [← pow_succ]; exact pow_le_pow_right₀ hr1.le (by omega)) hK0
        _ = K * r ^ L * r := by ring
    have hrL : r ^ L = ((2 : ℝ) ^ L) ^ ε := by
      rw [hr, ← Real.rpow_natCast, ← Real.rpow_natCast (2 : ℝ) L, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_mul (by norm_num), mul_comm]
    have hpow : ((2 : ℝ) ^ L) ^ ((1 : ℝ) / 2) * ((2 : ℝ) ^ L) ^ ε ≤ (X : ℝ) ^ θ := by
      rw [← Real.rpow_add (by positivity)]
      exact (Real.rpow_le_rpow h2L0 hXL (by positivity)).trans
        (Real.rpow_le_rpow_of_exponent_le hX1 hθh)
    have hE0 : (0 : ℝ) ≤ ((ℓ : ℝ) + 2) ^ 2 := by positivity
    calc 2 * (((M : ℝ) + 2 ^ ℓ) * ((ℓ : ℝ) + 2) ^ 2)
        ≤ 2 * ((M + M) * (K * r ^ L * r)) := by gcongr
      _ = 4 * K * r * (M * r ^ L) := by ring
      _ ≤ 4 * K * r * (2 * ((2 : ℝ) ^ L) ^ ((1 : ℝ) / 2) * ((2 : ℝ) ^ L) ^ ε) := by
          rw [hrL]; gcongr
      _ = 8 * K * r * (((2 : ℝ) ^ L) ^ ((1 : ℝ) / 2) * ((2 : ℝ) ^ L) ^ ε) := by ring
      _ ≤ 8 * K * r * (X : ℝ) ^ θ := by gcongr
  calc _ ≤ (Nat.fib (ℓ + 2) : ℝ) * M * (M + 1) / 2 ^ ℓ + 2 * ((M + 2 ^ ℓ) * (ℓ + 2) ^ 2) := hc1
    _ ≤ 8 * goldenRatio * (2 : ℝ) ^ σ * (X : ℝ) ^ θ + 8 * K * r * (X : ℝ) ^ θ := by
        push_cast; linarith
    _ = C₁ * (X : ℝ) ^ θ := by rw [hC₁]; ring

/-- **Lower bound at the exact exponent, shallow depths.**  For `a/b < 1/2`, at least
`c X^(1 - (a/b) σ)` of the non-square `D < X` have no `11` in the first `⌊(a/b) log₂ X⌋`
binary digits of `√D`, for all large `X`.  Elementary: every wide cell is full
(`card_cells_ge`). -/
@[blueprint (title := "Exact lower exponent for 11-free prefixes of sqrt D at shallow depths A log2 X, A < 1/2")]
theorem deepPrefixLower_sharp_shallow (a b : ℕ) (hab : 2 * a < b) :
    FareyLower.DeepPrefixLower (fun X => Nat.log 2 X * a / b) (1 - (a : ℝ) / b * σ) := by
  classical
  have hb : 0 < b := by omega
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  set A : ℝ := (a : ℝ) / b with hA
  have hA0 : 0 ≤ A := by positivity
  have hAh : A ≤ 1 / 2 := by
    rw [hA, div_le_iff₀ hbR]
    have : (2 * a : ℝ) ≤ b := by exact_mod_cast hab.le
    linarith
  have hσ0 := σ_pos
  have hσh := σ_lt_half
  set κ : ℝ := 1 - A * σ with hκ
  have hκh : 1 / 2 < κ := by rw [hκ]; nlinarith
  have hφ0 : 0 < goldenRatio := goldenRatio_pos
  set s : ℝ := (2 : ℝ) ^ (κ - 1 / 2) with hs
  have hs1 : 1 < s := Real.one_lt_rpow (by norm_num) (by linarith)
  obtain ⟨N₂, hN₂⟩ := pow_unbounded_of_one_lt (16 * (2 : ℝ) ^ κ) hs1
  set L₀ : ℕ := N₂ + 8 * b + 8 with hL₀
  refine ⟨1 / (8 * (2 : ℝ) ^ κ), by positivity, 2 ^ L₀, fun X hX => ?_⟩
  have hX0 : X ≠ 0 := by
    have : 0 < 2 ^ L₀ := by positivity
    omega
  have hXR : (0 : ℝ) < X := by exact_mod_cast Nat.pos_of_ne_zero hX0
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hX0
  obtain ⟨L, hL⟩ : ∃ L, L = Nat.log 2 X := ⟨_, rfl⟩
  simp only [← hL]
  have hpl : 2 ^ L ≤ X := by rw [hL]; exact Nat.pow_log_le_self 2 hX0
  have hpu : X < 2 ^ (L + 1) := by rw [hL]; exact Nat.lt_pow_succ_log_self (by norm_num) X
  have hLL₀ : L₀ ≤ L := by rw [hL]; exact Nat.le_log_of_pow_le (by norm_num) hX
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = L * a / b := ⟨_, rfl⟩
  simp only [← hℓ]
  have hbℓ : b * ℓ ≤ L * a := by rw [hℓ, mul_comm]; exact Nat.div_mul_le_self (L * a) b
  have hℓ2 : ℓ + 2 ≤ L / 2 := by
    have h1 : L * (2 * a + 1) ≤ L * b := Nat.mul_le_mul_left L hab
    by_contra hcon
    push Not at hcon
    have h3 : L ≤ 2 * (L / 2) + 1 := by omega
    have : b * (L / 2 + 1) ≤ b * (ℓ + 2) := Nat.mul_le_mul_left b (by omega)
    nlinarith
  obtain ⟨M, hM⟩ : ∃ M, M = 2 ^ (L / 2) := ⟨_, rfl⟩
  have hMsq : M ^ 2 = 2 ^ (2 * (L / 2)) := by rw [hM, ← pow_mul, mul_comm]
  have hMX : M ^ 2 ≤ X := by
    rw [hMsq]; exact (Nat.pow_le_pow_right (by norm_num) (by omega)).trans hpl
  have hML : 2 ^ L ≤ 2 * M ^ 2 := by
    rw [hMsq, ← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4Q : 4 * 2 ^ ℓ ≤ M := by
    rw [hM, show 4 * 2 ^ ℓ = 2 ^ (ℓ + 2) by ring]
    exact Nat.pow_le_pow_right (by norm_num) hℓ2
  -- the wide-cell count
  have hwide := prefixFree_card_ge_wide ℓ M
  have hQR : (0 : ℝ) < 2 ^ ℓ := by positivity
  have h4QR : 4 * (2 : ℝ) ^ ℓ ≤ M := by exact_mod_cast h4Q
  have hQ1 : (1 : ℝ) ≤ 2 ^ ℓ := one_le_pow₀ (by norm_num)
  have hMML : (2 : ℝ) ^ L ≤ 2 * (M : ℝ) ^ 2 := by exact_mod_cast hML
  have hwide2 : (M : ℝ) ^ 2 / (2 * 2 ^ ℓ) ≤ (M : ℝ) * (M - 1) / 2 ^ ℓ - M := by
    rw [div_sub' hQR.ne', div_le_div_iff₀ (by positivity) hQR]
    have h6 : 0 ≤ (M : ℝ) * 2 ^ ℓ * ((M : ℝ) - 2 - 2 * 2 ^ ℓ) := by
      have : 0 ≤ (M : ℝ) - 2 - 2 * 2 ^ ℓ := by linarith
      positivity
    nlinarith [h6]
  have hF : goldenRatio ^ ℓ ≤ (Nat.fib (ℓ + 2) : ℝ) := goldenRatio_pow_le_fib ℓ
  have hℓA : (ℓ : ℝ) ≤ A * L := by
    have h3 : (b : ℝ) * ℓ ≤ L * a := by exact_mod_cast hbℓ
    rw [hA, div_mul_eq_mul_div, le_div_iff₀ hbR]; linarith
  have hhalf : (2 : ℝ) ^ (-σ * (A * L)) ≤ (goldenRatio / 2) ^ ℓ := by
    rw [half_goldenRatio_pow]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    nlinarith
  have hLκ : ((2 : ℝ) ^ L) ^ κ = (2 : ℝ) ^ L * (2 : ℝ) ^ (-σ * (A * L)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 1; rw [hκ]; ring
  have hXκ : (X : ℝ) ^ κ ≤ (2 : ℝ) ^ κ * ((2 : ℝ) ^ L) ^ κ := by
    rw [← Real.mul_rpow (by norm_num) (by positivity)]
    apply Real.rpow_le_rpow hXR.le _ (by linarith)
    have : X ≤ 2 * 2 ^ L := by rw [← pow_succ']; exact hpu.le
    exact_mod_cast this
  have h2κ : (0 : ℝ) < 2 ^ κ := by positivity
  have hmainX : (X : ℝ) ^ κ / (4 * (2 : ℝ) ^ κ) ≤
      (Nat.fib (ℓ + 2) : ℝ) * ((M : ℝ) * (M - 1) / 2 ^ ℓ - M) := by
    have key : ∀ x : ℝ, x ^ ℓ * (2 * (M : ℝ) ^ 2) / (4 * 2 ^ ℓ) =
        x ^ ℓ * ((M : ℝ) ^ 2 / (2 * 2 ^ ℓ)) := by
      intro x; field_simp; ring
    calc (X : ℝ) ^ κ / (4 * (2 : ℝ) ^ κ)
        ≤ (2 : ℝ) ^ κ * ((2 : ℝ) ^ L * (2 : ℝ) ^ (-σ * (A * L))) / (4 * (2 : ℝ) ^ κ) := by
          rw [← hLκ]; gcongr
      _ = (2 : ℝ) ^ (-σ * (A * L)) * 2 ^ L / 4 := by field_simp
      _ ≤ (goldenRatio / 2) ^ ℓ * (2 * (M : ℝ) ^ 2) / 4 := by gcongr
      _ = goldenRatio ^ ℓ * (2 * (M : ℝ) ^ 2) / (4 * 2 ^ ℓ) := by rw [div_pow]; field_simp
      _ = goldenRatio ^ ℓ * ((M : ℝ) ^ 2 / (2 * 2 ^ ℓ)) := key _
      _ ≤ (Nat.fib (ℓ + 2) : ℝ) * ((M : ℝ) * (M - 1) / 2 ^ ℓ - M) := by
          gcongr
  -- monotonicity in the range and removal of the squares
  have hmono : (((range (M ^ 2)).filter fun D : ℕ => PrefixFree ℓ (Real.sqrt D)).card : ℝ) ≤
      (((range X).filter fun D : ℕ => PrefixFree ℓ (Real.sqrt D)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card
      (Finset.filter_subset_filter _ (Finset.range_subset_range.mpr hMX))
  have hsq := card_prefixFree_le_nonsquare_add X ℓ
  have hsqR : (((range X).filter fun D : ℕ => PrefixFree ℓ (Real.sqrt D)).card : ℝ) ≤
      (((range X).filter fun D : ℕ => ¬ IsSquare D ∧ PrefixFree ℓ (Real.sqrt D)).card : ℝ) +
        ((Nat.sqrt X : ℝ) + 1) := by exact_mod_cast hsq
  have hroot : (Nat.sqrt X : ℝ) + 1 ≤ (X : ℝ) ^ κ / (8 * (2 : ℝ) ^ κ) := by
    have hs1' : (Nat.sqrt X : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow]; exact Real.nat_sqrt_le_real_sqrt
    have hone : (1 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := Real.one_le_rpow hX1 (by norm_num)
    have hsL : 16 * (2 : ℝ) ^ κ ≤ (X : ℝ) ^ (κ - 1 / 2) := by
      have h1 : 16 * (2 : ℝ) ^ κ ≤ s ^ L := hN₂.le.trans (pow_le_pow_right₀ hs1.le (by omega))
      have h2 : s ^ L = ((2 : ℝ) ^ L) ^ (κ - 1 / 2) := by
        rw [hs, ← Real.rpow_natCast, ← Real.rpow_natCast (2 : ℝ) L, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_mul (by norm_num), mul_comm]
      have h3 : ((2 : ℝ) ^ L) ^ (κ - 1 / 2) ≤ (X : ℝ) ^ (κ - 1 / 2) :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast hpl) (by linarith)
      linarith
    have hsplit : (X : ℝ) ^ κ = (X : ℝ) ^ (κ - 1 / 2) * (X : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add hXR]; congr 1; ring
    rw [hsplit, le_div_iff₀ (by positivity)]
    set Y : ℝ := (X : ℝ) ^ ((1 : ℝ) / 2)
    set Z : ℝ := (X : ℝ) ^ (κ - 1 / 2)
    calc ((Nat.sqrt X : ℝ) + 1) * (8 * (2 : ℝ) ^ κ) ≤ (Y + Y) * (8 * (2 : ℝ) ^ κ) := by
          gcongr
      _ = Y * (16 * (2 : ℝ) ^ κ) := by ring
      _ ≤ Y * Z := by gcongr
      _ = Z * Y := by ring
  have hc : 1 / (8 * (2 : ℝ) ^ κ) * (X : ℝ) ^ κ = (X : ℝ) ^ κ / (8 * (2 : ℝ) ^ κ) := by ring
  have hhalf2 : (X : ℝ) ^ κ / (4 * (2 : ℝ) ^ κ) =
      (X : ℝ) ^ κ / (8 * (2 : ℝ) ^ κ) + (X : ℝ) ^ κ / (8 * (2 : ℝ) ^ κ) := by
    field_simp; ring
  rw [hc]
  linarith

/-- **The random-model exponent at every depth `A log₂ X`, `0 ≤ A < 1`, `A ≠ 1/2`.**  The number
of non-square `D < X` whose `√D` has no `11` in the first `⌊A log₂ X⌋` binary digits is at least
`c X^(1 - Aσ)` for all large `X` and at most `C X^θ` for every `θ > 1 - Aσ`, `A = a/b`,
`σ = 1 - log₂ φ`.  (At `A = 1/2` the upper bound holds, `deepPrefixNonsquare_sharp_shallow`;
the lower bound there is not stated.) -/
@[blueprint (title := "The 11-free prefix count of sqrt D has exponent 1 - A(1 - log2 phi) at every depth 0 <= A < 1, A != 1/2")]
theorem deepPrefix_sharp_exponent (a b : ℕ) (hab : a < b) (hhalf : 2 * a ≠ b) {θ : ℝ}
    (hθ : 1 - (a : ℝ) / b * σ < θ) :
    FareyLower.DeepPrefixLower (fun X => Nat.log 2 X * a / b) (1 - (a : ℝ) / b * σ) ∧
      DeepPrefixNonsquare (fun X => Nat.log 2 X * a / b) θ := by
  rcases Nat.lt_or_gt_of_ne hhalf with h | h
  · exact ⟨deepPrefixLower_sharp_shallow a b h,
      deepPrefixNonsquare_sharp_shallow a b (by omega) h.le hθ⟩
  · exact deepPrefix_sharp_two_sided a b h hab hθ

lemma prefixFree_mono {ℓ ℓ' : ℕ} {x : ℝ} (h : ℓ ≤ ℓ') (hx : PrefixFree ℓ' x) : PrefixFree ℓ x :=
  fun n hn => hx n (by omega)

/-- **Lower bound at the exact exponent at depth `½ log₂ X`.**  Monotonicity in the depth plus
`FareyLower.prefixFree_card_ge_half` two digits deeper. -/
@[blueprint (title := "Exact lower exponent for 11-free prefixes of sqrt D at depth (1/2) log2 X")]
theorem deepPrefixLower_sharp_half (a : ℕ) (ha : 0 < a) :
    FareyLower.DeepPrefixLower (fun X => Nat.log 2 X * a / (2 * a))
      (1 - (a : ℝ) / (2 * a : ℕ) * σ) := by
  classical
  have hA : (a : ℝ) / (2 * a : ℕ) = 1 / 2 := by
    have : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
    push_cast; field_simp
  rw [hA]
  have hσ0 := σ_pos
  have hσh := σ_lt_half
  set κ : ℝ := 1 - 1 / 2 * σ with hκ
  have hκh : 1 / 2 < κ := by rw [hκ]; linarith
  have hφ0 : 0 < goldenRatio := goldenRatio_pos
  have hφ1 := one_lt_goldenRatio
  obtain ⟨K, hK0, hK⟩ := prefixFree_card_ge_half
  set r : ℝ := goldenRatio ^ ((1 : ℝ) / 4) with hr
  have hr1 : 1 < r := Real.one_lt_rpow hφ1 (by norm_num)
  obtain ⟨K', hK'⟩ := sq_le_const_mul_pow r hr1
  have hK'0 : 0 ≤ K' := by have := hK' 0; simp at this; linarith
  obtain ⟨N₁, hN₁⟩ := pow_unbounded_of_one_lt (K * K' * goldenRatio ^ 3) hr1
  set s : ℝ := (2 : ℝ) ^ (κ - 1 / 2) with hs
  have hs1 : 1 < s := Real.one_lt_rpow (by norm_num) (by linarith)
  obtain ⟨N₂, hN₂⟩ := pow_unbounded_of_one_lt (256 * (2 : ℝ) ^ κ) hs1
  set L₀ : ℕ := N₁ + N₂ + 8 with hL₀
  refine ⟨1 / (128 * (2 : ℝ) ^ κ), by positivity, 2 ^ L₀, fun X hX => ?_⟩
  have hX0 : X ≠ 0 := by
    have : 0 < 2 ^ L₀ := by positivity
    omega
  have hXR : (0 : ℝ) < X := by exact_mod_cast Nat.pos_of_ne_zero hX0
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hX0
  obtain ⟨L, hL⟩ : ∃ L, L = Nat.log 2 X := ⟨_, rfl⟩
  simp only [← hL]
  have hpl : 2 ^ L ≤ X := by rw [hL]; exact Nat.pow_log_le_self 2 hX0
  have hpu : X < 2 ^ (L + 1) := by rw [hL]; exact Nat.lt_pow_succ_log_self (by norm_num) X
  have hLL₀ : L₀ ≤ L := by rw [hL]; exact Nat.le_log_of_pow_le (by norm_num) hX
  have hℓe : L * a / (2 * a) = L / 2 := by
    rw [show 2 * a = a * 2 by ring, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ ha]
  rw [hℓe]
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = L / 2 := ⟨_, rfl⟩
  rw [← hℓ]
  obtain ⟨p, hp⟩ : ∃ p, p = L / 2 - 1 := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = 2 * p + 2 - (ℓ + 2) := ⟨_, rfl⟩
  have hg' : (ℓ + 2) + g = 2 * p + 2 := by omega
  have hpℓ : p + 2 ≤ ℓ + 2 := by omega
  have hcond : K * (((ℓ + 2 : ℕ) : ℝ) + 1) ^ 2 ≤ goldenRatio ^ g := by
    have hLg : L ≤ 2 * g + 5 := by omega
    have hLgR : (L : ℝ) ≤ 2 * g + 5 := by exact_mod_cast hLg
    have hhalfL : goldenRatio ^ ((1 : ℝ) / 2 * L) = r ^ L * r ^ L := by
      rw [← mul_pow, hr, ← Real.rpow_add hφ0, ← Real.rpow_natCast, ← Real.rpow_mul hφ0.le]
      norm_num
    have hle : goldenRatio ^ ((1 : ℝ) / 2 * L) ≤ goldenRatio ^ (g + 3) := by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le hφ1.le
      push_cast; linarith
    have hrL : K * K' * goldenRatio ^ 3 ≤ r ^ L :=
      hN₁.le.trans (pow_le_pow_right₀ hr1.le (by omega))
    have hE : (((ℓ + 2 : ℕ) : ℝ) + 1) ^ 2 ≤ K' * r ^ L := by
      calc (((ℓ + 2 : ℕ) : ℝ) + 1) ^ 2 ≤ ((L : ℝ) + 1) ^ 2 := by
            gcongr
            have : ℓ + 2 ≤ L := by omega
            exact_mod_cast this
        _ ≤ K' * r ^ L := hK' L
    have hr0 : 0 < r ^ L := by positivity
    have hφ3 : 0 < goldenRatio ^ 3 := by positivity
    calc K * (((ℓ + 2 : ℕ) : ℝ) + 1) ^ 2 ≤ K * (K' * r ^ L) := by gcongr
      _ = (K * K' * goldenRatio ^ 3) * r ^ L / goldenRatio ^ 3 := by field_simp
      _ ≤ r ^ L * r ^ L / goldenRatio ^ 3 := by gcongr
      _ ≤ goldenRatio ^ (g + 3) / goldenRatio ^ 3 := by rw [← hhalfL]; gcongr
      _ = goldenRatio ^ g := by rw [pow_add]; field_simp
  have hmain := hK (ℓ + 2) g p hg' hpℓ hcond
  have hmainX : (X : ℝ) ^ κ / (64 * (2 : ℝ) ^ κ) ≤
      (Nat.fib (ℓ + 2 + 2) : ℝ) * 4 ^ p / (2 * 2 ^ (ℓ + 2)) := by
    have hF : goldenRatio ^ (ℓ + 2) ≤ (Nat.fib (ℓ + 2 + 2) : ℝ) := goldenRatio_pow_le_fib (ℓ + 2)
    have h4p : (2 : ℝ) ^ L ≤ 8 * 4 ^ p := by
      have : 2 ^ L ≤ 8 * 4 ^ p := by
        rw [show (4 : ℕ) ^ p = 2 ^ (2 * p) by rw [pow_mul]; norm_num,
          show 8 * 2 ^ (2 * p) = 2 ^ (2 * p + 3) by ring]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast this
    have hℓA : (ℓ : ℝ) ≤ 1 / 2 * L := by
      have : 2 * ℓ ≤ L := by omega
      have : (2 * ℓ : ℝ) ≤ L := by exact_mod_cast this
      linarith
    have hhalf : (2 : ℝ) ^ (-σ * (1 / 2 * L)) ≤ (goldenRatio / 2) ^ ℓ := by
      rw [half_goldenRatio_pow]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      nlinarith
    have hXκ : (X : ℝ) ^ κ ≤ (2 : ℝ) ^ κ * ((2 : ℝ) ^ L) ^ κ := by
      rw [← Real.mul_rpow (by norm_num) (by positivity)]
      apply Real.rpow_le_rpow hXR.le _ (by linarith)
      have : X ≤ 2 * 2 ^ L := by rw [← pow_succ']; exact hpu.le
      exact_mod_cast this
    have hLκ : ((2 : ℝ) ^ L) ^ κ = (2 : ℝ) ^ L * (2 : ℝ) ^ (-σ * (1 / 2 * L)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
      congr 1; rw [hκ]; ring
    have hφ1' : (1 : ℝ) ≤ goldenRatio ^ 2 := one_le_pow₀ hφ1.le
    have key : ∀ x : ℝ, x ^ ℓ * 4 ^ p / (8 * 2 ^ ℓ) = (x / 2) ^ ℓ * 4 ^ p / 8 := by
      intro x; rw [div_pow]; field_simp
    calc (X : ℝ) ^ κ / (64 * (2 : ℝ) ^ κ)
        ≤ (2 : ℝ) ^ κ * ((2 : ℝ) ^ L * (2 : ℝ) ^ (-σ * (1 / 2 * L))) / (64 * (2 : ℝ) ^ κ) := by
          rw [← hLκ]; gcongr
      _ = (2 : ℝ) ^ (-σ * (1 / 2 * L)) * 2 ^ L / 64 := by field_simp
      _ ≤ (goldenRatio / 2) ^ ℓ * (8 * 4 ^ p) / 64 := by gcongr
      _ = (goldenRatio / 2) ^ ℓ * 4 ^ p / 8 := by ring
      _ = goldenRatio ^ ℓ * 4 ^ p / (8 * 2 ^ ℓ) := (key _).symm
      _ ≤ goldenRatio ^ ℓ * goldenRatio ^ 2 * 4 ^ p / (8 * 2 ^ ℓ) := by
          gcongr; exact le_mul_of_one_le_right (by positivity) hφ1'
      _ = goldenRatio ^ (ℓ + 2) * 4 ^ p / (2 * 2 ^ (ℓ + 2)) := by rw [pow_add, pow_add]; ring
      _ ≤ (Nat.fib (ℓ + 2 + 2) : ℝ) * 4 ^ p / (2 * 2 ^ (ℓ + 2)) := by gcongr
  have hrange : 4 ^ (p + 1) ≤ X := by
    have : 4 ^ (p + 1) = 2 ^ (2 * (p + 1)) := by rw [pow_mul]; norm_num
    rw [this]; exact (Nat.pow_le_pow_right (by norm_num) (by omega)).trans hpl
  have hmono : (((range (4 ^ (p + 1))).filter fun D : ℕ =>
      PrefixFree (ℓ + 2) (Real.sqrt D)).card : ℝ) ≤
      (((range X).filter fun D : ℕ => PrefixFree ℓ (Real.sqrt D)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (fun D hD => by
      simp only [Finset.mem_filter, Finset.mem_range] at hD ⊢
      exact ⟨hD.1.trans_le hrange, prefixFree_mono (by omega) hD.2⟩)
  have hsq := card_prefixFree_le_nonsquare_add X ℓ
  have hsqR : (((range X).filter fun D : ℕ => PrefixFree ℓ (Real.sqrt D)).card : ℝ) ≤
      (((range X).filter fun D : ℕ => ¬ IsSquare D ∧ PrefixFree ℓ (Real.sqrt D)).card : ℝ) +
        ((Nat.sqrt X : ℝ) + 1) := by exact_mod_cast hsq
  have h2κ : (0 : ℝ) < 2 ^ κ := by positivity
  have hroot : (Nat.sqrt X : ℝ) + 1 ≤ (X : ℝ) ^ κ / (128 * (2 : ℝ) ^ κ) := by
    have hs1' : (Nat.sqrt X : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow]; exact Real.nat_sqrt_le_real_sqrt
    have hone : (1 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := Real.one_le_rpow hX1 (by norm_num)
    have hsL : 256 * (2 : ℝ) ^ κ ≤ (X : ℝ) ^ (κ - 1 / 2) := by
      have h1 : 256 * (2 : ℝ) ^ κ ≤ s ^ L := hN₂.le.trans (pow_le_pow_right₀ hs1.le (by omega))
      have h2 : s ^ L = ((2 : ℝ) ^ L) ^ (κ - 1 / 2) := by
        rw [hs, ← Real.rpow_natCast, ← Real.rpow_natCast (2 : ℝ) L, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_mul (by norm_num), mul_comm]
      have h3 : ((2 : ℝ) ^ L) ^ (κ - 1 / 2) ≤ (X : ℝ) ^ (κ - 1 / 2) :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast hpl) (by linarith)
      linarith
    have hsplit : (X : ℝ) ^ κ = (X : ℝ) ^ (κ - 1 / 2) * (X : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add hXR]; congr 1; ring
    rw [hsplit, le_div_iff₀ (by positivity)]
    set Y : ℝ := (X : ℝ) ^ ((1 : ℝ) / 2)
    set Z : ℝ := (X : ℝ) ^ (κ - 1 / 2)
    calc ((Nat.sqrt X : ℝ) + 1) * (128 * (2 : ℝ) ^ κ) ≤ (Y + Y) * (128 * (2 : ℝ) ^ κ) := by
          gcongr
      _ = Y * (256 * (2 : ℝ) ^ κ) := by ring
      _ ≤ Y * Z := by gcongr
      _ = Z * Y := by ring
  have hc : 1 / (128 * (2 : ℝ) ^ κ) * (X : ℝ) ^ κ = (X : ℝ) ^ κ / (128 * (2 : ℝ) ^ κ) := by ring
  have hhalf2 : (X : ℝ) ^ κ / (64 * (2 : ℝ) ^ κ) =
      (X : ℝ) ^ κ / (128 * (2 : ℝ) ^ κ) + (X : ℝ) ^ κ / (128 * (2 : ℝ) ^ κ) := by
    field_simp; ring
  rw [hc]
  linarith

/-- **The random-model exponent at every depth `A log₂ X`, `0 ≤ A < 1`.**  At least
`c X^(1 - Aσ)` for all large `X`, and at most `C X^θ` for every `θ > 1 - Aσ`, of the non-square
`D < X` have no `11` in the first `⌊A log₂ X⌋` binary digits of `√D` (`A = a/b`,
`σ = 1 - log₂ φ`). -/
@[blueprint (title := "The 11-free prefix count of sqrt D has exponent 1 - A(1 - log2 phi) at every depth 0 <= A < 1")]
theorem deepPrefix_sharp_exponent_all (a b : ℕ) (hab : a < b) {θ : ℝ}
    (hθ : 1 - (a : ℝ) / b * σ < θ) :
    FareyLower.DeepPrefixLower (fun X => Nat.log 2 X * a / b) (1 - (a : ℝ) / b * σ) ∧
      DeepPrefixNonsquare (fun X => Nat.log 2 X * a / b) θ := by
  by_cases hh : 2 * a = b
  · subst hh
    have ha : 0 < a := by omega
    refine ⟨deepPrefixLower_sharp_half a ha, ?_⟩
    exact deepPrefixNonsquare_sharp_shallow a (2 * a) (by omega) le_rfl hθ
  · exact deepPrefix_sharp_exponent a b hab hh hθ

end NormalNumbers.BorelClass.SharpExponent
