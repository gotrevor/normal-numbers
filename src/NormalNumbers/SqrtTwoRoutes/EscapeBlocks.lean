/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib

/-!
# Uniform escape blocks for `4^j / (P √2)` and the explicit Fourier product bound

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts").  A
quantitative replacement for the compactness step of `CantorSubsetRotation.dense_cantor_rotation`
(`CompactSpace.tendsto_subseq`, no rate).  Write `‖x‖ = dn x = |x - round x|`.

* `dn_lower`: for positive integers `A, P`, `‖A/(P√2)‖ ≥ 1/(4P(A + P))`, since
  `A² - 2P²k²` is a nonzero integer.
* `dn_mul_four`: `‖x‖ < 1/8 ⇒ ‖4x‖ = 4‖x‖`.
* `escape_block`: if `P (h + P) ≤ 2·4^C` then some `j ∈ [a, 2a + C]` has `‖h 4^j/(P√2)‖ ≥ 1/8`,
  uniformly in `a` (the norm at `a` is at least `4^(-a)/(4P(h + P))` and grows by `4` per step).
* `one_add_bound`: `‖x‖ ≥ 1/8 ⇒ |1 + e(x)| ≤ 15/8`, `e(x) = exp(2πix)`.
* `prod_formula`: `Σ_{S ⊆ I} e(Σ_{j∈S} θ_j) = Π_{j∈I} (1 + e(θ_j))`.
* `coef_bound`: with blocks `a₀ = B`, `a_(i+1) = 2a_i + C + 1` (`blk`), every `1 ≤ h` with
  `P (h + P) ≤ 2·4^C` has `|Σ_{S ⊆ [B, a_t)} e(h Σ_{j∈S} 4^j/(P√2))| ≤ 2^(a_t - B) (15/16)^t`,
  the escape positions depending on `h` freely.

* `fejerTransfer` (proves the named `FejerTransfer`): coefficients `≤ ε ≥ 0` for `1 ≤ h < H` and
  `2Hε + 1/(4Hδ²) < 1` put some subset sum within `δ` of any `z` mod `1`.  Average
  `|Σ_{h<H} e(h(x_S - z))|²` over `S`: expanded over `(h, h')` it is at least `2^|I| (H - H²ε)`
  (`norm_sq_sum`, `coef_signed`), and off the arc it is at most `1/(4δ²)` (`dirichlet_bound`).
* `witness_effective`: hence, unconditionally, `P (H + P) ≤ 2·4^C` and
  `2H (15/16)^t + 1/(4Hδ²) < 1` give a sum of distinct powers `4^j`, `j ∈ [B, a_t)`, with
  `Σ 4^j/(P√2)` within `δ` of `z` mod `1`.

**POSITIVE (kernel), elementary, unconditional.**  This is an effective (bit length polynomial in
`P 2^m`, since `a_t ~ (B + C + 1) 2^t`) version of `CantorSubsetRotation.sqrtTwo_witness`'s
rotation step, far short of height linear in `m`, and nothing uniform in the odd cut core.
-/

namespace NormalNumbers.SqrtTwoRoutes.EscapeBlocks

open Finset Complex

/-- Distance to the nearest integer. -/
noncomputable def dn (x : ℝ) : ℝ := |x - round x|

theorem dn_le_half (x : ℝ) : dn x ≤ 1 / 2 := abs_sub_round x

/-- **Diophantine floor** for `A / (P √2)`. -/
theorem dn_lower (A P : ℕ) (hA : 0 < A) (hP : 0 < P) :
    1 / (4 * P * (A + P) : ℝ) ≤ dn (A / (P * √2)) := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs1 : (1 : ℝ) < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2 : √2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hA' : (0 : ℝ) < A := by exact_mod_cast hA
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  set x : ℝ := A / (P * √2) with hx
  set k : ℤ := round x with hk
  have hxpos : 0 < x := by positivity
  have hkx : |x - k| ≤ 1 / 2 := abs_sub_round x
  -- the nonzero integer
  set z : ℤ := (A : ℤ) ^ 2 - 2 * (P : ℤ) ^ 2 * k ^ 2 with hz
  have hz0 : z ≠ 0 := by
    intro h0
    have hsq : ((A : ℤ)) ^ 2 = 2 * ((P : ℤ) * k) ^ 2 := by rw [hz] at h0; linear_combination h0
    by_cases hk0 : (P : ℤ) * k = 0
    · rw [hk0] at hsq; simp at hsq; omega
    · apply irrational_sqrt_two
      refine ⟨(A : ℚ) / |((P : ℤ) * k : ℤ)|, ?_⟩
      have hne : (0 : ℝ) < |(((P : ℤ) * k : ℤ) : ℝ)| := by
        rw [abs_pos]; exact_mod_cast hk0
      have hR : (A : ℝ) ^ 2 = 2 * (((P : ℤ) * k : ℤ) : ℝ) ^ 2 := by exact_mod_cast hsq
      have hne2 : (0 : ℝ) < |(P : ℝ) * k| := by
        rw [abs_pos]; exact_mod_cast hk0
      have hsqabs : (A : ℝ) = √2 * |((P : ℝ) * k)| := by
        have h1 : (√2 * |((P : ℝ) * k)|) ^ 2 = (A : ℝ) ^ 2 := by
          rw [mul_pow, sq_abs, Real.sq_sqrt (by norm_num)]; push_cast at hR; linarith
        have h3 : 0 ≤ √2 * |((P : ℝ) * k)| := by positivity
        nlinarith [sq_nonneg ((A : ℝ) - √2 * |((P : ℝ) * k)|),
          sq_nonneg ((A : ℝ) + √2 * |((P : ℝ) * k)|)]
      push_cast
      rw [div_eq_iff hne2.ne']
      linarith
  have hz1 : (1 : ℝ) ≤ |(z : ℝ)| := by
    have : (1 : ℤ) ≤ |z| := Int.one_le_abs hz0
    exact_mod_cast this
  -- factor: z = (A - k P √2)(A + k P √2)
  have hfac : (z : ℝ) = (A - k * P * √2) * (A + k * P * √2) := by
    rw [hz]; push_cast; linear_combination ((k : ℝ) ^ 2 * (P : ℝ) ^ 2) * h2
  have hkabs : |(k : ℝ)| ≤ x + 1 / 2 := by
    have := abs_sub_abs_le_abs_sub (k : ℝ) x
    rw [abs_sub_comm] at this
    rw [abs_of_pos hxpos] at this; linarith
  have hxP : x * (P * √2) = A := by rw [hx]; field_simp
  have hplus : |(A : ℝ) + k * P * √2| ≤ 2 * A + P := by
    calc |(A : ℝ) + k * P * √2| ≤ |(A : ℝ)| + |(k : ℝ) * P * √2| := abs_add_le _ _
      _ = A + |(k : ℝ)| * (P * √2) := by
          rw [abs_of_pos hA', mul_assoc, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < P * √2)]
      _ ≤ A + (x + 1 / 2) * (P * √2) := by gcongr
      _ = 2 * A + P * √2 / 2 := by rw [add_mul, hxP]; ring
      _ ≤ 2 * A + P := by nlinarith
  have hminus : 1 / (2 * A + P) ≤ |(A : ℝ) - k * P * √2| := by
    have hprod : 1 ≤ |(A : ℝ) - k * P * √2| * |(A : ℝ) + k * P * √2| := by
      rw [← abs_mul, ← hfac]; exact hz1
    rw [div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg ((A : ℝ) - k * P * √2)]
  have hdiff : x - k = (A - k * P * √2) / (P * √2) := by
    rw [hx]; field_simp
  unfold dn
  rw [← hk, hdiff, abs_div, abs_of_pos (by positivity : (0 : ℝ) < P * √2)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h4' : √2 * (2 * A + P) ≤ 4 * (A + P) := by nlinarith
  have h4 : P * √2 * (2 * A + P) ≤ 4 * P * (A + P) := by
    have := mul_le_mul_of_nonneg_left h4' hP'.le
    linarith
  calc 1 * (P * √2) ≤ |(A : ℝ) - k * P * √2| * (2 * A + P) * (P * √2) := by
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * A + P)).1 hminus
        nlinarith [this]
    _ ≤ |(A : ℝ) - k * P * √2| * (4 * P * (A + P)) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)

/-- Below `1/8`, multiplication by `4` multiplies the distance to `ℤ` by `4`. -/
theorem dn_mul_four (x : ℝ) (hx : dn x < 1 / 8) : dn (4 * x) = 4 * dn x := by
  unfold dn at hx ⊢
  have hr : round (4 * x) = 4 * round x := by
    rw [round_eq_iff]
    have h := abs_lt.1 hx
    push_cast
    constructor <;> linarith [h.1, h.2]
  rw [hr]; push_cast
  rw [show 4 * x - 4 * (round x : ℝ) = 4 * (x - round x) by ring, abs_mul]; norm_num

/-- **Uniform escape block.** -/
theorem escape_block (P h a C : ℕ) (hP : 0 < P) (hh : 0 < h) (hC : P * (h + P) ≤ 2 * 4 ^ C) :
    ∃ j, a ≤ j ∧ j ≤ 2 * a + C ∧ 1 / 8 ≤ dn ((h * 4 ^ j : ℕ) / (P * √2)) := by
  by_contra hcon
  push Not at hcon
  set w : ℕ → ℝ := fun i => dn ((h * 4 ^ (a + i) : ℕ) / (P * √2)) with hw
  have hgrow : ∀ i, i ≤ a + C → w i = 4 ^ i * w 0 := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have hsmall : w i < 1 / 8 := hcon (a + i) (by omega) (by omega)
      have he : ((h * 4 ^ (a + (i + 1)) : ℕ) : ℝ) / (P * √2) =
          4 * (((h * 4 ^ (a + i) : ℕ) : ℝ) / (P * √2)) := by
        push_cast; rw [show a + (i + 1) = a + i + 1 by omega, pow_succ]; ring
      show dn _ = _
      rw [he, dn_mul_four _ hsmall]
      change 4 * w i = 4 ^ (i + 1) * w 0
      rw [ih (by omega), pow_succ]; ring
  have hlow := dn_lower (h * 4 ^ a) P (by positivity) hP
  have hend : w (a + C) < 1 / 8 := hcon (a + (a + C)) (by omega) (by omega)
  rw [hgrow (a + C) le_rfl] at hend
  have hw0 : w 0 = dn ((h * 4 ^ a : ℕ) / (P * √2)) := by simp [hw]
  rw [hw0] at hend
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have hC' : (P : ℝ) * (h + P) ≤ 2 * 4 ^ C := by exact_mod_cast hC
  have h4a : (1 : ℝ) ≤ 4 ^ a := one_le_pow₀ (by norm_num)
  have hden : (0 : ℝ) < 4 * P * ((h * 4 ^ a : ℕ) + P) := by positivity
  have key : (1 : ℝ) / 8 ≤ 4 ^ (a + C) * (1 / (4 * P * ((h * 4 ^ a : ℕ) + P))) := by
    rw [mul_one_div, le_div_iff₀ hden, pow_add]
    push_cast
    have e1 := mul_le_mul_of_nonneg_left hC' (by positivity : (0 : ℝ) ≤ 4 ^ a)
    have e2 : (P : ℝ) ^ 2 ≤ P ^ 2 * 4 ^ a := le_mul_of_one_le_right (sq_nonneg _) h4a
    nlinarith [e1, e2]
  have := mul_le_mul_of_nonneg_left hlow (by positivity : (0 : ℝ) ≤ 4 ^ (a + C))
  linarith

/-- `e(x) = exp(2πix)`. -/
noncomputable def ee (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * x * Complex.I)

theorem norm_one_add_sq (x : ℝ) : ‖1 + ee x‖ ^ 2 = 2 + 2 * Real.cos (2 * Real.pi * x) := by
  have : ee x = (Real.cos (2 * Real.pi * x) : ℂ) + (Real.sin (2 * Real.pi * x) : ℂ) * I := by
    unfold ee
    rw [show (2 * Real.pi * x * I : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [this, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [add_re, one_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    sub_self, add_zero, add_im, one_im, mul_im, zero_add]
  nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * x)]

/-- At an escape, one Fourier factor is at most `15/8`. -/
theorem one_add_bound (x : ℝ) (hx : 1 / 8 ≤ dn x) : ‖1 + ee x‖ ≤ 15 / 8 := by
  set u := x - round x with hu
  have hu1 : |u| ≤ 1 / 2 := abs_sub_round x
  have hu8 : 1 / 8 ≤ |u| := hx
  have hcos : Real.cos (2 * Real.pi * x) = Real.cos (2 * Real.pi * |u|) := by
    have e1 : Real.cos (2 * Real.pi * x) = Real.cos (2 * Real.pi * u) := by
      rw [hu, show 2 * Real.pi * (x - round x) = 2 * Real.pi * x - (round x : ℤ) * (2 * Real.pi)
        by ring, Real.cos_sub_int_mul_two_pi]
    rw [e1]
    rcases abs_cases u with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]
    · rw [h, mul_neg, Real.cos_neg]
  have hle : Real.cos (2 * Real.pi * |u|) ≤ Real.cos (Real.pi / 4) := by
    apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
    · nlinarith [Real.pi_pos]
    · nlinarith [Real.pi_pos]
  rw [Real.cos_pi_div_four] at hle
  have hs2 : √2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsq := norm_one_add_sq x
  have h0 : 0 ≤ ‖1 + ee x‖ := norm_nonneg _
  nlinarith

theorem norm_one_add_le_two (x : ℝ) : ‖1 + ee x‖ ≤ 2 := by
  have hsq := norm_one_add_sq x
  have := Real.cos_le_one (2 * Real.pi * x)
  have h0 : 0 ≤ ‖1 + ee x‖ := norm_nonneg _
  nlinarith

/-- Subset sums of exponentials factor. -/
theorem prod_formula (I : Finset ℕ) (θ : ℕ → ℝ) :
    ∑ S ∈ I.powerset, ee (∑ j ∈ S, θ j) = ∏ j ∈ I, (1 + ee (θ j)) := by
  rw [prod_one_add]
  refine sum_congr rfl fun S _ => ?_
  unfold ee
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [mul_sum, sum_mul]

/-- The block endpoints `a₀ = B`, `a_(i+1) = 2 a_i + C + 1`. -/
def blk (B C : ℕ) : ℕ → ℕ
  | 0 => B
  | i + 1 => 2 * blk B C i + C + 1

theorem blk_mono (B C i : ℕ) : blk B C i ≤ blk B C (i + 1) := by
  show _ ≤ 2 * blk B C i + C + 1; omega

/-- One block carries a factor `15/16`. -/
theorem block_bound (P h a C : ℕ) (hP : 0 < P) (hh : 0 < h) (hC : P * (h + P) ≤ 2 * 4 ^ C) :
    ∏ j ∈ Ico a (2 * a + C + 1), ‖1 + ee ((h * 4 ^ j : ℕ) / (P * √2))‖ ≤
      2 ^ (2 * a + C + 1 - a) * (15 / 16) := by
  obtain ⟨j, hj1, hj2, hesc⟩ := escape_block P h a C hP hh hC
  have hmem : j ∈ Ico a (2 * a + C + 1) := mem_Ico.2 ⟨hj1, by omega⟩
  rw [← mul_prod_erase _ _ hmem]
  have hcard : ((Ico a (2 * a + C + 1)).erase j).card = 2 * a + C + 1 - a - 1 := by
    rw [card_erase_of_mem hmem, Nat.card_Ico]
  have hrest : ∏ i ∈ (Ico a (2 * a + C + 1)).erase j, ‖1 + ee ((h * 4 ^ i : ℕ) / (P * √2))‖ ≤
      2 ^ (2 * a + C + 1 - a - 1) := by
    refine (prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => norm_one_add_le_two _).trans
      (le_of_eq ?_)
    rw [prod_const, hcard]
  have hn : 2 * a + C + 1 - a = (2 * a + C + 1 - a - 1) + 1 := by omega
  rw [hn, pow_succ]
  have h1 := one_add_bound _ hesc
  calc ‖1 + ee ((h * 4 ^ j : ℕ) / (P * √2))‖ *
        ∏ i ∈ (Ico a (2 * a + C + 1)).erase j, ‖1 + ee ((h * 4 ^ i : ℕ) / (P * √2))‖
      ≤ 15 / 8 * 2 ^ (2 * a + C + 1 - a - 1) :=
        mul_le_mul h1 hrest (prod_nonneg fun _ _ => norm_nonneg _) (by norm_num)
    _ = 2 ^ (2 * a + C + 1 - a - 1) * 2 * (15 / 16) := by ring

/-- **Explicit Fourier product bound**, uniform in `h` with `P (h + P) ≤ 2·4^C`. -/
theorem coef_bound (P h B C : ℕ) (hP : 0 < P) (hh : 0 < h) (hC : P * (h + P) ≤ 2 * 4 ^ C)
    (t : ℕ) :
    ‖∑ S ∈ (Ico B (blk B C t)).powerset,
        ee (∑ j ∈ S, ((h * 4 ^ j : ℕ) : ℝ) / (P * √2))‖ ≤
      2 ^ (blk B C t - B) * (15 / 16) ^ t := by
  rw [prod_formula, norm_prod]
  induction t with
  | zero => simp [blk]
  | succ t ih =>
    have hBt : B ≤ blk B C t := by
      clear ih; induction t with
      | zero => exact le_rfl
      | succ t iht => exact iht.trans (blk_mono B C t)
    rw [← prod_Ico_consecutive _ hBt (blk_mono B C t)]
    have hb := block_bound P h (blk B C t) C hP hh hC
    have hst : blk B C (t + 1) = 2 * blk B C t + C + 1 := rfl
    rw [hst]
    calc (∏ j ∈ Ico B (blk B C t), ‖1 + ee ((h * 4 ^ j : ℕ) / (P * √2))‖) *
          ∏ j ∈ Ico (blk B C t) (2 * blk B C t + C + 1), ‖1 + ee ((h * 4 ^ j : ℕ) / (P * √2))‖
        ≤ (2 ^ (blk B C t - B) * (15 / 16) ^ t) *
            (2 ^ (2 * blk B C t + C + 1 - blk B C t) * (15 / 16)) :=
          mul_le_mul ih hb (prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
      _ = 2 ^ (2 * blk B C t + C + 1 - B) * (15 / 16) ^ (t + 1) := by
          rw [show 2 * blk B C t + C + 1 - B =
            (blk B C t - B) + (2 * blk B C t + C + 1 - blk B C t) by omega, pow_add, pow_succ]
          ring

/-- **Finite Fejér transfer** (proved below as `fejerTransfer`).  If every coefficient
`|2^(-|I|) Σ_{S ⊆ I} e(h x_S)|` with `1 ≤ h < H` is at most `ε ≥ 0`, and `2 H ε + 1/(4 H δ²) < 1`,
then some subset sum `x_S` lies within `δ` of `z` modulo `1`.  (Average the Fejér kernel
`K_H(x - z) = (1/H)|Σ_{h<H} e(h(x - z))|²` over `S`: the mean is within `2Hε` of `1`, and
`K_H ≤ 1/(4Hδ²)` off the arc.) -/
def FejerTransfer : Prop :=
  ∀ (I : Finset ℕ) (θ : ℕ → ℝ) (H : ℕ) (ε δ z : ℝ), 0 < H → 0 < δ → 0 ≤ ε →
    (∀ h : ℕ, 1 ≤ h → h < H →
      ‖∑ S ∈ I.powerset, ee (h * ∑ j ∈ S, θ j)‖ ≤ 2 ^ I.card * ε) →
    2 * H * ε + 1 / (4 * H * δ ^ 2) < 1 →
    ∃ S ∈ I.powerset, dn (∑ j ∈ S, θ j - z) < δ

/-- `coef_bound` in the form `FejerTransfer` consumes, for `θ j = 4^j/(P√2)`. -/
theorem coef_bound_fejer (P h B C : ℕ) (hP : 0 < P) (hh : 0 < h) (hC : P * (h + P) ≤ 2 * 4 ^ C)
    (t : ℕ) :
    ‖∑ S ∈ (Ico B (blk B C t)).powerset,
        ee (h * ∑ j ∈ S, ((4 ^ j : ℕ) : ℝ) / (P * √2))‖ ≤
      2 ^ (Ico B (blk B C t)).card * (15 / 16) ^ t := by
  have e : ∀ S : Finset ℕ, (h : ℝ) * ∑ j ∈ S, ((4 ^ j : ℕ) : ℝ) / (P * √2) =
      ∑ j ∈ S, ((h * 4 ^ j : ℕ) : ℝ) / (P * √2) := fun S => by
    rw [mul_sum]; refine sum_congr rfl fun j _ => ?_; push_cast; ring
  simp only [e]
  rw [Nat.card_Ico]
  exact coef_bound P h B C hP hh hC t

/-- **Effective witness, conditional on `FejerTransfer`**: if `P (H + P) ≤ 2·4^C` and
`2H (15/16)^t + 1/(4Hδ²) < 1`, some `S ⊆ [B, a_t)` has `Σ_{j∈S} 4^j/(P√2)` within `δ` of `z`
mod `1`; the exponents are explicit (`blk`). -/
theorem witness_of_fejer (hF : FejerTransfer) (P H B C t : ℕ) (δ z : ℝ) (hP : 0 < P)
    (hH : 0 < H) (hδ : 0 < δ) (hC : P * (H + P) ≤ 2 * 4 ^ C)
    (hbal : 2 * H * (15 / 16 : ℝ) ^ t + 1 / (4 * H * δ ^ 2) < 1) :
    ∃ S ∈ (Ico B (blk B C t)).powerset,
      dn (∑ j ∈ S, ((4 ^ j : ℕ) : ℝ) / (P * √2) - z) < δ := by
  refine hF _ _ H _ δ z hH hδ (by positivity) (fun h h1 hlt => ?_) hbal
  have hC' : P * (h + P) ≤ 2 * 4 ^ C :=
    le_trans (Nat.mul_le_mul_left _ (by omega)) hC
  exact coef_bound_fejer P h B C hP (by omega) hC' t

/-! ### The finite Fejér transfer -/

theorem ofReal_mul_I (x : ℝ) : (2 * Real.pi * x * I : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * I := by
  push_cast; ring

theorem norm_ee (x : ℝ) : ‖ee x‖ = 1 := by
  unfold ee; rw [ofReal_mul_I]; exact Complex.norm_exp_ofReal_mul_I _

theorem ee_add (a b : ℝ) : ee (a + b) = ee a * ee b := by
  unfold ee; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem ee_neg (a : ℝ) : ee (-a) = (starRingEnd ℂ) (ee a) := by
  unfold ee; rw [← Complex.exp_conj]; congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]; push_cast; ring

theorem re_ee (x : ℝ) : (ee x).re = Real.cos (2 * Real.pi * x) := by
  unfold ee; rw [ofReal_mul_I, Complex.exp_ofReal_mul_I_re]

theorem ee_nat_mul (h : ℕ) (u : ℝ) : ee (h * u) = ee u ^ h := by
  unfold ee; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

/-- `1 - cos(2πx) ≥ 8‖x‖²` (the argument of `G4.eight_mul_distZ_sq_le_one_sub_cos`). -/
theorem one_sub_cos_ge (x : ℝ) : 8 * dn x ^ 2 ≤ 1 - Real.cos (2 * Real.pi * x) := by
  have ht0 : 0 ≤ dn x := abs_nonneg _
  have ht2 : dn x ≤ 1 / 2 := abs_sub_round x
  have hcos : Real.cos (2 * Real.pi * x) = Real.cos (2 * Real.pi * dn x) := by
    have h1 : 2 * Real.pi * x = 2 * Real.pi * (x - round x) + (round x : ℤ) * (2 * Real.pi) := by
      ring
    rw [h1, Real.cos_add_int_mul_two_pi]
    unfold dn
    rcases abs_choice (x - round x) with h | h
    · rw [h]
    · rw [h, show 2 * Real.pi * -(x - round x) = -(2 * Real.pi * (x - round x)) by ring,
        Real.cos_neg]
  have h2 : Real.cos (2 * Real.pi * dn x) = 1 - 2 * Real.sin (Real.pi * dn x) ^ 2 := by
    rw [show 2 * Real.pi * dn x = 2 * (Real.pi * dn x) by ring, Real.cos_two_mul]
    have := Real.sin_sq_add_cos_sq (Real.pi * dn x)
    linarith
  have hj : 2 * dn x ≤ Real.sin (Real.pi * dn x) := by
    have hpi := Real.pi_pos
    have h := Real.mul_le_sin (x := Real.pi * dn x) (by positivity) (by nlinarith)
    calc 2 * dn x = 2 / Real.pi * (Real.pi * dn x) := by field_simp
      _ ≤ _ := h
  rw [hcos, h2]
  nlinarith [hj, ht0]

theorem norm_ee_sub_one_sq (x : ℝ) : ‖ee x - 1‖ ^ 2 = 2 - 2 * Real.cos (2 * Real.pi * x) := by
  have h := norm_one_add_sq (x + 1 / 2)
  have e : ee (x + 1 / 2) = -ee x := by
    rw [ee_add]
    have : ee (1 / 2) = -1 := by
      unfold ee
      rw [show (2 * Real.pi * ((1 / 2 : ℝ) : ℂ) * I : ℂ) = Real.pi * I by push_cast; ring,
        Complex.exp_pi_mul_I]
    rw [this]; ring
  rw [e, show (1 : ℂ) + -ee x = -(ee x - 1) by ring, norm_neg] at h
  rw [h, show 2 * Real.pi * (x + 1 / 2) = 2 * Real.pi * x + Real.pi by ring, Real.cos_add_pi]
  ring

/-- **Dirichlet-kernel bound** off an arc. -/
theorem dirichlet_bound (H : ℕ) (u δ : ℝ) (hδ : 0 < δ) (hu : δ ≤ dn u) :
    ‖∑ h ∈ range H, ee (h * u)‖ ≤ 1 / (2 * δ) := by
  have hd0 : 0 ≤ dn u := abs_nonneg _
  have hlow : 4 * dn u ≤ ‖ee u - 1‖ := by
    have h1 := one_sub_cos_ge u
    have h2 := norm_ee_sub_one_sq u
    have h0 : 0 ≤ ‖ee u - 1‖ := norm_nonneg _
    nlinarith
  have hne : ee u ≠ 1 := by
    intro h; rw [h, sub_self, norm_zero] at hlow; linarith
  simp only [ee_nat_mul]
  rw [geom_sum_eq hne, norm_div]
  have hnum : ‖ee u ^ H - 1‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, norm_ee, one_pow, norm_one]; norm_num
  rw [div_le_div_iff₀ (by linarith) (by positivity)]
  nlinarith [norm_nonneg (ee u ^ H - 1)]

/-- The squared Dirichlet sum as a real double sum. -/
theorem norm_sq_sum (H : ℕ) (u : ℝ) :
    ‖∑ h ∈ range H, ee (h * u)‖ ^ 2 =
      ∑ h ∈ range H, ∑ h' ∈ range H, Real.cos (2 * Real.pi * (((h : ℝ) - h') * u)) := by
  set w := ∑ h ∈ range H, ee (h * u)
  have hw : (‖w‖ ^ 2 : ℝ) = (w * (starRingEnd ℂ) w).re := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [hw, map_sum, sum_mul_sum, Complex.re_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [Complex.re_sum]
  refine sum_congr rfl fun h' _ => ?_
  rw [← ee_neg, ← ee_add, re_ee]
  congr 1; ring

/-- One off-diagonal coefficient, any sign of the frequency. -/
theorem coef_signed (I : Finset ℕ) (θ : ℕ → ℝ) (H : ℕ) (ε : ℝ)
    (hcoef : ∀ h : ℕ, 1 ≤ h → h < H →
      ‖∑ S ∈ I.powerset, ee (h * ∑ j ∈ S, θ j)‖ ≤ 2 ^ I.card * ε)
    (h h' : ℕ) (hh : h < H) (hh' : h' < H) (hne : h ≠ h') :
    ‖∑ S ∈ I.powerset, ee (((h : ℝ) - h') * ∑ j ∈ S, θ j)‖ ≤ 2 ^ I.card * ε := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hc := hcoef (h' - h) (by omega) (by omega)
    have e : ∀ S : Finset ℕ, ee (((h : ℝ) - h') * ∑ j ∈ S, θ j) =
        (starRingEnd ℂ) (ee (((h' - h : ℕ) : ℝ) * ∑ j ∈ S, θ j)) := fun S => by
      rw [← ee_neg]; congr 1; push_cast [Nat.cast_sub hlt.le]; ring
    simp only [e]
    rw [← map_sum, Complex.norm_conj]
    exact hc
  · have hc := hcoef (h - h') (by omega) (by omega)
    have e : ∀ S : Finset ℕ, ee (((h : ℝ) - h') * ∑ j ∈ S, θ j) =
        ee (((h - h' : ℕ) : ℝ) * ∑ j ∈ S, θ j) := fun S => by
      push_cast [Nat.cast_sub hgt.le]; rfl
    simp only [e]
    exact hc

/-- **The finite Fejér transfer** (proved). -/
theorem fejerTransfer : FejerTransfer := by
  intro I θ H ε δ z hH hδ hε hcoef hbal
  by_contra hcon
  push Not at hcon
  set n := I.card
  set x : Finset ℕ → ℝ := fun S => ∑ j ∈ S, θ j with hx
  have hH' : (0 : ℝ) < H := by exact_mod_cast hH
  -- upper bound: every subset sum is off the arc
  have hup : ∑ S ∈ I.powerset, ‖∑ h ∈ range H, ee (h * (x S - z))‖ ^ 2 ≤
      2 ^ n * (1 / (2 * δ)) ^ 2 := by
    calc _ ≤ ∑ S ∈ I.powerset, (1 / (2 * δ)) ^ 2 :=
          sum_le_sum fun S hS => pow_le_pow_left₀ (norm_nonneg _)
            (dirichlet_bound H _ δ hδ (hcon S hS)) 2
      _ = _ := by rw [sum_const, card_powerset, nsmul_eq_mul]; push_cast; ring
  -- lower bound: expand and use the coefficients
  have hterm : ∀ h ∈ range H, ∀ h' ∈ range H,
      (2 ^ n : ℝ) * (if h = h' then 1 else 0) - 2 ^ n * ε ≤
        ∑ S ∈ I.powerset, Real.cos (2 * Real.pi * (((h : ℝ) - h') * (x S - z))) := by
    intro h hh h' hh'
    by_cases he : h = h'
    · subst he
      simp only [sub_self, zero_mul, mul_zero, Real.cos_zero, sum_const, card_powerset,
        if_true, nsmul_eq_mul, mul_one]
      push_cast
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) n]
    · simp only [he, if_false, mul_zero, zero_sub]
      set d : ℝ := (h : ℝ) - h'
      have hre : ∑ S ∈ I.powerset, Real.cos (2 * Real.pi * (d * (x S - z))) =
          (ee (-(d * z)) * ∑ S ∈ I.powerset, ee (d * x S)).re := by
        rw [mul_sum, Complex.re_sum]
        refine sum_congr rfl fun S _ => ?_
        rw [← ee_add, re_ee]; congr 1; ring
      rw [hre]
      have hc := coef_signed I θ H ε hcoef h h' (mem_range.1 hh) (mem_range.1 hh') he
      have hb := Complex.abs_re_le_norm (ee (-(d * z)) * ∑ S ∈ I.powerset, ee (d * x S))
      rw [norm_mul, norm_ee, one_mul] at hb
      have := neg_abs_le (ee (-(d * z)) * ∑ S ∈ I.powerset, ee (d * x S)).re
      linarith
  have hlow : (2 ^ n : ℝ) * H - 2 ^ n * (H * H * ε) ≤
      ∑ S ∈ I.powerset, ‖∑ h ∈ range H, ee (h * (x S - z))‖ ^ 2 := by
    simp only [norm_sq_sum]
    rw [sum_comm]
    calc (2 ^ n : ℝ) * H - 2 ^ n * (H * H * ε) =
          ∑ h ∈ range H, ∑ h' ∈ range H, ((2 ^ n : ℝ) * (if h = h' then 1 else 0) - 2 ^ n * ε) := by
          have inner : ∀ h ∈ range H, ∑ h' ∈ range H,
              ((2 ^ n : ℝ) * (if h = h' then 1 else 0) - 2 ^ n * ε) = 2 ^ n - H * (2 ^ n * ε) := by
            intro h hh
            rw [sum_sub_distrib, ← mul_sum, sum_ite_eq (range H) h (fun _ => (1 : ℝ)), if_pos hh,
              sum_const, card_range, nsmul_eq_mul, mul_one]
          rw [sum_congr rfl inner, sum_const, card_range, nsmul_eq_mul]
          ring
      _ ≤ ∑ h ∈ range H, ∑ h' ∈ range H, ∑ S ∈ I.powerset,
            Real.cos (2 * Real.pi * (((h : ℝ) - h') * (x S - z))) :=
          sum_le_sum fun h hh => sum_le_sum fun h' hh' => hterm h hh h' hh'
      _ = _ := by
          refine sum_congr rfl fun h _ => ?_
          rw [sum_comm]
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have key : (H : ℝ) - H * H * ε ≤ (1 / (2 * δ)) ^ 2 := by
    have := hlow.trans hup
    nlinarith
  have hb2 : 1 / (4 * H * δ ^ 2) = (1 / (2 * δ)) ^ 2 / H := by field_simp; ring
  rw [hb2] at hbal
  have h3 : (1 / (2 * δ)) ^ 2 / H < 1 - 2 * H * ε := by linarith
  rw [div_lt_iff₀ hH'] at h3
  nlinarith [mul_nonneg (mul_nonneg hH'.le hH'.le) hε]

/-- **Effective witness, unconditional.** -/
theorem witness_effective (P H B C t : ℕ) (δ z : ℝ) (hP : 0 < P) (hH : 0 < H) (hδ : 0 < δ)
    (hC : P * (H + P) ≤ 2 * 4 ^ C)
    (hbal : 2 * H * (15 / 16 : ℝ) ^ t + 1 / (4 * H * δ ^ 2) < 1) :
    ∃ S ∈ (Ico B (blk B C t)).powerset,
      dn (∑ j ∈ S, ((4 ^ j : ℕ) : ℝ) / (P * √2) - z) < δ :=
  witness_of_fejer fejerTransfer P H B C t δ z hP hH hδ hC hbal

end NormalNumbers.SqrtTwoRoutes.EscapeBlocks
