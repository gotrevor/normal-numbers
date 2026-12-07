/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RidoutFewCycle
import NormalNumbers.SqrtTwoRoutes.PellReturnGap

/-!
# The Pell gap: near-misses of rate two for `√2` become norm equations

Read `../../../MAZE.md` (row "Sqrt2 window: ... 14 specified multiples").
Rate two (`PeriodicBlocks.block_bound`) says a
`p`-periodic digit block of `√2` starting at `s` has length `≤ s + O(p)`.  A **near-miss** is a
block of length close to that bound.  This file owns three elementary steps of the gap principle
that separates `√2` from the Kempner number (whose near-misses sit at every `s = 2^j`):

* **`near_miss_norm`** (near-miss to norm): a block of `√2` on `[s, s + p + k)` gives an integer
  `X` with `D = X² - 2 Y² ≠ 0` and `|D| 2^k < 4 Y`, where `Y = (2^p - 1) 2^s`, and
  `|X - Y √2| < 2^-k`.  So a block of length `≥ s - C` has `|D| < 4 (2^p - 1) 2^C`: a bounded
  norm.
* **`color_unit`**, **`color_step`** (fixed color): two solutions of `X² - 2 Y² = D` with
  `X₁ ≡ X₂`, `Y₁ ≡ Y₂` modulo `D` give integers `a, b` with `a² - 2 b² = 1`,
  `X₂ = a X₁ + 2 b Y₁` and `Y₂ = b X₁ + a Y₁`.
* **`same_color_step`**: if both points are within `1` of the line `X = Y √2` and `Y₁ < Y₂`, the
  quotient is positive, hence a positive power `(3 + 2√2)^n` (`PellReturnGap.fundamental`).
* **`gap_principle`** (odd norm, one color): for one period `p`, two near points at starts
  `1 ≤ s₁ < s₂` with the same odd norm and color have `2^(s₁-1) ≤ s₂ - s₁`, via
  `PellReturnGap.exponent_gap` (`Y₂ / Y₁ = 2^(s₂ - s₁)` exactly, so no logarithmic constant).

* **`near_miss_count`**, **`block_count`** (all classes): with colors `(D, X mod D, Y mod D)`,
  `gap_principle` makes the class map injective on any start interval `[S, S + 2^(S-1))`, so at
  most `(2B + 1) B²` odd-norm near-miss starts (tail length `k ≥ s - C`) lie there,
  `B = 4 (2^p - 1) 2^C` (`norm_lt` bounds the norm), independent of `S`.

Scope: fixed `p` and `C`.  A finite union of sparse classes can still hold nearby
starts of different colors; the counting bound is what survives the union.  Even norms (reduce
by `2^h`, `h = v₂(X)`) are not done here.  Starts of periodic digit blocks are
not window starts `N`; no saving for windows is claimed.  The Kempner
number fails the principle (its near-misses sit at `s = 2^j`, `probes/gap_principle.py`).
-/

namespace NormalNumbers.SqrtTwoRoutes.PellGap

open PeriodicBlocks

/-- **Near-miss to norm.** -/
theorem near_miss_norm {p s k : ℕ} (hp : 1 ≤ p) (hb : PerBlock (Real.sqrt 2) p s (s + p + k)) :
    ∃ X : ℤ, |(X : ℝ) - ((2 ^ p - 1) * 2 ^ s : ℕ) * Real.sqrt 2| < (1 / 2) ^ k ∧
      X ^ 2 - 2 * (((2 ^ p - 1) * 2 ^ s : ℕ) : ℤ) ^ 2 ≠ 0 ∧
      (|X ^ 2 - 2 * (((2 ^ p - 1) * 2 ^ s : ℕ) : ℤ) ^ 2| : ℝ) * 2 ^ k <
        4 * (((2 ^ p - 1) * 2 ^ s : ℕ) : ℝ) := by
  obtain ⟨Z, hZ⟩ := RidoutFewCycle.block_close hb
  set Y : ℕ := (2 ^ p - 1) * 2 ^ s with hY
  have h2s : (0 : ℝ) < 2 ^ s := by positivity
  have hYR : (Y : ℝ) = ((2 ^ p - 1 : ℕ) : ℝ) * 2 ^ s := by rw [hY]; push_cast; ring
  have hY1 : (1 : ℝ) ≤ Y := by
    have : 1 ≤ Y := Nat.one_le_iff_ne_zero.2 (by
      rw [hY]; exact Nat.mul_ne_zero (by have := Nat.one_lt_two_pow (n := p) (by omega); omega)
        (by positivity))
    exact_mod_cast this
  have hclose : |(Z : ℝ) - Y * Real.sqrt 2| < (1 / 2) ^ k := by
    have hid : (Z : ℝ) - Y * Real.sqrt 2 =
        -(2 ^ s * (((2 ^ p - 1 : ℕ) : ℝ) * Real.sqrt 2 - Z / 2 ^ s)) := by
      rw [hYR]; field_simp; ring
    rw [hid, abs_neg, abs_mul, abs_of_pos h2s]; exact hZ
  refine ⟨Z, hclose, ?_, ?_⟩
  · intro h0
    have hq : ((Z : ℝ)) ^ 2 = 2 * (Y : ℝ) ^ 2 := by
      have : ((Z ^ 2 - 2 * (Y : ℤ) ^ 2 : ℤ) : ℝ) = 0 := by rw [h0]; simp
      push_cast at this; linarith
    have hYpos : (0 : ℝ) < Y := by linarith
    have hs : Real.sqrt 2 = |(Z : ℝ)| / Y := by
      rw [eq_div_iff hYpos.ne', ← Real.sqrt_sq (abs_nonneg (Z : ℝ)), sq_abs, hq,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq hYpos.le]
    exact irrational_sqrt_two (by
      rw [hs]; exact ⟨(|Z| : ℚ) / Y, by push_cast; rfl⟩)
  · have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    have hs3 : Real.sqrt 2 < 3 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hD : ((Z ^ 2 - 2 * (Y : ℤ) ^ 2 : ℤ) : ℝ) =
        ((Z : ℝ) - Y * Real.sqrt 2) * ((Z : ℝ) + Y * Real.sqrt 2) := by
      push_cast; linear_combination ((Y : ℝ) ^ 2) * hs2
    have hk : (0 : ℝ) < 2 ^ k := by positivity
    have hhalf : (1 / 2 : ℝ) ^ k * 2 ^ k = 1 := by
      rw [← mul_pow]; norm_num
    have hsum : |(Z : ℝ) + Y * Real.sqrt 2| < 4 * Y / 1 := by
      have h1 : |(Z : ℝ) + Y * Real.sqrt 2| ≤
          |(Z : ℝ) - Y * Real.sqrt 2| + 2 * (Y * Real.sqrt 2) := by
        calc |(Z : ℝ) + Y * Real.sqrt 2|
            = |((Z : ℝ) - Y * Real.sqrt 2) + 2 * (Y * Real.sqrt 2)| := by ring_nf
          _ ≤ _ := by
              refine (abs_add_le _ _).trans ?_
              rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * ((Y : ℝ) * Real.sqrt 2))]
      have h2 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have h3 : Y * Real.sqrt 2 < Y * (3 / 2) := mul_lt_mul_of_pos_left hs3 (by linarith)
      rw [div_one]; nlinarith
    have hprod : |((Z : ℝ) - Y * Real.sqrt 2) * ((Z : ℝ) + Y * Real.sqrt 2)| * 2 ^ k <
        4 * Y := by
      rw [abs_mul]
      have ha := hclose
      have hb0 : 0 ≤ |(Z : ℝ) + Y * Real.sqrt 2| := abs_nonneg _
      calc |(Z : ℝ) - Y * Real.sqrt 2| * |(Z : ℝ) + Y * Real.sqrt 2| * 2 ^ k
          ≤ (1 / 2) ^ k * |(Z : ℝ) + Y * Real.sqrt 2| * 2 ^ k := by gcongr
        _ = |(Z : ℝ) + Y * Real.sqrt 2| := by
            rw [mul_comm ((1 / 2 : ℝ) ^ k), mul_assoc, hhalf, mul_one]
        _ < 4 * Y := by simpa using hsum
    have hcast : (|Z ^ 2 - 2 * (Y : ℤ) ^ 2| : ℝ) =
        |((Z : ℝ) - Y * Real.sqrt 2) * ((Z : ℝ) + Y * Real.sqrt 2)| := by
      rw [← hD]; push_cast; rfl
    rw [hcast]; exact hprod

/-- **Fixed color**: equal residues modulo the norm give an integral norm-one quotient. -/
theorem color_unit {X₁ Y₁ X₂ Y₂ D : ℤ} (hD : D ≠ 0) (h₁ : X₁ ^ 2 - 2 * Y₁ ^ 2 = D)
    (h₂ : X₂ ^ 2 - 2 * Y₂ ^ 2 = D) (hx : X₁ ≡ X₂ [ZMOD D]) (hy : Y₁ ≡ Y₂ [ZMOD D]) :
    ∃ a b : ℤ, D * a = X₁ * X₂ - 2 * Y₁ * Y₂ ∧ D * b = X₁ * Y₂ - X₂ * Y₁ ∧
      a ^ 2 - 2 * b ^ 2 = 1 := by
  have hA : D ∣ X₁ * X₂ - 2 * Y₁ * Y₂ := by
    have : X₁ * X₂ - 2 * Y₁ * Y₂ ≡ X₁ * X₁ - 2 * Y₁ * Y₁ [ZMOD D] :=
      ((Int.ModEq.refl X₁).mul hx.symm).sub ((Int.ModEq.refl (2 * Y₁)).mul hy.symm)
    rw [show X₁ * X₁ - 2 * Y₁ * Y₁ = D by rw [← h₁]; ring] at this
    have h3 := dvd_sub (dvd_refl D) (Int.ModEq.dvd this)
    simpa using h3
  have hB : D ∣ X₁ * Y₂ - X₂ * Y₁ := by
    have : X₁ * Y₂ - X₂ * Y₁ ≡ X₁ * Y₁ - X₁ * Y₁ [ZMOD D] :=
      ((Int.ModEq.refl X₁).mul hy.symm).sub (hx.symm.mul (Int.ModEq.refl Y₁))
    rw [sub_self] at this
    simpa using (Int.ModEq.dvd this.symm)
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  refine ⟨a, b, ha.symm, hb.symm, ?_⟩
  have hn : (X₁ * X₂ - 2 * Y₁ * Y₂) ^ 2 - 2 * (X₁ * Y₂ - X₂ * Y₁) ^ 2 = D ^ 2 := by
    linear_combination (X₂ ^ 2 - 2 * Y₂ ^ 2) * h₁ + D * h₂
  rw [ha, hb] at hn
  have hD2 : D ^ 2 ≠ 0 := pow_ne_zero 2 hD
  have : D ^ 2 * (a ^ 2 - 2 * b ^ 2) = D ^ 2 * 1 := by linear_combination hn
  exact mul_left_cancel₀ hD2 this

/-- **The quotient acts as the unit**: `X₂ = a X₁ + 2 b Y₁`, `Y₂ = b X₁ + a Y₁`. -/
theorem color_step {X₁ Y₁ X₂ Y₂ D a b : ℤ} (hD : D ≠ 0) (h₁ : X₁ ^ 2 - 2 * Y₁ ^ 2 = D)
    (ha : D * a = X₁ * X₂ - 2 * Y₁ * Y₂) (hb : D * b = X₁ * Y₂ - X₂ * Y₁) :
    X₂ = a * X₁ + 2 * b * Y₁ ∧ Y₂ = b * X₁ + a * Y₁ := by
  constructor
  · apply mul_left_cancel₀ hD
    linear_combination (-X₁) * ha + (-2 * Y₁) * hb + (-X₂) * h₁
  · apply mul_left_cancel₀ hD
    linear_combination (-Y₁) * ha + (-X₁) * hb + (-Y₂) * h₁

/-- **Same color, later start**: the quotient is a positive power of `3 + 2√2`. -/
theorem same_color_step {X₁ Y₁ X₂ Y₂ D : ℤ} (hD : D ≠ 0) (h₁ : X₁ ^ 2 - 2 * Y₁ ^ 2 = D)
    (h₂ : X₂ ^ 2 - 2 * Y₂ ^ 2 = D) (hx : X₁ ≡ X₂ [ZMOD D]) (hy : Y₁ ≡ Y₂ [ZMOD D])
    (c₁ : |(X₁ : ℝ) - Y₁ * Real.sqrt 2| < 1) (c₂ : |(X₂ : ℝ) - Y₂ * Real.sqrt 2| < 1)
    (hY₁ : 0 < Y₁) (hlt : Y₁ < Y₂) :
    ∃ n : ℕ, 0 < n ∧ Y₂ = (PellReturnGap.unit ^ n).y * X₁ + (PellReturnGap.unit ^ n).x * Y₁ := by
  obtain ⟨a, b, ha, hb, hab⟩ := color_unit hD h₁ h₂ hx hy
  obtain ⟨hX₂, hY₂⟩ := color_step hD h₁ ha hb
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs1 : (7 / 5 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hY₁R : (1 : ℝ) ≤ Y₁ := by exact_mod_cast hY₁
  have hltR : (Y₁ : ℝ) + 1 ≤ Y₂ := by exact_mod_cast hlt
  set v : ℝ := a + b * Real.sqrt 2
  set w : ℝ := a - b * Real.sqrt 2
  have hvw : v * w = 1 := by
    have : ((a ^ 2 - 2 * b ^ 2 : ℤ) : ℝ) = 1 := by rw [hab]; simp
    push_cast at this
    simp only [v, w]; linear_combination this - (b : ℝ) ^ 2 * hs2
  set P₁ : ℝ := X₁ + Y₁ * Real.sqrt 2
  set P₂ : ℝ := X₂ + Y₂ * Real.sqrt 2
  have hP : P₂ = v * P₁ := by
    have hX₂R : (X₂ : ℝ) = a * X₁ + 2 * b * Y₁ := by exact_mod_cast hX₂
    have hY₂R : (Y₂ : ℝ) = b * X₁ + a * Y₁ := by exact_mod_cast hY₂
    simp only [P₁, P₂, v]; rw [hX₂R, hY₂R]; linear_combination (-(b : ℝ) * Y₁) * hs2
  have l₁ := abs_lt.1 c₁
  have l₂ := abs_lt.1 c₂
  have hP₁ : 0 < P₁ := by simp only [P₁]; nlinarith
  have hP₁₂ : P₁ < P₂ := by simp only [P₁, P₂]; nlinarith
  have hv : 1 < v := by
    by_contra h
    push Not at h
    have : P₂ ≤ P₁ := by rw [hP]; nlinarith
    linarith
  have hw0 : 0 < w := by
    by_contra h
    push Not at h
    nlinarith
  have hw1 : w < 1 := by nlinarith
  have hapos : (0 : ℝ) < a := by
    have : (a : ℝ) = (v + w) / 2 := by simp only [v, w]; ring
    linarith
  have hbpos : (0 : ℝ) < b := by
    have : (b : ℝ) * Real.sqrt 2 = (v - w) / 2 := by simp only [v, w]; ring
    have : 0 < (b : ℝ) * Real.sqrt 2 := by linarith
    by_contra h
    push Not at h
    nlinarith
  have ha0 : 0 < a := by exact_mod_cast hapos
  have hb0 : 0 ≤ b := by
    have : (0 : ℝ) ≤ b := hbpos.le
    exact_mod_cast this
  let u : Pell.Solution₁ 2 := Pell.Solution₁.mk a b (by linear_combination hab)
  obtain ⟨n, hn⟩ := PellReturnGap.fundamental.eq_pow_of_nonneg (a := u) ha0 hb0
  have hx' : (PellReturnGap.unit ^ n).x = a := by rw [← hn]; rfl
  have hy' : (PellReturnGap.unit ^ n).y = b := by rw [← hn]; rfl
  refine ⟨n, ?_, by rw [hx', hy', hY₂]⟩
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0
    simp at hy' hx'
    rw [← hx', ← hy'] at hY₂
    omega
  · exact h0

/-- **The gap principle (odd norm, one color)**: two rate-two near-points of one period with the
same odd norm and the same color modulo it, at starts `1 ≤ s₁ < s₂`, have `2^(s₁-1) ≤ s₂ - s₁`. -/
theorem gap_principle {X₁ X₂ D : ℤ} {p s₁ s₂ : ℕ} (hp : 1 ≤ p) (hs : s₁ < s₂) (hs₁ : 1 ≤ s₁)
    (hDo : Odd D)
    (h₁ : X₁ ^ 2 - 2 * (((2 ^ p - 1) * 2 ^ s₁ : ℕ) : ℤ) ^ 2 = D)
    (h₂ : X₂ ^ 2 - 2 * (((2 ^ p - 1) * 2 ^ s₂ : ℕ) : ℤ) ^ 2 = D)
    (hx : X₁ ≡ X₂ [ZMOD D])
    (hy : (((2 ^ p - 1) * 2 ^ s₁ : ℕ) : ℤ) ≡ (((2 ^ p - 1) * 2 ^ s₂ : ℕ) : ℤ) [ZMOD D])
    (c₁ : |(X₁ : ℝ) - ((2 ^ p - 1) * 2 ^ s₁ : ℕ) * Real.sqrt 2| < 1)
    (c₂ : |(X₂ : ℝ) - ((2 ^ p - 1) * 2 ^ s₂ : ℕ) * Real.sqrt 2| < 1) :
    2 ^ (s₁ - 1) ≤ s₂ - s₁ := by
  set Y₁ : ℕ := (2 ^ p - 1) * 2 ^ s₁ with hY₁
  set Y₂ : ℕ := (2 ^ p - 1) * 2 ^ s₂ with hY₂
  have hu : 1 ≤ 2 ^ p - 1 := by have := Nat.one_lt_two_pow (n := p) (by omega); omega
  have hY₁pos : 0 < Y₁ := by rw [hY₁]; positivity
  have hY₂eq : Y₂ = 2 ^ (s₂ - s₁) * Y₁ := by
    have e : 2 ^ s₂ = 2 ^ s₁ * 2 ^ (s₂ - s₁) := by rw [← pow_add]; congr 1; omega
    rw [hY₂, hY₁, e]; ring
  have hlt : Y₁ < Y₂ := by
    rw [hY₂eq]
    have : 2 ≤ 2 ^ (s₂ - s₁) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (s₂ - s₁) := Nat.pow_le_pow_right (by norm_num) (by omega)
    nlinarith
  have hD0 : D ≠ 0 := by rintro rfl; exact absurd hDo (by decide)
  obtain ⟨n, hn, hstep⟩ := same_color_step hD0 h₁ h₂ hx hy c₁ c₂ (by exact_mod_cast hY₁pos)
    (by exact_mod_cast hlt)
  have hoddX : Odd X₁ := by
    by_contra hev
    rw [Int.not_odd_iff_even] at hev
    obtain ⟨k, hk⟩ := hev
    have : Even D := ⟨2 * k ^ 2 - (Y₁ : ℤ) ^ 2, by rw [← h₁, hk]; ring⟩
    exact (Int.not_even_iff_odd.2 hDo) this
  have hX₀ : 0 ≤ X₁ := by
    have l := (abs_lt.1 c₁).1
    have hs1 : (7 / 5 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hYR : (1 : ℝ) ≤ Y₁ := by exact_mod_cast hY₁pos
    have : (0 : ℝ) < X₁ := by nlinarith
    exact_mod_cast this.le
  have hstart : (2 : ℤ) ^ (s₁ - 1 + 1) ∣ (Y₁ : ℤ) := by
    rw [show s₁ - 1 + 1 = s₁ by omega, hY₁]; push_cast; exact dvd_mul_left _ _
  have hstep' : (2 : ℤ) ^ (s₂ - s₁) * (Y₁ : ℤ) =
      (PellReturnGap.unit ^ n).y * X₁ + (PellReturnGap.unit ^ n).x * (Y₁ : ℤ) := by
    rw [← hstep, hY₂eq]; push_cast; ring
  exact PellReturnGap.exponent_gap hn hoddX hX₀ (by exact_mod_cast hY₁pos) hstart hstep'

/-- **Counting over all classes**: in a start interval `[S, S + 2^(S-1))`, rate-two near points
of one period with odd norms `|D| < B` number at most `(2B + 1) B²`, whatever their colors. -/
theorem near_miss_count {p S B : ℕ} (hp : 1 ≤ p) (hS : 1 ≤ S) (T : Finset ℕ)
    (hT : ∀ s ∈ T, S ≤ s ∧ s < S + 2 ^ (S - 1)) (X : ℕ → ℤ)
    (c : ∀ s ∈ T, |(X s : ℝ) - ((2 ^ p - 1) * 2 ^ s : ℕ) * Real.sqrt 2| < 1)
    (hodd : ∀ s ∈ T, Odd (X s ^ 2 - 2 * (((2 ^ p - 1) * 2 ^ s : ℕ) : ℤ) ^ 2))
    (hB : ∀ s ∈ T, |X s ^ 2 - 2 * (((2 ^ p - 1) * 2 ^ s : ℕ) : ℤ) ^ 2| < (B : ℤ)) :
    T.card ≤ (2 * B + 1) * B * B := by
  classical
  let Y : ℕ → ℤ := fun s => (((2 ^ p - 1) * 2 ^ s : ℕ) : ℤ)
  let D : ℕ → ℤ := fun s => X s ^ 2 - 2 * Y s ^ 2
  let f : ℕ → ℤ × ℤ × ℤ := fun s => (D s, X s % D s, Y s % D s)
  let box : Finset (ℤ × ℤ × ℤ) :=
    Finset.Icc (-(B : ℤ)) B ×ˢ Finset.Ico 0 (B : ℤ) ×ˢ Finset.Ico 0 (B : ℤ)
  have hD0 : ∀ s ∈ T, D s ≠ 0 := fun s hs h => by
    have := hodd s hs; simp only [D, Y] at h; rw [h] at this; exact absurd this (by decide)
  have maps : ∀ s ∈ T, f s ∈ box := by
    intro s hs
    have hb := hB s hs
    have hd := hD0 s hs
    have hb' : ((D s).natAbs : ℤ) < B := by rw [Int.natCast_natAbs]; exact hb
    simp only [box, f, Finset.mem_product, Finset.mem_Icc, Finset.mem_Ico]
    refine ⟨⟨by linarith [neg_abs_le (D s)], by linarith [le_abs_self (D s)]⟩,
      ⟨Int.emod_nonneg _ hd, lt_trans (Int.emod_lt _ hd) hb'⟩,
      ⟨Int.emod_nonneg _ hd, lt_trans (Int.emod_lt _ hd) hb'⟩⟩
  have inj : Set.InjOn f T := by
    intro s₁ h₁ s₂ h₂ he
    simp only [f, Prod.mk.injEq] at he
    obtain ⟨eD, eX, eY⟩ := he
    by_contra hne
    have key : ∀ a ∈ T, ∀ b ∈ T, a < b → D a = D b → X a % D a = X b % D b →
        Y a % D a = Y b % D b → False := by
      intro a ha b hb hab eD' eX' eY'
      have hDo := hodd a ha
      have g := gap_principle (X₁ := X a) (X₂ := X b) (D := D a) hp hab
        (le_trans hS (hT a ha).1) hDo rfl eD'.symm (by show X a % D a = X b % D a; rw [eX', eD'])
        (by show Y a % D a = Y b % D a; rw [eY', eD']) (c a ha) (c b hb)
      have h1 := hT a ha
      have h2 := hT b hb
      have : 2 ^ (S - 1) ≤ 2 ^ (a - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact key s₁ h₁ s₂ h₂ hlt eD eX eY
    · exact key s₂ h₂ s₁ h₁ hlt eD.symm eX.symm eY.symm
  have hcard := Finset.card_le_card_of_injOn f maps inj
  have hbox : box.card = (2 * B + 1) * B * B := by
    simp only [box, Finset.card_product, Int.card_Icc, Int.card_Ico]
    have : ((B : ℤ) + 1 - -(B : ℤ)).toNat = 2 * B + 1 := by omega
    rw [this, show ((B : ℤ) - 0).toNat = B by omega]; ring
  omega

/-- **Closeness bounds the norm**: `|X - Y √2| < 2^-k` and `Y ≥ 1` give `|X² - 2Y²| 2^k < 4 Y`. -/
theorem norm_lt {X : ℤ} {Y : ℕ} {k : ℕ} (hY : 1 ≤ Y)
    (hc : |(X : ℝ) - Y * Real.sqrt 2| < (1 / 2) ^ k) :
    (|X ^ 2 - 2 * (Y : ℤ) ^ 2| : ℝ) * 2 ^ k < 4 * Y := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hYR : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  have hD : (|X ^ 2 - 2 * (Y : ℤ) ^ 2| : ℝ) =
      |(X : ℝ) - Y * Real.sqrt 2| * |(X : ℝ) + Y * Real.sqrt 2| := by
    rw [← abs_mul]; push_cast; congr 1; linear_combination ((Y : ℝ) ^ 2) * hs2
  have hsum : |(X : ℝ) + Y * Real.sqrt 2| < 4 * Y := by
    have h1 : |(X : ℝ) + Y * Real.sqrt 2| ≤
        |(X : ℝ) - Y * Real.sqrt 2| + |2 * (Y * Real.sqrt 2)| := by
      calc |(X : ℝ) + Y * Real.sqrt 2|
          = |((X : ℝ) - Y * Real.sqrt 2) + 2 * (Y * Real.sqrt 2)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * ((Y : ℝ) * Real.sqrt 2))] at h1
    have h2 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith
  have hhalf : (1 / 2 : ℝ) ^ k * 2 ^ k = 1 := by rw [← mul_pow]; norm_num
  rw [hD]
  calc |(X : ℝ) - Y * Real.sqrt 2| * |(X : ℝ) + Y * Real.sqrt 2| * 2 ^ k
      ≤ (1 / 2) ^ k * |(X : ℝ) + Y * Real.sqrt 2| * 2 ^ k := by gcongr
    _ = |(X : ℝ) + Y * Real.sqrt 2| := by
        rw [mul_comm ((1 / 2 : ℝ) ^ k), mul_assoc, hhalf, mul_one]
    _ < 4 * Y := hsum

/-- **Near-miss events, counted**: fix `p` and `C`; a start `s` is an odd-norm near-miss if some
`X` has `|X - Y √2| < 2^-k` with tail length `k ≥ s - C` (as `near_miss_norm` gives for a block on
`[s, s + p + k)`) and odd norm.  In `[S, S + 2^(S-1))` there are at most `(2B + 1) B²` such
starts, `B = 4 (2^p - 1) 2^C`, whatever their colors. -/
theorem block_count {p C S : ℕ} (hp : 1 ≤ p) (hS : 1 ≤ S) (T : Finset ℕ)
    (hT : ∀ s ∈ T, S ≤ s ∧ s < S + 2 ^ (S - 1))
    (ev : ∀ s ∈ T, ∃ k : ℕ, ∃ X : ℤ, s ≤ k + C ∧
      |(X : ℝ) - ((2 ^ p - 1) * 2 ^ s : ℕ) * Real.sqrt 2| < (1 / 2) ^ k ∧
      Odd (X ^ 2 - 2 * (((2 ^ p - 1) * 2 ^ s : ℕ) : ℤ) ^ 2)) :
    T.card ≤ (2 * (4 * (2 ^ p - 1) * 2 ^ C) + 1) * (4 * (2 ^ p - 1) * 2 ^ C) *
      (4 * (2 ^ p - 1) * 2 ^ C) := by
  classical
  have hu : 1 ≤ 2 ^ p - 1 := by have := Nat.one_lt_two_pow (n := p) (by omega); omega
  choose! k X hk hc ho using ev
  refine near_miss_count hp hS T hT X (fun s hs => (hc s hs).trans_le
    (pow_le_one₀ (by norm_num) (by norm_num))) ho (fun s hs => ?_)
  have hY : 1 ≤ (2 ^ p - 1) * 2 ^ s := Nat.one_le_iff_ne_zero.2 (by positivity)
  have h := norm_lt hY (hc s hs)
  have hpow : (2 : ℝ) ^ s ≤ 2 ^ k s * 2 ^ C := by
    rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (hk s hs)
  have hk0 : (0 : ℝ) < 2 ^ k s := by positivity
  have hlt : (|X s ^ 2 - 2 * (((2 ^ p - 1) * 2 ^ s : ℕ) : ℤ) ^ 2| : ℝ) <
      ((4 * (2 ^ p - 1) * 2 ^ C : ℕ) : ℝ) := by
    have hcast : (((2 ^ p - 1) * 2 ^ s : ℕ) : ℝ) = ((2 ^ p - 1 : ℕ) : ℝ) * 2 ^ s := by
      push_cast; ring
    have hu0 : (0 : ℝ) ≤ ((2 ^ p - 1 : ℕ) : ℝ) := by positivity
    rw [hcast] at h
    have : (|X s ^ 2 - 2 * (((2 ^ p - 1) * 2 ^ s : ℕ) : ℤ) ^ 2| : ℝ) * 2 ^ k s <
        4 * ((2 ^ p - 1 : ℕ) : ℝ) * 2 ^ C * 2 ^ k s := by nlinarith
    have := lt_of_mul_lt_mul_right this hk0.le
    push_cast at this ⊢; linarith
  exact_mod_cast hlt

end NormalNumbers.SqrtTwoRoutes.PellGap
