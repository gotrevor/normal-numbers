/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.QuadHeight
import NormalNumbers.SqrtTwoRoutes.QuadTail

/-!
# A height-uniform family: the first `11` of `(2^L - √(4^L - 4)) / 2` is exactly at `9L - 4`

Read `../../../MAZE.md` (row "Universal quadratic first-hit (tail height)").

For `L ≥ 3` and `q = 2^L`, the smaller root `x` of `x² - q x + 1`
is `x = (q - √(q² - 4)) / 2 = Σ Cₖ q^(-2k-1)` (Catalan numbers).  Its first `11` starts exactly at
position `9L - 4` (`catalan_first`), so every uniform first-hit bound satisfies
`f (2^L) ≥ 9L - 4` (`firstHitBound_ge`): in a bound `f H ≤ A log₂ H + B`, the slope `A` is at
least `9`.

**Certificate: one polynomial identity.**  With `S = q⁸ + q⁶ + 2q⁴ + 5q² + 14`, `⌊q⁹ x⌋ = S`
(`floor_eq`), because `S² - q¹⁰ S + q¹⁸ = 42q⁸ + 48q⁶ + 81q⁴ + 140q² + 196 > 0` and
`(S+1)² - q¹⁰ (S+1) + q¹⁸ < 0` for `q ≥ 8`.  The first `9L` bits of `x` are therefore the bits of
`S`: the blocks `1, 1, 10, 101, 1110` at stride `2L`, which do not touch for `L ≥ 3`
(`testBit_S`).  The only adjacent ones are bits `1, 2, 3` of `14`.

Scope: a first event at a chosen scale, in a different number for each scale.  It says nothing
about recurrence for a fixed member, and it is a lower bound on `f`, not an upper one.
-/

namespace NormalNumbers.SqrtTwoRoutes.QuadCatalan

open NormalNumbers QuadHeight QuadTail

/-- The integer `⌊q⁹ x⌋`, `q = 2^L`. -/
def S (L : ℕ) : ℕ := (2 ^ L) ^ 8 + (2 ^ L) ^ 6 + 2 * (2 ^ L) ^ 4 + 5 * (2 ^ L) ^ 2 + 14

/-! ## Bits of `S` -/

theorem S_blocks (L : ℕ) :
    S L = 2 ^ (2 * L) * (2 ^ (2 * L) * (2 ^ (2 * L) * (2 ^ (2 * L) * 1 + 1) + 2) + 5) + 14 := by
  have h : (2 : ℕ) ^ (2 * L) = (2 ^ L) ^ 2 := by rw [← pow_mul, mul_comm]
  rw [h, S]; ring

/-- Bits of a constant below `16`, as arithmetic. -/
theorem testBit_small (c i : ℕ) (hc : c < 16) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ i, P i → i < 4) (h4 : ∀ i < 4, c.testBit i = decide (P i)) :
    c.testBit i = true ↔ P i := by
  rcases lt_or_ge i 4 with h | h
  · rw [h4 i h]; simp
  · have : c < 2 ^ i := lt_of_lt_of_le hc (by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) h)
    rw [Nat.testBit_eq_false_of_lt this]
    exact ⟨fun h' => absurd h' (by simp), fun hp => absurd (hP i hp) (by omega)⟩

theorem tb14 (i : ℕ) : (14 : ℕ).testBit i = true ↔ i = 1 ∨ i = 2 ∨ i = 3 :=
  testBit_small 14 i (by norm_num) (fun i => i = 1 ∨ i = 2 ∨ i = 3) (by intro i hi; omega)
    (by intro i hi; interval_cases i <;> decide)

theorem tb5 (i : ℕ) : (5 : ℕ).testBit i = true ↔ i = 0 ∨ i = 2 :=
  testBit_small 5 i (by norm_num) (fun i => i = 0 ∨ i = 2) (by intro i hi; omega)
    (by intro i hi; interval_cases i <;> decide)

theorem tb2 (i : ℕ) : (2 : ℕ).testBit i = true ↔ i = 1 :=
  testBit_small 2 i (by norm_num) (fun i => i = 1) (by intro i hi; omega)
    (by intro i hi; interval_cases i <;> decide)

theorem tb1 (i : ℕ) : (1 : ℕ).testBit i = true ↔ i = 0 :=
  testBit_small 1 i (by norm_num) (fun i => i = 0) (by intro i hi; omega)
    (by intro i hi; interval_cases i <;> decide)

/-- **The bits of `S`** (`L ≥ 3`, so `2L ≥ 6` and the blocks are disjoint). -/
theorem testBit_S (L : ℕ) (hL : 3 ≤ L) (j : ℕ) :
    (S L).testBit j = true ↔
      j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 2 * L ∨ j = 2 * L + 2 ∨ j = 4 * L + 1 ∨ j = 6 * L ∨
        j = 8 * L := by
  have hk : 16 ≤ 2 ^ (2 * L) :=
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (2 * L) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [S_blocks, Nat.testBit_two_pow_mul_add _ (by omega)]
  split_ifs with h1
  · rw [tb14]; omega
  rw [Nat.testBit_two_pow_mul_add _ (by omega)]
  split_ifs with h2
  · rw [tb5]; omega
  rw [Nat.testBit_two_pow_mul_add _ (by omega)]
  split_ifs with h3
  · rw [tb2]; omega
  rw [Nat.testBit_two_pow_mul_add _ (by omega)]
  split_ifs with h4
  · rw [tb1]; omega
  · rw [tb1]; omega

/-- `11` in a bit string: `(m / 2^j) % 4 = 3` iff bits `j` and `j+1` are set. -/
theorem div_mod_four (m j : ℕ) :
    m / 2 ^ j % 4 = 3 ↔ m.testBit j = true ∧ m.testBit (j + 1) = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, pow_succ,
    ← Nat.div_div_eq_div_mul]
  simp only [decide_eq_true_eq]
  omega

/-! ## The floor identity -/

/-- The family member. -/
noncomputable def x (L : ℕ) : ℝ := ((2 : ℝ) ^ L - Real.sqrt (((2 : ℝ) ^ L) ^ 2 - 4)) / 2

theorem poly_pos (u : ℝ) (hu : 64 ≤ u) :
    0 < u ^ 5 - 44 * u ^ 4 - 50 * u ^ 3 - 85 * u ^ 2 - 150 * u - 225 := by
  have h0 : 0 ≤ u := by linarith
  have a1 : 64 * u ^ 4 ≤ u ^ 5 := by nlinarith [pow_nonneg h0 4]
  have a2 : 64 * u ^ 3 ≤ u ^ 4 := by nlinarith [pow_nonneg h0 3]
  have a3 : 64 * u ^ 2 ≤ u ^ 3 := by nlinarith [pow_nonneg h0 2]
  have a4 : 64 * u ≤ u ^ 2 := by nlinarith
  nlinarith

theorem floor_eq (L : ℕ) (hL : 3 ≤ L) : ⌊(2 : ℝ) ^ (9 * L) * x L⌋ = S L := by
  set q : ℝ := 2 ^ L with hq
  have hq8 : 8 ≤ q := by
    rw [hq]; calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ L := pow_le_pow_right₀ (by norm_num) hL
  set r := Real.sqrt (q ^ 2 - 4) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = q ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
  have hQ : (2 : ℝ) ^ (9 * L) = q ^ 9 := by rw [hq, ← pow_mul, mul_comm]
  have hS : ((S L : ℤ) : ℝ) = q ^ 8 + q ^ 6 + 2 * q ^ 4 + 5 * q ^ 2 + 14 := by
    rw [S, hq]; push_cast; ring
  set s : ℝ := q ^ 8 + q ^ 6 + 2 * q ^ 4 + 5 * q ^ 2 + 14 with hs
  have hu := poly_pos (q ^ 2) (by nlinarith)
  have hq9 : 0 < q ^ 9 := by positivity
  rw [Int.floor_eq_iff, hS, hQ, x, ← hq, ← hr]
  -- `A = q¹⁰ - 2s ≥ 0` and `A - 2 > 0`
  have hA : 0 < q ^ 10 - 2 * s - 2 := by rw [hs]; nlinarith
  have hR : (q ^ 10 - 2 * s) ^ 2 - (r * q ^ 9) ^ 2
      = 4 * (42 * q ^ 8 + 48 * q ^ 6 + 81 * q ^ 4 + 140 * q ^ 2 + 196) := by
    rw [mul_pow, hr2, hs]; ring
  have hR' : (r * q ^ 9) ^ 2 - (q ^ 10 - 2 * s - 2) ^ 2
      = 4 * ((q ^ 2) ^ 5 - 44 * (q ^ 2) ^ 4 - 50 * (q ^ 2) ^ 3 - 85 * (q ^ 2) ^ 2
          - 150 * q ^ 2 - 225) := by
    rw [mul_pow, hr2, hs]; ring
  have hrq : 0 ≤ r * q ^ 9 := by positivity
  constructor
  · -- `s ≤ q⁹ (q - r) / 2`, i.e. `r q⁹ ≤ q¹⁰ - 2s`
    have : r * q ^ 9 ≤ q ^ 10 - 2 * s := by
      by_contra hc
      push Not at hc
      have hA0 : 0 ≤ q ^ 10 - 2 * s := by linarith
      nlinarith [mul_lt_mul'' hc hc hA0 hA0, pow_pos (show (0 : ℝ) < q by linarith) 2]
    nlinarith
  · -- `q⁹ (q - r) / 2 < s + 1`, i.e. `q¹⁰ - 2s - 2 < r q⁹`
    have : q ^ 10 - 2 * s - 2 < r * q ^ 9 := by
      by_contra hc
      push Not at hc
      nlinarith [mul_le_mul hc hc hrq (by linarith)]
    nlinarith

/-! ## The first `9L` digits, and the first `11` -/

/-- Prefixes of length `≤ 9L` are read off `S`. -/
theorem floor_prefix (L : ℕ) (hL : 3 ≤ L) (n : ℕ) (hn : n + 2 ≤ 9 * L) :
    ⌊(2 : ℝ) ^ (n + 2) * x L⌋ = ((S L / 2 ^ (9 * L - (n + 2)) : ℕ) : ℤ) := by
  have e : (2 : ℝ) ^ (n + 2) * x L
      = (2 ^ (9 * L) * x L) / ((2 ^ (9 * L - (n + 2)) : ℕ) : ℝ) := by
    have h : (2 : ℝ) ^ (9 * L) = 2 ^ (n + 2) * 2 ^ (9 * L - (n + 2)) := by
      rw [← pow_add]; congr 1; omega
    rw [h]; push_cast; field_simp
  rw [e, Int.floor_div_natCast, floor_eq L hL, Int.natCast_div]

theorem occurs_iff_bits (L : ℕ) (hL : 3 ≤ L) (n : ℕ) (hn : n + 2 ≤ 9 * L) :
    OccursAt 2 (x L) [1, 1] n ↔
      (S L).testBit (9 * L - (n + 2)) = true ∧ (S L).testBit (9 * L - (n + 2) + 1) = true := by
  rw [occurs_iff_floor, floor_prefix L hL n hn, ← div_mod_four]
  omega

theorem sqrt_irrational (L : ℕ) (hL : 3 ≤ L) : Irrational (Real.sqrt (((2 : ℝ) ^ L) ^ 2 - 4)) := by
  set p : ℕ := 2 ^ L with hp
  have hp8 : 8 ≤ p := by
    rw [hp]; calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hL
  have h4 : 4 ≤ p ^ 2 := by nlinarith
  have hD : ¬ IsSquare (p ^ 2 - 4) := by
    apply not_isSquare_of_between _ (p - 1)
    · zify [h4, (by omega : 1 ≤ p)]; nlinarith
    · zify [h4, (by omega : 1 ≤ p)]; nlinarith
  have h := irrational_sqrt_natCast_iff.2 hD
  have hc : (((p ^ 2 - 4 : ℕ)) : ℝ) = ((2 : ℝ) ^ L) ^ 2 - 4 := by
    rw [Nat.cast_sub h4]; push_cast [hp]; ring
  rwa [hc] at h

/-- **The family (POSITIVE, every `L ≥ 3`).**  `x = (2^L - √(4^L - 4)) / 2 ∈ (0, 1)`, an
irrational root of `x² - 2^L x + 1` (height `2^L`), has its first `11` at exactly `9L - 4`. -/
theorem catalan_first (L : ℕ) (hL : 3 ≤ L) :
    Irrational (x L) ∧ x L ^ 2 - 2 ^ L * x L + 1 = 0 ∧ 0 < x L ∧ x L < 1 ∧
      (∀ n < 9 * L - 4, ¬ OccursAt 2 (x L) [1, 1] n) ∧ OccursAt 2 (x L) [1, 1] (9 * L - 4) := by
  set q : ℝ := 2 ^ L with hq
  have hq8 : 8 ≤ q := by
    rw [hq]; calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ L := pow_le_pow_right₀ (by norm_num) hL
  have hirr := sqrt_irrational L hL
  rw [← hq] at hirr
  set r := Real.sqrt (q ^ 2 - 4) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = q ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
  have hxr : x L = (q - r) / 2 := by rw [x, ← hq, ← hr]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨t, ht⟩
    apply hirr
    refine ⟨2 ^ L - 2 * t, ?_⟩
    push_cast; rw [ht, hxr, hq]; ring
  · rw [hxr]; nlinarith
  · rw [hxr]; nlinarith
  · rw [hxr]; nlinarith
  · intro n hn
    rw [occurs_iff_bits L hL n (by omega), testBit_S L hL, testBit_S L hL]
    omega
  · rw [occurs_iff_bits L hL _ (by omega), testBit_S L hL, testBit_S L hL]
    omega

/-- **Lower bound on every uniform first-hit bound**: `f (2^L) ≥ 9L - 4` for `L ≥ 3`.  So in
`f H ≤ A log₂ H + B` the slope is at least `9`. -/
theorem firstHitBound_ge {f : ℕ → ℕ} (hf : FirstHitBound f) (L : ℕ) (hL : 3 ≤ L) :
    9 * L - 4 ≤ f (2 ^ L) := by
  obtain ⟨hirr, hroot, h0, h1, hfirst, -⟩ := catalan_first L hL
  have hpow : (1 : ℤ) ≤ ((2 ^ L : ℕ) : ℤ) := by
    have : 1 ≤ 2 ^ L := Nat.one_le_two_pow
    exact_mod_cast this
  obtain ⟨n, hn, hocc⟩ := hf (2 ^ L) 1 (-(2 ^ L : ℕ)) 1 one_ne_zero (by simpa using hpow)
    (by rw [abs_neg, abs_of_nonneg (by positivity)]) (by simpa using hpow) (x L) hirr h0 h1
    (by push_cast; linarith)
  by_contra hc
  exact hfirst n (by omega) hocc

end NormalNumbers.SqrtTwoRoutes.QuadCatalan
