/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.Disjunctive
import Mathlib.Tactic

/-!
# The lifted period-doubling equation borrows: a run of `k` ones

Read `docs/borel-class/faceoff-pd-borrow-direction.md` for the route.

Over `𝔽₂` the period-doubling series `D` satisfies `D + D² = t²/(1 - t²)` and is a quadratic
irrational with no adjacent ones (`CharTwoSibling.lean`, the compass).  Over `ℝ` the algebraic lift
of that equation, `(q - 1)(x² + x) = 1` with `q = 2^k`, has a positive root whose binary expansion
carries a block of `k` ones starting at digit `3k`: squaring the terms `t², t⁶` produces `2t⁸`,
which flips the required coefficient's sign and borrows across a whole block.  The real carry kills
the characteristic-2 gap in this family, for every `k ≥ 2`.

Statement: 2026-11-28.
-/

namespace NormalNumbers.BorelClass.PeriodDoublingBorrow

open NormalNumbers

/-- Bit lemma: digits `e < k` of `2^(3k) + 2^k - 1` are ones. -/
theorem bits_ones (k e : ℕ) (he : e < k) :
    (2 ^ (3 * k) + 2 ^ k - 1) / 2 ^ e % 2 = 1 := by
  have h1 : 2 ^ (3 * k) = 2 ^ e * 2 ^ (3 * k - e) := by
    rw [← pow_add]; congr 1; omega
  have h2 : 2 ^ k = 2 ^ e * 2 ^ (k - e) := by
    rw [← pow_add]; congr 1; omega
  have hpe : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  have hpk : 1 ≤ 2 ^ (k - e) := Nat.one_le_two_pow
  have hsplit : 2 ^ (3 * k) + 2 ^ k - 1
      = (2 ^ e - 1) + 2 ^ e * (2 ^ (3 * k - e) + (2 ^ (k - e) - 1)) := by
    rw [h1, h2, Nat.mul_add, Nat.mul_sub, mul_one]
    have : 2 ^ e ≤ 2 ^ e * 2 ^ (k - e) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  rw [hsplit, Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt (by omega), zero_add]
  have he3 : 3 * k - e = (3 * k - e - 1) + 1 := by omega
  have hke : k - e = (k - e - 1) + 1 := by omega
  rw [he3, hke, pow_succ, pow_succ]
  have : 1 ≤ 2 ^ (k - e - 1) * 2 := by have := @Nat.one_le_two_pow (k - e - 1); omega
  omega


/-- The certificate, steps 1–2: `q³ + q - 1 < q⁴ x < q³ + q` with `q = 2^k`. -/
theorem scaled_bounds (k : ℕ) (hk : 2 ≤ k) (x : ℝ) (hx : 0 < x)
    (heq : ((2 : ℝ) ^ k - 1) * (x ^ 2 + x) = 1) :
    (2 : ℝ) ^ (3 * k) + 2 ^ k - 1 < (2 : ℝ) ^ (4 * k) * x ∧
      (2 : ℝ) ^ (4 * k) * x < (2 : ℝ) ^ (3 * k) + 2 ^ k := by
  have hq4 : (4 : ℝ) ≤ 2 ^ k := by
    have : (2 : ℝ) ^ 2 ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
    norm_num at this; linarith
  have e3 : (2 : ℝ) ^ (3 * k) = ((2 : ℝ) ^ k) ^ 3 := by rw [mul_comm, pow_mul]
  have e4 : (2 : ℝ) ^ (4 * k) = ((2 : ℝ) ^ k) ^ 4 := by rw [mul_comm, pow_mul]
  rw [e3, e4]
  generalize (2 : ℝ) ^ k = q at hq4 heq ⊢
  have hyeq : (q - 1) * ((q ^ 4 * x) ^ 2 + q ^ 4 * (q ^ 4 * x)) = q ^ 8 := by
    linear_combination q ^ 8 * heq
  have hy0 : 0 < q ^ 4 * x := by positivity
  generalize q ^ 4 * x = y at hyeq hy0
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hq2 : 0 < q - 2 := by linarith
  have hq40 : 0 ≤ q ^ 4 := by positivity
  constructor
  · by_contra h
    push Not at h
    set m := q ^ 3 + q - 1 with hm
    have hle : y ^ 2 + q ^ 4 * y ≤ m ^ 2 + q ^ 4 * m := by
      have h1 : y ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ hy0.le h 2
      have h2 : q ^ 4 * y ≤ q ^ 4 * m := mul_le_mul_of_nonneg_left h hq40
      linarith
    have key : (q - 1) * (m ^ 2 + q ^ 4 * m) - q ^ 8
        = -(3 * q ^ 3 * (q - 1) + 3 * q * (q - 1) + 1) := by rw [hm]; ring
    have hpos : 0 < 3 * q ^ 3 * (q - 1) + 3 * q * (q - 1) + 1 := by
      have := mul_pos (pow_pos hq0 3) hq1
      have := mul_pos hq0 hq1
      linarith
    have := mul_le_mul_of_nonneg_left hle hq1.le
    linarith
  · by_contra h
    push Not at h
    set a := q ^ 3 + q with ha
    have ha0 : 0 ≤ a := by positivity
    have hle : a ^ 2 + q ^ 4 * a ≤ y ^ 2 + q ^ 4 * y := by
      have h1 : a ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ ha0 h 2
      have h2 : q ^ 4 * a ≤ q ^ 4 * y := mul_le_mul_of_nonneg_left h hq40
      linarith
    have key : (q - 1) * (a ^ 2 + q ^ 4 * a) - q ^ 8
        = q ^ 2 * (q ^ 2 * (q - 2) + (q - 1)) := by rw [ha]; ring
    have hpos : 0 < q ^ 2 * (q ^ 2 * (q - 2) + (q - 1)) := by
      have := mul_pos (pow_pos hq0 2) hq2
      exact mul_pos (pow_pos hq0 2) (by linarith)
    have := mul_le_mul_of_nonneg_left hle hq1.le
    linarith

/-- The certificate, step 3: the root is irrational (discriminant `(q-1)(q+3)` is not a
square). -/
theorem irrational_root (k : ℕ) (hk : 2 ≤ k) (x : ℝ) (hx : 0 < x)
    (heq : ((2 : ℝ) ^ k - 1) * (x ^ 2 + x) = 1) : Irrational x := by
  have h4 : 4 ≤ 2 ^ k := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  set P : ℕ := 2 ^ k - 1 with hP
  have hP3 : 3 ≤ P := by omega
  have hPc : (P : ℝ) = (2 : ℝ) ^ k - 1 := by
    rw [hP, Nat.cast_sub (by omega)]; push_cast; ring
  rw [← hPc] at heq
  have hPpos : (0 : ℝ) < P := by exact_mod_cast (by omega : 0 < P)
  set s : ℝ := 2 * P * x + P with hs
  have hs0 : 0 < s := by positivity
  have hs2 : s ^ 2 = ((P * (P + 4) : ℕ) : ℝ) := by
    push_cast; rw [hs]; linear_combination 4 * P * heq
  have hsq : Real.sqrt ((P * (P + 4) : ℕ) : ℝ) = s := by
    rw [← hs2, Real.sqrt_sq hs0.le]
  have hns : ¬ IsSquare (P * (P + 4)) := by
    rintro ⟨r, hr⟩
    have h1 : P + 1 < r := by
      by_contra h; push Not at h
      have := Nat.mul_le_mul h h
      have : (P + 1) * (P + 1) < P * (P + 4) := by ring_nf; nlinarith
      omega
    have h2 : r < P + 2 := by
      by_contra h; push Not at h
      have := Nat.mul_le_mul h h
      have : P * (P + 4) < (P + 2) * (P + 2) := by ring_nf; nlinarith
      omega
    omega
  have hirr : Irrational s := by
    rw [← hsq]; exact irrational_sqrt_natCast_iff.mpr hns
  rintro ⟨r, hr⟩
  apply hirr
  refine ⟨2 * (P : ℚ) * r + P, ?_⟩
  push_cast; rw [hr]

/-- **Lifted period-doubling borrow.** -/
theorem lifted_period_doubling_borrow (k : ℕ) (hk : 2 ≤ k) (x : ℝ) (hx : 0 < x)
    (heq : ((2 : ℝ) ^ k - 1) * (x ^ 2 + x) = 1) :
    Irrational x ∧
    ⌊(2 : ℝ) ^ (4 * k) * x⌋ = (2 : ℤ) ^ (3 * k) + 2 ^ k - 1 ∧
    NormalNumbers.OccursAt 2 x (List.replicate k 1) (3 * k) := by
  obtain ⟨hlo, hhi⟩ := scaled_bounds k hk x hx heq
  have hfl : ⌊(2 : ℝ) ^ (4 * k) * x⌋ = (2 : ℤ) ^ (3 * k) + 2 ^ k - 1 := by
    rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
  refine ⟨irrational_root k hk x hx heq, hfl, ?_⟩
  have hx1 : x < 1 := by
    have h1 : (4 : ℝ) ≤ 2 ^ k := by
      have : (2 : ℝ) ^ 2 ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
      norm_num at this; linarith
    by_contra hc; push Not at hc
    have h2 : 2 ≤ x ^ 2 + x := by
      have : 1 ≤ x ^ 2 := one_le_pow₀ hc
      linarith
    have := mul_le_mul (by linarith : (3 : ℝ) ≤ 2 ^ k - 1) h2 (by norm_num) (by linarith)
    linarith
  intro j hj
  rw [List.length_replicate] at hj
  rw [List.getElem_replicate, Int.fract_eq_self.mpr ⟨hx.le, hx1⟩]
  unfold digitOf
  have hsplit : (2 : ℝ) ^ (4 * k) = 2 ^ (3 * k + j + 1) * ((2 ^ (k - j - 1) : ℕ) : ℝ) := by
    push_cast; rw [← pow_add]; congr 1; omega
  have hpos : (0 : ℝ) < ((2 ^ (k - j - 1) : ℕ) : ℝ) := by positivity
  have hxe : x * ((2 : ℕ) : ℝ) ^ (3 * k + j + 1)
      = (2 : ℝ) ^ (4 * k) * x / ((2 ^ (k - j - 1) : ℕ) : ℝ) := by
    rw [hsplit]; field_simp; push_cast; ring
  rw [hxe, Int.floor_div_natCast, hfl]
  have hcast : (2 : ℤ) ^ (3 * k) + 2 ^ k - 1 = ((2 ^ (3 * k) + 2 ^ k - 1 : ℕ) : ℤ) := by
    rw [Nat.cast_sub (Nat.one_le_two_pow.trans (Nat.le_add_left _ _))]; push_cast; ring
  rw [hcast, ← Int.natCast_div, Int.toNat_natCast]
  exact bits_ones k (k - j - 1) (by omega)
end NormalNumbers.BorelClass.PeriodDoublingBorrow
