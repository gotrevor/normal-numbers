/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.Disjunctive

/-!
# Binary `11` in `√2` is the marked pair of a continued-fraction period

`sqrtTwo_eleven_iff_cf`: the binary word `11` occurs at position `n` of `√2` exactly when
`z = frac(2^n √2)` has continued fraction `[0; 1, a₂, ...]` with `a₂ ≥ 3`
(`threeQuarter_iff_cf`: `z > 3/4` iff `⌊1/z⌋ = 1` and `⌊1/frac(1/z)⌋ ≥ 3`).

Context (prose, not formalized).  `z = √(2·4^n) − ⌊2^n √2⌋`, so the continued fraction of `z` is the
period of `√(2·4^n)`, and `(a₁, a₂)` is the pair right after the unique largest digit
`2⌊2^n √2⌋`.  Aka and Shapira (arXiv:1201.1280, Thm 2.8, Cor 2.10) prove that the period
statistics of `2^n √2` tend to Gauss-Kuzmin, but their measure is the counting measure on the
period, a function of the `PGL₂(ℤ)` class alone, so it does not see which atom is marked.
`experiments/aka_shapira_marked_check.py` checks the dictionary and the period averages for
`n ≤ 20`.  The Maze row records the quantified loss.

Scope.  A restatement of the binary question, not progress on it.
-/

namespace NormalNumbers.SqrtTwoRoutes.CFMark

open NormalNumbers

/-- **`z > 3/4` in continued-fraction terms**: for irrational `z ∈ (0, 1)`, `z > 3/4` iff the
first partial quotient is `1` and the second is at least `3`. -/
theorem threeQuarter_iff_cf {z : ℝ} (h0 : 0 < z) (h1 : z < 1) (hz : Irrational z) :
    3 / 4 < z ↔ ⌊z⁻¹⌋ = 1 ∧ 3 ≤ ⌊(Int.fract z⁻¹)⁻¹⌋ := by
  have hinv1 : 1 < z⁻¹ := by rw [lt_inv_comm₀ one_pos h0]; simpa using h1
  constructor
  · intro h
    have hlt : z⁻¹ < 2 := by
      rw [inv_lt_comm₀ h0 two_pos]; linarith
    have hfl : ⌊z⁻¹⌋ = 1 := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    refine ⟨hfl, ?_⟩
    have hf : Int.fract z⁻¹ = z⁻¹ - 1 := by rw [Int.fract, hfl]; push_cast; ring
    have hfpos : 0 < Int.fract z⁻¹ := by rw [hf]; linarith
    have hf3 : Int.fract z⁻¹ < 1 / 3 := by
      rw [hf]
      have : z⁻¹ < 4 / 3 := by rw [inv_lt_comm₀ h0 (by norm_num)]; linarith
      linarith
    have : (3 : ℝ) < (Int.fract z⁻¹)⁻¹ := by
      rw [lt_inv_comm₀ (by norm_num) hfpos]; simpa using hf3
    have h3 : ((3 : ℤ) : ℝ) ≤ (Int.fract z⁻¹)⁻¹ := by push_cast; linarith
    exact Int.le_floor.2 h3
  · rintro ⟨hfl, h3⟩
    have hf : Int.fract z⁻¹ = z⁻¹ - 1 := by rw [Int.fract, hfl]; push_cast; ring
    have hfpos : 0 < Int.fract z⁻¹ := by rw [hf]; linarith
    have h3' : (3 : ℝ) ≤ (Int.fract z⁻¹)⁻¹ := by
      have := Int.le_floor.1 h3; push_cast at this; exact this
    have hf3 : Int.fract z⁻¹ ≤ 1 / 3 := by
      rw [le_div_iff₀ (by norm_num)]
      have := mul_le_mul_of_nonneg_left h3' hfpos.le
      rw [mul_inv_cancel₀ hfpos.ne'] at this; linarith
    have hle : z⁻¹ ≤ 4 / 3 := by rw [hf] at hf3; linarith
    have hge : 3 / 4 ≤ z := by
      rw [inv_le_comm₀ h0 (by norm_num)] at hle; simpa using hle
    rcases hge.lt_or_eq with h | h
    · exact h
    · exfalso; apply hz; exact ⟨3 / 4, by rw [← h]; push_cast; ring⟩

/-- **The dictionary for `√2`**: binary `11` at position `n` iff `frac(2^n √2)` has continued
fraction `[0; 1, a₂, ...]` with `a₂ ≥ 3`. -/
theorem sqrtTwo_eleven_iff_cf (n : ℕ) :
    OccursAt 2 (Real.sqrt 2) [1, 1] n ↔
      ⌊(orbit 2 (Real.sqrt 2) n)⁻¹⌋ = 1 ∧
        3 ≤ ⌊(Int.fract (orbit 2 (Real.sqrt 2) n)⁻¹)⁻¹⌋ := by
  set z := orbit 2 (Real.sqrt 2) n with hzdef
  have hz : Irrational z := by
    simp only [hzdef, orbit, Int.fract]
    have : Irrational (Real.sqrt 2 * 2 ^ n) := by
      have := irrational_sqrt_two.mul_natCast (m := 2 ^ n) (by positivity)
      simpa using this
    exact this.sub_intCast _
  have h0 : 0 < z := by
    rcases (show 0 ≤ z from by simp only [hzdef, orbit]; exact Int.fract_nonneg _).lt_or_eq with h | h
    · exact h
    · exfalso; apply hz; exact ⟨0, by rw [← h]; simp⟩
  have h1 : z < 1 := by simp only [hzdef, orbit]; exact Int.fract_lt_one _
  rw [occursAt_iff_orbit_mem 2 le_rfl _ [1, 1] (by simp) n, ← hzdef, ← threeQuarter_iff_cf h0 h1 hz]
  norm_num [blockNatVal]
  constructor
  · intro h; rcases h.1.lt_or_eq with h' | h'
    · exact h'
    · exfalso; apply hz; exact ⟨3 / 4, by rw [← h']; push_cast; ring⟩
  · intro h; exact ⟨h.le, h1⟩

end NormalNumbers.SqrtTwoRoutes.CFMark
