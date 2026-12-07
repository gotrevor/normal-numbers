/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.GapExplicit

/-!
# Even/odd-bit complementarity of the Cantor phases at `P = 1`

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", off-resonance sieve).
Write `f̂_r(h) = Σ_(S ⊆ range r) e(h F_S/√2)`, `F_S = Σ_(j∈S) 4^j`, so
`f̂_r(h) = Π_(j<r)(1 + e(h 4^j/√2))`
(`EscapeBlocks.prod_formula`).

* `split`: every `n < 4^r` is `F_S + 2 F_T` with `S, T ⊆ range r` (even bits plus odd bits), so the
  Cantor phases `P_r` and their doubles `2 P_r` have sumset the whole rotation set
  `{n/√2 : n < 4^r}`.
* `tele`: in any commutative ring `(z - 1) Π_(i<r) (1 + z^(4^i)) (1 + z^(2·4^i)) = z^(4^r) - 1`.
* `pair_bound`: `‖A_r(y)‖ ‖A_r(2y)‖ ≤ 1/(2‖y‖)` for the Riesz products `A_r(y) = Π (1 + e(4^i y))`.
* `pair_cancel`: `‖f̂_r(h)‖ ‖f̂_r(2h)‖ ≤ 2(h + 1)` for every `h ≥ 1` (`EscapeBlocks.dn_lower`), and
  `min_cancel`: `min ‖f̂_r(h)‖ ‖f̂_r(2h)‖ ≤ √(2(h + 1))`, against the trivial `2^r`.

**POSITIVE (kernel), unconditional, at the resonant `P = 1`** (where `SquareEscape` gives nothing):
at every frequency, ONE of `h` and `2h` has cancellation `2^r → √(2(h+1))`, exponential in `r`.
**It cannot give `CoverAt` alone**: the base-4 `{0,1}` digit set `A` has a gap near `1/2`, yet
`A + 2A` is the full grid `4^-r ℤ`.  The open piece is an independent input that kills one parity
class along each doubling chain.
-/

namespace NormalNumbers.SqrtTwoRoutes.EvenOddSplit

open Finset EscapeBlocks

/-- **Even bits plus odd bits**: every `n < 4^r` is `F_S + 2 F_T`, `S, T ⊆ range r`. -/
theorem split (r n : ℕ) (hn : n < 4 ^ r) :
    ∃ S ∈ (range r).powerset, ∃ T ∈ (range r).powerset,
      n = PrimeAvgDecay.Fv S + 2 * PrimeAvgDecay.Fv T := by
  induction r generalizing n with
  | zero => exact ⟨∅, by simp, ∅, by simp, by simp at hn; simp [PrimeAvgDecay.Fv, hn]⟩
  | succ r ih =>
    have h4 : 0 < 4 ^ r := by positivity
    obtain ⟨S, hS, T, hT, he⟩ := ih (n % 4 ^ r) (Nat.mod_lt _ h4)
    have hS' : S ⊆ range r := mem_powerset.mp hS
    have hT' : T ⊆ range r := mem_powerset.mp hT
    have hrS : r ∉ S := fun h => by simpa using hS' h
    have hrT : r ∉ T := fun h => by simpa using hT' h
    have hins : ∀ U : Finset ℕ, r ∉ U →
        PrimeAvgDecay.Fv (insert r U) = 4 ^ r + PrimeAvgDecay.Fv U := fun U hU => by
      simp [PrimeAvgDecay.Fv, sum_insert hU]
    have hsub : ∀ U : Finset ℕ, U ⊆ range r → insert r U ∈ (range (r + 1)).powerset :=
      fun U hU => mem_powerset.mpr (insert_subset (by simp) (hU.trans (range_mono (by omega))))
    have hsub' : ∀ U : Finset ℕ, U ⊆ range r → U ∈ (range (r + 1)).powerset :=
      fun U hU => mem_powerset.mpr (hU.trans (range_mono (by omega)))
    have hdm := Nat.div_add_mod n (4 ^ r)
    have hd : n / 4 ^ r < 4 := by
      rw [Nat.div_lt_iff_lt_mul h4]; rw [pow_succ] at hn; linarith
    interval_cases hq : n / 4 ^ r
    · exact ⟨S, hsub' S hS', T, hsub' T hT', by omega⟩
    · exact ⟨insert r S, hsub S hS', T, hsub' T hT', by rw [hins S hrS]; omega⟩
    · exact ⟨S, hsub' S hS', insert r T, hsub T hT', by rw [hins T hrT]; omega⟩
    · exact ⟨insert r S, hsub S hS', insert r T, hsub T hT',
        by rw [hins S hrS, hins T hrT]; omega⟩

/-- **Telescoping** in any commutative ring. -/
theorem tele {R : Type*} [CommRing R] (z : R) (r : ℕ) :
    (z - 1) * ∏ i ∈ range r, ((1 + z ^ (4 ^ i)) * (1 + z ^ (2 * 4 ^ i))) = z ^ (4 ^ r) - 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [prod_range_succ, ← mul_assoc, ih]
    obtain ⟨w, hw⟩ : ∃ w, w = z ^ (4 ^ r) := ⟨_, rfl⟩
    have h2 : z ^ (2 * 4 ^ r) = w ^ 2 := by rw [hw, ← pow_mul, mul_comm]
    have h4 : z ^ (4 ^ (r + 1)) = w ^ 4 := by rw [hw, ← pow_mul, pow_succ]
    rw [h2, h4, ← hw]
    ring

/-- The pair identity for the Riesz products at `y` and `2y`. -/
theorem pair_identity (y : ℝ) (r : ℕ) :
    (ee y - 1) * ((∏ i ∈ range r, (1 + ee (((4 ^ i : ℕ) : ℝ) * y))) *
      ∏ i ∈ range r, (1 + ee (((2 * 4 ^ i : ℕ) : ℝ) * y))) = ee (((4 ^ r : ℕ) : ℝ) * y) - 1 := by
  simp only [ee_nat_mul]
  rw [← prod_mul_distrib]
  exact tele _ r

theorem four_dn_le (y : ℝ) : 4 * dn y ≤ ‖ee y - 1‖ := by
  have h1 := one_sub_cos_ge y
  have h2 := norm_ee_sub_one_sq y
  have h0 : 0 ≤ dn y := abs_nonneg _
  nlinarith [norm_nonneg (ee y - 1)]

/-- **Pair bound**: `‖A_r(y)‖ ‖A_r(2y)‖ ≤ 1/(2‖y‖)`. -/
theorem pair_bound (y : ℝ) (r : ℕ) (hy : 0 < dn y) :
    ‖∏ i ∈ range r, (1 + ee (((4 ^ i : ℕ) : ℝ) * y))‖ *
      ‖∏ i ∈ range r, (1 + ee (((2 * 4 ^ i : ℕ) : ℝ) * y))‖ ≤ 1 / (2 * dn y) := by
  have hid := congrArg norm (pair_identity y r)
  rw [norm_mul, norm_mul] at hid
  have hrhs : ‖ee (((4 ^ r : ℕ) : ℝ) * y) - 1‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by rw [norm_ee, norm_one]; norm_num)
  have hl := four_dn_le y
  have hab := mul_nonneg (norm_nonneg (∏ i ∈ range r, (1 + ee (((4 ^ i : ℕ) : ℝ) * y))))
    (norm_nonneg (∏ i ∈ range r, (1 + ee (((2 * 4 ^ i : ℕ) : ℝ) * y))))
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hl hab]

/-- The Cantor Fourier coefficient at `P = 1`. -/
noncomputable def fh (r h : ℕ) : ℂ :=
  ∑ S ∈ (range r).powerset, ee (∑ j ∈ S, ((h * 4 ^ j : ℕ) : ℝ) / √2)

theorem fh_prod (r h : ℕ) (c : ℕ) :
    fh r (c * h) = ∏ i ∈ range r, (1 + ee (((c * 4 ^ i : ℕ) : ℝ) * (h / √2))) := by
  rw [fh, prod_formula]
  refine prod_congr rfl fun i _ => ?_
  congr 2
  push_cast
  ring

/-- **Complementarity**: `‖f̂_r(h)‖ ‖f̂_r(2h)‖ ≤ 2(h + 1)` for every `h ≥ 1`, every `r`. -/
theorem pair_cancel (r h : ℕ) (hh : 0 < h) : ‖fh r h‖ * ‖fh r (2 * h)‖ ≤ 2 * (h + 1) := by
  have hlow := dn_lower h 1 hh one_pos
  simp only [Nat.cast_one, one_mul, mul_one] at hlow
  have hpos : 0 < dn (h / √2) := lt_of_lt_of_le (by positivity) hlow
  have hb := pair_bound (h / √2) r hpos
  have e1 : fh r h = ∏ i ∈ range r, (1 + ee (((4 ^ i : ℕ) : ℝ) * (h / √2))) := by
    simpa using fh_prod r h 1
  rw [e1, fh_prod r h 2]
  refine hb.trans ?_
  rw [div_le_iff₀ (by positivity)]
  have : 1 / (4 * ((h : ℝ) + 1)) * (4 * ((h : ℝ) + 1)) = 1 := by field_simp
  nlinarith [mul_le_mul_of_nonneg_right hlow (by positivity : (0 : ℝ) ≤ 4 * ((h : ℝ) + 1))]

/-- **One of `h`, `2h` cancels**: `min ‖f̂_r(h)‖ ‖f̂_r(2h)‖ ≤ √(2(h + 1))`. -/
theorem min_cancel (r h : ℕ) (hh : 0 < h) :
    min ‖fh r h‖ ‖fh r (2 * h)‖ ≤ √(2 * (h + 1)) := by
  apply Real.le_sqrt_of_sq_le
  have h0 : 0 ≤ min ‖fh r h‖ ‖fh r (2 * h)‖ := le_min (norm_nonneg _) (norm_nonneg _)
  calc min ‖fh r h‖ ‖fh r (2 * h)‖ ^ 2
      ≤ ‖fh r h‖ * ‖fh r (2 * h)‖ := by
        rw [sq]; exact mul_le_mul (min_le_left _ _) (min_le_right _ _) h0 (norm_nonneg _)
    _ ≤ 2 * (h + 1) := pair_cancel r h hh

end NormalNumbers.SqrtTwoRoutes.EvenOddSplit
