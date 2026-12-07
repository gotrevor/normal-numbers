/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.GoldenFourRun

/-!
# The counting floor: a fibbinary cover needs at least `log_φ 2 ≈ 1.44` bits per scale

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", fibbinary cover).

* `card_fib_le`: at most `Fib(n+2)` fibbinary numbers lie below `2^n` (an even one is twice a
  fibbinary number below `2^(n+1)`, an odd one is `4z + 1` with `z` fibbinary below `2^n`).
* `count_floor`: `PhaseCoverAt σ n m → 2^(m+4) ≤ Fib(n+2)`, for EVERY real `σ`: the `2^(m+4)`
  windows `[2 i w, 2 i w + w]`, `w = 2^-(m+5)`, are pairwise more than `w` apart mod 1, so their
  witnesses are distinct fibbinary labels below `2^n`.
* `fib_succ_le_gold_pow`: `Fib(k+1) ≤ φ^k`.
* `bits_floor`: hence `(m+4) log 2 ≤ (n+1) log φ`, i.e. `n ≥ 1.44 (m+4) - 1`.
* `fibCoverAt_floor`: the `1/√2` case.

**NEGATIVE (kernel), elementary: a floor on the constant of any linear rate.**  Scope: pure
counting, the same for every phase; it says nothing about whether a linear rate holds.  Against
`FourRun.fibCoverAt_nearlin` (`4096 (m+8) (log₂(2(m+8)) + 1)^2` bits) the gap is the `log^2`
and the constant.
-/

namespace NormalNumbers.SqrtTwoRoutes.CountFloor

open Finset Real

/-- The fibbinary numbers below `2^n`. -/
def fibBelow (n : ℕ) : Finset ℕ := (range (2 ^ n)).filter fun F => F &&& (F >>> 1) = 0

theorem fibBelow_sub (n : ℕ) :
    fibBelow (n + 2) ⊆ (fibBelow (n + 1)).image (2 * ·) ∪ (fibBelow n).image (4 * · + 1) := by
  intro x hx
  simp only [fibBelow, mem_filter, mem_range] at hx
  obtain ⟨hlt, hf⟩ := hx
  have hf' : x &&& (x >>> 1) = 0 := hf
  simp only [mem_union, mem_image, fibBelow, mem_filter, mem_range]
  rcases Nat.even_or_odd x with ⟨y, hy⟩ | ⟨y, hy⟩
  · left
    refine ⟨x / 2, ⟨?_, FibCover.fib_div_two x hf'⟩, ?_⟩
    · rw [pow_succ] at hlt ⊢; omega
    · omega
  · right
    have hodd : x % 2 = 1 := by omega
    have hh := FibCover.fib_odd_half_even x hf' hodd
    refine ⟨x / 4, ⟨?_, ?_⟩, ?_⟩
    · rw [show n + 2 = n + 1 + 1 by ring, pow_succ, pow_succ] at hlt; omega
    · have := FibCover.fib_div_two _ (FibCover.fib_div_two x hf')
      rwa [Nat.div_div_eq_div_mul] at this
    · omega

/-- **At most `Fib(n+2)` fibbinary numbers below `2^n`.** -/
theorem card_fib_le : ∀ n, (fibBelow n).card ≤ Nat.fib (n + 2)
  | 0 => by
    have : fibBelow 0 ⊆ {0} := by
      intro x hx; simp only [fibBelow, mem_filter, mem_range, pow_zero] at hx
      simp; omega
    simpa using card_le_card this
  | 1 => by
    have : fibBelow 1 ⊆ range 2 := fun x hx => by
      simp only [fibBelow, mem_filter, mem_range, pow_one] at hx; simpa using hx.1
    rw [show Nat.fib (1 + 2) = 2 by decide]; simpa using card_le_card this
  | (n + 2) => by
    have h1 := card_fib_le (n + 1)
    have h0 := card_fib_le n
    have := (card_le_card (fibBelow_sub n)).trans ((card_union_le _ _).trans
      (Nat.add_le_add card_image_le card_image_le))
    rw [show n + 2 + 2 = (n + 2) + 2 from rfl, Nat.fib_add_two]
    rw [show n + 1 + 2 = n + 3 from rfl] at h1
    rw [show n + 2 + 1 = n + 3 from rfl]
    omega

/-- **The counting floor**, at any phase denominator. -/
theorem count_floor {σ : ℝ} {n m : ℕ} (h : FourRun.PhaseCoverAt σ n m) :
    2 ^ (m + 4) ≤ Nat.fib (n + 2) := by
  classical
  set w : ℝ := 1 / 2 ^ (m + 5) with hw
  have hw0 : 0 < w := by positivity
  have hwM : (2 : ℝ) ^ (m + 4) * (2 * w) = 1 := by
    rw [hw]; field_simp; ring
  choose F hF hFf k hk1 hk2 using fun i : ℕ => h (2 * i * w)
  have hinj : Set.InjOn F (range (2 ^ (m + 4)) : Set ℕ) := by
    intro i hi j hj hij
    simp only [coe_range, Set.mem_Iio] at hi hj
    have hi' : (i : ℝ) + 1 ≤ 2 ^ (m + 4) := by exact_mod_cast hi
    have hj' : (j : ℝ) + 1 ≤ 2 ^ (m + 4) := by exact_mod_cast hj
    have e1 := hk1 i; have e2 := hk2 i; have e3 := hk1 j; have e4 := hk2 j
    rw [hij] at e1 e2
    rw [← hw] at e2 e4
    -- `2 (j - i) w` is within `w` of the integer `k j - k i`
    have hd1 : 2 * ((j : ℝ) - i) * w - w ≤ (k j - k i : ℤ) := by push_cast; linarith
    have hd2 : ((k j - k i : ℤ) : ℝ) ≤ 2 * ((j : ℝ) - i) * w + w := by push_cast; linarith
    have hiw := mul_le_mul_of_nonneg_right hi' (by positivity : (0 : ℝ) ≤ 2 * w)
    have hjw := mul_le_mul_of_nonneg_right hj' (by positivity : (0 : ℝ) ≤ 2 * w)
    have hi0 := mul_nonneg (Nat.cast_nonneg i : (0 : ℝ) ≤ i) hw0.le
    have hj0 := mul_nonneg (Nat.cast_nonneg j : (0 : ℝ) ≤ j) hw0.le
    have hb1 : 2 * ((j : ℝ) - i) * w ≤ 1 - 2 * w := by linarith
    have hb2 : -(1 - 2 * w) ≤ 2 * ((j : ℝ) - i) * w := by linarith
    have hz : k j - k i = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hl | hg
      · have : ((k j - k i : ℤ) : ℝ) ≤ -1 := by exact_mod_cast (by omega : k j - k i ≤ -1)
        linarith
      · have : (1 : ℝ) ≤ ((k j - k i : ℤ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k j - k i)
        linarith
    rw [hz] at hd1 hd2
    push_cast at hd1 hd2
    have : ((j : ℝ) - i) * (2 * w) ≤ w := by nlinarith
    have : -w ≤ ((j : ℝ) - i) * (2 * w) := by nlinarith
    have hlt : |(i : ℝ) - j| < 1 := by
      rw [abs_lt]; constructor <;> nlinarith
    have : ((i : ℤ) : ℝ) - (j : ℤ) = ((i - j : ℤ) : ℝ) := by push_cast; ring
    have hz' : (i : ℤ) - j = 0 := by
      have h' : |((i - j : ℤ) : ℝ)| < 1 := by push_cast; exact hlt
      rw [← Int.cast_abs] at h'
      have : |(i : ℤ) - j| < 1 := by exact_mod_cast h'
      exact Int.abs_lt_one_iff.mp this
    omega
  have hmaps : ∀ i ∈ range (2 ^ (m + 4)), F i ∈ fibBelow n := fun i _ => by
    simp only [fibBelow, mem_filter, mem_range]; exact ⟨hF i, hFf i⟩
  have := card_le_card_of_injOn F hmaps hinj
  simp only [card_range] at this
  exact this.trans (card_fib_le n)

/-- `Fib(k+1) ≤ φ^k`. -/
theorem fib_succ_le_gold_pow : ∀ k : ℕ, (Nat.fib (k + 1) : ℝ) ≤ goldenRatio ^ k
  | 0 => by simp
  | 1 => by simp; exact one_lt_goldenRatio.le
  | (k + 2) => by
    have h1 := fib_succ_le_gold_pow (k + 1)
    have h0 := fib_succ_le_gold_pow k
    have e : goldenRatio ^ (k + 2) = goldenRatio ^ k + goldenRatio ^ (k + 1) := by
      rw [pow_add, goldenRatio_sq, pow_succ]; ring
    rw [show k + 2 + 1 = (k + 1) + 2 by ring, Nat.fib_add_two, e]
    push_cast
    linarith

/-- **Bits floor**: `(m+4) log 2 ≤ (n+1) log φ`, i.e. at least `log_φ 2 ≈ 1.44` bits per scale. -/
theorem bits_floor {σ : ℝ} {n m : ℕ} (h : FourRun.PhaseCoverAt σ n m) :
    ((m : ℝ) + 4) * Real.log 2 ≤ ((n : ℝ) + 1) * Real.log goldenRatio := by
  have h1 : ((2 ^ (m + 4) : ℕ) : ℝ) ≤ goldenRatio ^ (n + 1) :=
    le_trans (by exact_mod_cast count_floor h) (fib_succ_le_gold_pow (n + 1))
  have h2 := Real.log_le_log (by positivity) h1
  rw [Nat.cast_pow, Real.log_pow, Real.log_pow] at h2
  push_cast at h2
  exact h2

/-- The `1/√2` case. -/
theorem fibCoverAt_floor {n m : ℕ} (h : FibWitness.FibCoverAt n m) :
    2 ^ (m + 4) ≤ Nat.fib (n + 2) :=
  count_floor ((FourRun.fibCoverAt_iff n m).mp h)

end NormalNumbers.SqrtTwoRoutes.CountFloor
