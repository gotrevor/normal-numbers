/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.MenuCount
import NormalNumbers.Disjunctive
import NormalNumbers.DigitInterval

/-!
# A menu cover at rate `Σ m < 2^k / F(k+2)` forces `11`

The digit link that finishes the counting bridge of `MenuCount`.

* `free11 k`: the codes in `[0, 2^k)` with no two adjacent one bits, built by the recursion
  "top bit `0`, or top bits `10`".  `card_free11`: at most `F(k+2)` elements.
* `code_succ`: `code (k+1) z = (digit 0 of z) · 2^k + code k (2 z)`.
* `code_mem_free11`: if `z` has no `11` among its first `k` digits, then `code k z ∈ free11 k`.
* **`eleven_of_menu_cover`**: let `x` be real, `M` a finite menu of positive integers, and `k` a
  width with `F(k+2) · Σ_{m ∈ M} m < 2^k`.  Suppose every `k`-bit code recurs at arbitrarily late
  starts in some `m x` with `m ∈ M`, the winner possibly depending on the code.  Then `11` occurs
  in `x` at arbitrarily late positions.

**Weight.**  A sufficient condition for the headline, with a computable threshold, and no claim
that it holds for `√2`.  For `k = 12` it needs `Σ m ≤ 10`: for example, the menu `{1, 3, 5}`
covering all `4096` twelve-bit words.  The lane's proved menus are far on the wrong side of this
(odd `m ≤ 101`, so `Σ m = 2601`, at width `12`).  A finite sample (4000 starts of a terminating
`11`-free prefix, `experiments/menu_count/check.py`) already shows the odd-`≤ 101` union
covering all twelve-bit words.  A frame construction makes this recurrent for an
irrational `11`-avoider: the prefix `0000010010100` gives, under `m = 5`, twelve-bit codes
`370`–`372`, each holding all eight triples.
Asymptotically the threshold is `Σ m ≈ (√5/φ²) (2/φ)^k ≈ 0.854 · 1.236^k`, using
`F(k+2) ~ φ^(k+2)/√5`.  So a menu ladder reaches `11` only if
its multiplier sum grows more slowly than `(2/φ)^k`.
-/

namespace NormalNumbers.SqrtTwoRoutes.MenuCoverEleven

open NormalNumbers NormalNumbers.SqrtTwoRoutes.MenuCount

/-- Codes in `[0, 2^k)` with no adjacent one bits. -/
def free11 : ℕ → Finset ℤ
  | 0 => {0}
  | 1 => {0, 1}
  | (k + 2) => free11 (k + 1) ∪ (free11 k).image (· + 2 ^ (k + 1))

theorem card_free11 : ∀ k, (free11 k).card ≤ Nat.fib (k + 2)
  | 0 => by simp [free11]
  | 1 => by decide
  | (k + 2) => by
    have h1 := card_free11 (k + 1)
    have h0 := card_free11 k
    have : (free11 (k + 2)).card ≤ (free11 (k + 1)).card + (free11 k).card := by
      have e : free11 (k + 2) = free11 (k + 1) ∪ (free11 k).image (· + 2 ^ (k + 1)) := rfl
      rw [e]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
    rw [show k + 2 + 2 = (k + 2) + 2 from rfl, Nat.fib_add_two]
    rw [show k + 1 + 2 = k + 3 from rfl] at h1
    rw [show k + 2 + 1 = k + 3 from rfl]
    omega

/-- The first digit of `z`, in `{0, 1}`. -/
theorem digit0_eq (z : ℝ) : (digitOf 2 (Int.fract z) 0 : ℤ) = ⌊2 * Int.fract z⌋ := by
  have h0 := Int.fract_nonneg z
  have h1 := Int.fract_lt_one z
  have hf0 : 0 ≤ ⌊2 * Int.fract z⌋ := Int.floor_nonneg.mpr (by linarith)
  have hf1 : ⌊2 * Int.fract z⌋ < 2 := by rw [Int.floor_lt]; push_cast; linarith
  unfold digitOf
  rw [pow_one, mul_comm (Int.fract z), Nat.cast_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Int.toNat_of_nonneg hf0]

theorem fract_two_mul_fract (z : ℝ) : Int.fract (2 * Int.fract z) = Int.fract (2 * z) := by
  have h : (2 : ℝ) * Int.fract z = 2 * z - ((2 * ⌊z⌋ : ℤ) : ℝ) := by
    rw [Int.fract]; push_cast; ring
  rw [h, Int.fract_sub_intCast]

/-- **Peeling the top bit of a code.** -/
theorem code_succ (k : ℕ) (z : ℝ) :
    code (k + 1) z = (digitOf 2 (Int.fract z) 0 : ℤ) * 2 ^ k + code k (2 * z) := by
  rw [digit0_eq]
  unfold MenuCount.code
  set w := Int.fract z
  have h := Int.floor_add_fract (2 * w)
  rw [fract_two_mul_fract] at h
  have e : (2 : ℝ) ^ (k + 1) * w = ((⌊2 * w⌋ * 2 ^ k : ℤ) : ℝ) + 2 ^ k * Int.fract (2 * z) := by
    push_cast
    rw [pow_succ]
    linear_combination (-(2 : ℝ) ^ k) * h
  rw [e, Int.floor_intCast_add]

/-- Digits of `2 z` are the digits of `z` shifted by one. -/
theorem digit_two_mul (z : ℝ) (i : ℕ) :
    digitOf 2 (Int.fract (2 * z)) i = digitOf 2 (Int.fract z) (1 + i) := by
  have := digitOf_orbit 2 le_rfl (Int.fract z) (Int.fract_nonneg z) 1 i
  unfold orbit at this
  rw [pow_one, mul_comm, Nat.cast_ofNat, fract_two_mul_fract] at this
  exact this

theorem digit_lt_two (z : ℝ) (i : ℕ) : digitOf 2 z i < 2 := Nat.mod_lt _ (by norm_num)

/-- **No `11` among the first `k` digits puts the code in `free11 k`.** -/
theorem code_mem_free11 : ∀ k (z : ℝ),
    (∀ i, i + 1 < k → ¬ (digitOf 2 (Int.fract z) i = 1 ∧ digitOf 2 (Int.fract z) (i + 1) = 1)) →
    code k z ∈ free11 k
  | 0, z, _ => by
    simp only [free11, Finset.mem_singleton]
    have := code_nonneg 0 z; have := code_lt 0 z; simp at *; omega
  | 1, z, _ => by
    simp only [free11, Finset.mem_insert, Finset.mem_singleton]
    have := code_nonneg 1 z; have := code_lt 1 z; omega
  | (k + 2), z, h => by
    have hshift : ∀ i, i + 1 < k + 1 →
        ¬ (digitOf 2 (Int.fract (2 * z)) i = 1 ∧ digitOf 2 (Int.fract (2 * z)) (i + 1) = 1) := by
      intro i hi hc
      rw [digit_two_mul, digit_two_mul] at hc
      exact h (1 + i) (by omega) ⟨hc.1, by rw [show 1 + i + 1 = 1 + (i + 1) by ring]; exact hc.2⟩
    rw [code_succ]
    have hd0 := digit_lt_two (Int.fract z) 0
    have e : free11 (k + 2) = free11 (k + 1) ∪ (free11 k).image (· + 2 ^ (k + 1)) := rfl
    rw [e]
    by_cases h0 : digitOf 2 (Int.fract z) 0 = 0
    · rw [h0]; simp only [Nat.cast_zero, zero_mul, zero_add]
      exact Finset.mem_union_left _ (code_mem_free11 (k + 1) (2 * z) hshift)
    · have h0' : digitOf 2 (Int.fract z) 0 = 1 := by omega
      have h1 : digitOf 2 (Int.fract z) 1 = 0 := by
        have := digit_lt_two (Int.fract z) 1
        by_contra hc
        exact h 0 (by omega) ⟨h0', by simpa using (by omega : digitOf 2 (Int.fract z) 1 = 1)⟩
      have h1' : digitOf 2 (Int.fract (2 * z)) 0 = 0 := by
        rw [digit_two_mul]; exact h1
      rw [h0', code_succ k (2 * z), h1']
      simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_one, one_mul]
      have hs2 : ∀ i, i + 1 < k →
          ¬ (digitOf 2 (Int.fract (2 * (2 * z))) i = 1 ∧
            digitOf 2 (Int.fract (2 * (2 * z))) (i + 1) = 1) := by
        intro i hi hc
        simp only [digit_two_mul] at hc
        exact h (1 + (1 + i)) (by omega)
          ⟨hc.1, by rw [show 1 + (1 + i) + 1 = 1 + (1 + (i + 1)) by ring]; exact hc.2⟩
      refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, code_mem_free11 k _ hs2, ?_⟩)
      ring

/-- **A menu cover below the Fibonacci rate forces `11` arbitrarily late.** -/
theorem eleven_of_menu_cover (x : ℝ) (k : ℕ) (M : Finset ℕ) (hM : ∀ m ∈ M, 0 < m)
    (hrate : Nat.fib (k + 2) * ∑ m ∈ M, m < 2 ^ k)
    (hcover : ∀ c ∈ Finset.Ico (0 : ℤ) (2 ^ k), ∃ m ∈ M, ∀ N, ∃ n ≥ N,
      code k ((2 : ℝ) ^ n * ((m : ℝ) * x)) = c) :
    ∀ N, ∃ n ≥ N, OccursAt 2 x [1, 1] n := by
  by_contra! hno
  obtain ⟨N₀, hN₀⟩ := hno
  refine cover_contra k M hM x (free11 k) N₀ (fun n hn => ?_) ?_ ?_
  · refine code_mem_free11 k _ fun i _ hc => hN₀ (n + i) (by omega) fun j hj => ?_
    have hfr : Int.fract ((2 : ℝ) ^ n * x) = orbit 2 (Int.fract x) n := by
      unfold orbit
      rw [mul_comm, Nat.cast_ofNat]
      have h : x * 2 ^ n = Int.fract x * 2 ^ n + ((⌊x⌋ * 2 ^ n : ℤ) : ℝ) := by
        rw [Int.fract]; push_cast; ring
      rw [h, Int.fract_add_intCast]
    simp only [List.length_cons, List.length_nil] at hj
    rw [hfr] at hc
    simp only [digitOf_orbit 2 le_rfl _ (Int.fract_nonneg x)] at hc
    interval_cases j
    · simpa using hc.1
    · simpa [add_assoc] using hc.2
  · exact (Nat.mul_le_mul_right _ (card_free11 k)).trans_lt hrate
  · intro c hc
    obtain ⟨m, hm, hrec⟩ := hcover c hc
    obtain ⟨n, hn, hcode⟩ := hrec N₀
    exact ⟨m, hm, n, hn, hcode⟩

end NormalNumbers.SqrtTwoRoutes.MenuCoverEleven
