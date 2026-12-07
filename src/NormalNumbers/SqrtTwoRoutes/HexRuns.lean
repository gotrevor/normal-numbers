/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.HexSixNine
import NormalNumbers.SqrtTwoRoutes.PairSqrtCount

/-!
# Inside long runs of sixes or nines every multiple `m x` has two ones per nibble

Second milestone of the construction, part (a): the interior
lemma.  With `x = xe e` (`HexSixNine`), `Int.fract (16^k x) = 2/5 + 3 E_k` with `E_k` the tail
of the
selector (`fract_shift`).  If the selector is `0` on `[k, k + h)` then
`2/5 ≤ fract (16^k x) ≤ 2/5 + 1 / (5 · 16^h)` (`six_tail`); if it is `1` there (and `0` arbitrarily
late) then `3/5 - 1 / (5 · 16^h) ≤ fract (16^k x) < 3/5` (`nine_tail`).  Once `16 m < 16^h`, the
binary digit `4k + r` of `m x` is fixed by arithmetic mod 5 (`six_digit`, `nine_digit`):

* six run: `[2^(r+1) m mod 5 ≥ 3]`;  nine run: `[3 · 2^r m mod 5 ∈ {0, 3, 4}]`;
* so a deep nibble of `m x` has exactly two ones when `5 ∤ m`, and `0` (six) or `4` (nine) ones
  when `5 ∣ m` (`six_ones`, `nine_ones`).

Part (b), the counting over a selector with growing runs, is not in this file.  Nothing about `√2`.
-/

namespace NormalNumbers.SqrtTwoRoutes.HexSixNine

open NormalNumbers TriplePin

variable {e : ℕ → ℕ}

/-! ## Splitting base-16 series -/

theorem rod_split {s : ℕ → ℕ} (hs : ∀ i, s i ≤ 15) (k : ℕ) :
    realOfDigits 16 s = ∑ i ∈ Finset.range k, (s i : ℝ) / 16 ^ (i + 1) +
      realOfDigits 16 (fun i => s (k + i)) / 16 ^ k := by
  unfold realOfDigits
  have hS := summable16 hs
  push_cast at hS ⊢
  rw [← hS.sum_add_tsum_nat_add k, ← tsum_div_const]
  congr 1
  refine tsum_congr fun i => ?_
  rw [show i + k + 1 = (i + 1) + k by ring, pow_add, add_comm k i]
  field_simp

/-- The selector tail from `k`. -/
noncomputable def tl (e : ℕ → ℕ) (k : ℕ) : ℝ := realOfDigits 16 (fun i => e (k + i))

theorem tl_nonneg (k : ℕ) : 0 ≤ tl e k := tsum_nonneg fun i => by positivity

theorem tl_le (he : ∀ j, e j < 2) (k : ℕ) : tl e k ≤ 1 / 15 := by
  unfold tl realOfDigits
  rw [← geo16]
  refine (summable16 (s := fun i => e (k + i)) fun i => by have := he (k + i); omega).tsum_le_tsum
    (fun i => ?_) (by simpa using summable16 (s := fun _ => 1) (fun _ => by norm_num))
  have := he (k + i)
  push_cast
  gcongr
  exact_mod_cast (by omega : e (k + i) ≤ 1)

theorem tl_lt (he : ∀ j, e j < 2) (h0 : ∀ N, ∃ j, N ≤ j ∧ e j = 0) (k : ℕ) : tl e k < 1 / 15 := by
  obtain ⟨j, hj, hz⟩ := h0 k
  unfold tl realOfDigits
  rw [← geo16]
  refine (summable16 (s := fun i => e (k + i)) fun i => by have := he (k + i); omega).tsum_lt_tsum
    (i := j - k) (fun i => ?_) ?_
    (by simpa using summable16 (s := fun _ => 1) (fun _ => by norm_num))
  · have := he (k + i)
    push_cast
    gcongr
    exact_mod_cast (by omega : e (k + i) ≤ 1)
  · show ((e (k + (j - k)) : ℕ) : ℝ) / ((16 : ℕ) : ℝ) ^ (j - k + 1) < 1 / 16 ^ (j - k + 1)
    rw [show k + (j - k) = j by omega, hz]; simp only [Nat.cast_zero, zero_div]; positivity

/-- `Σ_{i<h} 1/16^(i+1) = (1 - 1/16^h) / 15`. -/
theorem geo16_fin (h : ℕ) :
    ∑ i ∈ Finset.range h, (1 : ℝ) / 16 ^ (i + 1) = (1 - 1 / 16 ^ h) / 15 := by
  induction h with
  | zero => simp
  | succ h ih => rw [Finset.sum_range_succ, ih]; field_simp; ring

/-! ## The fractional part of `16^k x` -/

theorem fract_shift (he : ∀ j, e j < 2) (k : ℕ) :
    Int.fract (16 ^ k * xe e) = 2 / 5 + 3 * tl e k := by
  have hs : ∀ i, 6 + 3 * e i ≤ 15 := fun i => by have := he i; omega
  have split := rod_split hs k
  have tail : realOfDigits 16 (fun i => 6 + 3 * e (k + i)) = 2 / 5 + 3 * tl e k := by
    rw [rod_affine 6 3 (fun i => he (k + i))]; unfold tl; push_cast; ring
  have hint : (16 : ℝ) ^ k * ∑ i ∈ Finset.range k, ((6 + 3 * e i : ℕ) : ℝ) / 16 ^ (i + 1) =
      ((∑ i ∈ Finset.range k, (6 + 3 * e i) * 16 ^ (k - 1 - i) : ℕ) : ℝ) := by
    rw [Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [show k = (k - 1 - i) + (i + 1) by omega, pow_add]
    rw [show k - 1 - i + (i + 1) - 1 - i = k - 1 - i by omega]
    field_simp
  have hx : 16 ^ k * xe e = ((∑ i ∈ Finset.range k, (6 + 3 * e i) * 16 ^ (k - 1 - i) : ℕ) : ℝ) +
      (2 / 5 + 3 * tl e k) := by
    rw [xe, split, mul_add, hint, ← tail]
    field_simp
  rw [hx, Int.fract_natCast_add, Int.fract_eq_self]
  have := tl_nonneg (e := e) k
  have := tl_le he k
  constructor <;> linarith

theorem six_tail (he : ∀ j, e j < 2) {k h : ℕ} (hrun : ∀ i < h, e (k + i) = 0) :
    2 / 5 ≤ Int.fract (16 ^ k * xe e) ∧
      Int.fract (16 ^ k * xe e) ≤ 2 / 5 + 1 / (5 * 16 ^ h) := by
  rw [fract_shift he]
  have split := rod_split (s := fun i => e (k + i)) (fun i => by have := he (k + i); omega) h
  have h1 : ∑ i ∈ Finset.range h, ((e (k + i) : ℕ) : ℝ) / 16 ^ (i + 1) = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [hrun i (Finset.mem_range.1 hi)]; simp
  have h2 : realOfDigits 16 (fun i => e (k + (h + i))) = tl e (k + h) := by
    unfold tl; congr 1; funext i; rw [add_assoc]
  change tl e k = _ at split
  rw [h1, zero_add, h2] at split
  have := tl_nonneg (e := e) k
  have hb := tl_le he (k + h)
  have hp : (0 : ℝ) < 16 ^ h := by positivity
  constructor
  · linarith
  · rw [split]
    have : tl e (k + h) / 16 ^ h ≤ 1 / 15 / 16 ^ h := by gcongr
    have e2 : (3 : ℝ) * (1 / 15 / 16 ^ h) = 1 / (5 * 16 ^ h) := by field_simp; ring
    linarith

theorem nine_tail (he : ∀ j, e j < 2) (h0 : ∀ N, ∃ j, N ≤ j ∧ e j = 0) {k h : ℕ}
    (hrun : ∀ i < h, e (k + i) = 1) :
    3 / 5 - 1 / (5 * 16 ^ h) ≤ Int.fract (16 ^ k * xe e) ∧ Int.fract (16 ^ k * xe e) < 3 / 5 := by
  rw [fract_shift he]
  have split := rod_split (s := fun i => e (k + i)) (fun i => by have := he (k + i); omega) h
  have h1 : ∑ i ∈ Finset.range h, ((e (k + i) : ℕ) : ℝ) / 16 ^ (i + 1) =
      ∑ i ∈ Finset.range h, (1 : ℝ) / 16 ^ (i + 1) :=
    Finset.sum_congr rfl fun i hi => by rw [hrun i (Finset.mem_range.1 hi)]; simp
  change tl e k = _ at split
  rw [h1, geo16_fin] at split
  have hn : 0 ≤ realOfDigits 16 (fun i => e (k + (h + i))) := tsum_nonneg fun i => by positivity
  have hp : (0 : ℝ) < 16 ^ h := by positivity
  have := tl_lt he h0 k
  constructor
  · rw [split]
    have : 0 ≤ realOfDigits 16 (fun i => e (k + (h + i))) / 16 ^ h := by positivity
    have e2 : (2 : ℝ) / 5 + 3 * ((1 - 1 / 16 ^ h) / 15) = 3 / 5 - 1 / (5 * 16 ^ h) := by
      field_simp; ring
    linarith
  · linarith

/-! ## Digits by arithmetic mod 5 -/

theorem six_digit (A : ℕ) {u : ℝ} (h1 : (A : ℝ) / 5 ≤ u) (h2 : u < A / 5 + 1 / 10) :
    ⌊2 * Int.fract u⌋ = if 3 ≤ A % 5 then 1 else 0 := by
  have hA : (A : ℝ) = 5 * (A / 5 : ℕ) + (A % 5 : ℕ) := by exact_mod_cast (Nat.div_add_mod A 5).symm
  have hq : A % 5 < 5 := Nat.mod_lt _ (by norm_num)
  set Q := A / 5
  set q := A % 5
  have hf : Int.fract u = u - Q := by
    rw [Int.fract_eq_iff]
    refine ⟨by rw [hA] at h1; linarith, ?_, ⟨Q, by push_cast; ring⟩⟩
    have : (q : ℝ) ≤ 4 := by exact_mod_cast (by omega : q ≤ 4)
    rw [hA] at h2; linarith
  rw [hf, Int.floor_eq_iff]
  rw [hA] at h1 h2
  interval_cases q <;> norm_num at h1 h2 ⊢ <;> constructor <;> linarith

theorem nine_digit (B : ℕ) {u : ℝ} (h1 : (B : ℝ) / 5 - 1 / 10 ≤ u) (h2 : u < B / 5) :
    ⌊2 * Int.fract u⌋ = if B % 5 = 0 ∨ 3 ≤ B % 5 then 1 else 0 := by
  have hB : (B : ℝ) = 5 * (B / 5 : ℕ) + (B % 5 : ℕ) := by exact_mod_cast (Nat.div_add_mod B 5).symm
  have hq : B % 5 < 5 := Nat.mod_lt _ (by norm_num)
  set Q := B / 5
  set q := B % 5
  rcases Nat.eq_zero_or_pos q with h0 | hpos
  · have hf : Int.fract u = u - (Q - 1 : ℤ) := by
      rw [Int.fract_eq_iff]
      rw [hB, h0] at h1 h2
      push_cast at h1 h2 ⊢
      refine ⟨by linarith, by linarith, ⟨Q - 1, by push_cast; ring⟩⟩
    rw [hf, Int.floor_eq_iff, if_pos (Or.inl h0)]
    rw [hB, h0] at h1 h2
    push_cast at h1 h2 ⊢
    constructor <;> linarith
  · have hf : Int.fract u = u - Q := by
      rw [Int.fract_eq_iff]
      have : (1 : ℝ) ≤ q := by exact_mod_cast hpos
      have : (q : ℝ) ≤ 4 := by exact_mod_cast (by omega : q ≤ 4)
      rw [hB] at h1 h2
      refine ⟨by linarith, by linarith, ⟨Q, by push_cast; ring⟩⟩
    rw [hf, Int.floor_eq_iff]
    rw [hB] at h1 h2
    interval_cases q <;> norm_num at h1 h2 ⊢ <;> constructor <;> linarith

/-! ## The binary digits of `m x` inside a run -/

/-- The fractional part of `2^(4k+r) m x` is that of `2^r m · fract (16^k x)`. -/
theorem fract_digit (m k r : ℕ) (y : ℝ) :
    Int.fract (2 ^ (4 * k + r) * ((m : ℝ) * y)) =
      Int.fract (2 ^ r * m * Int.fract (16 ^ k * y)) := by
  have h16 : (2 : ℝ) ^ (4 * k + r) = 2 ^ r * 16 ^ k := by
    rw [pow_add, pow_mul]; norm_num; ring
  have e1 : (2 : ℝ) ^ (4 * k + r) * ((m : ℝ) * y) =
      ((2 ^ r * m * ⌊16 ^ k * y⌋ : ℤ) : ℝ) + 2 ^ r * m * Int.fract (16 ^ k * y) := by
    rw [h16]
    push_cast
    have := Int.floor_add_fract (16 ^ k * y)
    linear_combination (-(2 ^ r * (m : ℝ))) * this
  rw [e1, Int.fract_intCast_add]

/-- **Six runs.**  If the selector is `0` on `[k, k + h)` and `16 m < 16^h`, digit `4k + r` of
`m x` is `[2^(r+1) m mod 5 ≥ 3]`. -/
theorem six_dg (he : ∀ j, e j < 2) {m k h r : ℕ} (hh : 16 * m < 16 ^ h) (hr : r < 4)
    (hrun : ∀ i < h, e (k + i) = 0) :
    (dg ((m : ℝ) * xe e) (4 * k + r) : ℤ) = if 3 ≤ 2 ^ (r + 1) * m % 5 then 1 else 0 := by
  rw [PairSqrtCount.dg_eq_floor, fract_digit]
  obtain ⟨t1, t2⟩ := six_tail he hrun
  apply six_digit
  · push_cast
    have : (0 : ℝ) ≤ 2 ^ r * m := by positivity
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left t1 this]
  · push_cast
    have h16 : (16 : ℝ) * m < 16 ^ h := by exact_mod_cast hh
    have hr8 : (2 : ℝ) ^ r ≤ 8 := by
      have : 2 ^ r ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast this.trans (by norm_num)
    have hp : (0 : ℝ) < 16 ^ h := by positivity
    have hm : (0 : ℝ) ≤ 2 ^ r * m := by positivity
    have key : (2 : ℝ) ^ r * m * (1 / (5 * 16 ^ h)) < 1 / 10 := by
      rw [show (2 : ℝ) ^ r * m * (1 / (5 * 16 ^ h)) = 2 ^ r * m / (5 * 16 ^ h) by ring,
        div_lt_iff₀ (by positivity)]
      nlinarith
    calc (2 : ℝ) ^ r * m * Int.fract (16 ^ k * xe e)
        ≤ 2 ^ r * m * (2 / 5 + 1 / (5 * 16 ^ h)) := by gcongr
      _ = 2 ^ (r + 1) * m / 5 + 2 ^ r * m * (1 / (5 * 16 ^ h)) := by ring
      _ < 2 ^ (r + 1) * m / 5 + 1 / 10 := by linarith

/-- **Nine runs.**  If the selector is `1` on `[k, k + h)` (and `0` arbitrarily late) and
`16 m < 16^h`, digit `4k + r` of `m x` is `[3 · 2^r m mod 5 ∈ {0, 3, 4}]`. -/
theorem nine_dg (he : ∀ j, e j < 2) (h0 : ∀ N, ∃ j, N ≤ j ∧ e j = 0) {m k h r : ℕ} (hm : 1 ≤ m)
    (hh : 16 * m < 16 ^ h) (hr : r < 4) (hrun : ∀ i < h, e (k + i) = 1) :
    (dg ((m : ℝ) * xe e) (4 * k + r) : ℤ) =
      if 3 * 2 ^ r * m % 5 = 0 ∨ 3 ≤ 3 * 2 ^ r * m % 5 then 1 else 0 := by
  rw [PairSqrtCount.dg_eq_floor, fract_digit]
  obtain ⟨t1, t2⟩ := nine_tail he h0 hrun
  have hpos : (0 : ℝ) < 2 ^ r * m := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    positivity
  apply nine_digit
  · push_cast
    have h16 : (16 : ℝ) * m ≤ 16 ^ h := by exact_mod_cast hh.le
    have hr8 : (2 : ℝ) ^ r ≤ 8 := by
      have : 2 ^ r ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast this.trans (by norm_num)
    have key : (2 : ℝ) ^ r * m * (1 / (5 * 16 ^ h)) ≤ 1 / 10 := by
      rw [show (2 : ℝ) ^ r * m * (1 / (5 * 16 ^ h)) = 2 ^ r * m / (5 * 16 ^ h) by ring,
        div_le_iff₀ (by positivity)]
      nlinarith
    calc (3 : ℝ) * 2 ^ r * m / 5 - 1 / 10 ≤ 2 ^ r * m * (3 / 5 - 1 / (5 * 16 ^ h)) := by
          nlinarith
      _ ≤ 2 ^ r * m * Int.fract (16 ^ k * xe e) := by gcongr
  · push_cast
    calc (2 : ℝ) ^ r * m * Int.fract (16 ^ k * xe e) < 2 ^ r * m * (3 / 5) := by gcongr
      _ = 3 * 2 ^ r * m / 5 := by ring

/-- Two ones per deep nibble when `5 ∤ m`; `0` (six) or `4` (nine) when `5 ∣ m`. -/
theorem six_ones (m : ℕ) :
    ∑ r ∈ Finset.range 4, (if 3 ≤ 2 ^ (r + 1) * m % 5 then (1 : ℤ) else 0) =
      if m % 5 = 0 then 0 else 2 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  have : m % 5 < 5 := Nat.mod_lt _ (by norm_num)
  have e : ∀ c, c * m % 5 = c * (m % 5) % 5 := fun c => by
    rw [Nat.mul_mod, Nat.mul_mod c (m % 5), Nat.mod_mod]
  simp only [e]
  interval_cases (m % 5) <;> decide

theorem nine_ones (m : ℕ) :
    ∑ r ∈ Finset.range 4, (if 3 * 2 ^ r * m % 5 = 0 ∨ 3 ≤ 3 * 2 ^ r * m % 5 then (1 : ℤ) else 0) =
      if m % 5 = 0 then 4 else 2 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  have : m % 5 < 5 := Nat.mod_lt _ (by norm_num)
  have e : ∀ c, c * m % 5 = c * (m % 5) % 5 := fun c => by
    rw [Nat.mul_mod, Nat.mul_mod c (m % 5), Nat.mod_mod]
  simp only [e]
  interval_cases (m % 5) <;> decide

end NormalNumbers.SqrtTwoRoutes.HexSixNine
