/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.CoverControl


/-!
# A certified interval bit is the actual digit of the multiple

* `floor_sound`: if the integer endpoints `f a / D` and `(f (a + 1) - 1) / D` agree, then
  `floor (f z) = f a / D` for every real `z` with `a <= D z < a + 1`.
* **`digit_sound`**: with `f = m 2^(i+1)`, that common floor's parity is the binary digit
  `dg (m z) i`.

Weight.  Finite arithmetic bridge used by `CoverMultiples`.  Nothing about `sqrt 2`.
-/

namespace NormalNumbers.SqrtTwoRoutes.BlockIntervalBit

/-- Exact integer endpoints agree on the floor over the whole half-open cell. -/
theorem floor_sound (f a D : ℕ) (hf : 0 < f) (hD : 0 < D)
    (heq : f*a/D = (f*(a+1)-1)/D) {z : ℝ}
    (hl : (a : ℝ) ≤ D*z) (hu : D*z < (a:ℝ)+1) :
    ⌊(f:ℝ)*z⌋ = (↑(f*a/D) : ℤ) := by
  have low := Nat.div_mul_le_self (f*a) D
  have high := Nat.lt_mul_div_succ (f*(a+1)-1) hD
  rw [← heq] at high
  have upper : f*(a+1) ≤ D*(f*a/D+1) := by omega
  have lowR : (↑(f*a/D) : ℝ)*D ≤ (f:ℝ)*a := by exact_mod_cast low
  have highR : (f:ℝ)*((a:ℝ)+1) ≤ (D:ℝ)*(↑(f*a/D)+1) := by exact_mod_cast upper
  have hfR : 0 < (f:ℝ) := by exact_mod_cast hf
  have hDR : 0 < (D:ℝ) := by exact_mod_cast hD
  rw [Int.floor_eq_iff, Int.cast_natCast]
  constructor
  · apply le_of_mul_le_mul_right _ hDR
    calc
      _ ≤ (f:ℝ)*a := lowR
      _ ≤ (f:ℝ)*(D*z) := mul_le_mul_of_nonneg_left hl hfR.le
      _ = _ := by ring
  · apply lt_of_mul_lt_mul_right _ hDR.le
    calc
      _ = (f:ℝ)*(D*z) := by ring
      _ < (f:ℝ)*(a+1) := mul_lt_mul_of_pos_left hu hfR
      _ ≤ _ := by simpa [mul_comm] using highR

open NormalNumbers NormalNumbers.Adder NormalNumbers.SqrtTwoRoutes.TriplePin

/-- A bit certified by the endpoint test is the actual binary digit of the multiple. -/
theorem digit_sound (m i a D : ℕ) (hm : 0 < m) (hD : 0 < D)
    (heq : m*2^(i+1)*a/D = (m*2^(i+1)*(a+1)-1)/D) {z : ℝ}
    (hl : (a : ℝ) ≤ D*z) (hu : D*z < (a:ℝ)+1) :
    dg ((m:ℝ)*z) i = m*2^(i+1)*a/D % 2 := by
  have hf := floor_sound (m*2^(i+1)) a D (by positivity) hD heq hl hu
  have hd := dg_eq ((m:ℝ)*z) i
  unfold rdigit at hd
  rw [show (m:ℝ)*z*2^(i+1) = (↑(m*2^(i+1) : ℕ) : ℝ)*z by push_cast; ring, hf] at hd
  clear heq hf hl hu
  have hr := dg_le ((m:ℝ)*z) i
  omega

end NormalNumbers.SqrtTwoRoutes.BlockIntervalBit
