/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.PellBeatty11
import NormalNumbers.SqrtTwoRoutes.WindowedBlockReal

/-!
# Two seven-bit words in `√2`, `3√2` or `5√2` force `11` in unscaled `√2`

* **`eleven_of_words`**: if `0101111` or `0111011` occurs at `n` in `m √2` for some
  `m ∈ {1, 3, 5}`, then `11` occurs in `√2` at `n + i` for some `i ≤ 8`.  This is an elementary
  interval pullback.  An arbitrarily late hit of either word, in any of the three streams
  (varying freely), therefore gives `11` recurrence in `√2`.
* `six_bit_controls`: every one of the `64` six-bit words is produced from some terminating,
  `11`-free nine-bit input by one of `m = 1, 3, 5`.  So six-bit completeness of the union cannot
  force `11`, and seven bits is the first width where a pullback can.

**Weight.**  A sharp finite target for the multiplier route, not a recurrence: neither word is
asserted to recur in any `m √2`.  It names exactly what a menu theorem for `√2` would have to
deliver.  See `MenuCount` for the general rate: a menu cover of all `k`-bit words is
incompatible with an allowed set `A` once `|A| · Σ m < 2^k`.
-/

namespace NormalNumbers.SqrtTwoRoutes.SevenBitPullback
open NormalNumbers NormalNumbers.SqrtTwoRoutes.PellBeatty11
open NormalNumbers.SqrtTwoRoutes.TripleCountFive
open NormalNumbers.SqrtTwoRoutes.TwoFrequency
open NormalNumbers.SqrtTwoRoutes.WindowedBlock

/-- A dyadic interval whose entries have adjacent ones at offset i. -/
private theorem inside (u : ℝ) (i : ℕ) (j : ℤ)
    (lo : (j:ℝ)+3/4 ≤ 2^i*u) (hi : 2^i*u < (j:ℝ)+1) :
    3/4 ≤ Int.fract (2^i*u) := by rw [fract_eq_sub j (by linarith) hi]; linarith

/-- A seven-bit code in any of the three scaled streams forces 11 in the input
at an offset of at most eight. Codes 47 and 59 are 0101111 and 0111011. -/
theorem preimage (u : ℝ) (hu : 0 ≤ u ∧ u < 1) (m : ℕ)
    (hm : m=1 ∨ m=3 ∨ m=5) (c : ℤ) (hc : c=47 ∨ c=59)
    (hit : ⌊128 * Int.fract ((m:ℝ)*u)⌋ = c) :
    ∃ i : ℕ, i ≤ 8 ∧ 3/4 ≤ Int.fract (2^i*u) := by
  set z : ℤ := ⌊(m:ℝ)*u⌋ with hz
  have hl := Int.floor_le (128 * Int.fract ((m:ℝ)*u))
  have hh := Int.lt_floor_add_one (128 * Int.fract ((m:ℝ)*u))
  have hf : Int.fract ((m:ℝ)*u) = (m:ℝ)*u - z := rfl
  rw [hit, hf] at hl hh
  have zl : 0 ≤ z := Int.floor_nonneg.mpr (mul_nonneg (by positivity) hu.1)
  have hm0 : 0 < (m:ℝ) := by rcases hm with h|h|h <;> subst m <;> norm_num
  have zh : z < (m:ℤ) := by
    rw [hz, Int.floor_lt]; push_cast; simpa using mul_lt_mul_of_pos_left hu.2 hm0
  clear hz hf hit
  clear_value z
  rcases hm with rfl|rfl|rfl
  · rcases hc with rfl|rfl
    · have : z = 0 := by omega
      subst z
      norm_num at hl hh
      exact ⟨5,by decide,inside u 5 11 (by norm_num; linarith) (by norm_num; linarith)⟩
    · have : z = 0 := by omega
      subst z
      norm_num at hl hh
      exact ⟨2,by decide,inside u 2 1 (by norm_num; linarith) (by norm_num; linarith)⟩
  · rcases hc with rfl|rfl
    · norm_num at zh
      interval_cases z
      · norm_num at hl hh
        exact ⟨6,by decide,inside u 6 7 (by norm_num; linarith) (by norm_num; linarith)⟩
      · norm_num at hl hh
        exact ⟨2,by decide,inside u 2 1 (by norm_num; linarith) (by norm_num; linarith)⟩
      · norm_num at hl hh
        exact ⟨0,by decide,inside u 0 0 (by norm_num; linarith) (by norm_num; linarith)⟩
    · norm_num at zh
      interval_cases z
      · norm_num at hl hh
        exact ⟨6,by decide,inside u 6 9 (by norm_num; linarith) (by norm_num; linarith)⟩
      · norm_num at hl hh
        exact ⟨4,by decide,inside u 4 7 (by norm_num; linarith) (by norm_num; linarith)⟩
      · norm_num at hl hh
        exact ⟨0,by decide,inside u 0 0 (by norm_num; linarith) (by norm_num; linarith)⟩
  · rcases hc with rfl|rfl
    · norm_num at zh
      interval_cases z
      · norm_num at hl hh
        by_cases cut0 : u < (19:ℝ)/256
        · exact ⟨8,by decide,inside u 8 18 (by norm_num; linarith) (by norm_num; linarith)⟩
        exact ⟨6,by decide,inside u 6 4 (by norm_num; linarith) (by norm_num; linarith)⟩
      · norm_num at hl hh
        exact ⟨5,by decide,inside u 5 8 (by norm_num; linarith) (by norm_num; linarith)⟩
      · norm_num at hl hh
        exact ⟨3,by decide,inside u 3 3 (by norm_num; linarith) (by norm_num; linarith)⟩
      · norm_num at hl hh
        exact ⟨4,by decide,inside u 4 10 (by norm_num; linarith) (by norm_num; linarith)⟩
      · norm_num at hl hh
        exact ⟨0,by decide,inside u 0 0 (by norm_num; linarith) (by norm_num; linarith)⟩
    · norm_num at zh
      interval_cases z
      · norm_num at hl hh
        exact ⟨7,by decide,inside u 7 11 (by norm_num; linarith) (by norm_num; linarith)⟩
      · norm_num at hl hh
        by_cases cut0 : u < (75:ℝ)/256
        · exact ⟨8,by decide,inside u 8 74 (by norm_num; linarith) (by norm_num; linarith)⟩
        exact ⟨6,by decide,inside u 6 18 (by norm_num; linarith) (by norm_num; linarith)⟩
      · norm_num at hl hh
        exact ⟨5,by decide,inside u 5 15 (by norm_num; linarith) (by norm_num; linarith)⟩
      · norm_num at hl hh
        exact ⟨2,by decide,inside u 2 2 (by norm_num; linarith) (by norm_num; linarith)⟩
      · norm_num at hl hh
        exact ⟨1,by decide,inside u 1 1 (by norm_num; linarith) (by norm_num; linarith)⟩

/-- An actual hit in the binary orbit of a multiple gives a local hit in sqrt(2). -/
theorem eleven_of_hit (n m : ℕ) (hm : m=1 ∨ m=3 ∨ m=5)
    (h : ⌊128*orb ((m:ℝ)*Real.sqrt 2) n⌋ = 47 ∨
         ⌊128*orb ((m:ℝ)*Real.sqrt 2) n⌋ = 59) :
    ∃ i ≤ 8, OccursAt 2 (Real.sqrt 2) [1,1] (n+i) := by
  rw [orb_mul] at h
  change ⌊128*Int.fract ((m:ℝ)*y n)⌋ = 47 ∨ ⌊128*Int.fract ((m:ℝ)*y n)⌋ = 59 at h
  obtain ⟨i,hi,hh⟩ := preimage (y n) ⟨y_nonneg _,y_lt_one _⟩ m hm _ h rfl
  exact ⟨i,hi,(occurs11_iff _).mpr ⟨by rwa [y_add], y_lt_one _⟩⟩

private theorem floor_of_occurs (x : ℝ) (n : ℕ) (w : List ℕ)
    (hw : ∀ d ∈ w, d < 2) (hl : w.length = 7) (h : OccursAt 2 x w n) :
    ⌊128*orb x n⌋ = (blockNatVal 2 w : ℤ) := by
  have h' := (occursAt_iff_orbit_mem 2 le_rfl x w hw n).mp h
  have he : orbit 2 x n = orb x n := by unfold orbit orb; push_cast; rw [mul_comm]
  rw [hl, he] at h'
  obtain ⟨lo,hi⟩ := h'
  norm_num at lo hi
  apply Int.floor_eq_iff.mpr
  push_cast
  constructor <;> linarith

theorem eleven_of_words (n m : ℕ) (hm : m=1 ∨ m=3 ∨ m=5)
    (h : OccursAt 2 ((m:ℝ)*Real.sqrt 2) [0,1,0,1,1,1,1] n ∨
         OccursAt 2 ((m:ℝ)*Real.sqrt 2) [0,1,1,1,0,1,1] n) :
    ∃ i ≤ 8, OccursAt 2 (Real.sqrt 2) [1,1] (n+i) := by
  apply eleven_of_hit n m hm
  rcases h with h|h
  · exact Or.inl (floor_of_occurs _ _ _ (by decide) rfl h)
  · exact Or.inr (floor_of_occurs _ _ _ (by decide) rfl h)

set_option maxRecDepth 4096 in
/-- Every six-bit output code occurs at a terminating, 11-free nine-bit input
under at least one of the three multipliers. -/
theorem six_bit_controls : ∀ c : Fin 64, ((List.range 512).any fun a =>
    (a &&& (a / 2)) == 0 && ([1,3,5] : List ℕ).any fun m =>
      ((m*a)%512)/8 == c.val) = true := by decide

end NormalNumbers.SqrtTwoRoutes.SevenBitPullback
