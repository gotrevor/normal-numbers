/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.MenuCoverEleven

/-!
# Menu covers at rate `(2^L - 1)^q · Σ m < 2^(qL)` force any word of length `L`

The general counting bridge, for an arbitrary binary word.

* `code_add`: `code (a + b) z = code a z · 2^b + code b (2^a z)`.
* `avoidBlocks L w q`: codes in `[0, 2^(qL))` none of whose `q` aligned `L`-bit blocks equals `w`.
  `card_avoidBlocks`: at most `(2^L - 1)^q` of them.
* `code_mem_avoidBlocks`: if the word with code `w` occurs at none of the aligned offsets
  `0, L, …, (q-1)L` of `z`, then `code (qL) z ∈ avoidBlocks L w q`.
* **`recurs_of_menu_cover`**: suppose `W` is a binary word of length `L ≥ 1` and
  `(2^L - 1)^q · Σ_{m ∈ M} m < 2^(qL)`.  Suppose also that every `qL`-bit code recurs late in
  some `m x` with `m ∈ M`, the winner possibly depending on the code.  Then `W` occurs in `x` at
  arbitrarily late positions.

**Weight.**  The general sufficient condition behind `MenuCoverEleven`: a menu ladder whose
multiplier sums grow more slowly than `(2^L / (2^L - 1))^q` at width `qL`, for every `L`, would
make `x` disjunctive.  No such cover is claimed for `√2`.
-/

namespace NormalNumbers.SqrtTwoRoutes.MenuCoverWord

open NormalNumbers NormalNumbers.SqrtTwoRoutes.MenuCount
open NormalNumbers.SqrtTwoRoutes.MenuCoverEleven

/-- **Splitting a code**: the top `a` bits, then the next `b` bits. -/
theorem code_add (a b : ℕ) (z : ℝ) :
    code (a + b) z = code a z * 2 ^ b + code b ((2 : ℝ) ^ a * z) := by
  unfold MenuCount.code
  set w := Int.fract z with hw
  have hfr : Int.fract ((2 : ℝ) ^ a * w) = Int.fract ((2 : ℝ) ^ a * z) := by
    have h : (2 : ℝ) ^ a * w = 2 ^ a * z - ((2 ^ a * ⌊z⌋ : ℤ) : ℝ) := by
      rw [hw, Int.fract]; push_cast; ring
    rw [h, Int.fract_sub_intCast]
  have h := Int.floor_add_fract ((2 : ℝ) ^ a * w)
  rw [hfr] at h
  have e : (2 : ℝ) ^ (a + b) * w
      = ((⌊(2 : ℝ) ^ a * w⌋ * 2 ^ b : ℤ) : ℝ) + 2 ^ b * Int.fract ((2 : ℝ) ^ a * z) := by
    push_cast
    rw [pow_add]
    linear_combination (-(2 : ℝ) ^ b) * h
  rw [e, Int.floor_intCast_add]

/-- Codes of width `qL` with no aligned `L`-block equal to `w`. -/
noncomputable def avoidBlocks (L : ℕ) (w : ℤ) : ℕ → Finset ℤ
  | 0 => {0}
  | (q + 1) => ((avoidBlocks L w q) ×ˢ ((Finset.Ico (0 : ℤ) (2 ^ L)).erase w)).image
      fun p => p.2 * 2 ^ (q * L) + p.1

theorem card_avoidBlocks (L : ℕ) (w : ℤ) (hw : w ∈ Finset.Ico (0 : ℤ) (2 ^ L)) :
    ∀ q, (avoidBlocks L w q).card ≤ (2 ^ L - 1) ^ q
  | 0 => by simp [avoidBlocks]
  | (q + 1) => by
    have ih := card_avoidBlocks L w hw q
    have hc : ((Finset.Ico (0 : ℤ) (2 ^ L)).erase w).card = 2 ^ L - 1 := by
      have h2 : ((2 : ℤ) ^ L).toNat = 2 ^ L := by
        rw [show (2 : ℤ) ^ L = ((2 ^ L : ℕ) : ℤ) by push_cast; ring]; exact Int.toNat_natCast _
      rw [Finset.card_erase_of_mem hw, Int.card_Ico, sub_zero, h2]
    calc (avoidBlocks L w (q + 1)).card
        ≤ ((avoidBlocks L w q) ×ˢ ((Finset.Ico (0 : ℤ) (2 ^ L)).erase w)).card :=
          Finset.card_image_le
      _ = (avoidBlocks L w q).card * (2 ^ L - 1) := by rw [Finset.card_product, hc]
      _ ≤ (2 ^ L - 1) ^ q * (2 ^ L - 1) := Nat.mul_le_mul_right _ ih
      _ = (2 ^ L - 1) ^ (q + 1) := by rw [pow_succ]

/-- **No aligned block equal to `w` puts the code in `avoidBlocks`.**  Blocks are read with the
first `L` bits on top: `code ((q+1)L) z = code L z · 2^(qL) + code (qL) (2^L z)`. -/
theorem code_mem_avoidBlocks (L : ℕ) (w : ℤ) :
    ∀ q (z : ℝ), (∀ j < q, code L ((2 : ℝ) ^ (j * L) * z) ≠ w) →
      code (q * L) z ∈ avoidBlocks L w q
  | 0, z, _ => by
    simp only [zero_mul, avoidBlocks, Finset.mem_singleton]
    have := code_nonneg 0 z; have := code_lt 0 z; simp at *; omega
  | (q + 1), z, h => by
    have hsplit := code_add L (q * L) z
    rw [show L + q * L = (q + 1) * L by ring] at hsplit
    rw [hsplit]
    have hrest : code (q * L) ((2 : ℝ) ^ L * z) ∈ avoidBlocks L w q := by
      refine code_mem_avoidBlocks L w q _ fun j hj => ?_
      have := h (j + 1) (by omega)
      convert this using 2
      rw [show (j + 1) * L = j * L + L by ring, pow_add]; ring
    have htop : code L z ∈ (Finset.Ico (0 : ℤ) (2 ^ L)).erase w := by
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_Ico.mpr ⟨code_nonneg _ _, code_lt _ _⟩⟩
      have := h 0 (by omega)
      simpa using this
    exact Finset.mem_image.mpr ⟨(_, _), Finset.mem_product.mpr ⟨hrest, htop⟩, rfl⟩

/-- **Occurrence is a code value.** -/
theorem occursAt_iff_code (x : ℝ) (W : List ℕ) (hW : ∀ d ∈ W, d < 2) (n : ℕ) :
    OccursAt 2 x W n ↔ code W.length ((2 : ℝ) ^ n * x) = (blockNatVal 2 W : ℤ) := by
  rw [occursAt_iff_orbit_mem 2 le_rfl x W hW n]
  unfold orbit MenuCount.code
  have hfr : Int.fract (x * (2 : ℕ) ^ n) = Int.fract ((2 : ℝ) ^ n * x) := by
    rw [Nat.cast_ofNat, mul_comm]
  rw [hfr, Int.floor_eq_iff, Set.mem_Ico]
  have hp : (0 : ℝ) < 2 ^ W.length := by positivity
  simp only [Nat.cast_ofNat]
  push_cast
  rw [div_le_iff₀ hp, lt_div_iff₀ hp]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- **A menu cover at rate `(2^L - 1)^q · Σ m < 2^(qL)` forces the word `W`.** -/
theorem recurs_of_menu_cover (x : ℝ) (W : List ℕ) (hW : ∀ d ∈ W, d < 2) (q : ℕ)
    (M : Finset ℕ) (hM : ∀ m ∈ M, 0 < m)
    (hrate : (2 ^ W.length - 1) ^ q * ∑ m ∈ M, m < 2 ^ (q * W.length))
    (hcover : ∀ c ∈ Finset.Ico (0 : ℤ) (2 ^ (q * W.length)), ∃ m ∈ M, ∀ N, ∃ n ≥ N,
      code (q * W.length) ((2 : ℝ) ^ n * ((m : ℝ) * x)) = c) :
    ∀ N, ∃ n ≥ N, OccursAt 2 x W n := by
  by_contra! hno
  obtain ⟨N₀, hN₀⟩ := hno
  set L := W.length
  set v : ℤ := (blockNatVal 2 W : ℤ)
  have hv : v ∈ Finset.Ico (0 : ℤ) (2 ^ L) := by
    refine Finset.mem_Ico.mpr ⟨by positivity, ?_⟩
    have := blockNatVal_lt 2 W hW
    simp only [v, L]
    exact_mod_cast this
  refine cover_contra (q * L) M hM x (avoidBlocks L v q) N₀ (fun n hn => ?_) ?_ ?_
  · refine code_mem_avoidBlocks L v q _ fun j _ hc => hN₀ (n + j * L) (by omega) ?_
    rw [occursAt_iff_code x W hW]
    rw [show (2 : ℝ) ^ (n + j * L) * x = 2 ^ (j * L) * (2 ^ n * x) by rw [pow_add]; ring]
    exact hc
  · exact (Nat.mul_le_mul_right _ (card_avoidBlocks L v hv q)).trans_lt hrate
  · intro c hc
    obtain ⟨m, hm, hrec⟩ := hcover c hc
    obtain ⟨n, hn, hcode⟩ := hrec N₀
    exact ⟨m, hm, n, hn, hcode⟩

end NormalNumbers.SqrtTwoRoutes.MenuCoverWord
