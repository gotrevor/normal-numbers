/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib

/-!
# Counting bridge: a multiplier menu multiplies the number of visible `k`-bit words by `Σ m`

A counting bridge, for the question of whether a ladder of
multiplier-menu results can ever reach the unscaled headline.

For a real `z`, the `k`-bit code of `z` is `⌊2^k fract z⌋ ∈ [0, 2^k)`.

* `code_mul`: for `m : ℕ`,
  `⌊2^k fract (m z)⌋ = m ⌊2^k fract z⌋ + ⌊m fract (2^k z)⌋ - 2^k ⌊m fract z⌋`.  So the output
  code is `m a + r (mod 2^k)` with `a` the input code and `0 ≤ r < m`.
* `codes_mul_subset`, `card_codes_mul_le`: over any finite set `S` of start positions, the codes
  of `m x` number at most `m` times the codes of `x`.
* **`card_menu_le`**: the union over a finite menu `M` of the codes of `m x` has at most
  `(codes of x) · Σ_{m ∈ M} m` elements.  The winning multiplier may differ for every word.

**Weight.**  An elementary counting lemma that calibrates menu results.  A menu can enlarge the
visible word set only by the factor `Σ m`.  If `x` eventually omits a fixed word, then
`|B_x(k)| ≤ 2^k (1 - 2^-L)^⌊k/L⌋`, which is not formalized here.  So a ladder of menus that
covers all `2^k` words at arbitrarily large `k`, with `log Σ m = o(k)`, would make `x`
disjunctive.  Fixed-width menu theorems never supply that rate.  Nothing is claimed for `√2`.
-/

namespace NormalNumbers.SqrtTwoRoutes.MenuCount

/-- The `k`-bit code of `z`: `⌊2^k fract z⌋`. -/
noncomputable def code (k : ℕ) (z : ℝ) : ℤ := ⌊(2 : ℝ) ^ k * Int.fract z⌋

theorem code_nonneg (k : ℕ) (z : ℝ) : 0 ≤ code k z :=
  Int.floor_nonneg.mpr (mul_nonneg (by positivity) (Int.fract_nonneg z))

theorem code_lt (k : ℕ) (z : ℝ) : code k z < 2 ^ k := by
  unfold code
  rw [Int.floor_lt]
  push_cast
  have := Int.fract_lt_one z
  have h : (0 : ℝ) < 2 ^ k := by positivity
  nlinarith

/-- **The output code of `m z`**, exactly. -/
theorem code_mul (k m : ℕ) (z : ℝ) :
    code k ((m : ℝ) * z) = (m : ℤ) * code k z + ⌊(m : ℝ) * Int.fract ((2 : ℝ) ^ k * Int.fract z)⌋
      - 2 ^ k * ⌊(m : ℝ) * Int.fract z⌋ := by
  set w := Int.fract z with hw
  have hmz : Int.fract ((m : ℝ) * z) = Int.fract ((m : ℝ) * w) := by
    have : (m : ℝ) * z = (m : ℝ) * w + ((m * ⌊z⌋ : ℤ) : ℝ) := by
      rw [hw, Int.fract]; push_cast; ring
    rw [this, Int.fract_add_intCast]
  unfold code
  rw [hmz]
  set A := ⌊(2 : ℝ) ^ k * w⌋
  set t := Int.fract ((2 : ℝ) ^ k * w)
  have hA : (2 : ℝ) ^ k * w = A + t := (Int.floor_add_fract _).symm
  have key : (2 : ℝ) ^ k * Int.fract ((m : ℝ) * w)
      = (((m : ℤ) * A - 2 ^ k * ⌊(m : ℝ) * w⌋ : ℤ) : ℝ) + (m : ℝ) * t := by
    rw [Int.fract]; push_cast
    linear_combination (m : ℝ) * hA
  rw [key, Int.floor_intCast_add]
  ring

/-- The residue the output code is congruent to, with its carry `r ∈ [0, m)`. -/
theorem code_mul_mod (k m : ℕ) (hm : 0 < m) (z : ℝ) :
    ∃ r : ℤ, 0 ≤ r ∧ r < m ∧ code k ((m : ℝ) * z) = ((m : ℤ) * code k z + r) % 2 ^ k := by
  set t := Int.fract ((2 : ℝ) ^ k * Int.fract z)
  refine ⟨⌊(m : ℝ) * t⌋, Int.floor_nonneg.mpr (by positivity), ?_, ?_⟩
  · rw [Int.floor_lt]; push_cast
    have := Int.fract_lt_one ((2 : ℝ) ^ k * Int.fract z)
    have : (0 : ℝ) < m := by exact_mod_cast hm
    nlinarith
  · have h := code_mul k m z
    have h0 := code_nonneg k ((m : ℝ) * z)
    have h1 := code_lt k ((m : ℝ) * z)
    rw [← Int.emod_emod_of_dvd _ (dvd_refl _)]
    rw [show (m : ℤ) * code k z + ⌊(m : ℝ) * t⌋
        = code k ((m : ℝ) * z) + 2 ^ k * ⌊(m : ℝ) * Int.fract z⌋ by rw [h]; ring]
    rw [Int.add_mul_emod_self_left, Int.emod_emod_of_dvd _ (dvd_refl _),
      Int.emod_eq_of_lt h0 h1]

/-- The codes of `x` read at the start positions `S`. -/
noncomputable def codes (k : ℕ) (x : ℝ) (S : Finset ℕ) : Finset ℤ :=
  S.image fun n => code k ((2 : ℝ) ^ n * x)

theorem codes_mul_subset (k m : ℕ) (hm : 0 < m) (x : ℝ) (S : Finset ℕ) :
    codes k ((m : ℝ) * x) S ⊆
      ((codes k x S) ×ˢ (Finset.Ico (0 : ℤ) m)).image
        (fun p => ((m : ℤ) * p.1 + p.2) % 2 ^ k) := by
  intro c hc
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨r, hr0, hr1, hr⟩ := code_mul_mod k m hm ((2 : ℝ) ^ n * x)
  refine Finset.mem_image.mpr ⟨(code k ((2 : ℝ) ^ n * x), r), ?_, ?_⟩
  · exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨n, hn, rfl⟩, Finset.mem_Ico.mpr ⟨hr0, hr1⟩⟩
  · simp only
    rw [show (2 : ℝ) ^ n * ((m : ℝ) * x) = (m : ℝ) * ((2 : ℝ) ^ n * x) by ring, hr]

/-- **One multiplier**: at most `m` times as many codes. -/
theorem card_codes_mul_le (k m : ℕ) (hm : 0 < m) (x : ℝ) (S : Finset ℕ) :
    (codes k ((m : ℝ) * x) S).card ≤ (codes k x S).card * m := by
  calc (codes k ((m : ℝ) * x) S).card
      ≤ (((codes k x S) ×ˢ (Finset.Ico (0 : ℤ) m)).image _).card :=
        Finset.card_le_card (codes_mul_subset k m hm x S)
    _ ≤ ((codes k x S) ×ˢ (Finset.Ico (0 : ℤ) m)).card := Finset.card_image_le
    _ = (codes k x S).card * m := by rw [Finset.card_product]; simp

/-- **A whole menu**: the union of the code sets of `m x`, `m ∈ M`, has at most
`(codes of x) · Σ m` elements.  Different multipliers may win for different words. -/
theorem card_menu_le (k : ℕ) (M : Finset ℕ) (hM : ∀ m ∈ M, 0 < m) (x : ℝ) (S : Finset ℕ) :
    (M.biUnion fun m => codes k ((m : ℝ) * x) S).card ≤ (codes k x S).card * ∑ m ∈ M, m := by
  calc (M.biUnion fun m => codes k ((m : ℝ) * x) S).card
      ≤ ∑ m ∈ M, (codes k ((m : ℝ) * x) S).card := Finset.card_biUnion_le
    _ ≤ ∑ m ∈ M, (codes k x S).card * m :=
        Finset.sum_le_sum fun m hm => card_codes_mul_le k m (hM m hm) x S
    _ = (codes k x S).card * ∑ m ∈ M, m := by rw [Finset.mul_sum]

/-- Every code lies in `[0, 2^k)`. -/
theorem codes_subset_range (k : ℕ) (x : ℝ) (S : Finset ℕ) :
    codes k x S ⊆ Finset.Ico (0 : ℤ) (2 ^ k) := by
  intro c hc
  obtain ⟨n, -, rfl⟩ := Finset.mem_image.mp hc
  exact Finset.mem_Ico.mpr ⟨code_nonneg _ _, code_lt _ _⟩

/-- **Menu cover against a small allowed set.**  Suppose every code of `x` at positions `≥ N₀`
lies in `A`, every `k`-bit code recurs in some `m x` with `m ∈ M` (the winner may depend on
the code), and `|A| · Σ m < 2^k`.  This is impossible. -/
theorem cover_contra (k : ℕ) (M : Finset ℕ) (hM : ∀ m ∈ M, 0 < m) (x : ℝ) (A : Finset ℤ)
    (N₀ : ℕ) (hA : ∀ n ≥ N₀, code k ((2 : ℝ) ^ n * x) ∈ A)
    (hsmall : A.card * ∑ m ∈ M, m < 2 ^ k)
    (hcover : ∀ c ∈ Finset.Ico (0 : ℤ) (2 ^ k), ∃ m ∈ M, ∃ n ≥ N₀,
      code k ((2 : ℝ) ^ n * ((m : ℝ) * x)) = c) : False := by
  classical
  choose! f hfM n hn hcode using hcover
  set C := Finset.Ico (0 : ℤ) (2 ^ k)
  set S := C.image n
  have hcov : C ⊆ M.biUnion fun m => codes k ((m : ℝ) * x) S := by
    intro c hc
    refine Finset.mem_biUnion.mpr ⟨f c, hfM c hc, Finset.mem_image.mpr ⟨n c, ?_, hcode c hc⟩⟩
    exact Finset.mem_image.mpr ⟨c, hc, rfl⟩
  have hxA : codes k x S ⊆ A := by
    intro a ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hj
    exact hA _ (hn c hc)
  have h1 : (2 : ℕ) ^ k ≤ (M.biUnion fun m => codes k ((m : ℝ) * x) S).card := by
    have := Finset.card_le_card hcov
    simp only [C, Int.card_Ico, sub_zero] at this
    exact_mod_cast this
  have h2 := card_menu_le k M hM x S
  have h3 : (codes k x S).card * ∑ m ∈ M, m ≤ A.card * ∑ m ∈ M, m :=
    Nat.mul_le_mul_right _ (Finset.card_le_card hxA)
  omega

end NormalNumbers.SqrtTwoRoutes.MenuCount
