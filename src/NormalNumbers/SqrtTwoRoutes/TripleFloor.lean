/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.PaddedFactor

/-!
# Twelve powers of three do not force all eight triples into one stream

The question: does some member of a finite multiplier family always contain every three-bit
word?  For the menu `{3^j : j ≤ 11}`, which forces `00011` (`PowThreeCeiling.forced_eleven`), the
answer is no.

`triple_floor`: one irrational `x` such that each `3^j x`, `j ≤ 11`, misses some three-bit word
entirely.  `x = 3641 · blockReal 35 (blk 0 1)`, a separated marker `P = 3641` times the sparse
avoider of `PaddedFactor`.  The block width `35` exceeds every bit length of `3^j · 3641`
(at most `30`) by at least `3`, so multiplication has no carries and every window of `3^j x`
is a window of the zero-padded binary expansion of `3^j · 3641`
(`PaddedFactor.factor_of_occurs_blk`).  The missing words, `j = 0, ..., 11`: `101, 111, 011, 010,
011, 010, 011, 010, 111, 111, 111, 101` (checked independently; each is a
finite `decide +kernel`).  At `j = 12` this marker contains all eight triples.

`odd_triple_floor`: the same for all odd multipliers `1, 3, ..., 27`, with marker `P = 3`.

Scope.  A statement about one constructed `x` and finite families; nothing about `√2`.
-/

namespace NormalNumbers.SqrtTwoRoutes.TripleFloor

open NormalNumbers TriplePin PeriodicSound FiveBitEscape PaddedFactor

/-- No window: a nonzero three-bit word that is not a window of `m < 2^c` at any top exponent
`e < c + 3` is not a window of the zero-padded expansion at all. -/
theorem no_window3 {m c a b d : ℕ} (hm : m < 2 ^ c) (hnz : ¬ (a = 0 ∧ b = 0 ∧ d = 0))
    (hchk : ∀ e : ℕ, e < c + 3 → ¬ (a = bitZ m e ∧ b = bitZ m ((e : ℤ) - 1) ∧ d = bitZ m ((e : ℤ) - 2)))
    (h : ∃ e₀ : ℤ, ∀ j (hj : j < [a, b, d].length), [a, b, d][j] = bitZ m (e₀ - j)) : False := by
  obtain ⟨e₀, he⟩ := h
  have h0 := he 0 (by simp); have h1 := he 1 (by simp); have h2 := he 2 (by simp)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.cast_zero, sub_zero,
    Nat.cast_one, Nat.cast_ofNat] at h0 h1 h2
  have hhigh : ∀ e : ℤ, (c : ℤ) ≤ e → bitZ m e = 0 := by
    intro e he'
    unfold bitZ
    rw [if_neg (by omega)]
    have : m < 2 ^ e.toNat := lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.div_eq_of_lt this]
  rcases lt_or_ge e₀ 0 with hneg | hnn
  · apply hnz
    rw [h0, h1, h2, bitZ_neg m hneg, bitZ_neg m (by omega), bitZ_neg m (by omega)]
    simp
  rcases lt_or_ge e₀ (c + 3) with hlt | hge
  · obtain ⟨e, rfl⟩ : ∃ e : ℕ, e₀ = e := ⟨e₀.toNat, by omega⟩
    exact hchk e (by omega) ⟨h0, h1, h2⟩
  · apply hnz
    rw [h0, h1, h2, hhigh _ (by omega), hhigh _ (by omega), hhigh _ (by omega)]
    simp

/-- The sparse avoider with block width `35`. -/
noncomputable def y35 : ℝ := blockReal 35 (blk 0 1)

theorem y35_irrational : Irrational y35 :=
  blockReal_blk_irrational (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- A missing word for a multiplier `m < 2^c` against `blockReal (5 + c) (blk 0 1)`. -/
theorem missing_of_check {m c a b d : ℕ} (hm : m < 2 ^ c) (hnz : ¬ (a = 0 ∧ b = 0 ∧ d = 0))
    (hchk : ∀ e : ℕ, e < c + 3 →
      ¬ (a = bitZ m e ∧ b = bitZ m ((e : ℤ) - 1) ∧ d = bitZ m ((e : ℤ) - 2))) :
    ∀ n, ¬ OccursAt 2 ((m : ℝ) * blockReal (3 + 2 + c) (blk 0 1)) [a, b, d] n := fun n hocc =>
  no_window3 hm hnz hchk (factor_of_occurs_blk (c := c) [a, b, d] hm (by simp) hocc)

/-- **One `x` for the whole twelve-power menu**: an irrational `x` such that every `3^j x`,
`j ≤ 11`, misses some three-bit word. -/
theorem triple_floor : ∃ x : ℝ, Irrational x ∧ ∀ j ≤ 11, ∃ W : List ℕ, W.length = 3 ∧
    (∀ d ∈ W, d < 2) ∧ ∀ n, ¬ OccursAt 2 ((3 : ℝ) ^ j * x) W n := by
  refine ⟨3641 * y35, by simpa using y35_irrational.natCast_mul (m := 3641) (by norm_num),
    fun j hj => ?_⟩
  have e : (3 : ℝ) ^ j * (3641 * y35) = ((3 ^ j * 3641 : ℕ) : ℝ) * blockReal (3 + 2 + 30) (blk 0 1) := by
    simp only [y35]; push_cast; ring
  rw [e]
  interval_cases j
  · exact ⟨[1, 0, 1], rfl, by decide, missing_of_check (c := 30) (by norm_num) (by decide) (by decide +kernel)⟩
  · exact ⟨[1, 1, 1], rfl, by decide, missing_of_check (c := 30) (by norm_num) (by decide) (by decide +kernel)⟩
  · exact ⟨[0, 1, 1], rfl, by decide, missing_of_check (c := 30) (by norm_num) (by decide) (by decide +kernel)⟩
  · exact ⟨[0, 1, 0], rfl, by decide, missing_of_check (c := 30) (by norm_num) (by decide) (by decide +kernel)⟩
  · exact ⟨[0, 1, 1], rfl, by decide, missing_of_check (c := 30) (by norm_num) (by decide) (by decide +kernel)⟩
  · exact ⟨[0, 1, 0], rfl, by decide, missing_of_check (c := 30) (by norm_num) (by decide) (by decide +kernel)⟩
  · exact ⟨[0, 1, 1], rfl, by decide, missing_of_check (c := 30) (by norm_num) (by decide) (by decide +kernel)⟩
  · exact ⟨[0, 1, 0], rfl, by decide, missing_of_check (c := 30) (by norm_num) (by decide) (by decide +kernel)⟩
  · exact ⟨[1, 1, 1], rfl, by decide, missing_of_check (c := 30) (by norm_num) (by decide) (by decide +kernel)⟩
  · exact ⟨[1, 1, 1], rfl, by decide, missing_of_check (c := 30) (by norm_num) (by decide) (by decide +kernel)⟩
  · exact ⟨[1, 1, 1], rfl, by decide, missing_of_check (c := 30) (by norm_num) (by decide) (by decide +kernel)⟩
  · exact ⟨[1, 0, 1], rfl, by decide, missing_of_check (c := 30) (by norm_num) (by decide) (by decide +kernel)⟩

/-- **No single member is complete**: `{3^j : j ≤ 11}` does not force all eight triples into one
member, even once. -/
theorem not_all_triples_forced : ¬ ∀ x : ℝ, Irrational x → ∃ j ≤ 11,
    ∀ W : List ℕ, W.length = 3 → (∀ d ∈ W, d < 2) → ∃ n, OccursAt 2 ((3 : ℝ) ^ j * x) W n := by
  intro h
  obtain ⟨x, hx, hmiss⟩ := triple_floor
  obtain ⟨j, hj, hall⟩ := h x hx
  obtain ⟨W, hW3, hW2, hno⟩ := hmiss j hj
  obtain ⟨n, hn⟩ := hall W hW3 hW2
  exact hno n hn

/-- **All odd multipliers through `27`, marker `3`**: an irrational `x` such that every `m x`,
`m` odd, `m ≤ 27`, misses some three-bit word.  (`3 · 29 = 87 = 1010111` contains all eight.) -/
theorem odd_triple_floor : ∃ x : ℝ, Irrational x ∧ ∀ m : ℕ, Odd m → 1 ≤ m → m ≤ 27 →
    ∃ W : List ℕ, W.length = 3 ∧ (∀ d ∈ W, d < 2) ∧ ∀ n, ¬ OccursAt 2 ((m : ℝ) * x) W n := by
  refine ⟨3 * blockReal (3 + 2 + 7) (blk 0 1),
    by simpa using (blockReal_blk_irrational (p := 3 + 2 + 7) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).natCast_mul (m := 3) (by norm_num), fun m hodd h1 hm => ?_⟩
  have e : (m : ℝ) * (3 * blockReal (3 + 2 + 7) (blk 0 1))
      = ((m * 3 : ℕ) : ℝ) * blockReal (3 + 2 + 7) (blk 0 1) := by push_cast; ring
  rw [e]
  interval_cases m
  · exact ⟨[0, 1, 0], rfl, by decide,
      missing_of_check (c := 7) (by norm_num) (by decide) (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨[0, 1, 1], rfl, by decide,
      missing_of_check (c := 7) (by norm_num) (by decide) (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨[0, 1, 0], rfl, by decide,
      missing_of_check (c := 7) (by norm_num) (by decide) (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨[0, 1, 1], rfl, by decide,
      missing_of_check (c := 7) (by norm_num) (by decide) (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨[0, 1, 0], rfl, by decide,
      missing_of_check (c := 7) (by norm_num) (by decide) (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨[0, 1, 1], rfl, by decide,
      missing_of_check (c := 7) (by norm_num) (by decide) (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨[1, 0, 1], rfl, by decide,
      missing_of_check (c := 7) (by norm_num) (by decide) (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨[1, 1, 1], rfl, by decide,
      missing_of_check (c := 7) (by norm_num) (by decide) (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨[0, 1, 0], rfl, by decide,
      missing_of_check (c := 7) (by norm_num) (by decide) (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨[1, 0, 1], rfl, by decide,
      missing_of_check (c := 7) (by norm_num) (by decide) (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨[0, 1, 0], rfl, by decide,
      missing_of_check (c := 7) (by norm_num) (by decide) (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨[0, 1, 1], rfl, by decide,
      missing_of_check (c := 7) (by norm_num) (by decide) (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨[1, 1, 1], rfl, by decide,
      missing_of_check (c := 7) (by norm_num) (by decide) (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨[0, 1, 1], rfl, by decide,
      missing_of_check (c := 7) (by norm_num) (by decide) (by decide +kernel)⟩

/-- Teeth: at `j = 12` the marker `3^12 · 3641` contains `101` (the check fails). -/
theorem teeth_j12 : ¬ ∀ e : ℕ, e < 31 + 3 → ¬ (1 = bitZ (3 ^ 12 * 3641) e ∧
    0 = bitZ (3 ^ 12 * 3641) ((e : ℤ) - 1) ∧ 1 = bitZ (3 ^ 12 * 3641) ((e : ℤ) - 2)) := by
  decide +kernel

end NormalNumbers.SqrtTwoRoutes.TripleFloor
