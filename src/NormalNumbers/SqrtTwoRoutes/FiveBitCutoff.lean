/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FiveBitEscape
import NormalNumbers.SqrtTwoRoutes.FiveBitLoopCover

/-!
# The five-bit cutoff for the family `{1, 3, 5, 7}`

Read `FiveBitEscape.lean` and `docs/sqrt-two-routes/windowed-blocks.md` ("Scaling").

**`five_bit_cutoff`**: for every binary word `w` of length 5 there is an irrational `x` such that
none of `x, 3x, 5x, 7x` ever contains `w`.  So no window theorem of the form "some `m ∈ {1,3,5,7}`
shows `w` in every long window of every irrational" holds for any 5-bit word.  The same then goes
for every longer word, via its 5-bit prefix (`cutoff_of_length_ge_five`).

The witnesses are the three loop pairs (`FiveBitLoopCover.witness`, starts `0, 3359, 959`),
re-encoded here as 13-bit blocks `AB, BA`.  `cover` re-checks the 32-word cover in this file's
`walkOK` encoding by `decide +kernel`, independently of `FiveBitLoopCover.five_bit_loops`, which
is the same data in a list encoding.

Weight: a limitation theorem for the universal finite-graph mechanism with this fixed family.  It
says nothing about the actual `√2` streams, and nothing about larger families.
-/

namespace NormalNumbers.SqrtTwoRoutes.FiveBitEscape

open NormalNumbers

/-- Start cell and the two 13-bit blocks of each witness. -/
def wStart : Fin 3 → ℕ | 0 => 0 | 1 => 3359 | 2 => 959
def wU : Fin 3 → ℕ | 0 => 3360 | 1 => 4831 | 2 => 511
def wV : Fin 3 → ℕ | 0 => 6720 | 1 => 1471 | 2 => 7231

theorem witness_shape : ∀ i : Fin 3, wStart i < 3360 ∧ wU i ≠ wV i ∧ wU i + 2 ≤ 2 ^ 13 ∧
    wV i + 2 ≤ 2 ^ 13 := by decide

/-- **The 32-word cover**, in the `walkOK` encoding. -/
theorem cover : ∀ w : Fin 32, ∃ i : Fin 3,
    walkOK (wStart i) (wU i) w.val = true ∧ walkOK (wStart i) (wV i) w.val = true := by
  decide +kernel

/-- **Five-bit cutoff.** -/
theorem five_bit_cutoff (w : List ℕ) (hlen : w.length = 5) (hbits : ∀ b ∈ w, b < 2) :
    ∃ x : ℝ, Irrational x ∧ ∀ m ∈ ({1, 3, 5, 7} : Finset ℕ), ∀ n,
      ¬ OccursAt 2 ((m : ℝ) * x) w n := by
  match w, hlen with
  | [b0, b1, b2, b3, b4], _ =>
    have h0 := hbits b0 (by simp); have h1 := hbits b1 (by simp)
    have h2 := hbits b2 (by simp); have h3 := hbits b3 (by simp)
    have h4 := hbits b4 (by simp)
    obtain ⟨i, hU, hV⟩ := cover ⟨16 * b0 + 8 * b1 + 4 * b2 + 2 * b3 + b4, by omega⟩
    obtain ⟨hs, hne, hbU, hbV⟩ := witness_shape i
    exact escape_of_walks hs hne hbU hbV hU hV

theorem occursAt_take {b : ℕ} {x : ℝ} {w : List ℕ} {n : ℕ} (k : ℕ) (h : OccursAt b x w n) :
    OccursAt b x (w.take k) n := by
  intro j hj
  have hj' : j < w.length := by simp at hj; omega
  rw [List.getElem_take]
  exact h j hj'

/-- **Every binary word of length at least 5 escapes `{1, 3, 5, 7}`.** -/
theorem cutoff_of_length_ge_five (w : List ℕ) (hlen : 5 ≤ w.length) (hbits : ∀ b ∈ w, b < 2) :
    ∃ x : ℝ, Irrational x ∧ ∀ m ∈ ({1, 3, 5, 7} : Finset ℕ), ∀ n,
      ¬ OccursAt 2 ((m : ℝ) * x) w n := by
  obtain ⟨x, hx, hav⟩ := five_bit_cutoff (w.take 5) (by simp; omega)
    (fun b hb => hbits b (List.mem_of_mem_take hb))
  exact ⟨x, hx, fun m hm n hocc => hav m hm n (occursAt_take 5 hocc)⟩

end NormalNumbers.SqrtTwoRoutes.FiveBitEscape
