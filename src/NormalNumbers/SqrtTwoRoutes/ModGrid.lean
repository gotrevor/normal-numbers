/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.SwitchGrid
import NormalNumbers.SqrtTwoRoutes.NafTriple

/-!
# A modular grid of legal labels (four-run design, piece 1)

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", fibbinary cover).

* `place`: legal labels `ℓ t < 2^(w t)` at positions `u t` with one zero separator
  (`u t + w t + 1 ≤ u (t+1)`) sum to a legal number below `2^(u L - 1)`.
* `mod_grid`: for odd `h`, `p` coprime to `h`, `h ≤ 2^b`, there are fixed legal pairs
  `lo j, hi j < 2^(b+2)` at positions `(b+3) j`, `j < b`, such that every residue `k mod h` is
  `p * gval S` for some switch choice `S ⊆ range b`.  The jump of switch `j` is
  `d_j ≡ 2^j (p 2^((b+3) j))⁻¹ (mod h)`, realized by the non-adjacent form (`NafTriple.naf`).

**POSITIVE (kernel), elementary, pure arithmetic.**  Use: when the normalized rotation at a
block is `≈ p / h`, these labels hit every `k / h` from one common translation, so a coarse grid
of denominator `P` refines to `P h`.  Scope: the residue statement only; phase errors and the
refinement step are separate pieces.
-/

namespace NormalNumbers.SqrtTwoRoutes.ModGrid

open Finset FibCover

/-- Fibbinary as a predicate. -/
abbrev Fib (F : ℕ) : Prop := F &&& (F >>> 1) = 0

theorem fib_shift {y : ℕ} (hy : Fib y) (k : ℕ) : Fib (2 ^ k * y) := by
  induction k with
  | zero => simpa using hy
  | succ k ih => rw [pow_succ, mul_comm (2 ^ k) 2, mul_assoc]; exact fib_two_mul _ ih

/-- A list of placed labels. -/
def placed (ℓ u : ℕ → ℕ) (L : ℕ) : ℕ := ∑ t ∈ range L, ℓ t * 2 ^ (u t)

/-- **Placement.**  Legal labels `ℓ t < 2^(w t)` at separated positions give a legal sum with
`2 * placed < 2^(u L)`. -/
theorem place (ℓ u w : ℕ → ℕ) (L : ℕ) (hℓ : ∀ t < L, Fib (ℓ t) ∧ ℓ t < 2 ^ (w t))
    (hsep : ∀ t < L, u t + w t + 1 ≤ u (t + 1)) :
    Fib (placed ℓ u L) ∧ 2 * placed ℓ u L < 2 ^ (u L) := by
  induction L with
  | zero => exact ⟨by simp only [placed, range_zero, sum_empty]; decide, by simp [placed]⟩
  | succ L ih =>
    obtain ⟨hf, hb⟩ := ih (fun t ht => hℓ t (by omega)) (fun t ht => hsep t (by omega))
    obtain ⟨hfl, hlt⟩ := hℓ L (by omega)
    have hs := hsep L (by omega)
    have hsum : placed ℓ u (L + 1) = 2 ^ (u L) * ℓ L + placed ℓ u L := by
      rw [placed, sum_range_succ, ← placed]; ring
    rw [hsum]
    refine ⟨?_, ?_⟩
    · rcases Nat.eq_zero_or_pos (u L) with h0 | hpos
      · have : placed ℓ u L = 0 := by rw [h0] at hb; omega
        rw [this, add_zero]; exact fib_shift hfl _
      · obtain ⟨j, hj⟩ : ∃ j, u L = j + 1 := ⟨u L - 1, by omega⟩
        rw [hj] at hb ⊢
        exact SwitchGrid.concat hf hfl (by rw [pow_succ] at hb; omega)
    · have h1 : 2 ^ (u L) * ℓ L + 2 ^ (u L) ≤ 2 ^ (u L) * 2 ^ (w L) := by
        rw [← mul_add_one]; exact Nat.mul_le_mul_left _ hlt
      have h2 : 2 ^ (u L) * 2 ^ (w L) * 2 ≤ 2 ^ (u (L + 1)) := by
        rw [← pow_add, ← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      nlinarith

/-- The value of a switch choice in the modular grid. -/
def gval (lo hi : ℕ → ℕ) (b : ℕ) (S : Finset ℕ) : ℕ :=
  placed (fun j => if j ∈ S then hi j else lo j) (fun j => (b + 3) * j) b

/-- Every grid value is legal and below `2^(b (b+3))`. -/
theorem gval_legal (lo hi : ℕ → ℕ) (b : ℕ)
    (h : ∀ j < b, Fib (lo j) ∧ Fib (hi j) ∧ lo j < 2 ^ (b + 2) ∧ hi j < 2 ^ (b + 2))
    (S : Finset ℕ) : Fib (gval lo hi b S) ∧ gval lo hi b S < 2 ^ (b * (b + 3)) := by
  obtain ⟨hf, hb⟩ := place (fun j => if j ∈ S then hi j else lo j) (fun j => (b + 3) * j)
    (fun _ => b + 2) b (fun t ht => by
      obtain ⟨h1, h2, h3, h4⟩ := h t ht
      split_ifs <;> exact ⟨by assumption, by assumption⟩) (fun t _ => by ring_nf; omega)
  refine ⟨hf, ?_⟩
  have : (b + 3) * b = b * (b + 3) := by ring
  rw [this] at hb; rw [gval]; omega

/-- **The modular grid.**  For odd `h` and `p` coprime to `h`, with `h ≤ 2^b`, fixed legal
pairs realize every residue `p * gval S ≡ k (mod h)`. -/
theorem mod_grid (h p b : ℕ) (hh : Odd h) (hp : Nat.Coprime p h) (hb : h ≤ 2 ^ b) :
    ∃ lo hi : ℕ → ℕ, (∀ j < b, Fib (lo j) ∧ Fib (hi j) ∧ lo j < 2 ^ (b + 2) ∧
        hi j < 2 ^ (b + 2)) ∧
      ∀ k : ZMod h, ∃ S ⊆ range b, ((p * gval lo hi b S : ℕ) : ZMod h) = k := by
  have hh0 : h ≠ 0 := by rintro rfl; exact absurd hh (by decide)
  have : NeZero h := ⟨hh0⟩
  have h2 : Nat.Coprime 2 h := Nat.coprime_two_left.mpr hh
  set c : ℕ → ℕ := fun j => p * 2 ^ ((b + 3) * j)
  have hc : ∀ j, Nat.Coprime (c j) h := fun j => Nat.Coprime.mul_left hp (Nat.Coprime.pow_left _ h2)
  set d : ℕ → ℕ := fun j => (((2 : ZMod h) ^ j) * ((c j : ℕ) : ZMod h)⁻¹).val
  have hd : ∀ j, ((c j * d j : ℕ) : ZMod h) = 2 ^ j := by
    intro j
    simp only [d]
    push_cast
    rw [ZMod.natCast_zmod_val, mul_comm ((2 : ZMod h) ^ j), ← mul_assoc,
      ZMod.coe_mul_inv_eq_one _ (hc j), one_mul]
  have hdh : ∀ j, d j < h := fun j => ZMod.val_lt _
  -- non-adjacent form of each jump
  have hnaf : ∀ j, ∃ l g : ℕ, Fib l ∧ Fib g ∧ g = l + d j ∧ l < 2 ^ (b + 2) ∧ g < 2 ^ (b + 2) := by
    intro j
    rcases Nat.eq_zero_or_pos (d j) with h0 | hpos
    · exact ⟨0, 0, by decide, by decide, by omega, by positivity, by positivity⟩
    · obtain ⟨P, M, hPM, hP, hM, hS, hbd⟩ := NafTriple.naf (d j) hpos
      refine ⟨2 * M, P + M, fib_two_mul _ hM, hS, by omega, ?_, ?_⟩
      all_goals have : d j < 2 ^ b := lt_of_lt_of_le (hdh j) hb
      all_goals rw [pow_add]; omega
  choose lo hi hlo hhi hgl hlob hhib using hnaf
  refine ⟨lo, hi, fun j _ => ⟨hlo j, hhi j, hlob j, hhib j⟩, fun k => ?_⟩
  set base : ℕ := gval lo hi b ∅
  set A : ℕ := (k - ((p * base : ℕ) : ZMod h)).val
  have hA : A < 2 ^ b := lt_of_lt_of_le (ZMod.val_lt _) hb
  obtain ⟨S, hS, hsum⟩ := SwitchGrid.address b A hA
  refine ⟨S, hS, ?_⟩
  have hsplit : gval lo hi b S = base + ∑ j ∈ S, d j * 2 ^ ((b + 3) * j) := by
    simp only [base, gval, placed]
    rw [← sum_filter_add_sum_filter_not (range b) (· ∈ S)]
    rw [← sum_filter_add_sum_filter_not (range b) (· ∈ S) (f := fun j =>
      (if j ∈ (∅ : Finset ℕ) then hi j else lo j) * 2 ^ ((b + 3) * j))]
    have hT : (range b).filter (· ∈ S) = S := by
      ext t; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hS h, h⟩⟩
    rw [hT]
    have e1 : ∑ x ∈ S, (if x ∈ S then hi x else lo x) * 2 ^ ((b + 3) * x) =
        ∑ x ∈ S, (lo x * 2 ^ ((b + 3) * x) + d x * 2 ^ ((b + 3) * x)) := by
      apply sum_congr rfl; intro x hx; rw [if_pos hx, hgl x]; ring
    have e2 : ∑ x ∈ (range b).filter (· ∉ S), (if x ∈ S then hi x else lo x) * 2 ^ ((b + 3) * x) =
        ∑ x ∈ (range b).filter (· ∉ S),
          (if x ∈ (∅ : Finset ℕ) then hi x else lo x) * 2 ^ ((b + 3) * x) := by
      apply sum_congr rfl; intro x hx
      rw [if_neg (mem_filter.mp hx).2]; simp
    have e3 : ∑ x ∈ S, (if x ∈ (∅ : Finset ℕ) then hi x else lo x) * 2 ^ ((b + 3) * x) =
        ∑ x ∈ S, lo x * 2 ^ ((b + 3) * x) := by
      apply sum_congr rfl; intro x _; simp
    rw [e1, e2, e3, sum_add_distrib]; ring
  rw [hsplit, mul_add, mul_sum]
  push_cast
  have hterm : ∀ j ∈ S, ((p : ZMod h) * ((d j : ZMod h) * 2 ^ ((b + 3) * j))) = 2 ^ j := by
    intro j _
    have := hd j
    simp only [c] at this; push_cast at this
    rw [← this]; ring
  rw [sum_congr rfl hterm]
  have hA' : ((A : ℕ) : ZMod h) = k - ((p * base : ℕ) : ZMod h) := ZMod.natCast_zmod_val _
  have : (∑ j ∈ S, (2 : ZMod h) ^ j) = ((A : ℕ) : ZMod h) := by rw [← hsum]; push_cast; rfl
  rw [this, hA']
  push_cast; ring

end NormalNumbers.SqrtTwoRoutes.ModGrid
