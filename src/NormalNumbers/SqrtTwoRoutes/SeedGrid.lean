/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.CompressedGrid

/-!
# Seeded compressed grid: a positive-density seed costs only `O(log log C)` slots (direction H)

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", fibbinary cover).

Seeded growth lemma and the seed-then-slots shape, formalized here, reusing `CompressedGrid`'s
packets, slots, `sq_card` and `sum_cover`.

* `seeded_growth`: naturals only.  `h ≤ C c₀` and `h cⱼ ≤ c_(j+1)²` give
  `h^(2^i) ≤ C cᵢ^(2^i)`; with `C < 2^(2^i)` this forces `h < 2 cᵢ` (`half_of_seeded`).
* `seeded_packet_big`: if a set `G0` of legal labels with `2g < 2^((b+3) t0)` has at least
  `h / C` distinct residues `p g`, then `packet h p b (t0 + i)` holds more than half of `ZMod h`
  once `C < 2^(2^i)`.
* `seeded_grid`: then every residue is `p G` with `G` legal below `2^(2 (b+3)(t0+i))`
  (two packets, the second for multiplier `p 2^k`, whose seed is the same label set).

**POSITIVE (kernel), elementary.**  The growth half of the seed route: a seed of density
`1/C` at width `(b+3) t0` gives a cover at width `2 (b+3)(t0 + ⌈log₂ log₂ C⌉ + 1)`.  So a
constant-density one-block seed at width `O(b)` for every odd `h ≤ 2^b` would give a linear
grid width.  Scope: the seed is a hypothesis here; which moduli have one is the open part.
-/

namespace NormalNumbers.SqrtTwoRoutes.SeedGrid

open Finset FibCover ModGrid Pointwise CompressedGrid

/-- **Seeded growth** (naturals). -/
theorem seeded_growth (c : ℕ → ℕ) (h C : ℕ) (h0 : h ≤ C * c 0)
    (hs : ∀ j, h * c j ≤ c (j + 1) ^ 2) : ∀ i, h ^ (2 ^ i) ≤ C * c i ^ (2 ^ i) := by
  intro i
  induction i with
  | zero => simpa using h0
  | succ i ih =>
    have e : 2 ^ (i + 1) = 2 * 2 ^ i := by ring
    have h1 : (h * c i) ^ (2 ^ i) ≤ (c (i + 1) ^ 2) ^ (2 ^ i) := Nat.pow_le_pow_left (hs i) _
    calc h ^ 2 ^ (i + 1) = h ^ 2 ^ i * h ^ 2 ^ i := by rw [e, two_mul, pow_add]
      _ ≤ h ^ 2 ^ i * (C * c i ^ 2 ^ i) := Nat.mul_le_mul_left _ ih
      _ = C * (h * c i) ^ 2 ^ i := by rw [mul_pow]; ring
      _ ≤ C * (c (i + 1) ^ 2) ^ 2 ^ i := Nat.mul_le_mul_left _ h1
      _ = C * c (i + 1) ^ 2 ^ (i + 1) := by rw [← pow_mul, e, mul_comm 2]

/-- **Above half.** -/
theorem half_of_seeded {h C c i : ℕ} (hh : 1 ≤ h) (hg : h ^ (2 ^ i) ≤ C * c ^ (2 ^ i))
    (hC : C < 2 ^ (2 ^ i)) : h < 2 * c := by
  by_contra hc
  push Not at hc
  have h1 : (2 * c) ^ (2 ^ i) ≤ h ^ (2 ^ i) := Nat.pow_le_pow_left hc _
  rw [mul_pow] at h1
  have h2 : 2 ^ (2 ^ i) * h ^ (2 ^ i) ≤ 2 ^ (2 ^ i) * (C * c ^ (2 ^ i)) :=
    Nat.mul_le_mul_left _ hg
  have h3 : 2 ^ (2 ^ i) * h ^ (2 ^ i) ≤ C * h ^ (2 ^ i) := by
    calc 2 ^ (2 ^ i) * h ^ (2 ^ i) ≤ 2 ^ (2 ^ i) * (C * c ^ (2 ^ i)) := h2
      _ = C * (2 ^ (2 ^ i) * c ^ (2 ^ i)) := by ring
      _ ≤ C * h ^ (2 ^ i) := Nat.mul_le_mul_left _ h1
  have h4 : 0 < h ^ (2 ^ i) := pow_pos hh _
  have := Nat.le_of_mul_le_mul_right h3 h4
  omega

variable (h p b : ℕ) [NeZero h]

/-- **Seeded packets exceed half.** -/
theorem seeded_packet_big (hh : Odd h) (hp : Nat.Coprime p h) (hb : h ≤ 2 ^ b) (t0 i C : ℕ)
    (G0 : Finset ℕ) (hG0 : ∀ g ∈ G0, Fib g ∧ 2 * g < 2 ^ ((b + 3) * t0))
    (hC : h ≤ C * (G0.image (fun g => ((p * g : ℕ) : ZMod h))).card) (hCi : C < 2 ^ (2 ^ i)) :
    h < 2 * (packet h p b (t0 + i)).card := by
  classical
  set c : ℕ → ℕ := fun j => (packet h p b (t0 + j)).card with hc
  have h0 : h ≤ C * c 0 := by
    refine le_trans hC (Nat.mul_le_mul_left _ (card_le_card ?_))
    intro x hx
    obtain ⟨g, hg, rfl⟩ := mem_image.mp hx
    obtain ⟨hgf, hgb⟩ := hG0 g hg
    simp only [packet, mem_filter, mem_univ, true_and, add_zero]
    exact ⟨g, hgf, hgb, rfl⟩
  have hs : ∀ j, h * c j ≤ c (j + 1) ^ 2 := by
    intro j
    have h1 := sq_card (slot h p b (t0 + j)) (packet h p b (t0 + j))
      (slot_diff h p b hh hp hb (t0 + j))
    rw [ZMod.card] at h1
    have h2 := card_le_card (packet_step h p b (t0 + j))
    calc h * c j ≤ (packet h p b (t0 + j) + slot h p b (t0 + j)).card ^ 2 := h1
      _ ≤ c (j + 1) ^ 2 := Nat.pow_le_pow_left (by simpa [hc, add_assoc] using h2) 2
  exact half_of_seeded hh.pos (seeded_growth c h C h0 hs i) hCi

/-- **Seeded grid.**  A seed of density `1/C` gives a full modular grid. -/
theorem seeded_grid (hh : Odd h) (hp : Nat.Coprime p h) (hb : h ≤ 2 ^ b) (t0 i C : ℕ)
    (G0 : Finset ℕ) (hG0 : ∀ g ∈ G0, Fib g ∧ 2 * g < 2 ^ ((b + 3) * t0))
    (hC : h ≤ C * (G0.image (fun g => ((p * g : ℕ) : ZMod h))).card) (hCi : C < 2 ^ (2 ^ i))
    (r : ZMod h) :
    ∃ G : ℕ, Fib G ∧ G < 2 ^ (2 * ((b + 3) * (t0 + i))) ∧ ((p * G : ℕ) : ZMod h) = r := by
  classical
  set k := (b + 3) * (t0 + i) with hk
  have h2 : Nat.Coprime 2 h := Nat.coprime_two_left.mpr hh
  have hp' : Nat.Coprime (p * 2 ^ k) h := Nat.Coprime.mul_left hp (Nat.Coprime.pow_left _ h2)
  have hS := seeded_packet_big h p b hh hp hb t0 i C G0 hG0 hC hCi
  -- the second seed: same labels, multiplier `p 2^k`; the image is a unit dilate
  have hC' : h ≤ C * (G0.image (fun g => ((p * 2 ^ k * g : ℕ) : ZMod h))).card := by
    have hu : IsUnit ((2 ^ k : ℕ) : ZMod h) := by
      rw [ZMod.isUnit_iff_coprime]; exact Nat.Coprime.pow_left _ h2
    have himg : G0.image (fun g => ((p * 2 ^ k * g : ℕ) : ZMod h)) =
        (G0.image (fun g => ((p * g : ℕ) : ZMod h))).image
          (fun x => ((2 ^ k : ℕ) : ZMod h) * x) := by
      rw [image_image]; congr 1; funext g; simp only [Function.comp]; push_cast; ring
    rw [himg, card_image_of_injective _ (hu.mul_right_injective)]
    exact hC
  have hS' := seeded_packet_big h (p * 2 ^ k) b hh hp' hb t0 i C G0 hG0 hC' hCi
  have hS2 : Fintype.card (ZMod h) < 2 * (packet h p b (t0 + i)).card := by
    rw [ZMod.card]; exact hS
  have hS2' : Fintype.card (ZMod h) < 2 * (packet h (p * 2 ^ k) b (t0 + i)).card := by
    rw [ZMod.card]; exact hS'
  obtain ⟨s, hs, s', hs', hsum⟩ := sum_cover _ _ hS2 hS2' r
  simp only [packet, mem_filter, mem_univ, true_and] at hs hs'
  obtain ⟨g, hgf, hgb, rfl⟩ := hs
  obtain ⟨g', hg'f, hg'b, rfl⟩ := hs'
  rw [← hk] at hgb hg'b
  refine ⟨2 ^ k * g' + g, ?_, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos k with h0 | hpos
    · rw [h0] at hgb; have : g = 0 := by omega
      subst this; rw [h0]; simpa using hg'f
    · obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [hj]
      exact SwitchGrid.concat hgf hg'f (by rw [hj, pow_succ] at hgb; omega)
  · have h1 : 2 ^ k * g' + 2 ^ k ≤ 2 ^ k * 2 ^ k := by
      rw [← mul_add_one]; exact Nat.mul_le_mul_left _ (by omega)
    rw [two_mul, pow_add]; omega
  · rw [← hsum]; push_cast; ring

end NormalNumbers.SqrtTwoRoutes.SeedGrid
