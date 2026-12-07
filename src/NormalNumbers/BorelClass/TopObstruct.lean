/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.TopQueue

/-!
# No queue certificate at rate `3/2` for pieces of `4` bits

Lane E, laps 7 and 11.

`no_qTile_four`: there is no positive weight `φ` with `QTile 4 3 φ (3^4) (2^4)`.  This is the
obstruction behind the retirement of the route "top-half joint rate `3/2` by product queue tiles"
(`TopQueue.not_qTile32_four`, reopen node `TopQueue.QTile32`).

**How.**  A sub-eigenvector.  `subV` is a nonnegative integer vector `v` on the states `(κ, ζ)`,
`κ < 3`, `ζ < 32`, and `subC` picks for every state of its support a cell `(X, Pn)`, a carry `κ'`
and boundary bits `(p, q)` with

`3^4 · ξ(p, q) · v(κ, ζ) < 2^4 · ∑_{i ∈ Adm} ξ(i, o) · (v(0, V_i) + v(1, V_i) + v(2, V_i))`,

`V_i` the pushed piece at the lower corner of the cell (`subCert`, 46 states, margin `1.198`: the
monotone operator of the tile has growth at least `6.0667 > (3/2)^4 = 5.0625` per piece).  If `φ`
were a certificate, take the state of the support maximising `v / φ`: there the certificate
inequality for `φ` (with `wPush ≥` its lower corner) and the strict inequality for `v` collide.

Found by `experiments/ruler_zero/probe11_subeig.js` (table
`experiments/ruler_zero/tables8/subeig_Q4_32.json`); control: at rate `(8/5)^4` the same search
finds no sub-eigenvector, as it must (`TopCert.certQ_4`).
-/

namespace NormalNumbers.BorelClass.TopQueue

open NormalNumbers.BorelClass.SquareWindow
open NormalNumbers.BorelClass.SquareTile (top)

/-- The sub-eigenvector, indexed by `κ * 32 + ζ`. -/
def subV : Array ℕ := #[
    100000, 71481, 54945, 53143, 53143, 51369, 47619, 47619, 47619, 34798, 18315, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    16483, 31318, 42857, 42857, 42857, 44740, 47828, 52197, 54945, 70298, 100000, 100000,
    100000, 71481, 54945, 53143, 53143, 51369, 47619, 47619, 47619, 34798, 18315, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    16483, 31318, 42857, 42857, 42857, 44740, 47828, 52197, 54945, 70298, 100000, 100000]

/-- The choice `(X, Pn, κ', p, q)` at each state, indexed by `κ * 32 + ζ`. -/
def subC : Array (ℕ × ℕ × ℕ × ℕ × ℕ) := #[
    (40, 144, 0, 0, 0), (40, 144, 0, 0, 0), (112, 128, 0, 1, 1), (70, 168, 1, 1, 0),
    (70, 168, 0, 1, 0), (70, 168, 0, 1, 0), (112, 128, 2, 1, 0), (112, 128, 1, 1, 0),
    (112, 128, 0, 1, 0), (112, 128, 0, 1, 0), (0, 128, 0, 1, 0), (0, 128, 0, 0, 0),
    (0, 128, 0, 0, 0), (0, 128, 0, 0, 0), (0, 128, 0, 0, 0), (0, 128, 0, 0, 0),
    (0, 128, 0, 0, 0), (0, 128, 0, 0, 0), (0, 128, 0, 0, 0), (0, 128, 0, 0, 0),
    (0, 128, 0, 0, 0), (0, 128, 0, 0, 0), (0, 128, 0, 0, 0), (0, 128, 0, 0, 0),
    (0, 128, 0, 0, 0), (0, 128, 0, 0, 0), (0, 128, 0, 0, 0), (0, 128, 0, 0, 0),
    (0, 128, 0, 0, 0), (0, 128, 0, 0, 0), (0, 128, 0, 0, 0), (0, 128, 0, 0, 0),
    (0, 128, 0, 0, 0), (0, 128, 0, 0, 0), (0, 128, 0, 0, 0), (0, 128, 0, 0, 0),
    (6, 170, 2, 0, 0), (17, 169, 2, 0, 0), (27, 170, 2, 0, 0), (27, 170, 1, 0, 0),
    (27, 170, 0, 0, 0), (17, 169, 2, 0, 0), (27, 170, 2, 0, 0), (70, 168, 2, 1, 1),
    (91, 168, 2, 1, 1), (31, 144, 2, 0, 0), (40, 144, 2, 0, 0), (40, 144, 1, 0, 0),
    (40, 144, 0, 0, 0), (40, 144, 0, 0, 0), (112, 128, 0, 1, 1), (70, 168, 1, 1, 0),
    (70, 168, 0, 1, 0), (70, 168, 0, 1, 0), (112, 128, 2, 1, 0), (112, 128, 1, 1, 0),
    (112, 128, 0, 1, 0), (112, 128, 0, 1, 0), (0, 128, 0, 1, 0), (0, 128, 0, 0, 0),
    (0, 128, 0, 0, 0), (0, 128, 0, 0, 0), (0, 128, 0, 0, 0), (0, 128, 0, 0, 0),
    (0, 128, 0, 0, 0), (0, 128, 0, 0, 0), (0, 128, 0, 0, 0), (0, 128, 0, 0, 0),
    (0, 128, 0, 0, 0), (0, 128, 0, 0, 0), (0, 128, 0, 0, 0), (0, 128, 0, 0, 0),
    (0, 128, 0, 0, 0), (0, 128, 0, 0, 0), (0, 128, 0, 0, 0), (0, 128, 0, 0, 0),
    (0, 128, 0, 0, 0), (0, 128, 0, 0, 0), (0, 128, 0, 0, 0), (0, 128, 0, 0, 0),
    (0, 128, 0, 0, 0), (0, 128, 0, 0, 0), (0, 128, 0, 0, 0), (0, 128, 0, 0, 0),
    (6, 170, 2, 0, 0), (17, 169, 2, 0, 0), (27, 170, 2, 0, 0), (27, 170, 1, 0, 0),
    (27, 170, 0, 0, 0), (17, 169, 2, 0, 0), (27, 170, 2, 0, 0), (70, 168, 2, 1, 1),
    (91, 168, 2, 1, 1), (31, 144, 2, 0, 0), (40, 144, 2, 0, 0), (40, 144, 1, 0, 0)]

/-- The sub-eigenvector as a weight (zero off its table). -/
def vv (κ ζ : ℕ) : ℕ := if κ < 3 ∧ ζ < 32 then subV.getD (κ * 32 + ζ) 0 else 0

/-- The check at one state: off the support, or the strict inequality at the chosen cell. -/
def subOK (κ ζ : ℕ) : Bool :=
  let c := subC.getD (κ * 32 + ζ) (0, 128, 0, 0, 0)
  decide (vv κ ζ = 0) ||
    (decide (c.1 < 2 ^ (4 + 3)) && decide (2 ^ (4 + 3) ≤ c.2.1) &&
      decide (3 * c.2.1 < 2 ^ (4 + 3 + 2)) && freeB c.2.1 && decide (c.2.2.1 ≤ 2) &&
      decide (c.2.2.2.1 ≤ 1) && decide (c.2.2.2.2 ≤ 1) &&
      decide (3 ^ 4 * (xiQ c.2.2.2.1 c.2.2.2.2 * vv κ ζ) <
        2 ^ 4 * ∑ i ∈ Adm 4 ζ κ c.2.2.1 c.2.2.2.1 c.2.2.2.2,
          xiQ (i % 2) ((i + ζ + c.2.2.1) % 2) * wsum vv (pushV 4 3 c.1 c.2.1 i)))

/-- **The sub-eigenvector certificate**: every state passes, and the support is not empty. -/
theorem subCert :
    ((List.range 3).all fun κ => (List.range 32).all fun ζ => subOK κ ζ) = true ∧ 0 < vv 0 0 := by
  decide +kernel

theorem vv_pos_bound {κ ζ : ℕ} (h : 0 < vv κ ζ) : κ < 3 ∧ ζ < 32 := by
  unfold vv at h
  split_ifs at h with hc
  · exact hc
  · exact absurd h (lt_irrefl 0)

/-- The pushed weight is at least the weight at the lower corner of the cell. -/
theorem le_wPush (w : ℕ → ℕ) (b e X Pn i : ℕ) : w (pushV b e X Pn i) ≤ wPush w b e X Pn i := by
  unfold wPush
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

/-- **Pieces of `4` bits have no queue certificate at rate `3/2`.** -/
theorem no_qTile_four :
    ¬ ∃ φ : ℕ → ℕ → ℕ, (∀ κ ζ, 1 ≤ φ κ ζ) ∧ QTile 4 3 φ (3 ^ 4) (2 ^ 4) := by
  rintro ⟨φ, hpos, hQ⟩
  classical
  let S : Finset (ℕ × ℕ) :=
    (Finset.range 3 ×ˢ Finset.range 32).filter fun s => 0 < vv s.1 s.2
  have hS : S.Nonempty := ⟨(0, 0), Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨by simp, by simp⟩, subCert.2⟩⟩
  obtain ⟨⟨κ, ζ⟩, hs, hmax⟩ :=
    S.exists_max_image (fun s => (vv s.1 s.2 : ℚ) / (φ s.1 s.2 : ℚ)) hS
  have hsv : 0 < vv κ ζ := (Finset.mem_filter.mp hs).2
  have hκζ := vv_pos_bound hsv
  have hφ : 0 < φ κ ζ := hpos κ ζ
  have key : ∀ κ₁ ζ₁, vv κ₁ ζ₁ * φ κ ζ ≤ vv κ ζ * φ κ₁ ζ₁ := by
    intro κ₁ ζ₁
    rcases Nat.eq_zero_or_pos (vv κ₁ ζ₁) with h0 | hp
    · rw [h0, zero_mul]; exact Nat.zero_le _
    · have hb := vv_pos_bound hp
      have hmem : (κ₁, ζ₁) ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hb.1, Finset.mem_range.mpr hb.2⟩, hp⟩
      have h := hmax _ hmem
      have h1 : (0 : ℚ) < (φ κ₁ ζ₁ : ℚ) := by exact_mod_cast hpos κ₁ ζ₁
      have h2 : (0 : ℚ) < (φ κ ζ : ℚ) := by exact_mod_cast hφ
      have h3 : (vv κ₁ ζ₁ : ℚ) * (φ κ ζ : ℚ) ≤ (vv κ ζ : ℚ) * (φ κ₁ ζ₁ : ℚ) := by
        have := (div_le_div_iff₀ h1 h2).mp h
        linarith
      exact_mod_cast h3
  have hmix : ∀ V, wsum vv V * φ κ ζ ≤ vv κ ζ * wsum φ V := by
    intro V
    unfold wsum
    have a0 := key 0 V
    have a1 := key 1 V
    have a2 := key 2 V
    calc (vv 0 V + vv 1 V + vv 2 V) * φ κ ζ
        = vv 0 V * φ κ ζ + vv 1 V * φ κ ζ + vv 2 V * φ κ ζ := by ring
      _ ≤ vv κ ζ * φ 0 V + vv κ ζ * φ 1 V + vv κ ζ * φ 2 V := by omega
      _ = vv κ ζ * (φ 0 V + φ 1 V + φ 2 V) := by ring
  -- the certificate at the maximising state
  have hall := subCert.1
  rw [List.all_eq_true] at hall
  have h1 := hall κ (List.mem_range.mpr hκζ.1)
  rw [List.all_eq_true] at h1
  have h2 := h1 ζ (List.mem_range.mpr hκζ.2)
  simp only [subOK] at h2
  generalize subC.getD (κ * 32 + ζ) (0, 128, 0, 0, 0) = c at h2
  obtain ⟨X, Pn, κ', p, q⟩ := c
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, freeB_iff] at h2
  rcases h2 with h0 | ⟨⟨⟨⟨⟨⟨⟨hX, hPn1⟩, hPn2⟩, hfree⟩, hκ'⟩, hp⟩, hq⟩, hv⟩
  · omega
  have hq' := hQ X hX Pn hPn1 hPn2 hfree ζ κ (by omega) κ' hκ' p hp q hq
  have hsum : (∑ i ∈ Adm 4 ζ κ κ' p q,
        xiQ (i % 2) ((i + ζ + κ') % 2) * wsum vv (pushV 4 3 X Pn i)) * φ κ ζ ≤
      vv κ ζ * ∑ i ∈ Adm 4 ζ κ κ' p q,
        xiQ (i % 2) ((i + ζ + κ') % 2) * wPush (wsum φ) 4 3 X Pn i := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    calc xiQ (i % 2) ((i + ζ + κ') % 2) * wsum vv (pushV 4 3 X Pn i) * φ κ ζ
        = xiQ (i % 2) ((i + ζ + κ') % 2) * (wsum vv (pushV 4 3 X Pn i) * φ κ ζ) := by ring
      _ ≤ xiQ (i % 2) ((i + ζ + κ') % 2) * (vv κ ζ * wsum φ (pushV 4 3 X Pn i)) :=
          Nat.mul_le_mul_left _ (hmix _)
      _ ≤ xiQ (i % 2) ((i + ζ + κ') % 2) * (vv κ ζ * wPush (wsum φ) 4 3 X Pn i) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (le_wPush _ _ _ _ _ _))
      _ = vv κ ζ * (xiQ (i % 2) ((i + ζ + κ') % 2) * wPush (wsum φ) 4 3 X Pn i) := by ring
  generalize (∑ i ∈ Adm 4 ζ κ κ' p q,
    xiQ (i % 2) ((i + ζ + κ') % 2) * wsum vv (pushV 4 3 X Pn i)) = Sv at hv hsum
  generalize (∑ i ∈ Adm 4 ζ κ κ' p q,
    xiQ (i % 2) ((i + ζ + κ') % 2) * wPush (wsum φ) 4 3 X Pn i) = Sφ at hq' hsum
  have A : 3 ^ 4 * (xiQ p q * vv κ ζ) * φ κ ζ < 2 ^ 4 * Sv * φ κ ζ :=
    Nat.mul_lt_mul_of_pos_right hv hφ
  have B : 2 ^ 4 * Sv * φ κ ζ ≤ 2 ^ 4 * (vv κ ζ * Sφ) := by
    rw [mul_assoc]; exact Nat.mul_le_mul_left _ hsum
  have C : 2 ^ 4 * (vv κ ζ * Sφ) ≤ vv κ ζ * (3 ^ 4 * (xiQ p q * φ κ ζ)) := by
    calc 2 ^ 4 * (vv κ ζ * Sφ) = vv κ ζ * (2 ^ 4 * Sφ) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hq'
  have D : vv κ ζ * (3 ^ 4 * (xiQ p q * φ κ ζ)) = 3 ^ 4 * (xiQ p q * vv κ ζ) * φ κ ζ := by ring
  exact absurd (lt_of_lt_of_le A (B.trans C)) (by rw [D]; exact lt_irrefl _)

end NormalNumbers.BorelClass.TopQueue
