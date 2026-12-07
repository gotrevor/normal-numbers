/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib
import Architect

/-! # Primitive positive triples for rational-affine height amplification -/

namespace NormalNumbers.BorelClass.PrimitiveTriples

abbrev Triple := ℕ × ℕ × ℕ

def box (M : ℕ) : Finset Triple :=
  (Finset.Icc 1 M).product ((Finset.Icc 1 M).product (Finset.Icc 1 M))

def content (t : Triple) : ℕ := Nat.gcd t.1 (Nat.gcd t.2.1 t.2.2)

def primitive (M : ℕ) : Finset Triple := (box M).filter fun t => content t = 1

theorem mem_box {M : ℕ} {t : Triple} : t ∈ box M ↔
    (1 ≤ t.1 ∧ t.1 ≤ M) ∧ (1 ≤ t.2.1 ∧ t.2.1 ≤ M) ∧
      (1 ≤ t.2.2 ∧ t.2.2 ≤ M) := by simp [box]

theorem card_box (M : ℕ) : (box M).card = M ^ 3 := by
  simp [box, Nat.card_Icc, pow_succ, mul_assoc]

def scale (d : ℕ) (t : Triple) : Triple := (d * t.1, d * t.2.1, d * t.2.2)

theorem nonprimitive_cover (M : ℕ) :
    box M \ primitive M ⊆ (Finset.Icc 2 M).biUnion
      (fun d => (box (M / d)).image (scale d)) := by
  intro t ht
  obtain ⟨ht, hp⟩ := Finset.mem_sdiff.mp ht
  have hbounds := mem_box.mp ht
  have hne : content t ≠ 1 := by simpa [primitive, ht] using hp
  have hpos : 0 < content t := Nat.gcd_pos_of_pos_left _ hbounds.1.1
  have hd1 : content t ∣ t.1 := Nat.gcd_dvd_left _ _
  have hd2 : content t ∣ t.2.1 :=
    dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  have hd3 : content t ∣ t.2.2 :=
    dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
  have hle : content t ≤ M :=
    (Nat.le_of_dvd hbounds.1.1 hd1).trans hbounds.1.2
  refine Finset.mem_biUnion.mpr ⟨content t, Finset.mem_Icc.mpr ⟨by omega, hle⟩, ?_⟩
  refine Finset.mem_image.mpr ⟨(t.1 / content t, t.2.1 / content t,
    t.2.2 / content t), ?_, ?_⟩
  · apply mem_box.mpr
    exact ⟨⟨Nat.div_pos (Nat.le_of_dvd hbounds.1.1 hd1) hpos,
      Nat.div_le_div_right hbounds.1.2⟩,
      ⟨Nat.div_pos (Nat.le_of_dvd hbounds.2.1.1 hd2) hpos,
        Nat.div_le_div_right hbounds.2.1.2⟩,
      ⟨Nat.div_pos (Nat.le_of_dvd hbounds.2.2.1 hd3) hpos,
        Nat.div_le_div_right hbounds.2.2.2⟩⟩
  · simp [scale, Nat.mul_div_cancel' hd1, Nat.mul_div_cancel' hd2,
      Nat.mul_div_cancel' hd3]

theorem nonprimitive_card_le (M : ℕ) :
    (box M \ primitive M).card ≤ ∑ d ∈ Finset.Icc 2 M, (M / d) ^ 3 := by
  calc
    _ ≤ ((Finset.Icc 2 M).biUnion
        (fun d => (box (M / d)).image (scale d))).card :=
      Finset.card_le_card (nonprimitive_cover M)
    _ ≤ ∑ d ∈ Finset.Icc 2 M, ((box (M / d)).image (scale d)).card :=
      Finset.card_biUnion_le
    _ ≤ _ := Finset.sum_le_sum fun d _ =>
      (Finset.card_image_le).trans_eq (card_box _)

/-- A telescoping majorant for the reciprocal-cube tail, with no analytic input. -/
theorem reciprocal_cube_sum_le (M : ℕ) :
    (∑ d ∈ Finset.Icc 2 M, (1 : ℝ) / (d : ℝ) ^ 3) ≤ 1 / 2 := by
  have h : ∀ n : ℕ, (∑ d ∈ Finset.Icc 2 (n + 1), (1 : ℝ) / (d : ℝ) ^ 3)
      ≤ 1 / 2 - 1 / (2 * (n + 1 : ℕ)) := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hn : (0 : ℝ) < n + 1 := by positivity
      have hn2 : (0 : ℝ) < n + 2 := by positivity
      have hstep : (1 : ℝ) / (n + 2) ^ 3 ≤
          1 / (2 * (n + 1)) - 1 / (2 * (n + 2)) := by
        rw [show (1 : ℝ) / (2 * (n + 1)) - 1 / (2 * (n + 2)) =
          1 / (2 * (n + 1) * (n + 2)) by field_simp; ring]
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith [mul_le_mul_of_nonneg_right
          (show 2 * ((n : ℝ) + 1) ≤ (n + 2) ^ 2 by nlinarith) hn2.le]
      push_cast at ih ⊢
      rw [show (n : ℝ) + 1 + 1 = n + 2 by ring]
      linarith
  cases M with
  | zero => norm_num
  | succ n => exact (h n).trans (sub_le_self _ (by positivity))

theorem div_cube_sum_le (M : ℕ) :
    (∑ d ∈ Finset.Icc 2 M, ((M / d : ℕ) : ℝ) ^ 3) ≤ (M : ℝ) ^ 3 / 2 := by
  calc
    _ ≤ ∑ d ∈ Finset.Icc 2 M, ((M : ℝ) / d) ^ 3 := by
      apply Finset.sum_le_sum
      intro d hd
      apply pow_le_pow_left₀ (by positivity)
      have hdpos : 0 < d := by have := (Finset.mem_Icc.mp hd).1; omega
      apply (le_div_iff₀ (by exact_mod_cast hdpos)).mpr
      exact_mod_cast Nat.div_mul_le_self M d
    _ = (M : ℝ) ^ 3 * ∑ d ∈ Finset.Icc 2 M, (1 : ℝ) / (d : ℝ) ^ 3 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      simp [div_pow, div_eq_mul_inv, mul_pow]
    _ ≤ (M : ℝ) ^ 3 * (1 / 2) :=
      mul_le_mul_of_nonneg_left (reciprocal_cube_sum_le M) (by positivity)
    _ = _ := by ring

/-- At least half of the positive triples in a cube have no common divisor.
This is the three-parameter mass used in `AffineHeight`. -/
@[blueprint (title := "Cubic supply of primitive positive triples")]
theorem primitive_lower (M : ℕ) : M ^ 3 ≤ 2 * (primitive M).card := by
  have hc := nonprimitive_card_le M
  have hb : primitive M ⊆ box M := Finset.filter_subset _ _
  have hsplit := Finset.card_sdiff_add_card_eq_card hb
  rw [card_box] at hsplit
  have hreal : ((box M \ primitive M).card : ℝ) ≤ (M : ℝ) ^ 3 / 2 := by
    calc
      _ ≤ ((∑ d ∈ Finset.Icc 2 M, (M / d) ^ 3 : ℕ) : ℝ) := by exact_mod_cast hc
      _ = ∑ d ∈ Finset.Icc 2 M, ((M / d : ℕ) : ℝ) ^ 3 := by push_cast; rfl
      _ ≤ _ := div_cube_sum_le M
  have hsplitR : ((box M \ primitive M).card : ℝ) + (primitive M).card = (M : ℝ) ^ 3 :=
    by exact_mod_cast hsplit
  have hfinal : (M : ℝ) ^ 3 ≤ 2 * (primitive M).card := by linarith
  exact_mod_cast hfinal

end NormalNumbers.BorelClass.PrimitiveTriples
