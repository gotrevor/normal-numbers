/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.CubicBounded
import NormalNumbers.CollatzMirror.CritPrefix
import NormalNumbers.CollatzMirror.ZoomLevel

/-!
# Objective B off the gaps `9 ∣ e` (lane G, lap 44, review)

With `Cubic7Bounded` proved (lap 43), every Newton stratum of a gap `e` with `v_3 e ≤ 1` is
bounded: `3 ∤ e` is transversal (`diskColl_le_nine`); for `v_3 e = 1` the strata are the
quadratic stratum (`quadStratumBounded`), `DeepQuad` (`diskCollDeepQuad_le`), `Lin6`
(`diskCollOf_lin6_le`), `QuadA 7` (`diskCollQuadA_le`), `Cubic7` (`cubic7Bounded`), and `Deep8`,
which is empty at `v_3 e = 1` (`diskCollOf_deep8_eq_zero`).

* `diskColl_le_of_not_nine_dvd` (**proved**): `diskColl e n ≤ C (e + 1)` for every gap `9 ∤ e`
  and every depth `n`.  This is the statement `DiskMeanBounded` for the gaps
  with `v_3 e ≤ 1` (lap 38), now a theorem.
* `NineGapBounded` (open node) and the edge `diskMeanBounded_of_nineGap`: objective B rests on
  the gaps `9 ∣ e` alone, i.e. on the zoom recursion (`ZoomCancelBounded` and the shifted
  sub-recursion strata of `diskMeanBounded_of_cancel_recStrata`).
-/

namespace NormalNumbers.CollatzMirror.Sibling

/-- The constant part of the `v_3 e = 1` strata bound. -/
noncomputable def nineGapK : ℝ :=
  9 + 243 + (6561 + 162 * (9 / 5) ^ 6 * 27) + 2187 + (3 ^ 9 + 486 * (9 / 5) ^ 8 * 27)

theorem nineGapK_nonneg : 0 ≤ nineGapK := by unfold nineGapK; positivity

/-- **Objective B holds off the gaps `9 ∣ e`.**  For every gap `e` with `v_3 e ≤ 1` the disk
collision count is `O(e + 1)`, uniformly in the depth. -/
@[blueprint (title := "Objective B off 9 | e: for every gap e with v_3(e) ≤ 1 the disk collision count is O(e+1) uniformly in the depth")]
theorem diskColl_le_of_not_nine_dvd : ∃ C : ℝ, ∀ e n : ℕ, ¬ 9 ∣ e → diskColl e n ≤ C * (e + 1) := by
  obtain ⟨A, hA⟩ := quadStratumBounded
  obtain ⟨B, hB⟩ := cubic7Bounded
  have hK := nineGapK_nonneg
  refine ⟨nineGapK + |A| + |B|, fun e n h9 => ?_⟩
  have he1 : (1 : ℝ) ≤ e + 1 := by have : (0 : ℝ) ≤ e := e.cast_nonneg; linarith
  have hAe : A * (e + 1) ≤ |A| * (e + 1) := mul_le_mul_of_nonneg_right (le_abs_self A) (by linarith)
  have hBe : B * (e + 1) ≤ |B| * (e + 1) := mul_le_mul_of_nonneg_right (le_abs_self B) (by linarith)
  have hKe : nineGapK ≤ nineGapK * (e + 1) := le_mul_of_one_le_right hK he1
  have hA0 : 0 ≤ |A| * (e + 1) := mul_nonneg (abs_nonneg A) (by linarith)
  have hB0 : 0 ≤ |B| * (e + 1) := mul_nonneg (abs_nonneg B) (by linarith)
  have hsplit : (nineGapK + |A| + |B|) * (e + 1) =
      nineGapK * (e + 1) + |A| * (e + 1) + |B| * (e + 1) := by ring
  rw [hsplit]
  by_cases h3 : 3 ∣ e
  · obtain ⟨q, rfl⟩ := h3
    have hq : ¬ 3 ∣ q := fun ⟨k, hk⟩ => h9 ⟨k, by omega⟩
    have s0 := diskColl_le_strata (dvd_mul_right 3 q) n
    have s1 := hA (3 * q) n (dvd_mul_right 3 q)
    have s2 := diskCollDeep_le_split (3 * q) n
    have s3 := diskCollDeepQuad_le (3 * q) n
    have s4 := diskCollVeryDeep_le_split (3 * q) n
    have s5 := diskCollOf_lin6_le (3 * q) n
    have s6 := diskCollQuadA_le (α := 7) (by norm_num) le_rfl (3 * q) n
    have s7 := hB (3 * q) n (dvd_mul_right 3 q)
    have s8 := diskCollOf_deep8_eq_zero hq n
    push_cast at s1 s7 hAe hBe hKe hA0 hB0 ⊢
    unfold nineGapK at hKe ⊢
    linarith
  · have := diskColl_le_nine h3 n
    unfold nineGapK at hKe
    have : (0 : ℝ) ≤ 243 + (6561 + 162 * (9 / 5) ^ 6 * 27) + 2187 +
        (3 ^ 9 + 486 * (9 / 5) ^ 8 * 27) := by positivity
    unfold nineGapK
    linarith

/-- **Open node (lap 44): the gaps `9 ∣ e`.**  The whole remaining content of objective B: the
zoom recursion lives here (`v_3 e ≥ 2`).  Implied by `ZoomCancelBounded` and the four shifted
sub-recursion strata (`diskMeanBounded_of_cancel_recStrata` runs through the same split). -/
def NineGapBounded : Prop :=
  ∃ C : ℝ, ∀ e n : ℕ, 9 ∣ e → 0 < e → diskColl e n ≤ C * (e + 1)

/-- **Edge (lap 44): objective B rests on the gaps `9 ∣ e` alone.** -/
@[blueprint (title := "Objective B: DiskMeanBounded follows from the bound for the gaps 9 | e alone (gaps with v_3 e ≤ 1 are proved)")]
theorem diskMeanBounded_of_nineGap (h : NineGapBounded) : DiskMeanBounded := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨D, hD⟩ := diskColl_le_of_not_nine_dvd
  refine diskMeanBounded_of_degeneratePos ⟨|C| + |D|, fun e n he0 => ?_⟩
  have he1 : (0 : ℝ) ≤ e + 1 := by have : (0 : ℝ) ≤ e := e.cast_nonneg; linarith
  have hC' : C * (e + 1) ≤ (|C| + |D|) * (e + 1) :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self C, abs_nonneg D]) he1
  have hD' : D * (e + 1) ≤ (|C| + |D|) * (e + 1) :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self D, abs_nonneg C]) he1
  by_cases h9 : 9 ∣ e
  · exact (hC e n h9 he0).trans hC'
  · exact (hD e n h9).trans hD'

end NormalNumbers.CollatzMirror.Sibling
