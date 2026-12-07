/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.MovedTarget

/-!
# `RecD8Deep` by Newton height (lane G, lap 43)

The residue above the simple-root rung, `RecD8Deep` (`M = L + 1`: `3^{M+8} ∣ c_1, c_2`,
`3^{M+7} ∣ c_3`), split by the Newton height `h = min_{k ≥ 1} v_3 c_k − M`:

* `RecD8Cub8`: `v_3 c_3 = M + 7` (height 7, Weierstrass degree 3; the cubic rung one height up,
  with the quartic margin `1` instead of `2`);
* `RecD8H8`: height exactly 8 (`3^{M+8} ∣ c_3`, not all of `c_1 … c_4` divisible by `3^{M+9}`);
* `RecD8H9`: height `≥ 9` (`3^{M+9} ∣ c_1, …, c_4`; then `3^{M+9} ∣ c_k` for every `k ≥ 1` by the
  shape, `recD8H9_height`).

Probe `zoom14.py` (lap 43; `e = 27, 81`, `n = 15`, 24M `eq` samples each, ≈ 2k `RecD8Deep` pairs,
root counts by a Hensel tree): fractions of `RecD8Deep` by `(h, d)` (`d` the Weierstrass degree):
`(7,3)` 0.34–0.37, `(8,1)` 0.43–0.44, `(8,2)` 0.13–0.14, `(8,3)` 0.05–0.07, `(8,4)` 0.0005–0.002,
height `≥ 9` 0.006–0.015, height `≥ 10` one pair in 2234.  So the height step `8 → 9` costs
`≈ 1/70`–`1/100` and `9 → 10` about `1/30`: far below the `1/3` a count factor `3` allows.
Per-pair `count / 3^{M+h}`: max `2.33` (`(8,2)`,
`e = 81`), mean `≤ 0.012` in every cell.  Control: the full `eq` class at the same depth has
`(h, d) = (3,1)` for 62% (the shift-`M` linear stratum, proved), so the tabulation reproduces the
known bulk.
-/

namespace NormalNumbers.CollatzMirror.Sibling

open Finset Polynomial
open NormalNumbers.CollatzMirror.Ratio (wt wt_nonneg)

/-- Height 7, `v_3 c_3 = M + 7` (the cubic rung). -/
def RecD8Cub8 (L e : ℕ) (w w' : List ℕ) : Prop :=
  RecD8Deep L e w w' ∧ ¬ (3 : ℤ) ^ (L + 1 + 8) ∣ (pairPolyS e w w').coeff 3

/-- Height `≥ 9`: `3^{M+9}` divides `c_1, …, c_4`. -/
def RecD8H9 (L e : ℕ) (w w' : List ℕ) : Prop :=
  RecD8Deep L e w w' ∧ ∀ k, 1 ≤ k → k ≤ 4 → (3 : ℤ) ^ (L + 1 + 9) ∣ (pairPolyS e w w').coeff k

/-- Height exactly 8. -/
def RecD8H8 (L e : ℕ) (w w' : List ℕ) : Prop :=
  RecD8Deep L e w w' ∧ (3 : ℤ) ^ (L + 1 + 8) ∣ (pairPolyS e w w').coeff 3 ∧
    ¬ ∀ k, 1 ≤ k → k ≤ 4 → (3 : ℤ) ^ (L + 1 + 9) ∣ (pairPolyS e w w').coeff k

/-- `RecD8H9` has Newton height `≥ 9`: every non-constant coefficient is divisible by `3^{M+9}`. -/
theorem recD8H9_height {L e n : ℕ} (he : 3 ^ (L + 2) ∣ e) {w w' : List ℕ} (hw : w.length = n)
    (hw' : w'.length = n) (h : RecD8H9 L e w w') :
    ∀ k, 1 ≤ k → (3 : ℤ) ^ (L + 1 + 9) ∣ (pairPolyS e w w').coeff k := by
  intro k hk
  by_cases hk4 : k ≤ 4
  · exact h.2 k hk hk4
  · obtain ⟨hgen, -⟩ := rec_shape_of_zoomRec he hw hw' h.1.1.1
    have hm : 9 ≤ min (2 * k) (k + 7) := le_min (by omega) (by omega)
    exact dvd_trans (pow_dvd_pow 3 (by omega)) (hgen k)

open Classical in
theorem diskCollOf_recD8Deep_le_rungs (L e n : ℕ) :
    diskCollOf (RecD8Deep L) e n ≤
      diskCollOf (RecD8Cub8 L) e n + diskCollOf (RecD8H8 L) e n + diskCollOf (RecD8H9 L) e n := by
  unfold diskCollOf
  have s1 := summable_stratum_term (RecD8Cub8 L e) e n
  have s2 := summable_stratum_term (RecD8H8 L e) e n
  have s3 := summable_stratum_term (RecD8H9 L e) e n
  rw [← Summable.tsum_add s1 s2, ← Summable.tsum_add (s1.add s2) s3]
  refine Summable.tsum_le_tsum (fun p => ?_) (summable_stratum_term (RecD8Deep L e) e n)
    ((s1.add s2).add s3)
  have n1 := stratum_term_nonneg (RecD8Cub8 L e (List.ofFn p.1) (List.ofFn p.2)) e n p
  have n2 := stratum_term_nonneg (RecD8H8 L e (List.ofFn p.1) (List.ofFn p.2)) e n p
  have n3 := stratum_term_nonneg (RecD8H9 L e (List.ofFn p.1) (List.ofFn p.2)) e n p
  by_cases hz : RecD8Deep L e (List.ofFn p.1) (List.ofFn p.2)
  · rw [if_pos hz]
    by_cases h3 : (3 : ℤ) ^ (L + 1 + 8) ∣ (pairPolyS e (List.ofFn p.1) (List.ofFn p.2)).coeff 3
    · by_cases h9 : ∀ k, 1 ≤ k → k ≤ 4 →
          (3 : ℤ) ^ (L + 1 + 9) ∣ (pairPolyS e (List.ofFn p.1) (List.ofFn p.2)).coeff k
      · rw [if_pos (show RecD8H9 L e _ _ from ⟨hz, h9⟩)]; linarith
      · rw [if_pos (show RecD8H8 L e _ _ from ⟨hz, h3, h9⟩)]; linarith
    · rw [if_pos (show RecD8Cub8 L e _ _ from ⟨hz, h3⟩)]; linarith
  · rw [if_neg hz, mul_zero]; linarith

/-- **Open node (lap 43): the cubic rung of the residue.**  Height 7, `v_3 c_3 = M + 7`, quartic
margin `1` (`3^{M+8} ∣ c_4`).  Mechanism (designed, not built): on each class `s ≡ s₀ mod 3` the
substitution `s = s₀ + 3x` restores the margin `2` of `CubicShape` one level down; per-pair count
by `cubic_rootSet_le_sharp`, probability side by the `Cubic7` step lemmas at the class point.
Probe: 34–37% of `RecD8Deep`, max count `3^{M+7}` (`e = 81`). -/
def RecD8Cub8Bounded : Prop :=
  ∃ C : ℝ, ∀ e n L : ℕ, 9 ∣ e → L + 2 ≤ e.factorization 3 → diskCollOf (RecD8Cub8 L) e n ≤ C * 3 ^ L

/-- **Open node (lap 43): height exactly 8.**  Weierstrass degree `1–4` (`zoom14.py`: `d = 4` in
`≤ 0.2%`); per-pair count `≤ 2.33·3^{M+8}` observed. -/
def RecD8H8Bounded : Prop :=
  ∃ C : ℝ, ∀ e n L : ℕ, 9 ∣ e → L + 2 ≤ e.factorization 3 → diskCollOf (RecD8H8 L) e n ≤ C * 3 ^ L

/-- **Open node (lap 43): height `≥ 9`.**  Mass `0.6–1.5%` of `RecD8Deep` (`zoom14.py`), each
further height step `≈ 1/30` or less; no deterministic cap on the height (`zoom13.py`).  Needs a
height-step digit lemma for the coefficients `c_1 … c_4` (each gains a digit at a distinct letter
index `M + h − 2k`). -/
def RecD8H9Bounded : Prop :=
  ∃ C : ℝ, ∀ e n L : ℕ, 9 ∣ e → L + 2 ≤ e.factorization 3 → diskCollOf (RecD8H9 L) e n ≤ C * 3 ^ L

/-- **Edge (lap 43): `RecD8Deep` rests on its three height rungs.** -/
@[blueprint (title := "Zoom sub-recursion residue: RecD8DeepBounded follows from its height rungs (cubic rung at height 7, height 8, height at least 9)")]
theorem recD8DeepBounded_of_rungs (h1 : RecD8Cub8Bounded) (h2 : RecD8H8Bounded)
    (h3 : RecD8H9Bounded) : RecD8DeepBounded := by
  obtain ⟨A, hA⟩ := h1
  obtain ⟨B, hB⟩ := h2
  obtain ⟨C, hC⟩ := h3
  refine ⟨|A| + |B| + |C|, fun e n L h9 hL => ?_⟩
  have h0 := diskCollOf_recD8Deep_le_rungs L e n
  have h3L : (0 : ℝ) ≤ 3 ^ L := by positivity
  have a1 := (hA e n L h9 hL).trans (mul_le_mul_of_nonneg_right (le_abs_self A) h3L)
  have a2 := (hB e n L h9 hL).trans (mul_le_mul_of_nonneg_right (le_abs_self B) h3L)
  have a3 := (hC e n L h9 hL).trans (mul_le_mul_of_nonneg_right (le_abs_self C) h3L)
  nlinarith

end NormalNumbers.CollatzMirror.Sibling
