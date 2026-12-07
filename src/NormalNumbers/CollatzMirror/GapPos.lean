/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.VeryDeepSplit

/-!
# The zero gap refutes the stratum nodes; the corrected chain (lane G, lap 35, review)

The disk mean of the sibling second moment needs only the gaps `e ≥ 1`
(`U_{n+1}(r) = 2 Σ_{e ≥ 1} 4^{-e} F^{(r)}_n(2e)`, `sibUnitMass_succ_eq`), but the nodes
`DegenerateGapBounded`, `DeepStratumBounded`, `VeryDeepBounded` and `Deep8Bounded` quantify over
every `e` with `3 ∣ e`, including `e = 0`.  At `e = 0` the collision is the self-collision of two
words, and the disk count grows linearly in the depth: probe
`experiments/collatz_mirror/sibling_l2/zoom.py` (160k pairs) gives `diskColl 0 n = 9.2, 12.4, 14.4,
18.4` and `diskCollOf Deep8 0 n = 3.0, 7.0, 8.9, 13.0` for `n = 4, 6, 8, 10`.  So those four nodes are
false as stated (`not_deep8Bounded`, English proof in its docstring, and its consequences, proved
here by monotonicity of the strata).  The statements stay, pointed at their refutation.

The corrected nodes carry `0 < e`; the edges are the old ones with that hypothesis threaded
through (they only ever used the bound at `e + 1`):
`diskMeanBounded_of_cubic7_deep8Pos : Cubic7Bounded → Deep8BoundedPos → DiskMeanBounded`.
`Cubic7Bounded` is untouched: `Cubic7` is empty at `e = 0` (`3^7 ∣ c_3` there).
-/

namespace NormalNumbers.CollatzMirror.Sibling

open Finset Polynomial
open NormalNumbers.CollatzMirror.Ratio (wt wt_nonneg)

/-! ### Monotonicity of stratum sums -/

open Classical in
theorem tsum_stratum_mono (e n : ℕ) (P Q : List ℕ → List ℕ → Prop)
    (h : ∀ w w', P w w' → Q w w') :
    (∑' p : (Fin n → ℕ) × (Fin n → ℕ), wt p.1 * wt p.2 *
      (if P (List.ofFn p.1) (List.ofFn p.2) then
        (3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) / 3 ^ n else 0)) ≤
    ∑' p : (Fin n → ℕ) × (Fin n → ℕ), wt p.1 * wt p.2 *
      (if Q (List.ofFn p.1) (List.ofFn p.2) then
        (3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) / 3 ^ n else 0) := by
  refine Summable.tsum_le_tsum (fun p => ?_) (summable_stratum_term P e n)
    (summable_stratum_term Q e n)
  by_cases hP : P (List.ofFn p.1) (List.ofFn p.2)
  · rw [if_pos hP, if_pos (h _ _ hP)]
  · rw [if_neg hP, mul_zero]
    exact stratum_term_nonneg _ e n p

open Classical in
theorem tsum_stratum_le_diskColl (e n : ℕ) (P : List ℕ → List ℕ → Prop) :
    (∑' p : (Fin n → ℕ) × (Fin n → ℕ), wt p.1 * wt p.2 *
      (if P (List.ofFn p.1) (List.ofFn p.2) then
        (3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) / 3 ^ n else 0)) ≤
    diskColl e n := by
  unfold diskColl
  refine Summable.tsum_le_tsum (fun p => stratum_term_le _ e n p) (summable_stratum_term P e n)
    ?_
  refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => le_refl _) ?_
  · have := wt_nonneg p.1; have := wt_nonneg p.2; positivity
  · have h := summable_stratum_term (fun _ _ => True) e n
    simpa using h

theorem diskCollOf_deep8_le_veryDeep (e n : ℕ) : diskCollOf Deep8 e n ≤ diskCollVeryDeep e n := by
  unfold diskCollOf diskCollVeryDeep
  exact tsum_stratum_mono e n (Deep8 e) (VeryDeep e) fun w w' h =>
    ⟨dvd_trans (pow_dvd_pow 3 (by norm_num)) h.1, dvd_trans (pow_dvd_pow 3 (by norm_num)) h.2.1⟩

theorem diskCollVeryDeep_le_deep (e n : ℕ) : diskCollVeryDeep e n ≤ diskCollDeep e n := by
  unfold diskCollVeryDeep diskCollDeep
  exact tsum_stratum_mono e n (VeryDeep e) (DeepStratum e) fun w w' h =>
    ⟨h.1, dvd_trans (pow_dvd_pow 3 (by norm_num)) h.2⟩

theorem diskCollDeep_le_diskColl (e n : ℕ) : diskCollDeep e n ≤ diskColl e n := by
  unfold diskCollDeep
  exact tsum_stratum_le_diskColl e n (DeepStratum e)

theorem deep8Bounded_of_veryDeepBounded (h : VeryDeepBounded) : Deep8Bounded := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, fun e n he => (diskCollOf_deep8_le_veryDeep e n).trans (hC e n he)⟩

theorem veryDeepBounded_of_deepStratumBounded (h : DeepStratumBounded) : VeryDeepBounded := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, fun e n he => (diskCollVeryDeep_le_deep e n).trans (hC e n he)⟩

theorem deepStratumBounded_of_degenerateGapBounded (h : DegenerateGapBounded) :
    DeepStratumBounded := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, fun e n _ => (diskCollDeep_le_diskColl e n).trans (hC e n)⟩

/-! ### The refutation at `e = 0` -/

/-- **Refuted node (lap 35): `Deep8Bounded` is false, through the zero gap `e = 0`.**

English proof.  At `e = 0` the zoom identity (`wordVal_append`) reads
`pairPolyS 0 (p ++ u) (p ++ u') = 3^{|p|} (2+9X)^{S_p} pairPolyS 0 u u'` (`Λ_0 = 0`), and
`pairPolyS 0 (0 :: t) (2 :: t') = 3 (2+9X) pairPolyS 1 t t'`.  Take `|p| = L ≥ 4`, `t` starting
with an even letter and `t'` with an odd one (`|t| = |t'| = n − L − 1 ≥ 1`).  Then
`F = 3^{L+1}(2+9X)^{S_p+1} G` with `G = pairPolyS 1 t t'`, so `3^{L+1+2k} ∣ c_k(F)`: `F` is in
`Deep8` (`L + 3 ≥ 7`, `L + 5 ≥ 8`, `L + 7 ≥ 7`).  Mod 9, `wordVal 2 t ≡ 7`, `wordVal 2 t' ≡ 4` and
`r² ≡ 4`, so `9 ∣ G(s)` for every `s`; `G(s) − G(s') = 9(s − s')·unit` (`3 ∤ 1`), so `G` has a
3-adic root `s*` and `3^{n+1} ∣ F(s)` for the `3^{L+2}` values `s < 3^n`, `s ≡ s* mod 3^{n−L−2}`.
The contribution `3·3^{L+2}` times the weight `3^{-L}·(1/2)(1/8)·(2/3)(1/3)` is `3/8` per level,
so `diskCollOf Deep8 0 n ≥ (3/8)(n − 5)`, unbounded.

Evidence (`zoom.py`, 160k pairs): `diskCollOf Deep8 0 n = 3.0, 7.0, 8.9, 13.0` (`n = 4, 6, 8, 10`);
control: the same probe gives `diskColl e n` flat in `n` for `e = 9, 27` (`5.66`, `7.24`/`7.08`). -/
theorem not_deep8Bounded : ¬ Deep8Bounded := by
  sorry

/-- `VeryDeepBounded` is false (through `e = 0`). -/
theorem not_veryDeepBounded : ¬ VeryDeepBounded := fun h =>
  not_deep8Bounded (deep8Bounded_of_veryDeepBounded h)

/-- `DeepStratumBounded` is false (through `e = 0`). -/
theorem not_deepStratumBounded : ¬ DeepStratumBounded := fun h =>
  not_veryDeepBounded (veryDeepBounded_of_deepStratumBounded h)

/-- `DegenerateGapBounded` is false (through `e = 0`). -/
theorem not_degenerateGapBounded : ¬ DegenerateGapBounded := fun h =>
  not_deepStratumBounded (deepStratumBounded_of_degenerateGapBounded h)

/-- `DegenerateGapLogBounded` is false (through `e = 0`, where `v_3 0 = 0`). -/
theorem not_degenerateGapLogBounded : ¬ DegenerateGapLogBounded := fun h =>
  not_degenerateGapBounded (degenerateGapBounded_of_log h)

/-! ### The corrected nodes and the corrected chain -/

/-- **Corrected node:** the disk collision count of every gap `e ≥ 1` is `O(e)`. -/
def DegenerateGapBoundedPos : Prop :=
  ∃ C : ℝ, ∀ e n : ℕ, 0 < e → diskColl e n ≤ C * (e + 1)

/-- Corrected `DeepStratumBounded` (gaps `e ≥ 1`). -/
def DeepStratumBoundedPos : Prop :=
  ∃ C : ℝ, ∀ e n : ℕ, 3 ∣ e → 0 < e → diskCollDeep e n ≤ C * (e + 1)

/-- Corrected `VeryDeepBounded` (gaps `e ≥ 1`). -/
def VeryDeepBoundedPos : Prop :=
  ∃ C : ℝ, ∀ e n : ℕ, 3 ∣ e → 0 < e → diskCollVeryDeep e n ≤ C * (e + 1)

/-- **Corrected open node (lap 35): `Deep8` for the gaps `e ≥ 1`.**  Nonempty only for `9 ∣ e`
(for `v_3 e = 1`, `c_3` has valuation exactly 6 by `newton_height`).  By the zoom
(`ZoomLevel.lean`) it is a shifted copy of the tied problem at the common-prefix level
`v_3 e − 1`.  Probe (`zoom.py`, `n = 9`, 320k pairs): `e = 9, 27, 81`: `0.027, 0.232, 1.449`. -/
def Deep8BoundedPos : Prop :=
  ∃ C : ℝ, ∀ e n : ℕ, 3 ∣ e → 0 < e → diskCollOf Deep8 e n ≤ C * (e + 1)

/-- **Edge (corrected): `DegenerateGapBoundedPos → DiskMeanBounded`.**  The disk mean only sees
the gaps `e + 1 ≥ 1`. -/
@[blueprint (title := "Objective B (corrected): DiskMeanBounded follows from the O(e) bound for the gaps e ≥ 1")]
theorem diskMeanBounded_of_degeneratePos (h : DegenerateGapBoundedPos) : DiskMeanBounded := by
  obtain ⟨C, hC⟩ := h
  have hC0 : 0 ≤ C := by
    have h1 := hC 1 0 one_pos
    push_cast at h1
    have h2 : 0 ≤ diskColl 1 0 := tsum_nonneg fun p => by
      have := wt_nonneg p.1; have := wt_nonneg p.2; positivity
    linarith
  refine ⟨2 + 2 * C, fun n => ?_⟩
  rcases n with _ | n
  · simp only [sibUnitMass_zero, sum_const, nsmul_eq_mul]
    have : (0 : ℝ) ≤ ((range (3 ^ (0 + 1))).filter (fun r => r % 9 = 2)).card := by positivity
    nlinarith
  · change ∑ r ∈ diskSet (n + 1), sibUnitMass r (n + 1) ≤ (2 + 2 * C) * (diskSet (n + 1)).card
    rw [card_diskSet_succ]
    have hmem : ∀ r ∈ diskSet (n + 1), r % 3 = 2 := by
      intro r hr
      simp only [diskSet, mem_filter] at hr
      omega
    rw [sum_congr rfl fun r hr => sibUnitMass_succ_eq (hmem r hr) n, ← mul_sum]
    have hsum : ∀ r ∈ diskSet (n + 1), Summable (fun e : ℕ =>
        (1 / 4 : ℝ) ^ (e + 1) * sibCorr r n (2 * (e + 1))) := by
      intro r _
      refine Summable.of_nonneg_of_le (fun e => mul_nonneg (by positivity) (sibCorr_nonneg _ _ _))
        (fun e => mul_le_mul_of_nonneg_left (sibCorr_le r n _) (by positivity))
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).comp_injective
          (add_left_injective 1) |>.mul_right _)
    rw [← Summable.tsum_finsetSum hsum]
    simp_rw [← mul_sum, sum_diskSet_sibCorr]
    have hb : ∀ e : ℕ, (1 / 4 : ℝ) ^ (e + 1) * (3 ^ n * diskColl (e + 1) n) ≤
        3 ^ n * C * (1 / 2 : ℝ) ^ (e + 1) := by
      intro e
      have hd := hC (e + 1) n (Nat.succ_pos e)
      have hd0 : 0 ≤ diskColl (e + 1) n := tsum_nonneg fun p => by
        have := wt_nonneg p.1; have := wt_nonneg p.2; positivity
      have h4 : (1 / 4 : ℝ) ^ (e + 1) = (1 / 2) ^ (e + 1) * (1 / 2) ^ (e + 1) := by
        rw [← mul_pow]; norm_num
      have h2 : (1 / 2 : ℝ) ^ (e + 1) * ((e + 1 : ℕ) + 1 : ℝ) ≤ 1 := by
        have := add_two_le_two_pow e
        rw [one_div_pow, one_div, inv_mul_le_iff₀ (by positivity), mul_one]
        push_cast; linarith
      have h3n : (0 : ℝ) ≤ 3 ^ n := by positivity
      have hp : (0 : ℝ) ≤ (1 / 2) ^ (e + 1) := by positivity
      calc (1 / 4 : ℝ) ^ (e + 1) * (3 ^ n * diskColl (e + 1) n)
          ≤ (1 / 4 : ℝ) ^ (e + 1) * (3 ^ n * (C * ((e + 1 : ℕ) + 1))) := by gcongr
        _ = 3 ^ n * C * (1 / 2) ^ (e + 1) * ((1 / 2) ^ (e + 1) * ((e + 1 : ℕ) + 1 : ℝ)) := by
          rw [h4]; ring
        _ ≤ 3 ^ n * C * (1 / 2) ^ (e + 1) * 1 :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg (mul_nonneg h3n hC0) hp)
        _ = 3 ^ n * C * (1 / 2 : ℝ) ^ (e + 1) := mul_one _
    have hg : Summable (fun e : ℕ => 3 ^ n * C * (1 / 2 : ℝ) ^ (e + 1)) :=
      ((summable_geometric_two).comp_injective (add_left_injective 1)).mul_left _
    have hl : Summable (fun e : ℕ => (1 / 4 : ℝ) ^ (e + 1) * (3 ^ n * diskColl (e + 1) n)) :=
      Summable.of_nonneg_of_le (fun e => by
        have hd0 : 0 ≤ diskColl (e + 1) n := tsum_nonneg fun p => by
          have := wt_nonneg p.1; have := wt_nonneg p.2; positivity
        positivity) hb hg
    have htot : ∑' e : ℕ, 3 ^ n * C * (1 / 2 : ℝ) ^ (e + 1) = 3 ^ n * C := by
      rw [tsum_mul_left]
      have : ∑' e : ℕ, (1 / 2 : ℝ) ^ (e + 1) = 1 := by
        simp_rw [pow_succ]
        rw [tsum_mul_right, tsum_geometric_two]; norm_num
      rw [this, mul_one]
    have := Summable.tsum_le_tsum hb hl hg
    rw [htot] at this
    have h3n : (0 : ℝ) ≤ 3 ^ n := by positivity
    push_cast
    nlinarith

/-- Corrected edge: the deep stratum closes the gaps `e ≥ 1`. -/
theorem degenerateGapBoundedPos_of_deepPos (hd : DeepStratumBoundedPos) :
    DegenerateGapBoundedPos := by
  obtain ⟨A, hA⟩ := quadStratumBounded
  obtain ⟨B, hB⟩ := hd
  refine ⟨243 + |A| + |B|, fun e n he0 => ?_⟩
  have he1 : (1 : ℝ) ≤ e + 1 := by have : (0 : ℝ) ≤ e := e.cast_nonneg; linarith
  have hAa : A * (e + 1) ≤ |A| * (e + 1) := mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity)
  have hBa : B * (e + 1) ≤ |B| * (e + 1) := mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity)
  have hA0 : (0 : ℝ) ≤ |A| := abs_nonneg A
  have hB0 : (0 : ℝ) ≤ |B| := abs_nonneg B
  by_cases he : 3 ∣ e
  · have := diskColl_le_strata he n
    have := hA e n he
    have := hB e n he he0
    nlinarith
  · have := diskColl_le_nine he n
    nlinarith

/-- Corrected edge: the deep stratum rests on its very deep part. -/
theorem deepStratumBoundedPos_of_veryDeepPos (h : VeryDeepBoundedPos) : DeepStratumBoundedPos := by
  obtain ⟨C, hC⟩ := h
  refine ⟨6561 + 162 * (9 / 5) ^ 6 * 27 + |C|, fun e n he he0 => ?_⟩
  have he1 : (1 : ℝ) ≤ e + 1 := by have : (0 : ℝ) ≤ e := e.cast_nonneg; linarith
  have h1 := diskCollDeep_le_split e n
  have h2 := diskCollDeepQuad_le e n
  have h3 := hC e n he he0
  have hCa : C * (e + 1) ≤ |C| * (e + 1) :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
  have hB : (0 : ℝ) ≤ 6561 + 162 * (9 / 5) ^ 6 * 27 := by positivity
  nlinarith

/-- Corrected edge: the very deep stratum rests on `Cubic7` and the corrected `Deep8`. -/
theorem veryDeepBoundedPos_of_cubic7_deep8Pos (hc : Cubic7Bounded) (hd : Deep8BoundedPos) :
    VeryDeepBoundedPos := by
  obtain ⟨A, hA⟩ := hc
  obtain ⟨B, hB⟩ := hd
  refine ⟨2187 + (3 ^ 9 + 486 * (9 / 5) ^ 8 * 27) + |A| + |B|, fun e n he he0 => ?_⟩
  have he1 : (1 : ℝ) ≤ e + 1 := by have : (0 : ℝ) ≤ e := e.cast_nonneg; linarith
  have h0 := diskCollVeryDeep_le_split e n
  have h1 := diskCollOf_lin6_le e n
  have h2 := diskCollQuadA_le (α := 7) (by norm_num) le_rfl e n
  have h3 := hA e n he
  have h4 := hB e n he he0
  have hAa : A * (e + 1) ≤ |A| * (e + 1) :=
    mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity)
  have hBa : B * (e + 1) ≤ |B| * (e + 1) :=
    mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity)
  have hK : (0 : ℝ) ≤ 2187 + (3 ^ 9 + 486 * (9 / 5) ^ 8 * 27) := by positivity
  have hA0 := abs_nonneg A
  have hB0 := abs_nonneg B
  nlinarith

/-- **The corrected chain: `DiskMeanBounded ⟸ Cubic7Bounded ∧ Deep8BoundedPos`.** -/
@[blueprint (title := "Objective B (corrected): DiskMeanBounded follows from Cubic7Bounded and Deep8 for the gaps e ≥ 1")]
theorem diskMeanBounded_of_cubic7_deep8Pos (hc : Cubic7Bounded) (hd : Deep8BoundedPos) :
    DiskMeanBounded :=
  diskMeanBounded_of_degeneratePos (degenerateGapBoundedPos_of_deepPos
    (deepStratumBoundedPos_of_veryDeepPos (veryDeepBoundedPos_of_cubic7_deep8Pos hc hd)))

/-! ### The retired multiplicity tower -/

/-- **Why the lap-34 tower is retired.**  A per-step weight `ρ` controls a multiplicity-`j`
cluster only if `(3ρ)^{j−1}·5/9 < 1`; at the joint weight `ρ = 65/189` of `pairParityQ_le` this
fails already at `j = 20`. -/
theorem tower_margin_fails : 1 ≤ (3 * (65 / 189 : ℝ)) ^ 19 * (5 / 9) := by norm_num

end NormalNumbers.CollatzMirror.Sibling
