/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.CubicCritSteps

/-!
# `Cubic7`: the mass of the class-local critical event (lane G, lap 42)

The critical event `CubicCritEv n l K c` (critical level `l`, class `c`, depth `K`) is filtered by
the inflection steps below `5 + 3l` (joint `65/189` while `k ≤ 3 + 2l`, value `5/9` while
`k ≤ 4 + 3l`, capped by `n`) and by the class-local critical steps from `5 + 3l` to `K − 2`
(value `5/9` at `CritPtC`).  `cubic7_critEv_mass_le`: its weight is `≤ ∏_{2 ≤ k < n} critρ`.
-/

namespace NormalNumbers.CollatzMirror.Sibling

open Finset Polynomial
open NormalNumbers.CollatzMirror.Ratio (wt wt_nonneg)

/-- The combined step: the inflection step below `5 + 3l`, the class-local critical step from
`5 + 3l` on (while `k + 2 ≤ K`, `k + 5 ≤ P`). -/
def CritInflStep (e l : ℕ) (c : ℤ) (P a b K k : ℕ) (w w' : List ℕ) : Prop :=
  if k < 5 + 3 * l then InflStep e 0 P a b k w w'
  else (k + 2 ≤ K → k + 5 ≤ P → ValStepAt (CritPtC e l c) e k w w')

/-- Its weight. -/
noncomputable def critρ (l P a b K k : ℕ) : ℝ :=
  if k < 5 + 3 * l then inflρ 0 P a b k else if k + 2 ≤ K ∧ k + 5 ≤ P then 5 / 9 else 1

theorem critρ_nonneg (l P a b K k : ℕ) : 0 ≤ critρ l P a b K k := by
  unfold critρ; split_ifs
  · exact inflρ_nonneg _ _ _ _ _
  · norm_num
  · norm_num

open Classical in
theorem critInflStep_weight_le (e l : ℕ) (c : ℤ) (P a b K k : ℕ) (w w' : List ℕ)
    (hw : w.length = k) (hw' : w'.length = k) :
    ∑' q : ℕ × ℕ, letG q * (if CritInflStep e l c P a b K k (w ++ [q.1]) (w' ++ [q.2]) then
      (1 : ℝ) else 0) ≤ critρ l P a b K k := by
  unfold CritInflStep critρ
  by_cases hk : k < 5 + 3 * l
  · simp only [if_pos hk]
    exact inflStep_weight_le e 0 P a b k w w' hw hw'
  · simp only [if_neg hk]
    by_cases hK : k + 2 ≤ K ∧ k + 5 ≤ P
    · rw [if_pos hK]
      exact (tsum_letG_ite_mono fun q hq => hq hK.1 hK.2).trans
        (valStepAt_weight_le (CritPtC e l c) e k w w' hw hw')
    · rw [if_neg hK]
      convert tsum_letG_ite_le_one (fun q : ℕ × ℕ =>
        k + 2 ≤ K → k + 5 ≤ P → ValStepAt (CritPtC e l c) e k (w ++ [q.1]) (w' ++ [q.2]))

/-- `Cubic7` gives `CubicShape` of the pair polynomial (for `3 ∣ e`). -/
theorem cubicShape_of_cubic7 {e : ℕ} (he : 3 ∣ e) {w w' : List ℕ} (hc : Cubic7 e w w') :
    CubicShape (pairPolyS e w w') :=
  ⟨shapeAt_zero_pairPolyS he w w', hc.1, hc.2.1, hc.2.2⟩

/-- A `Cubic7` pair in the class-local critical event passes the combined steps `2 ≤ k < n`. -/
theorem cubic7_critPrefixEv {e n l K : ℕ} {c : ℤ} (he : 3 ∣ e) (hc3 : ¬ (3 : ℤ) ∣ c)
    {W W' : List ℕ} (hW : W.length = n) (hW' : W'.length = n) (hc : Cubic7 e W W')
    (hE : CubicCritEv n l K c (pairPolyS e W W')) :
    PrefixEv (CritInflStep e l c (2 * n + 10) (7 + 2 * l) (min (n + 1) (6 + 3 * l)) K) 2 n
      W W' := by
  obtain ⟨t, hP, ha, hb, z, h1, h0⟩ := hE
  intro k hk2 hkn
  unfold CritInflStep
  by_cases hk : k < 5 + 3 * l
  · rw [if_pos hk]
    intro hM hkP hkb
    exact cubic_inflSteps (M := 0) hW hW' (shapeAt_zero_pairPolyS he W W') hc.2.2 hP ha hb
      (by omega) k (by omega) hkP hkb hkn
  · rw [if_neg hk]
    intro hkK hkP
    exact cubic_critSteps hW hW' (cubicShape_of_cubic7 he hc) hc3 hP h1 h0 k (by omega)
      (by omega) hkK hkP hkn

open Classical in
/-- **The mass of the class-local critical event of `Cubic7`.** -/
@[blueprint (title := "Cubic7 critical-event mass: inflection steps below 5 + 3l, class-local critical value steps from 5 + 3l to K - 2")]
theorem cubic7_critEv_mass_le (e n l K : ℕ) (c : ℤ) (he : 3 ∣ e) (hc3 : ¬ (3 : ℤ) ∣ c) :
    (∑' p : (Fin n → ℕ) × (Fin n → ℕ), wt p.1 * wt p.2 *
      (if Cubic7 e (List.ofFn p.1) (List.ofFn p.2) ∧
          CubicCritEv n l K c (pairPolyS e (List.ofFn p.1) (List.ofFn p.2)) then (1 : ℝ)
        else 0)) ≤
      ∏ k ∈ Ico 2 n, critρ l (2 * n + 10) (7 + 2 * l) (min (n + 1) (6 + 3 * l)) K k := by
  have hmass := prefixMass_le_prod
    (CritInflStep e l c (2 * n + 10) (7 + 2 * l) (min (n + 1) (6 + 3 * l)) K) 2
    (critρ l (2 * n + 10) (7 + 2 * l) (min (n + 1) (6 + 3 * l)) K) (critρ_nonneg _ _ _ _ _)
    (fun k _ w w' hw hw' => critInflStep_weight_le e l c _ _ _ K k w w' hw hw') n n le_rfl
  refine le_trans ?_ hmass
  unfold prefixMass
  refine Summable.tsum_le_tsum (fun p => ?_) (summable_wt_ite 1 (by norm_num) _)
    (summable_wt_ite 1 (by norm_num) _)
  have hw := mul_nonneg (wt_nonneg p.1) (wt_nonneg p.2)
  split_ifs with hE hP
  · exact le_rfl
  · exact absurd (cubic7_critPrefixEv he hc3 (by simp) (by simp) hE.1 hE.2) hP
  · simpa using hw
  · exact le_rfl

end NormalNumbers.CollatzMirror.Sibling
