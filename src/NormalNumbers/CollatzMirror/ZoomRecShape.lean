/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.ZoomCancel
import NormalNumbers.CollatzMirror.ZoomTied

/-!
# The sub-recursion of the zoom: its top level is transversal, its tied class is not a shifted copy

Lane G, lap 38 (deep reflection).  The open node `ZoomRecBounded` collects the pairs whose first
disagreement `(a, a')` at a level `L < v = v_3 e` has `6 ∣ a' − a`.  Then
`F = Λ_e U' + 3^{L+1} r^σ F_{e₁}(t, t')`, `e₁ = e + (a' − a)/2`, `3 ∣ e₁`, and a disk root needs
`v_3 F_{e₁}(t, t') = v − L` exactly: a tail problem with a target.

**Proved here.**
* `diskCollOf_zoomRec_top_le`: at the top level `L = v − 1` the sub-recursion carries `≤ 27`.
  Since `3 ∣ a − a'`, the tied residue `κ = (−1)^{S_p+a}(a − a') − q ≡ −q` is never `0 mod 3`, so
  the lap-37 transversality `disk_pair_sub_of_kappa` applies verbatim.
* `zoomRecBounded_of_low`: `ZoomRecBounded` therefore rests on the levels `L ≤ v − 2` alone.
* `tiedRec_cubic_witness`: **the relative Newton height fails in the sub-recursion's tied class.**
  For `e = 9` (`v = 2`), `w = [7]`, `w' = [1]` (`a − a' = 6`, `e₁ = 6`, `1 + v_3 e₁ = 2 = v − L`)
  the cubic disk coefficient has valuation exactly `10`, not `v + 5 = 7`.  Here
  `F = Λ_9 + 3r^8 Λ_6` (`Λ_e = 1 − r^{2e}`): two `Λ`-terms of equal valuation `3` and equal
  slope `4` whose leading parts cancel, and since both are, to leading order, a constant times the
  same function `log r²`, every low Taylor coefficient cancels at once.  Contrast
  `rel_newton_height` (the tied level `L = v − 1`, exact valuation `v + 5`).

**Probe** (`experiments/collatz_mirror/sibling_l2/zoom4.py`, `zoom5.py`, `n = 9`, 3.2M pairs; exact
Hensel counts and exact Taylor coefficients).  The sub-recursion at level `L` splits by the tail
gap's valuation `v₁ = v_3 e₁` against the target valuation `m = v − L`:
* `gt` (`1 + v₁ > m`; all of `L = v − 1`): max contribution exactly `3^{v+2}` (`81, 243, 729` at
  `e = 9, 27, 81`), mass `0.064, 0.066, 0.068`; `v_3 c_3 = v + 5` exactly.  Transversal (proved
  above for `L = v − 1`).
* `lt` (`1 + v₁ < m`): mass `0.135, 0.142` (`e = 27`, `L = 0`; `e = 81`, `L = 0`), `0.127`
  (`e = 81`, `L = 1`); `v_3 c_3 = L + 7` exactly (a shifted Newton height, shift `L + 1`).
* `eq` (`1 + v₁ = m`, typically `L = v − 2`, `v₁ = 1`): mass `0.156, 0.178, 0.193`
  (`e = 9, 27, 81`), flat in `v`; max contributions up to `39366`; `v_3 c_3` spread over
  `v + 5, …, v + 14` with frequencies falling by a factor `≈ 0.3–0.45` per step.
**Weight.**  The event `a ≠ a'`, `6 ∣ a − a'` has probability `2/189` (`Σ_{k ≥ 1} 2·2^{-6k}/3`);
after the rescaling `3^{L+1}` against the prefix weight `3^{-L}`, a level of the sub-recursion
contributes `(2/63)·(normalized tail mass)`: the recursion contracts strongly, which is why its
mass is `≈ 0.03 ×` the `≈ 5` of a gap problem.
-/

namespace NormalNumbers.CollatzMirror.Sibling

open Finset Polynomial
open NormalNumbers.CollatzMirror.Ratio (wt wt_nonneg)

/-! ### The top level of the sub-recursion is transversal -/

/-- Level `L`, even first disagreement, tied residue `κ ≢ 0 mod 3` (no condition on
`(a' − a) mod 3`): the hypotheses of `disk_pair_sub_of_kappa`. -/
def ZoomKappaAll (L e : ℕ) (w w' : List ℕ) : Prop :=
  ZoomLevel L e w w' ∧ letterAt w L % 2 = letterAt w' L % 2 ∧
    ¬ (3 : ℤ) ∣ tieKappa (letterSum (w.take L)) (letterAt w L) (letterAt w' L) (ordCompl[3] e)

open Classical in
/-- At `L = v_3 e − 1` the whole class `κ ≢ 0` carries at most `27` (`diskCollOf_zoomKappa_le`
without the condition `3 ∤ a' − a`, which its proof never used). -/
theorem diskCollOf_zoomKappaAll_le {e L : ℕ} (he0 : 0 < e) (hL : L + 1 = e.factorization 3)
    (n : ℕ) : diskCollOf (ZoomKappaAll L) e n ≤ 27 := by
  have hq : ¬ 3 ∣ ordCompl[3] e := Nat.not_dvd_ordCompl Nat.prime_three he0.ne'
  have heq : e = 3 ^ (L + 1) * ordCompl[3] e := by rw [hL]; exact eq_ordProj_mul
  rcases le_or_gt n L with hnL | hLn
  · unfold diskCollOf
    rw [tsum_congr fun p => by
      rw [if_neg (fun h => by
        have := (zoomLevel_decomp (n := n) (by simp) (by simp) h.1).1; omega), mul_zero],
      tsum_zero]
    norm_num
  have hterm : ∀ p : (Fin n → ℕ) × (Fin n → ℕ),
      wt p.1 * wt p.2 * (if ZoomKappaAll L e (List.ofFn p.1) (List.ofFn p.2) then
        (3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) / 3 ^ n else 0) ≤
      (3 : ℝ) ^ (L + 3) * (wt p.1 * wt p.2 *
        (if PrefixEv AgreeStep 0 L (List.ofFn p.1) (List.ofFn p.2) then (1 : ℝ) else 0)) := by
    intro p
    have hw : 0 ≤ wt p.1 * wt p.2 := mul_nonneg (wt_nonneg _) (wt_nonneg _)
    by_cases hP : ZoomKappaAll L e (List.ofFn p.1) (List.ofFn p.2)
    · rw [if_pos hP, if_pos (prefixEv_of_take_eq le_rfl hP.1.1), mul_one]
      have hc : (diskCount e n (List.ofFn p.1) (List.ofFn p.2) : ℝ) ≤ 3 ^ (L + 2) := by
        have := diskCount_le_of_kappa hq (n := n) (by simp) (by simp)
          (heq ▸ hP.1) hP.2.1 hP.2.2
        rw [← heq] at this
        exact_mod_cast this
      have h3 : (3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) / 3 ^ n ≤
          3 ^ (L + 3) := by
        rw [div_le_iff₀ (by positivity), pow_succ, show L + 3 = L + 2 + 1 by ring, pow_succ]
        have : (0 : ℝ) < 3 ^ n := by positivity
        nlinarith
      calc wt p.1 * wt p.2 * ((3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) /
            3 ^ n) ≤ wt p.1 * wt p.2 * 3 ^ (L + 3) := mul_le_mul_of_nonneg_left h3 hw
        _ = _ := by ring
    · rw [if_neg hP, mul_zero]
      positivity
  unfold diskCollOf
  have hs2 : Summable (fun p : (Fin n → ℕ) × (Fin n → ℕ) => (3 : ℝ) ^ (L + 3) * (wt p.1 * wt p.2 *
      (if PrefixEv AgreeStep 0 L (List.ofFn p.1) (List.ofFn p.2) then (1 : ℝ) else 0))) :=
    (summable_wt_ite 1 (by norm_num) _).mul_left _
  calc _ ≤ ∑' p : (Fin n → ℕ) × (Fin n → ℕ), (3 : ℝ) ^ (L + 3) * (wt p.1 * wt p.2 *
        (if PrefixEv AgreeStep 0 L (List.ofFn p.1) (List.ofFn p.2) then (1 : ℝ) else 0)) :=
        Summable.tsum_le_tsum hterm (summable_stratum_term (ZoomKappaAll L e) e n) hs2
    _ = 3 ^ (L + 3) * prefixMass AgreeStep 0 L n := by rw [tsum_mul_left]; rfl
    _ ≤ 3 ^ (L + 3) * (1 / 3) ^ (L - 0) := by
        gcongr
        exact prefixMass_le AgreeStep 0 (by norm_num)
          (fun k _ l l' hl hl' => agreeStep_weight k l l' hl hl') n L hLn.le
    _ = 27 := by
        rw [Nat.sub_zero, pow_add, mul_comm, ← mul_assoc, ← mul_pow]; norm_num

/-- With `3 ∣ a − a'` and `3 ∤ q`, the tied residue `κ` is not divisible by `3`. -/
theorem not_three_dvd_tieKappa_of_rec {S a a' q : ℕ} (hq : ¬ 3 ∣ q) (h3 : a % 3 = a' % 3) :
    ¬ (3 : ℤ) ∣ tieKappa S a a' q := by
  unfold tieKappa
  intro h
  obtain ⟨k, hk⟩ : (3 : ℤ) ∣ (a : ℤ) - a' := by
    rw [Int.dvd_iff_emod_eq_zero]; omega
  apply hq
  have : (3 : ℤ) ∣ (q : ℤ) := by
    have e1 : (q : ℤ) = (-1) ^ (S + a) * ((a : ℤ) - a') - ((-1) ^ (S + a) * ((a : ℤ) - a') - q) := by
      ring
    rw [e1]
    exact dvd_sub (Dvd.dvd.mul_left ⟨k, hk⟩ _) h
  exact_mod_cast this

open Classical in
/-- **The top level of the sub-recursion carries at most `27`.**  At `L = v_3 e − 1`, a first
disagreement with `6 ∣ a' − a` has tied residue `κ ≡ −q ≢ 0 mod 3`, so the pair is transversal
(`disk_pair_sub_of_kappa`): at most `3^{L+2}` disk roots, prefix weight `3^{-L}`. -/
@[blueprint (title := "Zoom sub-recursion: its top level L = v_3 e - 1 is transversal and carries at most 27")]
theorem diskCollOf_zoomRec_top_le {e L : ℕ} (he0 : 0 < e) (hL : L + 1 = e.factorization 3)
    (n : ℕ) : diskCollOf (ZoomRec L) e n ≤ 27 := by
  have hq : ¬ 3 ∣ ordCompl[3] e := Nat.not_dvd_ordCompl Nat.prime_three he0.ne'
  have heq : e = 3 ^ (L + 1) * ordCompl[3] e := by rw [hL]; exact eq_ordProj_mul
  have hmono : diskCollOf (ZoomRec L) e n ≤ diskCollOf (ZoomKappaAll L) e n := by
    unfold diskCollOf
    refine Summable.tsum_le_tsum (fun p => ?_) (summable_stratum_term (ZoomRec L e) e n)
      (summable_stratum_term (ZoomKappaAll L e) e n)
    have n2 := stratum_term_nonneg (ZoomKappaAll L e (List.ofFn p.1) (List.ofFn p.2)) e n p
    by_cases hz : ZoomRec L e (List.ofFn p.1) (List.ofFn p.2)
    · rw [if_pos hz, if_pos (show ZoomKappaAll L e _ _ from
        ⟨hz.1, hz.2.1, not_three_dvd_tieKappa_of_rec hq hz.2.2⟩)]
    · rw [if_neg hz, mul_zero]; exact n2
  exact hmono.trans (diskCollOf_zoomKappaAll_le he0 hL n)

/-! ### `ZoomRecBounded` rests on the levels `L ≤ v − 2` -/

/-- **Open node (lap 38): the sub-recursion below its top level.**  Levels `L + 2 ≤ v_3 e`
(`9 ∣ e`), `6 ∣ a' − a`.  Weak form `O(3^L)`.  Probe (`zoom4.py`, `n = 9`, 3.2M pairs): the classes
`lt`/`eq` of the module docstring carry `0.13–0.19` per level, flat in `v`. -/
def ZoomRecLowBounded : Prop :=
  ∃ C : ℝ, ∀ e n L : ℕ, 9 ∣ e → L + 2 ≤ e.factorization 3 → diskCollOf (ZoomRec L) e n ≤ C * 3 ^ L

/-- **Edge (lap 38): the sub-recursion bound rests on its levels below the top.** -/
@[blueprint (title := "Zoom sub-recursion: ZoomRecBounded follows from the bound on the levels L <= v_3 e - 2 (the top level is transversal)")]
theorem zoomRecBounded_of_low (h : ZoomRecLowBounded) : ZoomRecBounded := by
  obtain ⟨C, hC⟩ := h
  refine ⟨27 + |C|, fun e n L h9 hL => ?_⟩
  have he0 : 0 < e := by
    rcases Nat.eq_zero_or_pos e with rfl | h
    · simp at hL
    · exact h
  have h3L : (1 : ℝ) ≤ 3 ^ L := one_le_pow₀ (by norm_num)
  have hC0 := abs_nonneg C
  rcases Nat.lt_or_ge (L + 1) (e.factorization 3) with h | h
  · have := (hC e n L h9 (by omega)).trans
      (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
    nlinarith
  · have := diskCollOf_zoomRec_top_le he0 (by omega : L + 1 = e.factorization 3) n
    nlinarith

/-- **Corollary (lap 38): objective B from `Cubic7Bounded`, the tied-level cancel class and the
sub-recursion below its top level.** -/
@[blueprint (title := "Objective B: DiskMeanBounded follows from Cubic7Bounded, the tied-level cancel-class bound and the low sub-recursion bound")]
theorem diskMeanBounded_of_cubic7_cancel_recLow (hc : Cubic7Bounded) (ht : ZoomCancelBounded)
    (hr : ZoomRecLowBounded) : DiskMeanBounded :=
  diskMeanBounded_of_cubic7_cancel_rec hc ht (zoomRecBounded_of_low hr)

/-! ### The tied class of the sub-recursion is not a shifted copy of the `v = 1` problem -/

/-- `coeff 3` of `(X + 2)^n` is `2^{n−3} C(n, 3)`. -/
theorem coeff_three_X_add_two_pow (n : ℕ) :
    ((X + C 2 : ℤ[X]) ^ n).coeff 3 = 2 ^ (n - 3) * (n.choose 3 : ℤ) := by
  rw [coeff_X_add_C_pow]

/-- **The relative Newton height fails in the sub-recursion's tied class.**  `e = 9` (`v = 2`),
`w = [7]`, `w' = [1]`: level `L = 0`, `a − a' = 6`, tail gap `e₁ = 6` with `1 + v_3 e₁ = 2 = v − L`
(the class `eq`).  The disk polynomial is `Λ_9 + 3r^8 Λ_6` up to sign conventions, and its cubic
coefficient has valuation exactly `10`, not the `v + 5 = 7` of the tied level
(`rel_newton_height`).  So `eq` pairs can have Weierstrass degree above `3`: the shifted strata
engine (degree `≤ 3`) does not cover them. -/
@[blueprint (title := "Zoom sub-recursion: in its tied class the cubic disk coefficient can have valuation v + 8 (e = 9, words [7], [1]), so it is not a shifted copy of the v = 1 problem")]
theorem tiedRec_cubic_witness :
    (3 : ℤ) ^ 10 ∣ (pairPolyS 9 [7] [1]).coeff 3 ∧ ¬ (3 : ℤ) ^ 11 ∣ (pairPolyS 9 [7] [1]).coeff 3 := by
  have hY : pairPolyY 9 [7] [1] =
      1 + C 3 * (X + C 2) ^ 8 - (X + C 2) ^ 18 - C 3 * (X + C 2) ^ 20 := by
    unfold pairPolyY
    simp only [wordVal]
    rw [show (3 : ℤ[X]) = C 3 from rfl]
    ring
  have hc : (pairPolyY 9 [7] [1]).coeff 3 = 3 * 2 ^ 5 * 56 - 2 ^ 15 * 816 - 3 * 2 ^ 17 * 1140 := by
    rw [hY]
    simp only [coeff_add, coeff_sub, coeff_one, coeff_C_mul, coeff_three_X_add_two_pow]
    norm_num [Nat.choose]
  rw [coeff_pairPolyS_eq, hc]
  constructor
  · norm_num
  · norm_num

end NormalNumbers.CollatzMirror.Sibling
