/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.CubicCount

/-!
# The sub-recursion's deep stratum split by the shifted `v = 1` strata (lane G, lap 41)

`RecDeep L` (sub-recursion pairs at level `L` in `ShiftDeep (L+1)`: `3^{M+6} ∣ c_1, c_2`,
`M = L + 1`) splits exactly as the `v = 1` deep stratum, shifted by `M`:

* `ShDeepQuad M`: `v_3 c_2 = M + 6` (port: `QuadShapeA (M+6)`, `c_3` arbitrary `≥ M + 6`);
* `ShLin6 M`: `v_3 c_1 = M + 6`, `3^{M+7} ∣ c_2` (**closed here**, no filter:
  `diskCollOf_recLin6_le`, `≤ 6561` per level);
* `ShQuadA7 M`: `3^{M+7} ∣ c_1`, `v_3 c_2 = M + 7`, `3^{M+7} ∣ c_3` (port: `QuadShapeA (M+7)`);
* `ShCubic7 M`: `3^{M+7} ∣ c_1, c_2`, `v_3 c_3 = M + 6` (port: `CubicShape` by `shapeAt_scale`);
* `ShDeep8 M`: `3^{M+7} ∣ c_1`, `3^{M+8} ∣ c_2`, `3^{M+7} ∣ c_3`: the **residue**.

At `v = 1` the residue `Deep8` is empty (`v_3 c_3 = 6` exactly); in the sub-recursion it is not.
Probes (`zoom11.py`, `zoom12.py`, lap 41): the residue lives only in the tied class `eq` at the
level `L = v_3 e − 2` (tail gap `v_3 e₁ = 1`), carries `2·10^{-5}`–`4·10^{-4}` per level, flat in
`n`; its Newton height `min_k v_3 c_k − M` is `7` or `8` in 99.5% of about 16k sampled pairs
(`e = 9, 27, 45, 81, 243`, tails forced to share up to 4 letters), `9` in the rest, never `≥ 10`.
So the residue is a short tower of the same stratum types one or two heights up (`Lin7`, `QuadA8`,
`Cubic8`), not a new recursion.

Nodes: `RecDeepQuadBounded`, `RecQuadA7Bounded`, `RecCubic7Bounded`, `RecDeep8Bounded`; edge
`recDeepBounded_of_strata`.
-/

namespace NormalNumbers.CollatzMirror.Sibling

open Finset Polynomial
open NormalNumbers.CollatzMirror.Ratio (wt wt_nonneg)

/-! ### The shifted strata -/

/-- Shifted `DeepQuad`: `3^{M+6} ∣ c_1`, `v_3 c_2 = M + 6`. -/
def ShDeepQuad (M e : ℕ) (w w' : List ℕ) : Prop :=
  (3 : ℤ) ^ (M + 6) ∣ (pairPolyS e w w').coeff 1 ∧ (3 : ℤ) ^ (M + 6) ∣ (pairPolyS e w w').coeff 2 ∧
    ¬ (3 : ℤ) ^ (M + 7) ∣ (pairPolyS e w w').coeff 2

/-- Shifted `Lin6`: `v_3 c_1 = M + 6`, `3^{M+7} ∣ c_2`. -/
def ShLin6 (M e : ℕ) (w w' : List ℕ) : Prop :=
  (3 : ℤ) ^ (M + 6) ∣ (pairPolyS e w w').coeff 1 ∧ ¬ (3 : ℤ) ^ (M + 7) ∣ (pairPolyS e w w').coeff 1 ∧
    (3 : ℤ) ^ (M + 7) ∣ (pairPolyS e w w').coeff 2

/-- Shifted `QuadA 7`: `3^{M+7} ∣ c_1`, `v_3 c_2 = M + 7`, `3^{M+7} ∣ c_3`. -/
def ShQuadA7 (M e : ℕ) (w w' : List ℕ) : Prop :=
  (3 : ℤ) ^ (M + 7) ∣ (pairPolyS e w w').coeff 1 ∧ (3 : ℤ) ^ (M + 7) ∣ (pairPolyS e w w').coeff 2 ∧
    ¬ (3 : ℤ) ^ (M + 8) ∣ (pairPolyS e w w').coeff 2 ∧ (3 : ℤ) ^ (M + 7) ∣ (pairPolyS e w w').coeff 3

/-- Shifted `Cubic7`: `3^{M+7} ∣ c_1, c_2`, `v_3 c_3 = M + 6` (given the shape). -/
def ShCubic7 (M e : ℕ) (w w' : List ℕ) : Prop :=
  (3 : ℤ) ^ (M + 7) ∣ (pairPolyS e w w').coeff 1 ∧ (3 : ℤ) ^ (M + 7) ∣ (pairPolyS e w w').coeff 2 ∧
    ¬ (3 : ℤ) ^ (M + 7) ∣ (pairPolyS e w w').coeff 3

/-- Shifted `Deep8`: `3^{M+7} ∣ c_1`, `3^{M+8} ∣ c_2`, `3^{M+7} ∣ c_3`. -/
def ShDeep8 (M e : ℕ) (w w' : List ℕ) : Prop :=
  (3 : ℤ) ^ (M + 7) ∣ (pairPolyS e w w').coeff 1 ∧ (3 : ℤ) ^ (M + 8) ∣ (pairPolyS e w w').coeff 2 ∧
    (3 : ℤ) ^ (M + 7) ∣ (pairPolyS e w w').coeff 3

/-- **The shifted deep stratum is covered by the five shifted strata.** -/
theorem shiftDeep_cases {M e : ℕ} {w w' : List ℕ} (h : ShiftDeep M e w w') :
    ShDeepQuad M e w w' ∨ ShLin6 M e w w' ∨ ShQuadA7 M e w w' ∨ ShCubic7 M e w w' ∨
      ShDeep8 M e w w' := by
  obtain ⟨h1, h2⟩ := h
  by_cases h27 : (3 : ℤ) ^ (M + 7) ∣ (pairPolyS e w w').coeff 2
  · by_cases h17 : (3 : ℤ) ^ (M + 7) ∣ (pairPolyS e w w').coeff 1
    · by_cases h37 : (3 : ℤ) ^ (M + 7) ∣ (pairPolyS e w w').coeff 3
      · by_cases h28 : (3 : ℤ) ^ (M + 8) ∣ (pairPolyS e w w').coeff 2
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h17, h28, h37⟩)))
        · exact Or.inr (Or.inr (Or.inl ⟨h17, h27, h28, h37⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h17, h27, h37⟩)))
    · exact Or.inr (Or.inl ⟨h1, h17, h27⟩)
  · exact Or.inl ⟨h1, h2, h27⟩

/-! ### The shifted linear part, over an abstract shape -/

/-- `F' ≡ c_1 mod 3^{M+7}` on the disk, for the shape at `M` with `3^{M+7} ∣ c_2`. -/
theorem shape_deriv_sub_seven {M : ℕ} {F : ℤ[X]} (hF : ShapeAt M F)
    (h2 : (3 : ℤ) ^ (M + 7) ∣ F.coeff 2) (s : ℤ) :
    (3 : ℤ) ^ (M + 7) ∣ F.derivative.eval s - F.coeff 1 := by
  have : C ((3 : ℤ) ^ (M + 7)) ∣ F.derivative - C (F.coeff 1) := by
    refine (C_dvd_iff_dvd_coeff _ _).2 fun n => ?_
    rw [coeff_sub, coeff_derivative, coeff_C]
    rcases n with _ | n
    · simp
    · rw [if_neg (by omega), sub_zero]
      rcases n with _ | n
      · exact dvd_mul_of_dvd_left h2 _
      · rcases n with _ | n
        · have h6 : (3 : ℤ) ^ (M + 6) ∣ F.coeff (0 + 1 + 1 + 1) :=
            dvd_trans (pow_dvd_pow 3 (by norm_num)) (hF 3)
          have h3 : (3 : ℤ) ∣ ((((0 + 1 + 1 : ℕ)) : ℤ) + 1) := ⟨1, by norm_num⟩
          have := mul_dvd_mul h6 h3
          rwa [← pow_succ] at this
        · exact dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow 3 (by omega)) (hF _)) _
  have h := C_dvd_eval this s
  simpa using h

/-- `F^{[2]} ≡ c_2 mod 3^{M+7}` on the disk, for the shape at `M`. -/
theorem shape_hasse_two_sub_seven {M : ℕ} {F : ℤ[X]} (hF : ShapeAt M F) (s : ℤ) :
    (3 : ℤ) ^ (M + 7) ∣ (hasseDeriv 2 F).eval s - F.coeff 2 := by
  have : C ((3 : ℤ) ^ (M + 7)) ∣ hasseDeriv 2 F - C (F.coeff 2) := by
    refine (C_dvd_iff_dvd_coeff _ _).2 fun n => ?_
    rw [coeff_sub, hasseDeriv_coeff, coeff_C]
    rcases n with _ | n
    · simp
    · rw [if_neg (by omega), sub_zero]
      rcases n with _ | n
      · -- `C(3,2) c_3 = 3 c_3`
        have h6 : (3 : ℤ) ^ (M + 6) ∣ F.coeff (0 + 1 + 2) :=
          dvd_trans (pow_dvd_pow 3 (by norm_num)) (hF 3)
        have h3 : (3 : ℤ) ∣ (((0 + 1 + 2).choose 2 : ℕ) : ℤ) := ⟨1, by norm_num⟩
        have := mul_dvd_mul h3 h6
        rw [← pow_succ'] at this
        exact this
      · exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow 3 (by omega)) (hF _)) _
  have h := C_dvd_eval this s
  simpa using h

/-- **Shifted `Lin6`, abstract**: for the shape at `M` with `v_3 c_1 = M + 6` and `3^{M+7} ∣ c_2`,
the roots mod `3^{n+1}` in each class mod 3 are congruent mod `3^{n+1−(M+6)}`. -/
theorem card_roots_le_of_shLin6 {M : ℕ} {F : ℤ[X]} (hF : ShapeAt M F) {l : ℤ}
    (hl : ¬ (3 : ℤ) ∣ l) (h1 : F.coeff 1 = l * 3 ^ (M + 6)) (h2 : (3 : ℤ) ^ (M + 7) ∣ F.coeff 2)
    (n : ℕ) :
    ((range (3 ^ n)).filter (fun s : ℕ => (3 : ℤ) ^ (n + 1) ∣ F.eval (s : ℤ))).card ≤
      3 * 3 ^ (n - (n + 1 - (M + 6))) := by
  have hclass : ∀ s s' : ℕ, (3 : ℤ) ^ (n + 1) ∣ F.eval (s : ℤ) →
      (3 : ℤ) ^ (n + 1) ∣ F.eval (s' : ℤ) → s % 3 = s' % 3 →
      s % 3 ^ (n + 1 - (M + 6)) = s' % 3 ^ (n + 1 - (M + 6)) := by
    intro s s' hs hs' hmod
    rcases Nat.lt_or_ge n (M + 5) with hn | hn
    · rw [show n + 1 - (M + 6) = 0 by omega, pow_zero, Nat.mod_one, Nat.mod_one]
    obtain ⟨m, hm⟩ := shape_hasse_two_sub_seven hF (s : ℤ)
    obtain ⟨c', hc'⟩ := h2
    have h2' : (hasseDeriv 2 F).eval (s : ℤ) = 3 ^ (M + 6) * (3 * (m + c')) := by
      linear_combination hm + hc'
    obtain ⟨w₃, hw₃⟩ := (show (3 : ℤ) ^ (M + 6) ∣ (hasseDeriv 3 F).eval (s : ℤ) from by
      have := shape_hasse_dvd hF 3 (s : ℤ)
      rwa [show min (2 * 3) (3 + 7) = 6 by norm_num] at this)
    obtain ⟨H, hH⟩ := localCub_of_taylor F (s : ℤ) h2' hw₃ fun k hk =>
      dvd_trans (pow_dvd_pow 3 (by omega)) (shape_hasse_dvd hF k (s : ℤ))
    obtain ⟨z, hz⟩ := shape_deriv_sub_seven hF ⟨c', hc'⟩ (s : ℤ)
    have hlam : F.derivative.eval (s : ℤ) = 3 ^ (M + 6) * (l + 3 * z) := by
      linear_combination hz + h1
    have hx : (3 : ℤ) ∣ (s' : ℤ) - s := ⟨((s' / 3 : ℕ) : ℤ) - ((s / 3 : ℕ) : ℤ), by omega⟩
    have hd := dvd_sub_of_linear_class hH ⟨m + c', rfl⟩ hlam (three_not_dvd_unit_add hl)
      (by omega : M + 6 ≤ n + 1) hs hs' hx
    rw [show n + 1 - (M + 6) = n - (M + 5) by omega] at hd ⊢
    have : s ≡ s' [MOD 3 ^ (n - (M + 5))] := by
      rw [Nat.modEq_iff_dvd]; push_cast; exact hd
    exact this
  refine (card_filter_le_three_classes _ n).trans ?_
  have hcl : ∀ ρ : ℕ, ((range (3 ^ n)).filter (fun s : ℕ => s % 3 = ρ ∧
      (3 : ℤ) ^ (n + 1) ∣ F.eval (s : ℤ))).card ≤ 3 ^ (n - (n + 1 - (M + 6))) := by
    intro ρ
    refine card_le_of_modEq_pow (fun s hs => (mem_filter.1 hs).1) ?_
    intro s hs s' hs'
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hs
    obtain ⟨-, h1', h2'⟩ := mem_filter.1 hs'
    exact hclass s s' h2 h2' (h1.trans h1'.symm)
  have := hcl 0; have := hcl 1; have := hcl 2
  omega

/-- The shifted `Lin6` count is at most `3^{M+6}`. -/
theorem diskCount_le_of_shLin6 {M e n : ℕ} {w w' : List ℕ} (hF : ShapeAt M (pairPolyS e w w'))
    (h : ShLin6 M e w w') : diskCount e n w w' ≤ 3 ^ (M + 6) := by
  obtain ⟨h1, h17, h2⟩ := h
  obtain ⟨l, hl, hl1⟩ := exists_unit_of_val h1 h17
  rw [diskCount_eq_card_pairPolyS]
  refine (card_roots_le_of_shLin6 hF hl hl1 h2 n).trans ?_
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-! ### The sub-recursion strata -/

/-- Sub-recursion pairs in shifted `DeepQuad`. -/
def RecDQ (L e : ℕ) (w w' : List ℕ) : Prop := ZoomRec L e w w' ∧ ShDeepQuad (L + 1) e w w'

/-- Sub-recursion pairs in shifted `Lin6`. -/
def RecLin6 (L e : ℕ) (w w' : List ℕ) : Prop := ZoomRec L e w w' ∧ ShLin6 (L + 1) e w w'

/-- Sub-recursion pairs in shifted `QuadA 7`. -/
def RecQA7 (L e : ℕ) (w w' : List ℕ) : Prop := ZoomRec L e w w' ∧ ShQuadA7 (L + 1) e w w'

/-- Sub-recursion pairs in shifted `Cubic7`. -/
def RecCub7 (L e : ℕ) (w w' : List ℕ) : Prop := ZoomRec L e w w' ∧ ShCubic7 (L + 1) e w w'

/-- Sub-recursion pairs in shifted `Deep8`: the residue. -/
def RecD8 (L e : ℕ) (w w' : List ℕ) : Prop := ZoomRec L e w w' ∧ ShDeep8 (L + 1) e w w'

open Classical in
/-- **The sub-recursion's shifted linear part `Lin6` carries at most `6561` per level.** -/
@[blueprint (title := "Zoom sub-recursion: its shifted Lin6 stratum carries at most 6561 per level")]
theorem diskCollOf_recLin6_le {e L : ℕ} (he : 3 ^ (L + 2) ∣ e) (n : ℕ) :
    diskCollOf (RecLin6 L) e n ≤ 6561 := by
  rcases le_or_gt n L with hnL | hLn
  · unfold diskCollOf
    rw [tsum_congr fun p => by
      rw [if_neg (fun h => by
        have := (zoomLevel_decomp (n := n) (by simp) (by simp) h.1.1).1; omega), mul_zero],
      tsum_zero]
    norm_num
  have hterm : ∀ p : (Fin n → ℕ) × (Fin n → ℕ),
      wt p.1 * wt p.2 * (if RecLin6 L e (List.ofFn p.1) (List.ofFn p.2) then
        (3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) / 3 ^ n else 0) ≤
      (3 : ℝ) ^ (L + 8) * (wt p.1 * wt p.2 *
        (if PrefixEv AgreeStep 0 L (List.ofFn p.1) (List.ofFn p.2) then (1 : ℝ) else 0)) := by
    intro p
    have hw : 0 ≤ wt p.1 * wt p.2 := mul_nonneg (wt_nonneg _) (wt_nonneg _)
    by_cases hP : RecLin6 L e (List.ofFn p.1) (List.ofFn p.2)
    · rw [if_pos hP, if_pos (prefixEv_of_take_eq le_rfl hP.1.1.1), mul_one]
      have hc : (diskCount e n (List.ofFn p.1) (List.ofFn p.2) : ℝ) ≤ 3 ^ (L + 7) := by
        obtain ⟨hgen, -⟩ := rec_shape_of_zoomRec (n := n) he (by simp) (by simp) hP.1
        have := diskCount_le_of_shLin6 (n := n) (M := L + 1) hgen hP.2
        rw [show L + 1 + 6 = L + 7 by ring] at this
        exact_mod_cast this
      have h3 : (3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) / 3 ^ n ≤
          3 ^ (L + 8) := by
        rw [div_le_iff₀ (by positivity), pow_succ, show L + 8 = L + 7 + 1 by ring, pow_succ]
        have : (0 : ℝ) < 3 ^ n := by positivity
        nlinarith
      calc wt p.1 * wt p.2 * ((3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) /
            3 ^ n) ≤ wt p.1 * wt p.2 * 3 ^ (L + 8) := mul_le_mul_of_nonneg_left h3 hw
        _ = _ := by ring
    · rw [if_neg hP, mul_zero]
      positivity
  unfold diskCollOf
  have hs2 : Summable (fun p : (Fin n → ℕ) × (Fin n → ℕ) => (3 : ℝ) ^ (L + 8) * (wt p.1 * wt p.2 *
      (if PrefixEv AgreeStep 0 L (List.ofFn p.1) (List.ofFn p.2) then (1 : ℝ) else 0))) :=
    (summable_wt_ite 1 (by norm_num) _).mul_left _
  calc _ ≤ ∑' p : (Fin n → ℕ) × (Fin n → ℕ), (3 : ℝ) ^ (L + 8) * (wt p.1 * wt p.2 *
        (if PrefixEv AgreeStep 0 L (List.ofFn p.1) (List.ofFn p.2) then (1 : ℝ) else 0)) :=
        Summable.tsum_le_tsum hterm (summable_stratum_term (RecLin6 L e) e n) hs2
    _ = 3 ^ (L + 8) * prefixMass AgreeStep 0 L n := by rw [tsum_mul_left]; rfl
    _ ≤ 3 ^ (L + 8) * (1 / 3) ^ (L - 0) := by
        gcongr
        exact prefixMass_le AgreeStep 0 (by norm_num)
          (fun k _ l l' hl hl' => agreeStep_weight k l l' hl hl') n L hLn.le
    _ = 6561 := by
        rw [Nat.sub_zero, pow_add, mul_comm, ← mul_assoc, ← mul_pow]; norm_num

/-! ### The split and the nodes -/

open Classical in
theorem diskCollOf_recDeep_le_split (L e n : ℕ) :
    diskCollOf (RecDeep L) e n ≤
      diskCollOf (RecDQ L) e n + diskCollOf (RecLin6 L) e n + diskCollOf (RecQA7 L) e n +
        diskCollOf (RecCub7 L) e n + diskCollOf (RecD8 L) e n := by
  unfold diskCollOf
  have s1 := summable_stratum_term (RecDQ L e) e n
  have s2 := summable_stratum_term (RecLin6 L e) e n
  have s3 := summable_stratum_term (RecQA7 L e) e n
  have s4 := summable_stratum_term (RecCub7 L e) e n
  have s5 := summable_stratum_term (RecD8 L e) e n
  rw [← Summable.tsum_add s1 s2, ← Summable.tsum_add (s1.add s2) s3,
    ← Summable.tsum_add ((s1.add s2).add s3) s4,
    ← Summable.tsum_add (((s1.add s2).add s3).add s4) s5]
  refine Summable.tsum_le_tsum (fun p => ?_) (summable_stratum_term (RecDeep L e) e n)
    ((((s1.add s2).add s3).add s4).add s5)
  have n1 := stratum_term_nonneg (RecDQ L e (List.ofFn p.1) (List.ofFn p.2)) e n p
  have n2 := stratum_term_nonneg (RecLin6 L e (List.ofFn p.1) (List.ofFn p.2)) e n p
  have n3 := stratum_term_nonneg (RecQA7 L e (List.ofFn p.1) (List.ofFn p.2)) e n p
  have n4 := stratum_term_nonneg (RecCub7 L e (List.ofFn p.1) (List.ofFn p.2)) e n p
  have n5 := stratum_term_nonneg (RecD8 L e (List.ofFn p.1) (List.ofFn p.2)) e n p
  by_cases hz : RecDeep L e (List.ofFn p.1) (List.ofFn p.2)
  · rw [if_pos hz]
    rcases shiftDeep_cases hz.2 with h | h | h | h | h
    · rw [if_pos (show RecDQ L e _ _ from ⟨hz.1, h⟩)]; linarith
    · rw [if_pos (show RecLin6 L e _ _ from ⟨hz.1, h⟩)]; linarith
    · rw [if_pos (show RecQA7 L e _ _ from ⟨hz.1, h⟩)]; linarith
    · rw [if_pos (show RecCub7 L e _ _ from ⟨hz.1, h⟩)]; linarith
    · rw [if_pos (show RecD8 L e _ _ from ⟨hz.1, h⟩)]; linarith
  · rw [if_neg hz, mul_zero]; linarith

/-- **Node (lap 41): the sub-recursion's shifted `DeepQuad`.**  Port of the `v = 1` deep quadratic
engine over `QuadShapeA (M+6)` (`quadShapeA_card_le`; `c_3 ≥ M + 6` is all it needs, so the deep
`c_3` of the `eq` class does no harm).  Probe (`zoom11.py`): the bulk of `RecDeep`,
`0.002–0.008` per level. -/
def RecDeepQuadBounded : Prop :=
  ∃ C : ℝ, ∀ e n L : ℕ, 9 ∣ e → L + 2 ≤ e.factorization 3 → diskCollOf (RecDQ L) e n ≤ C * 3 ^ L

/-- **Node (lap 41): the sub-recursion's shifted `QuadA 7`.**  Port over `QuadShapeA (M+7)`.
Probe: a few pairs in 3.2M, `≤ 4·10^{-5}`. -/
def RecQuadA7Bounded : Prop :=
  ∃ C : ℝ, ∀ e n L : ℕ, 9 ∣ e → L + 2 ≤ e.factorization 3 → diskCollOf (RecQA7 L) e n ≤ C * 3 ^ L

/-- **Node (lap 41): the sub-recursion's shifted `Cubic7`.**  The `v = 1` node `Cubic7Bounded`
at shift `M = L + 1` (`shapeAt_scale` reduces the per-pair count to `cubic_rootSet_le`; the
probability side is the same as `Cubic7`'s).  Probe: `≤ 4·10^{-4}` per level. -/
def RecCubic7Bounded : Prop :=
  ∃ C : ℝ, ∀ e n L : ℕ, 9 ∣ e → L + 2 ≤ e.factorization 3 → diskCollOf (RecCub7 L) e n ≤ C * 3 ^ L

/-- **Open node (lap 41): the residue, shifted `Deep8` inside the sub-recursion.**  Empty at
`v = 1`; here it lives in the tied class `eq` at `L = v_3 e − 2` (tail gap `v_3 e₁ = 1`).
Probes (`zoom11.py`, `zoom12.py`): `2·10^{-5}`–`4·10^{-4}` per level, flat in `n`; Newton height
`7–8` (99.5%), `9` (0.5%), never `≥ 10` in about 16k pairs.  Mechanism: the same strata one or
two heights up (`Lin7`, `QuadA8`, `Cubic8`) plus a height-`≥ 9` tail; no deterministic height cap
is known. -/
def RecDeep8Bounded : Prop :=
  ∃ C : ℝ, ∀ e n L : ℕ, 9 ∣ e → L + 2 ≤ e.factorization 3 → diskCollOf (RecD8 L) e n ≤ C * 3 ^ L

/-- **Edge (lap 41): `RecDeepBounded` rests on the four shifted strata nodes** (the shifted `Lin6`
part is bounded unconditionally, `diskCollOf_recLin6_le`). -/
@[blueprint (title := "Zoom sub-recursion: RecDeepBounded follows from its shifted DeepQuad, QuadA7, Cubic7 and Deep8 strata (shifted Lin6 is bounded)")]
theorem recDeepBounded_of_strata (h1 : RecDeepQuadBounded) (h2 : RecQuadA7Bounded)
    (h3 : RecCubic7Bounded) (h4 : RecDeep8Bounded) : RecDeepBounded := by
  obtain ⟨C₁, hC₁⟩ := h1
  obtain ⟨C₂, hC₂⟩ := h2
  obtain ⟨C₃, hC₃⟩ := h3
  obtain ⟨C₄, hC₄⟩ := h4
  refine ⟨6561 + |C₁| + |C₂| + |C₃| + |C₄|, fun e n L h9 hL => ?_⟩
  have he : 3 ^ (L + 2) ∣ e := (pow_dvd_pow 3 hL).trans (Nat.ordProj_dvd e 3)
  have h3L : (1 : ℝ) ≤ 3 ^ L := one_le_pow₀ (by norm_num)
  have hs := diskCollOf_recDeep_le_split L e n
  have hl := diskCollOf_recLin6_le he n
  have hb : ∀ C : ℝ, ∀ x : ℝ, x ≤ C * 3 ^ L → x ≤ |C| * 3 ^ L := fun C x hx =>
    hx.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  have a1 := hb _ _ (hC₁ e n L h9 hL)
  have a2 := hb _ _ (hC₂ e n L h9 hL)
  have a3 := hb _ _ (hC₃ e n L h9 hL)
  have a4 := hb _ _ (hC₄ e n L h9 hL)
  have := abs_nonneg C₁; have := abs_nonneg C₂; have := abs_nonneg C₃; have := abs_nonneg C₄
  nlinarith

/-- **Corollary (lap 41): objective B from `Cubic7Bounded`, the tied-level cancel class and the
sub-recursion's shifted deep strata.** -/
@[blueprint (title := "Objective B: DiskMeanBounded follows from Cubic7Bounded, ZoomCancelBounded and the sub-recursion's shifted DeepQuad, QuadA7, Cubic7 and Deep8 strata")]
theorem diskMeanBounded_of_cubic7_cancel_recStrata (hc : Cubic7Bounded) (ht : ZoomCancelBounded)
    (h1 : RecDeepQuadBounded) (h2 : RecQuadA7Bounded) (h3 : RecCubic7Bounded)
    (h4 : RecDeep8Bounded) : DiskMeanBounded :=
  diskMeanBounded_of_cubic7_cancel_recDeep hc ht (recDeepBounded_of_strata h1 h2 h3 h4)

end NormalNumbers.CollatzMirror.Sibling
