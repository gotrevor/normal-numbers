/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.RecD8Rungs
import NormalNumbers.CollatzMirror.LocalCubic

/-!
# The `Cub8` rung of the residue `RecD8`, split by its class polynomial (lane G, lap 44)

`RecD8Cub8` (`M = L + 1`): `3^{M+8} ∣ c_1, c_2`, `v_3 c_3 = M + 7`, and the shape gives
`3^{M+8} ∣ c_4`, `3^{M+10} ∣ c_k` (`k ≥ 5`).  The quartic margin is 1, so the `Cubic7` engine
(margin 2) does not apply to `F` itself (lap-43 finding).  On a residue class `s = c + 3y` it does:
the class polynomial `ballPoly F c = F(c + 3y)` has `y`-coefficients `h_j = 3^j F^{[j]}(c)` with

    v h_1 ≥ M + 9,  v h_2 ≥ M + 10,  v h_3 = M + 10 exactly,  v h_k ≥ M + 12 (k ≥ 4)

(`ball_coeff_one`, `ball_coeff_two`, `ball_coeff_three`, `ball_coeff_ge_four`).  A class can
carry roots only if `3^{M+9} ∣ F(c)` (`ball_card_eq_zero`).  On such a class:

* `v h_1 = M + 9`, or `v h_1 = M + 10` with `3^{M+11} ∣ h_2`: simple roots mod 3 at height
  `M + 9`/`M + 10` (`card_roots_le_of_simpleAt`), at most `3^{M+11}` per class: the part
  `RecD8Cub8Lin`, **bounded** (`diskCollOf_recD8Cub8Lin_le`, `≤ 3^{14}`);
* `3^{M+11} ∣ h_1, h_2` (`Cub8CubAt`): the class polynomial is `3^{M+4}` times a `CubicShape`
  polynomial (`cub8Cub_ball_shape`), so the lap-40/42 per-pair count applies; open node
  `RecD8Cub8CubBounded` (the probability side for the class polynomial);
* `3^{M+10} ∣ h_1`, `v h_2 = M + 10` (`Cub8QuadAt`): `QuadShapeA (M + 10)` (`cub8Quad_ball_shape`);
  open node `RecD8Cub8QuadBounded`.

The inflection class never has to be located: the split reads `v h_1`, `v h_2` on each class.
Edge: `recD8Cub8Bounded_of_parts`.
-/

namespace NormalNumbers.CollatzMirror.Sibling

open Finset Polynomial
open NormalNumbers.CollatzMirror.Ratio (wt wt_nonneg)

/-- The class polynomial `y ↦ F(c + 3y)`. -/
noncomputable def ballPoly (F : ℤ[X]) (c : ℤ) : ℤ[X] := F.comp (C c + C 3 * X)

theorem coeff_ballPoly (F : ℤ[X]) (c : ℤ) (j : ℕ) :
    (ballPoly F c).coeff j = (hasseDeriv j F).eval c * 3 ^ j := by
  have h : ballPoly F c = (taylor c F).comp (C 3 * X) := by
    rw [ballPoly, taylor_apply, comp_assoc]
    congr 1
    simp only [add_comp, X_comp, C_comp]
    ring
  rw [h, comp_C_mul_X_coeff, taylor_coeff]

theorem ballPoly_coeff_zero (F : ℤ[X]) (c : ℤ) : (ballPoly F c).coeff 0 = F.eval c := by
  rw [coeff_ballPoly, hasseDeriv_zero]
  simp

/-- If every non-constant coefficient is divisible by `3^A`, the values are congruent to the
constant coefficient mod `3^A`. -/
theorem dvd_eval_sub_coeff_zero {P : ℤ[X]} {A : ℕ} (h : ∀ k, 1 ≤ k → (3 : ℤ) ^ A ∣ P.coeff k)
    (y : ℤ) : (3 : ℤ) ^ A ∣ P.eval y - P.coeff 0 := by
  have hC : C ((3 : ℤ) ^ A) ∣ P - C (P.coeff 0) := by
    refine (C_dvd_iff_dvd_coeff _ _).2 fun k => ?_
    rw [coeff_sub, coeff_C]
    rcases k with _ | k
    · simp
    · rw [if_neg (Nat.succ_ne_zero k), sub_zero]
      exact h (k + 1) (by omega)
  have := C_dvd_eval hC y
  simpa using this

/-- The `Cub8` coefficient shape at shift `M`. -/
def Cub8Shape (M : ℕ) (F : ℤ[X]) : Prop :=
  ShapeAt M F ∧ (3 : ℤ) ^ (M + 8) ∣ F.coeff 1 ∧ (3 : ℤ) ^ (M + 8) ∣ F.coeff 2 ∧
    (3 : ℤ) ^ (M + 7) ∣ F.coeff 3 ∧ ¬ (3 : ℤ) ^ (M + 8) ∣ F.coeff 3

section Shape

variable {M : ℕ} {F : ℤ[X]}

theorem cub8_coeff_ge_four (hF : Cub8Shape M F) {k : ℕ} (hk : 4 ≤ k) :
    (3 : ℤ) ^ (M + 8) ∣ F.coeff k := by
  have hm : 8 ≤ min (2 * k) (k + 7) := le_min (by omega) (by omega)
  exact dvd_trans (pow_dvd_pow 3 (by omega)) (hF.1 k)

theorem cub8_three_mul_coeff_three (hF : Cub8Shape M F) : (3 : ℤ) ^ (M + 8) ∣ 3 * F.coeff 3 := by
  obtain ⟨z, hz⟩ := hF.2.2.2.1
  exact ⟨z, by rw [hz]; ring⟩

theorem cub8_hasse_one (hF : Cub8Shape M F) (s : ℤ) :
    (3 : ℤ) ^ (M + 8) ∣ (hasseDeriv 1 F).eval s := by
  refine C_dvd_eval ((C_dvd_iff_dvd_coeff _ _).2 fun m => ?_) s
  rw [hasseDeriv_coeff]
  rcases m with _ | _ | _ | m
  · simpa using hF.2.1
  · exact dvd_mul_of_dvd_right hF.2.2.1 _
  · have h3 := cub8_three_mul_coeff_three hF
    norm_num
    exact h3
  · exact dvd_mul_of_dvd_right (cub8_coeff_ge_four hF (by omega)) _

theorem cub8_hasse_two (hF : Cub8Shape M F) (s : ℤ) :
    (3 : ℤ) ^ (M + 8) ∣ (hasseDeriv 2 F).eval s := by
  refine C_dvd_eval ((C_dvd_iff_dvd_coeff _ _).2 fun m => ?_) s
  rw [hasseDeriv_coeff]
  rcases m with _ | _ | m
  · simpa using hF.2.2.1
  · have h3 := cub8_three_mul_coeff_three hF
    norm_num
    exact h3
  · exact dvd_mul_of_dvd_right (cub8_coeff_ge_four hF (by omega)) _

theorem cub8_hasse_three_sub (hF : Cub8Shape M F) (s : ℤ) :
    (3 : ℤ) ^ (M + 8) ∣ (hasseDeriv 3 F).eval s - F.coeff 3 := by
  have hC : C ((3 : ℤ) ^ (M + 8)) ∣ hasseDeriv 3 F - C (F.coeff 3) := by
    refine (C_dvd_iff_dvd_coeff _ _).2 fun m => ?_
    rw [coeff_sub, hasseDeriv_coeff, coeff_C]
    rcases m with _ | m
    · simp
    · rw [if_neg (Nat.succ_ne_zero m), sub_zero]
      exact dvd_mul_of_dvd_right (cub8_coeff_ge_four hF (by omega)) _
  have := C_dvd_eval hC s
  simpa using this

theorem ball_coeff_one (hF : Cub8Shape M F) (c : ℤ) :
    (3 : ℤ) ^ (M + 9) ∣ (ballPoly F c).coeff 1 := by
  rw [coeff_ballPoly]
  obtain ⟨z, hz⟩ := cub8_hasse_one hF c
  exact ⟨z, by rw [hz]; ring⟩

theorem ball_coeff_two (hF : Cub8Shape M F) (c : ℤ) :
    (3 : ℤ) ^ (M + 10) ∣ (ballPoly F c).coeff 2 := by
  rw [coeff_ballPoly]
  obtain ⟨z, hz⟩ := cub8_hasse_two hF c
  exact ⟨z, by rw [hz]; ring⟩

/-- `h_3 = 3^{M+10}·u` with `u` a unit. -/
theorem ball_coeff_three (hF : Cub8Shape M F) (c : ℤ) :
    ∃ u : ℤ, ¬ (3 : ℤ) ∣ u ∧ (ballPoly F c).coeff 3 = 3 ^ (M + 10) * u := by
  obtain ⟨u₀, hu₀, h3⟩ := exists_unit_of_val hF.2.2.2.1 hF.2.2.2.2
  obtain ⟨z, hz⟩ := cub8_hasse_three_sub hF c
  refine ⟨u₀ + 3 * z, fun ⟨m, hm⟩ => hu₀ ⟨m - z, by linarith⟩, ?_⟩
  rw [coeff_ballPoly]
  have : (hasseDeriv 3 F).eval c = 3 ^ (M + 7) * (u₀ + 3 * z) := by
    rw [show (hasseDeriv 3 F).eval c = F.coeff 3 + ((hasseDeriv 3 F).eval c - F.coeff 3) by ring,
      hz, h3]
    ring
  rw [this]
  ring

theorem ball_coeff_ge_four (hF : Cub8Shape M F) (c : ℤ) {k : ℕ} (hk : 4 ≤ k) :
    (3 : ℤ) ^ (M + 12) ∣ (ballPoly F c).coeff k := by
  rw [coeff_ballPoly]
  have h := shape_hasse_dvd hF.1 k c
  have hm : 12 ≤ min (2 * k) (k + 7) + k := by
    have : 8 ≤ min (2 * k) (k + 7) := le_min (by omega) (by omega)
    omega
  have h' : (3 : ℤ) ^ (M + min (2 * k) (k + 7) + k) ∣ (hasseDeriv k F).eval c * 3 ^ k := by
    rw [pow_add]; exact mul_dvd_mul h dvd_rfl
  exact dvd_trans (pow_dvd_pow 3 (by omega)) h'

/-- All non-constant class coefficients are divisible by `3^{M+9}`. -/
theorem ball_coeff_pos (hF : Cub8Shape M F) (c : ℤ) {k : ℕ} (hk : 1 ≤ k) :
    (3 : ℤ) ^ (M + 9) ∣ (ballPoly F c).coeff k := by
  rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k by omega) with rfl | rfl | rfl | hk4
  · exact ball_coeff_one hF c
  · exact dvd_trans (pow_dvd_pow 3 (by omega)) (ball_coeff_two hF c)
  · obtain ⟨u, -, hu⟩ := ball_coeff_three hF c
    exact ⟨3 * u, by rw [hu]; ring⟩
  · exact dvd_trans (pow_dvd_pow 3 (by omega)) (ball_coeff_ge_four hF c hk4)

/-- A class with `3^{M+9} ∤ F(c)` carries no roots once the modulus reaches `3^{M+9}`. -/
theorem ball_card_eq_zero (hF : Cub8Shape M F) {c : ℤ} (h0 : ¬ (3 : ℤ) ^ (M + 9) ∣ F.eval c)
    {R N : ℕ} (hN : M + 9 ≤ N) :
    ((range (3 ^ R)).filter (fun y : ℕ => (3 : ℤ) ^ N ∣ (ballPoly F c).eval (y : ℤ))).card = 0 := by
  rw [card_eq_zero, filter_eq_empty_iff]
  intro y _ hy
  apply h0
  have h1 := dvd_eval_sub_coeff_zero (fun k hk => ball_coeff_pos hF c hk) (y : ℤ)
  have h2 : (3 : ℤ) ^ (M + 9) ∣ (ballPoly F c).eval (y : ℤ) := dvd_trans (pow_dvd_pow 3 hN) hy
  rw [← ballPoly_coeff_zero]
  have := dvd_sub h2 h1
  simpa using this

end Shape

/-- `3^{M+11} ∣ h_1, h_2` on a root-carrying class: the cubic part. -/
def Cub8CubAt (M : ℕ) (F : ℤ[X]) (c : ℕ) : Prop :=
  (3 : ℤ) ^ (M + 9) ∣ F.eval (c : ℤ) ∧ (3 : ℤ) ^ (M + 11) ∣ (ballPoly F c).coeff 1 ∧
    (3 : ℤ) ^ (M + 11) ∣ (ballPoly F c).coeff 2

/-- `3^{M+10} ∣ h_1`, `v h_2 = M + 10` on a root-carrying class: the quadratic part. -/
def Cub8QuadAt (M : ℕ) (F : ℤ[X]) (c : ℕ) : Prop :=
  (3 : ℤ) ^ (M + 9) ∣ F.eval (c : ℤ) ∧ (3 : ℤ) ^ (M + 10) ∣ (ballPoly F c).coeff 1 ∧
    ¬ (3 : ℤ) ^ (M + 11) ∣ (ballPoly F c).coeff 2

/-- The per-class count outside the cubic and quadratic parts: at most `3^{M+11}`. -/
theorem ball_card_le_of_lin {M : ℕ} {F : ℤ[X]} (hF : Cub8Shape M F) {c : ℕ}
    (hcub : ¬ Cub8CubAt M F c) (hquad : ¬ Cub8QuadAt M F c) {R : ℕ} (hR : M + 8 ≤ R) :
    ((range (3 ^ R)).filter (fun y : ℕ => (3 : ℤ) ^ (R + 2) ∣ (ballPoly F c).eval (y : ℤ))).card ≤
      3 ^ (M + 11) := by
  by_cases h0 : (3 : ℤ) ^ (M + 9) ∣ F.eval (c : ℤ)
  swap
  · rw [ball_card_eq_zero hF h0 (by omega)]; exact Nat.zero_le _
  have hmono : ((range (3 ^ R)).filter
      (fun y : ℕ => (3 : ℤ) ^ (R + 2) ∣ (ballPoly F c).eval (y : ℤ))).card ≤
      ((range (3 ^ R)).filter
        (fun y : ℕ => (3 : ℤ) ^ (R + 1) ∣ (ballPoly F c).eval (y : ℤ))).card :=
    card_le_card (monotone_filter_right _ fun y _ hy => dvd_trans (pow_dvd_pow 3 (by omega)) hy)
  refine hmono.trans ?_
  obtain ⟨u, hu, hu3⟩ := ball_coeff_three hF (c : ℤ)
  by_cases h1 : (3 : ℤ) ^ (M + 10) ∣ (ballPoly F c).coeff 1
  · -- `v h_1 = M + 10`, `3^{M+11} ∣ h_2`
    have h2 : (3 : ℤ) ^ (M + 11) ∣ (ballPoly F c).coeff 2 := by
      by_contra h2; exact hquad ⟨h0, h1, h2⟩
    have h1' : ¬ (3 : ℤ) ^ (M + 10 + 1) ∣ (ballPoly F c).coeff 1 := fun h => hcub ⟨h0, h, h2⟩
    obtain ⟨l, hl, hl1⟩ := exists_unit_of_val h1 h1'
    have hk := card_roots_le_of_simpleAt (α := M + 10) hl hl1 h2 ⟨u, hu3⟩
      (fun k hk => dvd_trans (pow_dvd_pow 3 (by omega)) (ball_coeff_ge_four hF c hk)) R
    refine hk.trans ?_
    calc 3 * 3 ^ (R - (R + 1 - (M + 10))) ≤ 3 * 3 ^ (M + 10) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
      _ = 3 ^ (M + 11) := by rw [← pow_succ']
  · -- `v h_1 = M + 9`
    obtain ⟨l, hl, hl1⟩ := exists_unit_of_val (ball_coeff_one hF c) h1
    have hk := card_roots_le_of_simpleAt (α := M + 9) hl hl1 (ball_coeff_two hF c)
      ⟨3 * u, by rw [hu3]; ring⟩
      (fun k hk => dvd_trans (pow_dvd_pow 3 (by omega)) (ball_coeff_ge_four hF c hk)) R
    refine hk.trans ?_
    calc 3 * 3 ^ (R - (R + 1 - (M + 9))) ≤ 3 * 3 ^ (M + 10) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
      _ = 3 ^ (M + 11) := by rw [← pow_succ']

/-! ### The split of `RecD8Cub8` -/

/-- `Cub8` pairs with a cubic-type root class. -/
def RecD8Cub8Cub (L e : ℕ) (w w' : List ℕ) : Prop :=
  RecD8Cub8 L e w w' ∧ ∃ c, c < 3 ∧ Cub8CubAt (L + 1) (pairPolyS e w w') c

/-- `Cub8` pairs with a quadratic-type root class. -/
def RecD8Cub8Quad (L e : ℕ) (w w' : List ℕ) : Prop :=
  RecD8Cub8 L e w w' ∧ ∃ c, c < 3 ∧ Cub8QuadAt (L + 1) (pairPolyS e w w') c

/-- `Cub8` pairs all of whose classes are simple-root (or root-free). -/
def RecD8Cub8Lin (L e : ℕ) (w w' : List ℕ) : Prop :=
  RecD8Cub8 L e w w' ∧ ∀ c, c < 3 →
    ¬ Cub8CubAt (L + 1) (pairPolyS e w w') c ∧ ¬ Cub8QuadAt (L + 1) (pairPolyS e w w') c

theorem cub8Shape_of_recD8Cub8 {L e n : ℕ} (he : 3 ^ (L + 2) ∣ e) {w w' : List ℕ}
    (hw : w.length = n) (hw' : w'.length = n) (h : RecD8Cub8 L e w w') :
    Cub8Shape (L + 1) (pairPolyS e w w') := by
  obtain ⟨⟨⟨hz, -, h28, h37⟩, h18⟩, h38⟩ := h
  obtain ⟨hgen, -⟩ := rec_shape_of_zoomRec he hw hw' hz
  exact ⟨hgen, h18, h28, h37, h38⟩

/-- **Per-pair bound for the simple-root part of `Cub8`.** -/
theorem diskCount_le_of_recD8Cub8Lin {L e n : ℕ} (he : 3 ^ (L + 2) ∣ e) {w w' : List ℕ}
    (hw : w.length = n) (hw' : w'.length = n) (h : RecD8Cub8Lin L e w w') :
    diskCount e n w w' ≤ 3 ^ (L + 13) := by
  have hF := cub8Shape_of_recD8Cub8 he hw hw' h.1
  rw [diskCount_eq_card_pairPolyS]
  set F := pairPolyS e w w' with hFdef
  rcases le_or_gt n (L + 9) with hn | hn
  · refine (card_filter_le _ _).trans ?_
    rw [card_range]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨R, rfl⟩ : ∃ R, n = R + 1 := ⟨n - 1, by omega⟩
  refine (card_filter_le_three_classes _ (R + 1)).trans ?_
  have hcl : ∀ c, c < 3 → ((range (3 ^ (R + 1))).filter
      (fun s : ℕ => s % 3 = c ∧ (3 : ℤ) ^ (R + 1 + 1) ∣ F.eval (s : ℤ))).card ≤ 3 ^ (L + 12) := by
    intro c hc
    rw [card_filter_class_eq F (R + 1 + 1) c R hc]
    obtain ⟨hcub, hquad⟩ := h.2 c hc
    have := ball_card_le_of_lin hF hcub hquad (R := R) (by omega)
    simpa [ballPoly] using this
  have h0 := hcl 0 (by norm_num)
  have h1 := hcl 1 (by norm_num)
  have h2 := hcl 2 (by norm_num)
  calc _ ≤ 3 ^ (L + 12) + 3 ^ (L + 12) + 3 ^ (L + 12) := by omega
    _ = 3 ^ (L + 13) := by ring

open Classical in
/-- **The simple-root part of `Cub8` carries at most `3^{14}` per level.** -/
@[blueprint (title := "Zoom sub-recursion residue RecD8, cubic rung: its simple-root part (class polynomial of height M+9 or M+10) carries at most 3^14 per level")]
theorem diskCollOf_recD8Cub8Lin_le {e L : ℕ} (he : 3 ^ (L + 2) ∣ e) (n : ℕ) :
    diskCollOf (RecD8Cub8Lin L) e n ≤ 3 ^ 14 := by
  rcases le_or_gt n L with hnL | hLn
  · unfold diskCollOf
    rw [tsum_congr fun p => by
      rw [if_neg (fun h => by
        have := (zoomLevel_decomp (n := n) (by simp) (by simp) h.1.1.1.1.1).1; omega),
        mul_zero], tsum_zero]
    norm_num
  have hterm : ∀ p : (Fin n → ℕ) × (Fin n → ℕ),
      wt p.1 * wt p.2 * (if RecD8Cub8Lin L e (List.ofFn p.1) (List.ofFn p.2) then
        (3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) / 3 ^ n else 0) ≤
      (3 : ℝ) ^ (L + 14) * (wt p.1 * wt p.2 *
        (if PrefixEv AgreeStep 0 L (List.ofFn p.1) (List.ofFn p.2) then (1 : ℝ) else 0)) := by
    intro p
    have hw : 0 ≤ wt p.1 * wt p.2 := mul_nonneg (wt_nonneg _) (wt_nonneg _)
    by_cases hP : RecD8Cub8Lin L e (List.ofFn p.1) (List.ofFn p.2)
    · rw [if_pos hP, if_pos (prefixEv_of_take_eq le_rfl hP.1.1.1.1.1.1), mul_one]
      have hc : (diskCount e n (List.ofFn p.1) (List.ofFn p.2) : ℝ) ≤ 3 ^ (L + 13) := by
        have := diskCount_le_of_recD8Cub8Lin (n := n) he (by simp) (by simp) hP
        exact_mod_cast this
      have h3 : (3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) / 3 ^ n ≤
          3 ^ (L + 14) := by
        rw [div_le_iff₀ (by positivity), pow_succ, show L + 14 = L + 13 + 1 by ring, pow_succ]
        have : (0 : ℝ) < 3 ^ n := by positivity
        nlinarith
      calc wt p.1 * wt p.2 * ((3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) /
            3 ^ n) ≤ wt p.1 * wt p.2 * 3 ^ (L + 14) := mul_le_mul_of_nonneg_left h3 hw
        _ = _ := by ring
    · rw [if_neg hP, mul_zero]
      positivity
  unfold diskCollOf
  have hs2 : Summable (fun p : (Fin n → ℕ) × (Fin n → ℕ) => (3 : ℝ) ^ (L + 14) * (wt p.1 * wt p.2 *
      (if PrefixEv AgreeStep 0 L (List.ofFn p.1) (List.ofFn p.2) then (1 : ℝ) else 0))) :=
    (summable_wt_ite 1 (by norm_num) _).mul_left _
  calc _ ≤ ∑' p : (Fin n → ℕ) × (Fin n → ℕ), (3 : ℝ) ^ (L + 14) * (wt p.1 * wt p.2 *
        (if PrefixEv AgreeStep 0 L (List.ofFn p.1) (List.ofFn p.2) then (1 : ℝ) else 0)) :=
        Summable.tsum_le_tsum hterm (summable_stratum_term (RecD8Cub8Lin L e) e n) hs2
    _ = 3 ^ (L + 14) * prefixMass AgreeStep 0 L n := by rw [tsum_mul_left]; rfl
    _ ≤ 3 ^ (L + 14) * (1 / 3) ^ (L - 0) := by
        gcongr
        exact prefixMass_le AgreeStep 0 (by norm_num)
          (fun k _ l l' hl hl' => agreeStep_weight k l l' hl hl') n L hLn.le
    _ = 3 ^ 14 := by
        rw [Nat.sub_zero, pow_add, mul_comm, ← mul_assoc, ← mul_pow]; norm_num

open Classical in
theorem diskCollOf_recD8Cub8_le_split (L e n : ℕ) :
    diskCollOf (RecD8Cub8 L) e n ≤
      diskCollOf (RecD8Cub8Lin L) e n + diskCollOf (RecD8Cub8Cub L) e n +
        diskCollOf (RecD8Cub8Quad L) e n := by
  unfold diskCollOf
  have s1 := summable_stratum_term (RecD8Cub8Lin L e) e n
  have s2 := summable_stratum_term (RecD8Cub8Cub L e) e n
  have s3 := summable_stratum_term (RecD8Cub8Quad L e) e n
  rw [← Summable.tsum_add s1 s2, ← Summable.tsum_add (s1.add s2) s3]
  refine Summable.tsum_le_tsum (fun p => ?_) (summable_stratum_term (RecD8Cub8 L e) e n)
    ((s1.add s2).add s3)
  have n1 := stratum_term_nonneg (RecD8Cub8Lin L e (List.ofFn p.1) (List.ofFn p.2)) e n p
  have n2 := stratum_term_nonneg (RecD8Cub8Cub L e (List.ofFn p.1) (List.ofFn p.2)) e n p
  have n3 := stratum_term_nonneg (RecD8Cub8Quad L e (List.ofFn p.1) (List.ofFn p.2)) e n p
  by_cases hz : RecD8Cub8 L e (List.ofFn p.1) (List.ofFn p.2)
  · rw [if_pos hz]
    by_cases hc : ∃ c, c < 3 ∧ Cub8CubAt (L + 1) (pairPolyS e (List.ofFn p.1) (List.ofFn p.2)) c
    · rw [if_pos (show RecD8Cub8Cub L e _ _ from ⟨hz, hc⟩)]; linarith
    · by_cases hq : ∃ c, c < 3 ∧
          Cub8QuadAt (L + 1) (pairPolyS e (List.ofFn p.1) (List.ofFn p.2)) c
      · rw [if_pos (show RecD8Cub8Quad L e _ _ from ⟨hz, hq⟩)]; linarith
      · have hl : RecD8Cub8Lin L e (List.ofFn p.1) (List.ofFn p.2) :=
          ⟨hz, fun c hc3 => ⟨fun h => hc ⟨c, hc3, h⟩, fun h => hq ⟨c, hc3, h⟩⟩⟩
        rw [if_pos hl]; linarith
  · rw [if_neg hz, mul_zero]; linarith

/-! ### The two engine parts -/

/-- On a cubic-type class the class polynomial is `3^{M+4}` times a `CubicShape` polynomial: the
lap-40/42 per-pair count applies to it (through `card_rootSet_scale`). -/
theorem cub8Cub_ball_shape {M : ℕ} {F : ℤ[X]} (hF : Cub8Shape M F) {c : ℕ}
    (h : Cub8CubAt M F c) :
    ∃ G : ℤ[X], ballPoly F c = C ((3 : ℤ) ^ (M + 4)) * G ∧ CubicShape G := by
  obtain ⟨h0, h1, h2⟩ := h
  obtain ⟨u, hu, hu3⟩ := ball_coeff_three hF (c : ℤ)
  have hS : ShapeAt (M + 4) (ballPoly F c) := by
    intro k
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k by omega) with rfl | rfl | rfl | rfl | hk4
    · rw [ballPoly_coeff_zero]; exact dvd_trans (pow_dvd_pow 3 (by omega)) h0
    · exact dvd_trans (pow_dvd_pow 3 (by omega)) h1
    · exact dvd_trans (pow_dvd_pow 3 (by omega)) h2
    · rw [hu3]; exact dvd_mul_of_dvd_left (pow_dvd_pow 3 (by omega)) _
    · rw [coeff_ballPoly]
      have hh := shape_hasse_dvd hF.1 k (c : ℤ)
      have h' : (3 : ℤ) ^ (M + min (2 * k) (k + 7) + k) ∣
          (hasseDeriv k F).eval (c : ℤ) * 3 ^ k := by
        rw [pow_add]; exact mul_dvd_mul hh dvd_rfl
      exact dvd_trans (pow_dvd_pow 3 (by omega)) h'
  obtain ⟨G, hG, hG0⟩ := shapeAt_scale hS
  have hcoef : ∀ k, (ballPoly F c).coeff k = 3 ^ (M + 4) * G.coeff k := by
    intro k; rw [hG, coeff_C_mul]
  have hcancel : ∀ k j, (3 : ℤ) ^ (M + 4 + j) ∣ (ballPoly F c).coeff k → (3 : ℤ) ^ j ∣ G.coeff k := by
    intro k j hk
    rw [hcoef, pow_add] at hk
    exact (mul_dvd_mul_iff_left (pow_ne_zero _ (by norm_num))).1 hk
  refine ⟨G, hG, hG0, hcancel 1 7 (by simpa using h1), hcancel 2 7 (by simpa using h2), ?_⟩
  intro h3
  have h3' : (3 : ℤ) ^ (M + 11) ∣ (ballPoly F c).coeff 3 := by
    rw [hcoef, show M + 11 = M + 4 + 7 by ring, pow_add]; exact mul_dvd_mul dvd_rfl h3
  rw [hu3, show M + 11 = M + 10 + 1 by ring, pow_succ] at h3'
  exact hu ((mul_dvd_mul_iff_left (pow_ne_zero _ (by norm_num))).1 h3')

/-- On a quadratic-type class the class polynomial has the abstract quadratic shape at height
`M + 10`, so `quadShapeA_card_le` applies. -/
theorem cub8Quad_ball_shape {M : ℕ} {F : ℤ[X]} (hF : Cub8Shape M F) {c : ℕ}
    (h : Cub8QuadAt M F c) : QuadShapeA (M + 10) (ballPoly F c) := by
  obtain ⟨-, h1, h2⟩ := h
  obtain ⟨u, -, hu3⟩ := ball_coeff_three hF (c : ℤ)
  exact ⟨h1, ball_coeff_two hF c, h2, ⟨u, hu3⟩,
    fun k hk => dvd_trans (pow_dvd_pow 3 (by omega)) (ball_coeff_ge_four hF c hk)⟩

/-- **Open node (lap 44): the cubic-type part of `Cub8`.**  Per pair: `cub8Cub_ball_shape` +
`card_rootSet_scale` + the lap-42 sharp count; owed: the inflection and critical masses for the
class polynomial (the lap-42 step lemmas read the pair polynomial; the class polynomial is its
composition with `c + 3y`, `c` read from the first `M + 9` digits). -/
def RecD8Cub8CubBounded : Prop :=
  ∃ C : ℝ, ∀ e n L : ℕ, 9 ∣ e → L + 2 ≤ e.factorization 3 →
    diskCollOf (RecD8Cub8Cub L) e n ≤ C * 3 ^ L

/-- **Open node (lap 44): the quadratic-type part of `Cub8`.**  Per pair: `cub8Quad_ball_shape`
+ `quadShapeA_card_le`; owed: the critical-event mass of the class polynomial at height `M + 10`
(`CritEvP (M + 10) K` of the class polynomial is `CritEvP (M + 9) K` of the pair polynomial at a
point of the class). -/
def RecD8Cub8QuadBounded : Prop :=
  ∃ C : ℝ, ∀ e n L : ℕ, 9 ∣ e → L + 2 ≤ e.factorization 3 →
    diskCollOf (RecD8Cub8Quad L) e n ≤ C * 3 ^ L

/-- **Edge (lap 44): the `Cub8` rung rests on its cubic- and quadratic-type parts.** -/
@[blueprint (title := "Zoom sub-recursion residue RecD8: the cubic rung Cub8 follows from its cubic-type and quadratic-type class parts (the simple-root part is bounded)")]
theorem recD8Cub8Bounded_of_parts (h1 : RecD8Cub8CubBounded) (h2 : RecD8Cub8QuadBounded) :
    RecD8Cub8Bounded := by
  obtain ⟨A, hA⟩ := h1
  obtain ⟨B, hB⟩ := h2
  refine ⟨3 ^ 14 + |A| + |B|, fun e n L h9 hL => ?_⟩
  have he : 3 ^ (L + 2) ∣ e := (pow_dvd_pow 3 hL).trans (Nat.ordProj_dvd e 3)
  have hs := diskCollOf_recD8Cub8_le_split L e n
  have hl := diskCollOf_recD8Cub8Lin_le he n
  have ha := hA e n L h9 hL
  have hb := hB e n L h9 hL
  have h3L : (1 : ℝ) ≤ 3 ^ L := one_le_pow₀ (by norm_num)
  have hA' : A * 3 ^ L ≤ |A| * 3 ^ L :=
    mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity)
  have hB' : B * 3 ^ L ≤ |B| * 3 ^ L :=
    mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity)
  have h14 : (3 : ℝ) ^ 14 ≤ 3 ^ 14 * 3 ^ L := le_mul_of_one_le_right (by positivity) h3L
  nlinarith

end NormalNumbers.CollatzMirror.Sibling
