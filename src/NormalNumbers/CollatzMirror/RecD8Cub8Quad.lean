/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.RecD8Cub8Split
import NormalNumbers.CollatzMirror.QuadAlpha
import NormalNumbers.CollatzMirror.ZoomFilter
import NormalNumbers.CollatzMirror.QuadEdge

/-!
# The quadratic-type part of the `Cub8` rung (lane G, lap 45)

`RecD8Cub8Quad` (`M = L + 1`): a `Cub8` pair (`Cub8Shape M F`) with a root class `c` on which the
class polynomial `H = F(c + 3y)` has `QuadShapeA (M + 10)` (`cub8Quad_ball_shape`).

* **One root class** (`cub8_class_unique`): mod `3^{M+8}`, `F(c') − F(c) ≡ c_3 (c' − c)^3`, and
  `v_3 c_3 = M + 7`, so at most one class `c < 3` has `3^{M+8} ∣ F(c)`.
* **Per pair** (`recD8Cub8Quad_term_le`): the other two classes carry no root, and
  `quadShapeA_card_le` on `H` (range `3^{n−1}`, `d = 2`) gives
  `3·#roots ≤ 3^{L+12} + Σ_K 2·3^{⌊(K+L+11)/2⌋+1}·[Cub8QuadCrit L e K]`.
* **Probability side** (`cub8QuadCrit_prefix`): a critical event at depth `K` passes, at every
  step `L + 7 ≤ k < K − 1`, the parity step at the **class-restricted** critical point of the
  `k`-letter prefix (`critPtC`).  The window starts at `L + 7 = M + 6`, not at `2(M+10) − 7`:
  the prefix derivative is read to precision `3^{k+3}` (not `3^{α + k/2}` as in `QuadAlpha`), so
  the prefix critical point is within `3^{k − M − 6}` of the true one in the class variable, and
  the value moves by `3^{M+10}·3^{2(k−M−6)} ⊆ 3^{k+2}` once `k ≥ M + 4`.  With the agreement of the
  first `L` letters (weight `3^{−L}`) the mass is `≤ 3·3^{−L}(5/9)^{K−L−8}`
  (`cub8QuadCritMass_le`).
* **Theorem** (`diskCollOf_recD8Cub8Quad_le`): `diskCollOf (RecD8Cub8Quad L) e n ≤
  3^{12} + 6·3^{11}(L + 35)`, so `recD8Cub8QuadBounded : RecD8Cub8QuadBounded`.
-/

namespace NormalNumbers.CollatzMirror.Sibling

open Finset Polynomial
open NormalNumbers.CollatzMirror.Ratio (wt wt_nonneg)

/-! ### One root class -/

/-- **At most one class mod 3 is a root class of a `Cub8` polynomial.** -/
theorem cub8_class_unique {M : ℕ} {F : ℤ[X]} (hF : Cub8Shape M F) {c c' : ℕ} (hc : c < 3)
    (hc' : c' < 3) (h : (3 : ℤ) ^ (M + 8) ∣ F.eval (c : ℤ))
    (h' : (3 : ℤ) ^ (M + 8) ∣ F.eval (c' : ℤ)) : c = c' := by
  set T := taylor (c : ℤ) F with hT
  have hQ : C ((3 : ℤ) ^ (M + 8)) ∣ T - C (T.coeff 0) - C (T.coeff 3) * X ^ 3 := by
    refine (C_dvd_iff_dvd_coeff _ _).2 fun k => ?_
    rw [coeff_sub, coeff_sub, coeff_C, coeff_C_mul, coeff_X_pow]
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k by omega) with rfl | rfl | rfl | rfl | hk
    · simp
    · simp only [one_ne_zero, if_false, sub_zero, show (1 : ℕ) ≠ 3 by decide, mul_zero]
      rw [hT, taylor_coeff]; exact cub8_hasse_one hF _
    · simp only [two_ne_zero, if_false, sub_zero, show (2 : ℕ) ≠ 3 by decide, mul_zero]
      rw [hT, taylor_coeff]; exact cub8_hasse_two hF _
    · simp
    · rw [if_neg (by omega), if_neg (by omega), sub_zero, mul_zero, sub_zero, hT, taylor_coeff]
      have h1 := shape_hasse_dvd hF.1 k (c : ℤ)
      have hm : 8 ≤ min (2 * k) (k + 7) := le_min (by omega) (by omega)
      exact dvd_trans (pow_dvd_pow 3 (by omega)) h1
  obtain ⟨d, hd⟩ : ∃ d : ℤ, d = (c' : ℤ) - c := ⟨_, rfl⟩
  have hE := C_dvd_eval hQ d
  simp only [eval_sub, eval_C, eval_mul, eval_pow, eval_X] at hE
  have hTe : T.eval d = F.eval (c' : ℤ) := by
    rw [hT, taylor_eval, hd, sub_add_cancel]
  have hT0 : T.coeff 0 = F.eval (c : ℤ) := by rw [hT, taylor_coeff]; simp
  have hT3 : (3 : ℤ) ^ (M + 8) ∣ T.coeff 3 - F.coeff 3 := by
    rw [hT, taylor_coeff]; exact cub8_hasse_three_sub hF _
  rw [hTe, hT0] at hE
  obtain ⟨u, hu, hu3⟩ := exists_unit_of_val hF.2.2.2.1 hF.2.2.2.2
  -- `3^{M+8} ∣ c_3 d^3`
  have h3 : (3 : ℤ) ^ (M + 8) ∣ F.coeff 3 * d ^ 3 := by
    have := dvd_sub (dvd_sub (dvd_sub h' h) hE) (dvd_mul_of_dvd_left hT3 (d ^ 3))
    have heq : F.coeff 3 * d ^ 3 = F.eval (c' : ℤ) - F.eval (c : ℤ) -
        (F.eval (c' : ℤ) - F.eval (c : ℤ) - T.coeff 3 * d ^ 3) - (T.coeff 3 - F.coeff 3) * d ^ 3 := by
      ring
    rw [heq]; exact this
  rw [hu3, show M + 8 = M + 7 + 1 by ring, pow_succ,
    show u * 3 ^ (M + 7) * d ^ 3 = 3 ^ (M + 7) * (u * d ^ 3) by ring] at h3
  have h4 : (3 : ℤ) ∣ u * d ^ 3 := (mul_dvd_mul_iff_left (pow_ne_zero _ (by norm_num))).1 h3
  rcases (Int.prime_three.dvd_mul).1 h4 with h5 | h5
  · exact absurd h5 hu
  · have h6 : (3 : ℤ) ∣ d := Int.prime_three.dvd_of_dvd_pow h5
    rw [hd] at h6
    omega

/-! ### The class-restricted prefix step -/

/-- The parity step at a prescribed evaluation point `σ k p p'` of the `k`-letter prefix. -/
def CritStepAt (σ : ℕ → List ℕ → List ℕ → ℤ) (e k : ℕ) (l l' : List ℕ) : Prop :=
  (3 : ℤ) ^ (k + 2) ∣
    (pairPolyS e (l.take k) (l'.take k)).eval (σ k (l.take k) (l'.take k)) +
    3 ^ (k + 1) * ((-1) ^ letterSum l - (-1) ^ letterSum l')

open Classical in
/-- **The parity step has fresh-letter weight `≤ 5/9` at any evaluation point.** -/
theorem critStepAt_weight_le (σ : ℕ → List ℕ → List ℕ → ℤ) (e k : ℕ) (p p' : List ℕ)
    (hp : p.length = k) (hp' : p'.length = k) :
    ∑' q : ℕ × ℕ, letG q * (if CritStepAt σ e k (p ++ [q.1]) (p' ++ [q.2]) then (1 : ℝ) else 0)
      ≤ 5 / 9 := by
  set Xv : ℤ := (pairPolyS e p p').eval (σ k p p') with hXv
  have hstep : ∀ a b, CritStepAt σ e k (p ++ [a]) (p' ++ [b]) ↔ (3 : ℤ) ^ (k + 2) ∣ Xv +
      3 ^ (k + 1) * ((-1) ^ (letterSum p + (a + 1)) - (-1) ^ (letterSum p' + (b + 1))) := by
    intro a b
    unfold CritStepAt
    rw [List.take_left' hp, List.take_left' hp', letterSum_append_single, letterSum_append_single]
  have e2 : (3 : ℤ) ^ (k + 2) = 3 ^ (k + 1) * 3 := by ring
  obtain ⟨g, hg⟩ : ∃ g : ℤ, ∀ a b, CritStepAt σ e k (p ++ [a]) (p' ++ [b]) →
      (3 : ℤ) ∣ g + (-1) ^ (letterSum p + (a + 1)) - (-1) ^ (letterSum p' + (b + 1)) := by
    by_cases hX : (3 : ℤ) ^ (k + 1) ∣ Xv
    · obtain ⟨g, hgX⟩ := hX
      refine ⟨g, fun a b h => ?_⟩
      rw [hstep, hgX, e2] at h
      have h' : (3 : ℤ) ^ (k + 1) * 3 ∣ 3 ^ (k + 1) *
          (g + (-1) ^ (letterSum p + (a + 1)) - (-1) ^ (letterSum p' + (b + 1))) := by
        convert h using 1; ring
      exact (mul_dvd_mul_iff_left (by positivity)).1 h'
    · refine ⟨0, fun a b h => absurd ?_ hX⟩
      rw [hstep, e2] at h
      have h1 := dvd_trans (dvd_mul_right ((3 : ℤ) ^ (k + 1)) 3) h
      have h2 := dvd_sub h1 (dvd_mul_right ((3 : ℤ) ^ (k + 1))
        ((-1) ^ (letterSum p + (a + 1)) - (-1) ^ (letterSum p' + (b + 1))))
      simpa using h2
  have hsum : ∀ (P : ℕ × ℕ → Prop) [DecidablePred P],
      Summable (fun q : ℕ × ℕ => letG q * (if P q then (1 : ℝ) else 0)) := fun P _ =>
    Summable.of_nonneg_of_le (fun q => by have := letG_nonneg q; split_ifs <;> positivity)
      (fun q => by have := letG_nonneg q; split_ifs <;> simp [this]) summable_letG
  calc _ ≤ ∑' q : ℕ × ℕ, letG q * (if (3 : ℤ) ∣ g + (-1) ^ (letterSum p + (q.1 + 1)) -
        (-1) ^ (letterSum p' + (q.2 + 1)) then (1 : ℝ) else 0) := by
        refine Summable.tsum_le_tsum (fun q => ?_) (hsum _) (hsum _)
        have := letG_nonneg q
        by_cases hc : CritStepAt σ e k (p ++ [q.1]) (p' ++ [q.2])
        · rw [if_pos hc, if_pos (hg q.1 q.2 hc)]
        · rw [if_neg hc, mul_zero]; split_ifs <;> positivity
    _ ≤ 5 / 9 := pairParity_le g _ _

open Classical in
/-- The class-restricted critical point of the `k`-letter prefix: a point `σ ≡ c mod 3` with
`3^{k+3} ∣ F_k'(σ)` (the precision at which the prefix derivative is the full one). -/
noncomputable def critPtC (e c k : ℕ) (p p' : List ℕ) : ℤ :=
  if h : ∃ σ : ℤ, (3 : ℤ) ∣ σ - c ∧ (3 : ℤ) ^ (k + 3) ∣ (pairPolyS e p p').derivative.eval σ
  then h.choose else 0

theorem Cub8Quad.critPtC_spec {e c k : ℕ} {p p' : List ℕ}
    (h : ∃ σ : ℤ, (3 : ℤ) ∣ σ - c ∧ (3 : ℤ) ^ (k + 3) ∣ (pairPolyS e p p').derivative.eval σ) :
    (3 : ℤ) ∣ critPtC e c k p p' - c ∧
      (3 : ℤ) ^ (k + 3) ∣ (pairPolyS e p p').derivative.eval (critPtC e c k p p') := by
  unfold critPtC
  rw [dif_pos h]
  exact h.choose_spec

theorem eval_ballPoly (F : ℤ[X]) (c y : ℤ) : (ballPoly F c).eval y = F.eval (c + 3 * y) := by
  simp [ballPoly, eval_comp]

theorem eval_derivative_ballPoly (F : ℤ[X]) (c y : ℤ) :
    (ballPoly F c).derivative.eval y = 3 * F.derivative.eval (c + 3 * y) := by
  simp [ballPoly, derivative_comp, eval_comp]

/-- **Digit determination for the class critical event**: at every step `L + 7 ≤ k < K − 1` the
pair passes the parity step at the class critical point of its prefix. -/
theorem cub8QuadCrit_step {L e n K c : ℕ} {W W' : List ℕ} (hW : W.length = n)
    (hW' : W'.length = n) (hK : K ≤ n + 1) (hF : Cub8Shape (L + 1) (pairPolyS e W W'))
    (hq : Cub8QuadAt (L + 1) (pairPolyS e W W') c)
    (hE : CritEvP (L + 1 + 10) K (ballPoly (pairPolyS e W W') c)) (k : ℕ) (hk7 : L + 7 ≤ k)
    (hkK : k < K - 1) :
    CritStepAt (critPtC e c) e k (W.take (k + 1)) (W'.take (k + 1)) := by
  obtain ⟨y₀, h1, h0⟩ := hE
  have hk2 : k + 2 ≤ K := by omega
  have hkn : k + 1 ≤ n := by omega
  have hpl : (W.take k).length = k := List.length_take_of_le (by omega)
  have hpl' : (W'.take k).length = k := List.length_take_of_le (by omega)
  have hl : W.take (k + 1) = W.take k ++ [W[k]'(by omega)] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]; rfl
  have hl' : W'.take (k + 1) = W'.take k ++ [W'[k]'(by omega)] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]; rfl
  have hT1 : ∀ x : ℤ, (3 : ℤ) ^ (k + 2) ∣ (pairPolyS e W W').eval x -
      (pairPolyS e (W.take (k + 1)) (W'.take (k + 1))).eval x := fun x =>
    eval_pairPolyS_take_dvd e (by omega) (by omega) x
  have hD : ∀ x : ℤ, (3 : ℤ) ^ (k + 3) ∣ (pairPolyS e W W').derivative.eval x -
      (pairPolyS e (W.take k) (W'.take k)).derivative.eval x := fun x =>
    deriv_pairPolyS_take_dvd e (by omega) (by omega) x
  set F := pairPolyS e W W' with hFdef
  set Fk := pairPolyS e (W.take k) (W'.take k) with hFk
  set H := ballPoly F c with hH
  set s₀ : ℤ := c + 3 * y₀ with hs₀
  -- the full derivative at `s₀`
  have hs₀F : (3 : ℤ) ^ (k + 3) ∣ F.derivative.eval s₀ := by
    rw [eval_derivative_ballPoly] at h1
    have h1' : (3 : ℤ) ^ (K + (L + 1 + 10) - 1) * 3 ∣ 3 * F.derivative.eval s₀ := by
      rw [← pow_succ, show K + (L + 1 + 10) - 1 + 1 = K + (L + 1 + 10) by omega]; exact h1
    rw [mul_comm (3 ^ _) 3] at h1'
    exact dvd_trans (pow_dvd_pow 3 (by omega))
      ((mul_dvd_mul_iff_left (by norm_num : (3 : ℤ) ≠ 0)).1 h1')
  have hex : (3 : ℤ) ^ (k + 3) ∣ Fk.derivative.eval s₀ := by
    have := dvd_sub hs₀F (hD s₀)
    simpa using this
  set σ := critPtC e c k (W.take k) (W'.take k) with hσdef
  obtain ⟨hσc, hσk⟩ := Cub8Quad.critPtC_spec (e := e) (c := c) (k := k) (p := W.take k) (p' := W'.take k)
    ⟨s₀, ⟨y₀, by rw [hs₀]; ring⟩, hex⟩
  rw [← hσdef] at hσc hσk
  rw [← hFk] at hσk
  have hσF : (3 : ℤ) ^ (k + 3) ∣ F.derivative.eval σ := by
    have := dvd_add hσk (hD σ)
    simpa using this
  obtain ⟨y₁, hy₁⟩ := hσc
  have hσ : σ = c + 3 * y₁ := by linear_combination hy₁
  -- the class polynomial: both points are critical to precision `3^{k+4}`
  have hH1 : (3 : ℤ) ^ (k + 4) ∣ H.derivative.eval y₁ := by
    rw [hH, eval_derivative_ballPoly, ← hσ, pow_succ, mul_comm _ (3 : ℤ)]
    exact mul_dvd_mul_left 3 hσF
  have hH0 : (3 : ℤ) ^ (k + 4) ∣ H.derivative.eval y₀ := dvd_trans (pow_dvd_pow 3 (by omega)) h1
  have hQ := cub8Quad_ball_shape hF hq
  obtain ⟨v, G', h2v, hG'⟩ := quadShapeA_derivTaylor hQ
  have hclose : (3 : ℤ) ^ (k + 4 - (L + 1 + 10)) ∣ y₁ - y₀ :=
    dvd_sub_of_taylor_roots hG' h2v (by omega) hH1 hH0
  obtain ⟨m, hm⟩ := hclose
  obtain ⟨u, w₃, Hh, -, hLC⟩ := quadShapeA_localCub_at hQ y₀
  have hHy : (3 : ℤ) ^ (k + 2) ∣ H.eval y₁ := by
    rw [hLC y₁, hm]
    refine dvd_add (dvd_add (dvd_add (dvd_add ?_ ?_) ?_) ?_) ?_
    · exact dvd_trans (pow_dvd_pow 3 hk2) h0
    · exact dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow 3 (by omega)) h1) _
    · exact dvd_trans (pow_dvd_pow 3
        (show k + 2 ≤ L + 1 + 10 + 2 * (k + 4 - (L + 1 + 10)) by omega)) ⟨u * m ^ 2, by ring⟩
    · exact dvd_trans (pow_dvd_pow 3
        (show k + 2 ≤ L + 1 + 10 + 3 * (k + 4 - (L + 1 + 10)) by omega)) ⟨w₃ * m ^ 3, by ring⟩
    · exact dvd_trans (pow_dvd_pow 3
        (show k + 2 ≤ L + 1 + 10 + 1 + 4 * (k + 4 - (L + 1 + 10)) by omega))
        ⟨m ^ 4 * Hh.eval y₁, by ring⟩
  have hFσ : (3 : ℤ) ^ (k + 2) ∣ F.eval σ := by
    rw [hH, eval_ballPoly, ← hσ] at hHy; exact hHy
  have hT3 := pairPolyS_snoc_dvd e (u := W.take k) (u' := W'.take k) (hpl.trans hpl'.symm)
    (W[k]'(by omega)) (W'[k]'(by omega)) σ
  rw [hpl] at hT3
  have hT1σ := hT1 σ
  rw [hl, hl'] at hT1σ
  unfold CritStepAt
  rw [hl, hl', List.take_left' hpl, List.take_left' hpl', letterSum_append_single,
    letterSum_append_single]
  have key : Fk.eval σ + 3 ^ (k + 1) * ((-1) ^ (letterSum (W.take k) + (W[k]'(by omega) + 1)) -
      (-1) ^ (letterSum (W'.take k) + (W'[k]'(by omega) + 1))) =
      F.eval σ - (F.eval σ - (pairPolyS e (W.take k ++ [W[k]'(by omega)])
        (W'.take k ++ [W'[k]'(by omega)])).eval σ) -
      ((pairPolyS e (W.take k ++ [W[k]'(by omega)]) (W'.take k ++ [W'[k]'(by omega)])).eval σ -
        Fk.eval σ - 3 ^ (k + 1) * ((-1) ^ (letterSum (W.take k) + (W[k]'(by omega) + 1)) -
          (-1) ^ (letterSum (W'.take k) + (W'[k]'(by omega) + 1)))) := by ring
  rw [key]
  exact dvd_sub (dvd_sub hFσ hT1σ) hT3

/-! ### Per pair -/

/-- The class critical event of a `Cub8` pair at depth `K`: a quadratic-type root class whose
class polynomial has a critical point of depth `K`. -/
def Cub8QuadCrit (L e K : ℕ) (w w' : List ℕ) : Prop :=
  ∃ c, c < 3 ∧ Cub8QuadAt (L + 1) (pairPolyS e w w') c ∧
    CritEvP (L + 1 + 10) K (ballPoly (pairPolyS e w w') c)

open Classical in
/-- **Per-pair bound for the quadratic-type part of `Cub8`.** -/
theorem recD8Cub8Quad_term_le {L e n : ℕ} (he : 3 ^ (L + 2) ∣ e) {w w' : List ℕ}
    (hw : w.length = n) (hw' : w'.length = n) (h : RecD8Cub8Quad L e w w') :
    (3 : ℝ) ^ (n + 1) * diskCount e n w w' / 3 ^ n ≤
      3 ^ (L + 12) + ∑ K ∈ range (n + 2), 2 * (3 : ℝ) ^ ((K + (L + 1 + 10)) / 2 + 1) *
        (if Cub8QuadCrit L e K w w' then 1 else 0) := by
  have hF := cub8Shape_of_recD8Cub8 he hw hw' h.1
  obtain ⟨c, hc, hq⟩ := h.2
  set F := pairPolyS e w w' with hFdef
  set S := ∑ K ∈ range (n + 2), 2 * (3 : ℝ) ^ ((K + (L + 1 + 10)) / 2 + 1) *
        (if Cub8QuadCrit L e K w w' then 1 else 0) with hS
  have hS0 : 0 ≤ S := sum_nonneg fun K _ => by split_ifs <;> positivity
  have h3n : (0 : ℝ) < 3 ^ n := by positivity
  have hval : (3 : ℝ) ^ (n + 1) * diskCount e n w w' / 3 ^ n = 3 * diskCount e n w w' := by
    field_simp; ring
  rw [hval]
  rcases le_or_gt n (L + 8) with hn | hn
  · have hc' : (diskCount e n w w' : ℝ) ≤ 3 ^ (L + 8) := by
      have := diskCount_le_pow e n w w'
      exact_mod_cast this.trans (Nat.pow_le_pow_right (by norm_num) hn)
    have : (3 : ℝ) * 3 ^ (L + 8) ≤ 3 ^ (L + 12) := by
      rw [← pow_succ']; exact pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  obtain ⟨R, rfl⟩ : ∃ R, n = R + 1 := ⟨n - 1, by omega⟩
  set A : ℕ → ℕ := fun c' => ((range (3 ^ R)).filter (fun y : ℕ =>
      (3 : ℤ) ^ (R + 2) ∣ (ballPoly F c').eval (y : ℤ))).card with hA
  have hcl : ∀ c', c' < 3 → ((range (3 ^ (R + 1))).filter
      (fun s : ℕ => s % 3 = c' ∧ (3 : ℤ) ^ (R + 1 + 1) ∣ F.eval (s : ℤ))).card = A c' := by
    intro c' hc'
    rw [card_filter_class_eq F (R + 1 + 1) c' R hc']
    rfl
  have hsplit : diskCount e (R + 1) w w' ≤ A 0 + A 1 + A 2 := by
    rw [diskCount_eq_card_pairPolyS, ← hcl 0 (by norm_num), ← hcl 1 (by norm_num),
      ← hcl 2 (by norm_num)]
    exact card_filter_le_three_classes _ (R + 1)
  have hzero : ∀ c', c' < 3 → c' ≠ c → A c' = 0 := by
    intro c' hc' hne
    have h0 : ¬ (3 : ℤ) ^ (L + 1 + 9) ∣ F.eval (c' : ℤ) := by
      intro h9
      exact hne (cub8_class_unique hF hc' hc (dvd_trans (pow_dvd_pow 3 (by omega)) h9)
        (dvd_trans (pow_dvd_pow 3 (by omega)) hq.1))
    exact ball_card_eq_zero hF h0 (by omega)
  have hsum3 : A 0 + A 1 + A 2 = A c := by
    rcases (show c = 0 ∨ c = 1 ∨ c = 2 by omega) with rfl | rfl | rfl
    · simp [hzero 1 (by norm_num) (by norm_num), hzero 2 (by norm_num) (by norm_num)]
    · simp [hzero 0 (by norm_num) (by norm_num), hzero 2 (by norm_num) (by norm_num)]
    · simp [hzero 0 (by norm_num) (by norm_num), hzero 1 (by norm_num) (by norm_num)]
  have hdc : (diskCount e (R + 1) w w' : ℝ) ≤ A c := by
    have := hsplit.trans hsum3.le
    exact_mod_cast this
  have hmain : (3 : ℝ) ^ 2 * (A c : ℝ) ≤ 3 ^ (L + 1 + 10 + 2) +
      ∑ K ∈ range (R + 2 + 1), 2 * (3 : ℝ) ^ ((K + (L + 1 + 10)) / 2 + 1) *
        (if CritEvP (L + 1 + 10) K (ballPoly F c) then 1 else 0) :=
    quadShapeA_card_le (cub8Quad_ball_shape hF hq) (d := 2) (by omega) R
  have hSS : ∑ K ∈ range (R + 2 + 1), 2 * (3 : ℝ) ^ ((K + (L + 1 + 10)) / 2 + 1) *
      (if CritEvP (L + 1 + 10) K (ballPoly F c) then 1 else 0) ≤ S := by
    rw [hS, show R + 1 + 2 = R + 2 + 1 by ring]
    refine sum_le_sum fun K _ => ?_
    by_cases hE : CritEvP (L + 1 + 10) K (ballPoly F c)
    · rw [if_pos hE, if_pos ⟨c, hc, hq, hE⟩]
    · rw [if_neg hE, mul_zero]; split_ifs <;> positivity
  have hp : (3 : ℝ) ^ (L + 1 + 10 + 2) = 3 * 3 ^ (L + 12) := by ring
  rw [hp, show (3 : ℝ) ^ 2 = 9 by norm_num] at hmain
  linarith

/-! ### The probability side -/

open Classical in
/-- **The class critical tail**: weight `≤ 3·3^{−L}(5/9)^{K−L−8}`. -/
theorem cub8QuadCritMass_le {L e : ℕ} (he : 3 ^ (L + 2) ∣ e) {n K : ℕ} (hK : K ≤ n + 1) :
    (∑' p : (Fin n → ℕ) × (Fin n → ℕ), wt p.1 * wt p.2 *
      (if RecD8Cub8Quad L e (List.ofFn p.1) (List.ofFn p.2) ∧
          Cub8QuadCrit L e K (List.ofFn p.1) (List.ofFn p.2) then (1 : ℝ) else 0)) ≤
      3 * ((1 / 3) ^ L * (5 / 9) ^ (K - (L + 8))) := by
  rcases le_or_gt n L with hnL | hLn
  · rw [tsum_congr fun p => by
      rw [if_neg (fun h => by
        have := (zoomLevel_decomp (n := n) (by simp) (by simp) h.1.1.1.1.1.1).1; omega),
        mul_zero], tsum_zero]
    positivity
  set m := max (K - 1) L with hm
  have hmn : m ≤ n := by omega
  have hpt : ∀ p : (Fin n → ℕ) × (Fin n → ℕ), wt p.1 * wt p.2 *
      (if RecD8Cub8Quad L e (List.ofFn p.1) (List.ofFn p.2) ∧
          Cub8QuadCrit L e K (List.ofFn p.1) (List.ofFn p.2) then (1 : ℝ) else 0) ≤
      ∑ c ∈ range 3, wt p.1 * wt p.2 *
        (if PrefixEv (MixStep L (L + 7) (CritStepAt (critPtC e c) e)) 0 m
          (List.ofFn p.1) (List.ofFn p.2) then (1 : ℝ) else 0) := by
    intro p
    have hw := mul_nonneg (wt_nonneg p.1) (wt_nonneg p.2)
    have hnn : ∀ c ∈ range 3, 0 ≤ wt p.1 * wt p.2 *
        (if PrefixEv (MixStep L (L + 7) (CritStepAt (critPtC e c) e)) 0 m
          (List.ofFn p.1) (List.ofFn p.2) then (1 : ℝ) else 0) := fun c _ => by
      split_ifs <;> simp [hw]
    by_cases hE : RecD8Cub8Quad L e (List.ofFn p.1) (List.ofFn p.2) ∧
        Cub8QuadCrit L e K (List.ofFn p.1) (List.ofFn p.2)
    · rw [if_pos hE]
      obtain ⟨hQ, c, hc, hq, hcrit⟩ := hE
      have hF := cub8Shape_of_recD8Cub8 (n := n) he (by simp) (by simp) hQ.1
      have hP : PrefixEv (MixStep L (L + 7) (CritStepAt (critPtC e c) e)) 0 m
          (List.ofFn p.1) (List.ofFn p.2) :=
        mixEv_of hQ.1.1.1.1.1.1 (fun k hk1 hk2 =>
          cub8QuadCrit_step (n := n) (by simp) (by simp) hK hF hq hcrit k hk1 (by omega))
      have := single_le_sum hnn (mem_range.2 hc)
      simp only [if_pos hP] at this
      linarith
    · rw [if_neg hE, mul_zero]; exact sum_nonneg hnn
  calc _ ≤ ∑' p : (Fin n → ℕ) × (Fin n → ℕ), ∑ c ∈ range 3, wt p.1 * wt p.2 *
        (if PrefixEv (MixStep L (L + 7) (CritStepAt (critPtC e c) e)) 0 m
          (List.ofFn p.1) (List.ofFn p.2) then (1 : ℝ) else 0) :=
        Summable.tsum_le_tsum hpt (summable_wt_ite 1 (by norm_num) _)
          (summable_sum fun c _ => summable_wt_ite 1 (by norm_num) _)
    _ = ∑ c ∈ range 3, prefixMass (MixStep L (L + 7) (CritStepAt (critPtC e c) e)) 0 m n := by
        rw [Summable.tsum_finsetSum (fun c _ => summable_wt_ite 1 (by norm_num) _)]
        rfl
    _ ≤ ∑ c ∈ range 3, (1 / 3 : ℝ) ^ L * (5 / 9) ^ (m - (L + 7)) :=
        sum_le_sum fun c _ => prefixMass_mix_le L (L + 7) (by omega) _ (by norm_num)
          (fun k _ l l' hl hl' => critStepAt_weight_le _ e k l l' hl hl') n m hmn (by omega)
    _ ≤ 3 * ((1 / 3) ^ L * (5 / 9) ^ (K - (L + 8))) := by
        rw [sum_const, card_range, nsmul_eq_mul]
        push_cast
        have : (5 / 9 : ℝ) ^ (m - (L + 7)) ≤ (5 / 9) ^ (K - (L + 8)) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        have h0 : (0 : ℝ) ≤ (1 / 3) ^ L := by positivity
        nlinarith

/-! ### The part is bounded -/

/-- One depth term of the critical sum. -/
theorem cub8Quad_K_term_le (L K : ℕ) :
    2 * (3 : ℝ) ^ ((K + (L + 1 + 10)) / 2 + 1) * (3 * ((1 / 3) ^ L * (5 / 9) ^ (K - (L + 8)))) ≤
      6 * 3 ^ 11 * (75 / 81 : ℝ) ^ ((K - (L + 8)) / 2) := by
  obtain ⟨j, hj⟩ : ∃ j, j = K - (L + 8) := ⟨_, rfl⟩
  rw [← hj]
  have h1 : (3 : ℝ) ^ ((K + (L + 1 + 10)) / 2 + 1) ≤ 3 ^ (L + 11) * 3 ^ (j / 2) := by
    rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h2 : (5 / 9 : ℝ) ^ j ≤ (25 / 81) ^ (j / 2) := by
    rw [show (25 / 81 : ℝ) = (5 / 9) ^ 2 by norm_num, ← pow_mul]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h3 : (3 : ℝ) ^ (L + 11) * (1 / 3) ^ L = 3 ^ 11 := by
    rw [pow_add, mul_comm ((3 : ℝ) ^ L), mul_assoc, ← mul_pow]; norm_num
  have h4 : (3 : ℝ) ^ (j / 2) * (25 / 81) ^ (j / 2) = (75 / 81) ^ (j / 2) := by
    rw [← mul_pow]; norm_num
  calc _ ≤ 2 * (3 ^ (L + 11) * 3 ^ (j / 2)) * (3 * ((1 / 3) ^ L * (25 / 81) ^ (j / 2))) := by
        gcongr
    _ = 6 * ((3 : ℝ) ^ (L + 11) * (1 / 3) ^ L) * ((3 : ℝ) ^ (j / 2) * (25 / 81) ^ (j / 2)) := by
        ring
    _ = _ := by rw [h3, h4]

theorem sum_range_pow_half_sub_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (a : ℕ) :
    ∀ N : ℕ, ∑ K ∈ range N, x ^ ((K - a) / 2) ≤ a + 2 / (1 - x) := by
  have h2 : 0 ≤ 2 / (1 - x) := div_nonneg (by norm_num) (by linarith)
  induction a with
  | zero => intro N; simpa using sum_range_pow_half_le hx0 hx1 N
  | succ a ih =>
    intro N
    rcases N with _ | N
    · simp only [range_zero, sum_empty]; push_cast; positivity
    · rw [sum_range_succ']
      have heq : ∑ K ∈ range N, x ^ ((K + 1 - (a + 1)) / 2) =
          ∑ K ∈ range N, x ^ ((K - a) / 2) :=
        sum_congr rfl fun K _ => by rw [Nat.add_sub_add_right]
      rw [heq]
      have := ih N
      simp only [Nat.zero_sub, Nat.zero_div, pow_zero]
      push_cast; linarith

open Classical in
/-- **The quadratic-type part of the `Cub8` rung is bounded** (linearly in the zoom level). -/
@[blueprint (title := "Zoom sub-recursion residue RecD8, cubic rung: the quadratic-type class part carries at most 3^12 + 6·3^11·(L + 35) per level")]
theorem diskCollOf_recD8Cub8Quad_le {e L : ℕ} (he : 3 ^ (L + 2) ∣ e) (n : ℕ) :
    diskCollOf (RecD8Cub8Quad L) e n ≤ 3 ^ 12 + 6 * 3 ^ 11 * ((L : ℝ) + 8 + 27) := by
  rcases le_or_gt n L with hnL | hLn
  · unfold diskCollOf
    rw [tsum_congr fun p => by
      rw [if_neg (fun h => by
        have := (zoomLevel_decomp (n := n) (by simp) (by simp) h.1.1.1.1.1).1; omega),
        mul_zero], tsum_zero]
    positivity
  set ind : ℕ → (Fin n → ℕ) × (Fin n → ℕ) → ℝ := fun K p => wt p.1 * wt p.2 *
    (if RecD8Cub8Quad L e (List.ofFn p.1) (List.ofFn p.2) ∧
      Cub8QuadCrit L e K (List.ofFn p.1) (List.ofFn p.2) then (1 : ℝ) else 0) with hind
  have hind0 : ∀ K p, 0 ≤ ind K p := fun K p => by
    simp only [hind]; have := wt_nonneg p.1; have := wt_nonneg p.2; split_ifs <;> positivity
  have hsind : ∀ K, Summable (ind K) := fun K => summable_wt_ite 1 (by norm_num) _
  have hpt : ∀ p : (Fin n → ℕ) × (Fin n → ℕ), wt p.1 * wt p.2 *
      (if RecD8Cub8Quad L e (List.ofFn p.1) (List.ofFn p.2) then
        (3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) / 3 ^ n else 0) ≤
      3 ^ (L + 12) * (wt p.1 * wt p.2 *
        (if PrefixEv AgreeStep 0 L (List.ofFn p.1) (List.ofFn p.2) then (1 : ℝ) else 0)) +
        ∑ K ∈ range (n + 2), 2 * (3 : ℝ) ^ ((K + (L + 1 + 10)) / 2 + 1) * ind K p := by
    intro p
    have hw := mul_nonneg (wt_nonneg p.1) (wt_nonneg p.2)
    have hs0 : 0 ≤ ∑ K ∈ range (n + 2), 2 * (3 : ℝ) ^ ((K + (L + 1 + 10)) / 2 + 1) * ind K p :=
      sum_nonneg fun K _ => mul_nonneg (by positivity) (hind0 K p)
    by_cases hq : RecD8Cub8Quad L e (List.ofFn p.1) (List.ofFn p.2)
    · rw [if_pos hq, if_pos (prefixEv_of_take_eq le_rfl hq.1.1.1.1.1.1), mul_one]
      have hb := recD8Cub8Quad_term_le (n := n) he (by simp) (by simp) hq
      have heq : ∑ K ∈ range (n + 2), 2 * (3 : ℝ) ^ ((K + (L + 1 + 10)) / 2 + 1) * ind K p =
          wt p.1 * wt p.2 * ∑ K ∈ range (n + 2), 2 * (3 : ℝ) ^ ((K + (L + 1 + 10)) / 2 + 1) *
            (if Cub8QuadCrit L e K (List.ofFn p.1) (List.ofFn p.2) then 1 else 0) := by
        rw [mul_sum]
        refine sum_congr rfl fun K _ => ?_
        simp only [hind]
        by_cases hE : Cub8QuadCrit L e K (List.ofFn p.1) (List.ofFn p.2)
        · rw [if_pos hE, if_pos ⟨hq, hE⟩]; ring
        · rw [if_neg hE, if_neg (fun h => hE h.2)]; ring
      rw [heq]
      calc _ ≤ wt p.1 * wt p.2 * (3 ^ (L + 12) + ∑ K ∈ range (n + 2),
            2 * (3 : ℝ) ^ ((K + (L + 1 + 10)) / 2 + 1) *
              (if Cub8QuadCrit L e K (List.ofFn p.1) (List.ofFn p.2) then 1 else 0)) :=
            mul_le_mul_of_nonneg_left hb hw
        _ = _ := by ring
    · rw [if_neg hq, mul_zero]
      have : 0 ≤ 3 ^ (L + 12) * (wt p.1 * wt p.2 *
          (if PrefixEv AgreeStep 0 L (List.ofFn p.1) (List.ofFn p.2) then (1 : ℝ) else 0)) := by
        split_ifs <;> positivity
      linarith
  have hsA : Summable (fun p : (Fin n → ℕ) × (Fin n → ℕ) => 3 ^ (L + 12) * (wt p.1 * wt p.2 *
      (if PrefixEv AgreeStep 0 L (List.ofFn p.1) (List.ofFn p.2) then (1 : ℝ) else 0))) :=
    (summable_wt_ite 1 (by norm_num) _).mul_left _
  have hsB : Summable (fun p : (Fin n → ℕ) × (Fin n → ℕ) =>
      ∑ K ∈ range (n + 2), 2 * (3 : ℝ) ^ ((K + (L + 1 + 10)) / 2 + 1) * ind K p) :=
    summable_sum fun K _ => (hsind K).mul_left _
  have hAg : prefixMass AgreeStep 0 L n ≤ (1 / 3) ^ (L - 0) :=
    prefixMass_le AgreeStep 0 (by norm_num)
      (fun k _ l l' hl hl' => agreeStep_weight k l l' hl hl') n L hLn.le
  rw [Nat.sub_zero] at hAg
  have hgeo := sum_range_pow_half_sub_le (x := 75 / 81) (by norm_num) (by norm_num) (L + 8) (n + 2)
  rw [show (2 : ℝ) / (1 - 75 / 81) = 27 by norm_num] at hgeo
  push_cast at hgeo
  have h12 : (3 : ℝ) ^ (L + 12) * (1 / 3) ^ L = 3 ^ 12 := by
    rw [pow_add, mul_comm ((3 : ℝ) ^ L), mul_assoc, ← mul_pow]; norm_num
  unfold diskCollOf
  calc _ ≤ ∑' p : (Fin n → ℕ) × (Fin n → ℕ), (3 ^ (L + 12) * (wt p.1 * wt p.2 *
        (if PrefixEv AgreeStep 0 L (List.ofFn p.1) (List.ofFn p.2) then (1 : ℝ) else 0)) +
        ∑ K ∈ range (n + 2), 2 * (3 : ℝ) ^ ((K + (L + 1 + 10)) / 2 + 1) * ind K p) :=
        Summable.tsum_le_tsum hpt (summable_stratum_term (RecD8Cub8Quad L e) e n) (hsA.add hsB)
    _ = 3 ^ (L + 12) * prefixMass AgreeStep 0 L n +
        ∑ K ∈ range (n + 2), 2 * (3 : ℝ) ^ ((K + (L + 1 + 10)) / 2 + 1) * ∑' p, ind K p := by
        rw [Summable.tsum_add hsA hsB, tsum_mul_left,
          Summable.tsum_finsetSum fun K _ => (hsind K).mul_left _]
        congr 1
        exact sum_congr rfl fun K _ => tsum_mul_left
    _ ≤ 3 ^ (L + 12) * (1 / 3) ^ L +
        ∑ K ∈ range (n + 2), 6 * 3 ^ 11 * (75 / 81 : ℝ) ^ ((K - (L + 8)) / 2) := by
        refine add_le_add (mul_le_mul_of_nonneg_left hAg (by positivity))
          (sum_le_sum fun K hK => ?_)
        have hKn : K ≤ n + 1 := by have := mem_range.1 hK; omega
        exact (mul_le_mul_of_nonneg_left (cub8QuadCritMass_le he hKn) (by positivity)).trans
          (cub8Quad_K_term_le L K)
    _ ≤ 3 ^ 12 + 6 * 3 ^ 11 * ((L : ℝ) + 8 + 27) := by
        rw [h12, ← mul_sum]
        have : (0 : ℝ) ≤ 6 * 3 ^ 11 := by positivity
        nlinarith

/-- **`RecD8Cub8QuadBounded` holds.** -/
@[blueprint (title := "Zoom sub-recursion residue RecD8: the quadratic-type part of the cubic rung Cub8 is bounded (node RecD8Cub8QuadBounded proved)")]
theorem recD8Cub8QuadBounded : RecD8Cub8QuadBounded := by
  refine ⟨3 ^ 12 + 6 * 3 ^ 11 * 35, fun e n L _ hL => ?_⟩
  have he : 3 ^ (L + 2) ∣ e := (pow_dvd_pow 3 hL).trans (Nat.ordProj_dvd e 3)
  have h := diskCollOf_recD8Cub8Quad_le he n
  have h1 : (1 : ℝ) + L * 2 ≤ (1 + 2) ^ L := one_add_mul_le_pow (by norm_num) L
  norm_num at h1
  have hL0 : (0 : ℝ) ≤ L := L.cast_nonneg
  nlinarith

/-- **Edge (lap 45): the `Cub8` rung rests on its cubic-type part alone.** -/
@[blueprint (title := "Zoom sub-recursion residue RecD8: the cubic rung Cub8 follows from its cubic-type class part alone")]
theorem recD8Cub8Bounded_of_cub (h : RecD8Cub8CubBounded) : RecD8Cub8Bounded :=
  recD8Cub8Bounded_of_parts h recD8Cub8QuadBounded

end NormalNumbers.CollatzMirror.Sibling
