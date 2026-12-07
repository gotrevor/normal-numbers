/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.RecD8Split

/-!
# The probability side of `Cubic7`: prefix inflection steps (lane G, lap 41)

The per-pair count of the cubic stratum (`cubic_rootSet_le`) is a sum of inflection events
`InflEv P a b`: an approximate inflection point `t` (`3^P ∣ F^{[2]}(t)`) with `3^a ∣ F'(t)`,
`3^b ∣ F(t)`.  Here the event is read on prefixes.

* `InflPt e k p p'`: a point of the `k`-prefix polynomial `F_k` with `3^{k+5} ∣ F_k^{[2]}` (a
  function of the prefix only).  Since `F^{[2]} − F_k^{[2]} ≡ 0 mod 3^{k+5}`
  (`hasse_two_pairPolyS_take_dvd`) and `F^{[2]}` has a simple Taylor form with slope valuation
  `M + 7` (`v_3 c_3 = M + 6`), the prefix point is within `3^{k−2−M}` of `t`.
* `ValStepI`, `JointStepI`: the fresh letter pair makes `3^{k+2} ∣ F_{k+1}(σ_k)` (value digit,
  weight `≤ 5/9`, `valStepI_weight_le`) and also `3^{k+4} ∣ F'_{k+1}(σ_k)` (slope digit, joint
  weight `≤ 65/189`, `jointStepI_weight_le`).
-/

namespace NormalNumbers.CollatzMirror.Sibling

open Finset Polynomial

/-! ### The prefix inflection point -/

/-- **The second Hasse derivative is read on prefixes to precision `3^{k+5}`.** -/
theorem hasse_two_pairPolyS_take_dvd (e : ℕ) {k : ℕ} {W W' : List ℕ} (hk : k ≤ W.length)
    (hk' : k ≤ W'.length) (s : ℤ) :
    (3 : ℤ) ^ (k + 5) ∣ (hasseDeriv 2 (pairPolyS e W W')).eval s -
      (hasseDeriv 2 (pairPolyS e (W.take k) (W'.take k))).eval s := by
  have hl : (W.take k).length = (W'.take k).length := by
    rw [List.length_take_of_le hk, List.length_take_of_le hk']
  obtain ⟨P, hP⟩ := pairPolyS_append e hl (W.drop k) (W'.drop k)
  rw [List.take_append_drop, List.take_append_drop, List.length_take_of_le hk] at hP
  rw [hP, map_add, eval_add, add_sub_cancel_left]
  refine C_dvd_eval ((C_dvd_iff_dvd_coeff _ _).2 fun j => ?_) s
  rw [hasseDeriv_coeff, coeff_C_mul, comp_C_mul_X_coeff]
  exact dvd_mul_of_dvd_right ⟨P.coeff (j + 2) * 9 ^ j, by ring⟩ _

open Classical in
/-- A point of the `k`-prefix polynomial where `3^{k+5} ∣ F_k^{[2]}`, if there is one. -/
noncomputable def InflPt (e k : ℕ) (p p' : List ℕ) : ℤ :=
  if h : ∃ σ : ℤ, (3 : ℤ) ^ (k + 5) ∣ (hasseDeriv 2 (pairPolyS e p p')).eval σ then h.choose
  else 0

theorem inflPt_spec {e k : ℕ} {p p' : List ℕ}
    (h : ∃ σ : ℤ, (3 : ℤ) ^ (k + 5) ∣ (hasseDeriv 2 (pairPolyS e p p')).eval σ) :
    (3 : ℤ) ^ (k + 5) ∣ (hasseDeriv 2 (pairPolyS e p p')).eval (InflPt e k p p') := by
  unfold InflPt
  rw [dif_pos h]
  exact h.choose_spec

/-! ### The steps and their weights -/

/-- The value step at the prefix inflection point. -/
def ValStepI (e k : ℕ) (l l' : List ℕ) : Prop :=
  (3 : ℤ) ^ (k + 2) ∣ (pairPolyS e l l').eval (InflPt e k (l.take k) (l'.take k))

/-- The joint value–slope step at the prefix inflection point. -/
def JointStepI (e k : ℕ) (l l' : List ℕ) : Prop :=
  ValStepI e k l l' ∧
    (3 : ℤ) ^ (k + 4) ∣ (pairPolyS e l l').derivative.eval (InflPt e k (l.take k) (l'.take k))

theorem tsum_letG_ite_mono {P Q : ℕ × ℕ → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ q, P q → Q q) :
    ∑' q : ℕ × ℕ, letG q * (if P q then (1 : ℝ) else 0) ≤
      ∑' q : ℕ × ℕ, letG q * (if Q q then (1 : ℝ) else 0) := by
  have hsum : ∀ (R : ℕ × ℕ → Prop) [DecidablePred R],
      Summable (fun q : ℕ × ℕ => letG q * (if R q then (1 : ℝ) else 0)) := fun R _ =>
    Summable.of_nonneg_of_le (fun q => by have := letG_nonneg q; split_ifs <;> positivity)
      (fun q => by have := letG_nonneg q; split_ifs <;> simp [this]) summable_letG
  refine Summable.tsum_le_tsum (fun q => ?_) (hsum _) (hsum _)
  have := letG_nonneg q
  by_cases hp : P q
  · rw [if_pos hp, if_pos (h q hp)]
  · rw [if_neg hp, mul_zero]; split_ifs <;> positivity

theorem tsum_letG_ite_false :
    ∑' q : ℕ × ℕ, letG q * (if False then (1 : ℝ) else 0) = 0 := by simp

/-- `(−1)^{2e + x} = (−1)^x`. -/
theorem neg_one_pow_two_mul_add (e x : ℕ) : (-1 : ℤ) ^ (2 * e + x) = (-1) ^ x := by
  rw [pow_add, pow_mul]; norm_num

open Classical in
/-- **The value step at the prefix inflection point has weight `≤ 5/9`.** -/
theorem valStepI_weight_le (e k : ℕ) (p p' : List ℕ) (hp : p.length = k) (hp' : p'.length = k) :
    ∑' q : ℕ × ℕ, letG q * (if ValStepI e k (p ++ [q.1]) (p' ++ [q.2]) then (1 : ℝ) else 0)
      ≤ 5 / 9 := by
  have hstep : ∀ a b, ValStepI e k (p ++ [a]) (p' ++ [b]) → (3 : ℤ) ^ (k + 2) ∣
      (pairPolyS e p p').eval (InflPt e k p p') +
      3 ^ (k + 1) * ((-1) ^ (letterSum p + (a + 1)) - (-1) ^ (letterSum p' + (b + 1))) := by
    intro a b h
    unfold ValStepI at h
    rw [List.take_left' hp, List.take_left' hp'] at h
    have hs := pairPolyS_snoc_dvd e (u := p) (u' := p') (hp.trans hp'.symm) a b (InflPt e k p p')
    rw [hp] at hs
    have key : (pairPolyS e p p').eval (InflPt e k p p') +
        3 ^ (k + 1) * ((-1) ^ (letterSum p + (a + 1)) - (-1) ^ (letterSum p' + (b + 1))) =
        (pairPolyS e (p ++ [a]) (p' ++ [b])).eval (InflPt e k p p') -
        ((pairPolyS e (p ++ [a]) (p' ++ [b])).eval (InflPt e k p p') -
          (pairPolyS e p p').eval (InflPt e k p p') -
          3 ^ (k + 1) * ((-1) ^ (letterSum p + (a + 1)) - (-1) ^ (letterSum p' + (b + 1)))) := by
      ring
    rw [key]; exact dvd_sub h hs
  have e2 : (3 : ℤ) ^ (k + 2) = 3 ^ (k + 1) * 3 := by ring
  by_cases hX : (3 : ℤ) ^ (k + 1) ∣ (pairPolyS e p p').eval (InflPt e k p p')
  · obtain ⟨g, hgX⟩ := hX
    calc _ ≤ ∑' q : ℕ × ℕ, letG q * (if (3 : ℤ) ∣ g + (-1) ^ (letterSum p + (q.1 + 1)) -
          (-1) ^ (letterSum p' + (q.2 + 1)) then (1 : ℝ) else 0) := by
          refine tsum_letG_ite_mono fun q hq => ?_
          have h := hstep q.1 q.2 hq
          rw [hgX, e2] at h
          have h' : (3 : ℤ) ^ (k + 1) * 3 ∣ 3 ^ (k + 1) *
              (g + (-1) ^ (letterSum p + (q.1 + 1)) - (-1) ^ (letterSum p' + (q.2 + 1))) := by
            convert h using 1; ring
          exact (mul_dvd_mul_iff_left (by positivity)).1 h'
      _ ≤ 5 / 9 := pairParity_le g _ _
  · calc _ ≤ ∑' q : ℕ × ℕ, letG q * (if False then (1 : ℝ) else 0) := by
          refine tsum_letG_ite_mono fun q hq => hX ?_
          have h := hstep q.1 q.2 hq
          rw [e2] at h
          have h1 := dvd_trans (dvd_mul_right ((3 : ℤ) ^ (k + 1)) 3) h
          have h2 := dvd_sub h1 (dvd_mul_right ((3 : ℤ) ^ (k + 1))
            ((-1) ^ (letterSum p + (q.1 + 1)) - (-1) ^ (letterSum p' + (q.2 + 1))))
          simpa using h2
      _ ≤ 5 / 9 := by rw [tsum_letG_ite_false]; norm_num

open Classical in
/-- **The joint step at the prefix inflection point has weight `≤ 65/189`.** -/
theorem jointStepI_weight_le (e k : ℕ) (p p' : List ℕ) (hp : p.length = k)
    (hp' : p'.length = k) :
    ∑' q : ℕ × ℕ, letG q * (if JointStepI e k (p ++ [q.1]) (p' ++ [q.2]) then (1 : ℝ) else 0)
      ≤ 65 / 189 := by
  have hsgn : ∀ b, (-1 : ℤ) ^ (2 * e + letterSum p' + (b + 1)) =
      (-1) ^ (letterSum p' + (b + 1)) := fun b => by
    rw [show 2 * e + letterSum p' + (b + 1) = 2 * e + (letterSum p' + (b + 1)) by ring,
      neg_one_pow_two_mul_add]
  have hval : ∀ a b, JointStepI e k (p ++ [a]) (p' ++ [b]) → (3 : ℤ) ^ (k + 2) ∣
      (pairPolyS e p p').eval (InflPt e k p p') + 3 ^ (k + 1) *
        ((-1) ^ (letterSum p + (a + 1)) - (-1) ^ (2 * e + letterSum p' + (b + 1))) := by
    intro a b h
    have h0 := h.1
    unfold ValStepI at h0
    rw [List.take_left' hp, List.take_left' hp'] at h0
    have hs := pairPolyS_snoc_dvd e (u := p) (u' := p') (hp.trans hp'.symm) a b (InflPt e k p p')
    rw [hp] at hs
    rw [hsgn]
    have key : (pairPolyS e p p').eval (InflPt e k p p') +
        3 ^ (k + 1) * ((-1) ^ (letterSum p + (a + 1)) - (-1) ^ (letterSum p' + (b + 1))) =
        (pairPolyS e (p ++ [a]) (p' ++ [b])).eval (InflPt e k p p') -
        ((pairPolyS e (p ++ [a]) (p' ++ [b])).eval (InflPt e k p p') -
          (pairPolyS e p p').eval (InflPt e k p p') -
          3 ^ (k + 1) * ((-1) ^ (letterSum p + (a + 1)) - (-1) ^ (letterSum p' + (b + 1)))) := by
      ring
    rw [key]; exact dvd_sub h0 hs
  have hder : ∀ a b, JointStepI e k (p ++ [a]) (p' ++ [b]) → (3 : ℤ) ^ (k + 4) ∣
      (pairPolyS e p p').derivative.eval (InflPt e k p p') -
      3 ^ (k + 3) * (((letterSum p + (a + 1) : ℕ) : ℤ) * (-1) ^ (letterSum p + (a + 1)) -
        ((2 * e + letterSum p' + (b + 1) : ℕ) : ℤ) * (-1) ^ (2 * e + letterSum p' + (b + 1))) := by
    intro a b h
    have h1 := h.2
    rw [List.take_left' hp, List.take_left' hp'] at h1
    have hs := deriv_pairPolyS_snoc_dvd e (u := p) (u' := p') (hp.trans hp'.symm) a b
      (InflPt e k p p')
    rw [hp] at hs
    have hBe : 2 * e + letterSum p' + (b + 1) = 2 * e + (letterSum p' + (b + 1)) := by ring
    rw [hsgn, hBe]
    have key : (pairPolyS e p p').derivative.eval (InflPt e k p p') -
        3 ^ (k + 3) * (((letterSum p + (a + 1) : ℕ) : ℤ) * (-1) ^ (letterSum p + (a + 1)) -
          ((2 * e + (letterSum p' + (b + 1)) : ℕ) : ℤ) * (-1) ^ (letterSum p' + (b + 1))) =
        (pairPolyS e (p ++ [a]) (p' ++ [b])).derivative.eval (InflPt e k p p') -
        ((pairPolyS e (p ++ [a]) (p' ++ [b])).derivative.eval (InflPt e k p p') -
          (pairPolyS e p p').derivative.eval (InflPt e k p p') +
          3 ^ (k + 3) * (((letterSum p + (a + 1) : ℕ) : ℤ) * (-1) ^ (letterSum p + (a + 1)) -
          ((2 * e + (letterSum p' + (b + 1)) : ℕ) : ℤ) * (-1) ^ (letterSum p' + (b + 1)))) := by
      ring
    rw [key]; exact dvd_sub h1 hs
  have e2 : (3 : ℤ) ^ (k + 2) = 3 ^ (k + 1) * 3 := by ring
  have e4 : (3 : ℤ) ^ (k + 4) = 3 ^ (k + 3) * 3 := by ring
  by_cases hX : (3 : ℤ) ^ (k + 1) ∣ (pairPolyS e p p').eval (InflPt e k p p')
  · by_cases hY : (3 : ℤ) ^ (k + 3) ∣ (pairPolyS e p p').derivative.eval (InflPt e k p p')
    · obtain ⟨g, hgX⟩ := hX
      obtain ⟨h, hhY⟩ := hY
      calc _ ≤ ∑' q : ℕ × ℕ, letG q *
            (if JointEv g (-h) (letterSum p) (2 * e + letterSum p') q.1 q.2 then (1 : ℝ) else 0) := by
            refine tsum_letG_ite_mono fun q hq => ⟨?_, ?_⟩
            · have hv := hval q.1 q.2 hq
              rw [hgX, e2] at hv
              have h' : (3 : ℤ) ^ (k + 1) * 3 ∣ 3 ^ (k + 1) *
                  (g + (-1) ^ (letterSum p + (q.1 + 1)) -
                    (-1) ^ (2 * e + letterSum p' + (q.2 + 1))) := by
                convert hv using 1; ring
              exact (mul_dvd_mul_iff_left (by positivity)).1 h'
            · have hd := hder q.1 q.2 hq
              rw [hhY, e4] at hd
              have h' : (3 : ℤ) ^ (k + 3) * 3 ∣ 3 ^ (k + 3) * -(-h +
                  ((letterSum p + (q.1 + 1) : ℕ) : ℤ) * (-1) ^ (letterSum p + (q.1 + 1)) -
                  ((2 * e + letterSum p' + (q.2 + 1) : ℕ) : ℤ) *
                    (-1) ^ (2 * e + letterSum p' + (q.2 + 1))) := by
                convert hd using 1; ring
              have := (mul_dvd_mul_iff_left (by positivity)).1 h'
              exact (dvd_neg).1 this
        _ ≤ 65 / 189 := pairParityQ_le g (-h) _ _
    · calc _ ≤ ∑' q : ℕ × ℕ, letG q * (if False then (1 : ℝ) else 0) := by
            refine tsum_letG_ite_mono fun q hq => hY ?_
            have h := hder q.1 q.2 hq
            rw [e4] at h
            have h1 := dvd_trans (dvd_mul_right ((3 : ℤ) ^ (k + 3)) 3) h
            have h2 := dvd_add h1 (dvd_mul_right ((3 : ℤ) ^ (k + 3))
              (((letterSum p + (q.1 + 1) : ℕ) : ℤ) * (-1) ^ (letterSum p + (q.1 + 1)) -
                ((2 * e + letterSum p' + (q.2 + 1) : ℕ) : ℤ) *
                  (-1) ^ (2 * e + letterSum p' + (q.2 + 1))))
            simpa using h2
        _ ≤ 65 / 189 := by rw [tsum_letG_ite_false]; norm_num
  · calc _ ≤ ∑' q : ℕ × ℕ, letG q * (if False then (1 : ℝ) else 0) := by
          refine tsum_letG_ite_mono fun q hq => hX ?_
          have h := hval q.1 q.2 hq
          rw [e2] at h
          have h1 := dvd_trans (dvd_mul_right ((3 : ℤ) ^ (k + 1)) 3) h
          have h2 := dvd_sub h1 (dvd_mul_right ((3 : ℤ) ^ (k + 1))
            ((-1) ^ (letterSum p + (q.1 + 1)) - (-1) ^ (2 * e + letterSum p' + (q.2 + 1))))
          simpa using h2
      _ ≤ 65 / 189 := by rw [tsum_letG_ite_false]; norm_num

/-! ### The full inflection event passes the prefix steps -/

theorem dvd_term_pow {c x m : ℤ} {h δ N j : ℕ} (hc : (3 : ℤ) ^ h ∣ c) (hx : x = 3 ^ δ * m)
    (hN : N ≤ h + δ * j) : (3 : ℤ) ^ N ∣ c * x ^ j := by
  have : (3 : ℤ) ^ (h + δ * j) ∣ c * x ^ j := by
    rw [hx, mul_pow, ← pow_mul, pow_add]
    exact mul_dvd_mul hc (dvd_mul_right _ _)
  exact dvd_trans (pow_dvd_pow 3 hN) this

/-- **Digit determination for the cubic stratum (abstract shift `M`).**  A pair with the shape at
`M`, `v_3 c_3 = M + 6`, and an approximate inflection point `t` (`3^P ∣ F^{[2]}(t)`,
`3^a ∣ F'(t)`, `3^b ∣ F(t)`, `M + 4 ≤ a`) passes the value step at every `k` with
`M + 2 ≤ k`, `k + 5 ≤ P`, `k + 2 ≤ b`, `k < n`, and the joint step when also `k + 4 ≤ a`. -/
theorem cubic_inflSteps {M e n P a b : ℕ} {W W' : List ℕ} (hW : W.length = n)
    (hW' : W'.length = n) (hF : ShapeAt M (pairPolyS e W W'))
    (h3 : ¬ (3 : ℤ) ^ (M + 7) ∣ (pairPolyS e W W').coeff 3) {t : ℤ}
    (hP : (3 : ℤ) ^ P ∣ (hasseDeriv 2 (pairPolyS e W W')).eval t)
    (ha : (3 : ℤ) ^ a ∣ (pairPolyS e W W').derivative.eval t)
    (hb : (3 : ℤ) ^ b ∣ (pairPolyS e W W').eval t) (haM : M + 4 ≤ a)
    (k : ℕ) (hkM : M + 2 ≤ k) (hkP : k + 5 ≤ P) (hkb : k + 2 ≤ b) (hkn : k < n) :
    ValStepI e k (W.take (k + 1)) (W'.take (k + 1)) ∧
      (k + 4 ≤ a → JointStepI e k (W.take (k + 1)) (W'.take (k + 1))) := by
  set F := pairPolyS e W W' with hFdef
  have htk : (W.take (k + 1)).take k = W.take k := by rw [List.take_take]; congr 1; omega
  have htk' : (W'.take (k + 1)).take k = W'.take k := by rw [List.take_take]; congr 1; omega
  set σ := InflPt e k (W.take k) (W'.take k) with hσdef
  -- the prefix inflection point
  have hT2 := hasse_two_pairPolyS_take_dvd e (k := k) (W := W) (W' := W') (by omega) (by omega)
  simp only [← hFdef] at hT2
  have hσk : (3 : ℤ) ^ (k + 5) ∣
      (hasseDeriv 2 (pairPolyS e (W.take k) (W'.take k))).eval σ := by
    refine inflPt_spec ⟨t, ?_⟩
    have := dvd_sub (dvd_trans (pow_dvd_pow 3 hkP) hP) (hT2 t)
    simpa using this
  have hσF : (3 : ℤ) ^ (k + 5) ∣ (hasseDeriv 2 F).eval σ := by
    have := dvd_add hσk (hT2 σ)
    simpa using this
  -- the Taylor form of `F^{[2]}` (slope valuation `M + 7`)
  have h36 : (3 : ℤ) ^ (M + 6) ∣ F.coeff 3 := by
    have := hF 3; rwa [show min (2 * 3) (3 + 7) = 6 by norm_num] at this
  obtain ⟨u, hu, hu3⟩ := exists_unit_of_val h36 h3
  have hT1 : (hasseDeriv 2 F).coeff 1 = u * 3 ^ (M + 7) := by
    rw [hasseDeriv_coeff, show 1 + 2 = 3 from rfl, hu3]; norm_num [Nat.choose]; ring
  have hTk : ∀ j, 2 ≤ j → (3 : ℤ) ^ (M + 7 + 1) ∣ (hasseDeriv 2 F).coeff j := by
    intro j hj
    rw [hasseDeriv_coeff]
    exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow 3 (by omega)) (hF (j + 2))) _
  obtain ⟨G, hG⟩ := taylorForm_of_coeff hT1 hTk
  have htP : (3 : ℤ) ^ (k + 5) ∣ (hasseDeriv 2 F).eval t := dvd_trans (pow_dvd_pow 3 hkP) hP
  have hclose : (3 : ℤ) ^ (k + 5 - (M + 7)) ∣ σ - t :=
    dvd_sub_of_taylor_roots hG hu (by omega) hσF htP
  obtain ⟨m, hm⟩ := hclose
  set δ := k + 5 - (M + 7) with hδ
  have hx : σ = t + 3 ^ δ * m := by linear_combination hm
  -- shape bounds on the Hasse derivatives at `t`
  have hH : ∀ j, (3 : ℤ) ^ (M + min (2 * j) (j + 7)) ∣ (hasseDeriv j F).eval t :=
    fun j => shape_hasse_dvd hF j t
  have hH3 : (3 : ℤ) ^ (M + 6) ∣ (hasseDeriv 3 F).eval t := by
    have := hH 3; rwa [show min (2 * 3) (3 + 7) = 6 by norm_num] at this
  have hH4 : ∀ j, 4 ≤ j → (3 : ℤ) ^ (M + 8) ∣ (hasseDeriv j F).eval t := fun j hj =>
    dvd_trans (pow_dvd_pow 3 (le_min (by omega) (by omega) |> fun h => by omega)) (hH j)
  -- the value at `σ`
  have hFσ : (3 : ℤ) ^ (k + 2) ∣ F.eval σ := by
    obtain ⟨r, hr, hFx⟩ := eval_add_taylor_trunc F t (3 ^ δ * m) 4 (d := (3 : ℤ) ^ (M + 8)) hH4
    rw [hx, hFx]
    simp only [sum_range_succ, sum_range_zero, zero_add, hasseDeriv_zero, LinearMap.id_apply,
      hasseDeriv_one, pow_zero, mul_one, pow_one]
    refine dvd_add (dvd_add (dvd_add (dvd_add ?_ ?_) ?_) ?_) ?_
    · exact dvd_trans (pow_dvd_pow 3 hkb) hb
    · have := dvd_term_pow (m := m) (j := 1) ha rfl (show k + 2 ≤ a + δ * 1 by omega)
      simpa using this
    · exact dvd_term_pow (m := m) (j := 2) hP rfl (show k + 2 ≤ P + δ * 2 by omega)
    · exact dvd_term_pow (m := m) (j := 3) hH3 rfl (show k + 2 ≤ M + 6 + δ * 3 by omega)
    · rw [mul_comm]; exact dvd_term_pow (m := m) (j := 4) hr rfl (show k + 2 ≤ M + 8 + δ * 4 by omega)
  have hval : ValStepI e k (W.take (k + 1)) (W'.take (k + 1)) := by
    unfold ValStepI
    rw [htk, htk', ← hσdef]
    have h2 := eval_pairPolyS_take_dvd e (k := k + 1) (W := W) (W' := W') (by omega) (by omega) σ
    simp only [← hFdef] at h2
    have := dvd_sub hFσ h2
    simpa using this
  refine ⟨hval, fun hka => ⟨hval, ?_⟩⟩
  -- the slope at `σ`
  have hD : ∀ j, (hasseDeriv j F.derivative).eval t =
      ((j + 1).choose j : ℤ) * (hasseDeriv (j + 1) F).eval t := by
    intro j
    rw [← hasseDeriv_one, hasseDeriv_hasseDeriv_eval]
  have hD3 : ∀ j, 3 ≤ j → (3 : ℤ) ^ (M + 8) ∣ (hasseDeriv j F.derivative).eval t := by
    intro j hj
    rw [hD j]
    exact dvd_mul_of_dvd_right (hH4 (j + 1) (by omega)) _
  have hF'σ : (3 : ℤ) ^ (k + 4) ∣ F.derivative.eval σ := by
    obtain ⟨r, hr, hFx⟩ := eval_add_taylor_trunc F.derivative t (3 ^ δ * m) 3
      (d := (3 : ℤ) ^ (M + 8)) hD3
    rw [hx, hFx]
    simp only [sum_range_succ, sum_range_zero, zero_add, hasseDeriv_zero, LinearMap.id_apply,
      pow_zero, mul_one, pow_one]
    refine dvd_add (dvd_add (dvd_add ?_ ?_) ?_) ?_
    · exact dvd_trans (pow_dvd_pow 3 hka) ha
    · rw [hD 1]
      have := dvd_term_pow (m := m) (j := 1) (dvd_mul_of_dvd_right hP ((((1 + 1).choose 1 : ℕ)) : ℤ))
        rfl (show k + 4 ≤ P + δ * 1 by omega)
      simpa [mul_assoc] using this
    · rw [hD 2]
      have h3' : (3 : ℤ) ^ (M + 7) ∣ (((2 + 1).choose 2 : ℕ) : ℤ) * (hasseDeriv (2 + 1) F).eval t := by
        rw [pow_succ']
        exact mul_dvd_mul ⟨1, by norm_num [Nat.choose]⟩ hH3
      exact dvd_term_pow (m := m) (j := 2) h3' rfl (show k + 4 ≤ M + 7 + δ * 2 by omega)
    · rw [mul_comm]; exact dvd_term_pow (m := m) (j := 3) hr rfl (show k + 4 ≤ M + 8 + δ * 3 by omega)
  rw [htk, htk', ← hσdef]
  have h2 := deriv_pairPolyS_take_dvd e (k := k + 1) (W := W) (W' := W') (by omega) (by omega) σ
  simp only [← hFdef] at h2
  have := dvd_sub hF'σ h2
  simpa using this

end NormalNumbers.CollatzMirror.Sibling
