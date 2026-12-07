/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.ZoomRecStrata
import NormalNumbers.CollatzMirror.QuadAlpha

/-!
# The quadratic engine over an abstract Taylor shape (lane G, lap 39)

The lap-32 quadratic engine (`CritPrefix.lean`, `QuadEdge.lean`) reads the `v = 1` shape
`3^{2k} ∣ c_k`.  Here it is stated over the **zoom shape at shift `M`**
(`ShapeAt M F : ∀ k, 3^{M + min(2k, k+7)} ∣ c_k`) and the shifted quadratic stratum `ShiftQuad M`
(`3^{M+5} ∣ c_1`, `v_3 c_2 = M + 5`):

* `quadAt_derivTaylor`, `quadAt_localQuad_at`: the derivative is in Taylor form with slope
  valuation `M + 5`, and the polynomial is in local quadratic form (`α = M + 5`) at every point;
* `quadAt_term_le`: per pair, `3·diskCount ≤ 3^{M+5} + Σ_K 2·3^{⌊(K+M+5)/2⌋+1}·[CritEventM M K]`;
* `quadAt_steps`: a critical event at depth `K` passes the prefix steps `M + 3 ≤ k ≤ K − 2` of the
  lap-33 height-parametrized step `CritStepA ((M+9)/2)` (fresh-letter weight `≤ 5/9`,
  `critStepA_weight_le`).

**Application** (`recQuadBounded`): the node `RecQuadBounded` of the sub-recursion is proved.  A
sub-recursion pair at level `L` has the shape at `M = L + 1` (`rec_shape`), agrees on `L` letters
(weight `3^{−L}`) and passes the critical steps from `L + 4` on (`prefixMass_mix_le`), so the
quadratic stratum carries `≤ (729 + 486·(9/5)^5·27)·3^L`.
-/

namespace NormalNumbers.CollatzMirror.Sibling

open Finset Polynomial
open NormalNumbers.CollatzMirror.Ratio (wt wt_nonneg)

/-! ### The abstract shape -/

/-- The zoom Taylor shape at shift `M`. -/
def ShapeAt (M : ℕ) (F : ℤ[X]) : Prop := ∀ k, (3 : ℤ) ^ (M + min (2 * k) (k + 7)) ∣ F.coeff k

theorem shape_hasse_dvd {M : ℕ} {F : ℤ[X]} (hF : ShapeAt M F) (k : ℕ) (s : ℤ) :
    (3 : ℤ) ^ (M + min (2 * k) (k + 7)) ∣ (hasseDeriv k F).eval s := by
  refine C_dvd_eval ((C_dvd_iff_dvd_coeff _ _).2 fun n => ?_) s
  rw [hasseDeriv_coeff]
  exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow 3 (by omega)) (hF (n + k))) _

theorem shape_hasse_two_sub {M : ℕ} {F : ℤ[X]} (hF : ShapeAt M F) (s : ℤ) :
    (3 : ℤ) ^ (M + 6) ∣ (hasseDeriv 2 F).eval s - F.coeff 2 := by
  have : C ((3 : ℤ) ^ (M + 6)) ∣ hasseDeriv 2 F - C (F.coeff 2) := by
    refine (C_dvd_iff_dvd_coeff _ _).2 fun n => ?_
    rw [coeff_sub, hasseDeriv_coeff, coeff_C]
    rcases n with _ | n
    · simp
    · rw [if_neg (by omega), sub_zero]
      exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow 3 (by omega)) (hF (n + 1 + 2))) _
  have h := C_dvd_eval this s
  simpa using h

theorem unit_of_exact {M : ℕ} {c : ℤ} (h2 : (3 : ℤ) ^ (M + 5) ∣ c)
    (h6 : ¬ (3 : ℤ) ^ (M + 6) ∣ c) : ∃ v : ℤ, ¬ (3 : ℤ) ∣ v ∧ c = 3 ^ (M + 5) * v := by
  obtain ⟨v, hv⟩ := h2
  exact ⟨v, fun ⟨t, ht⟩ => h6 ⟨t, by rw [hv, ht]; ring⟩, hv⟩

/-- The derivative in Taylor form with slope valuation `M + 5`. -/
theorem quadAt_derivTaylor {M : ℕ} {F : ℤ[X]} (hF : ShapeAt M F)
    (h2 : (3 : ℤ) ^ (M + 5) ∣ F.coeff 2) (h6 : ¬ (3 : ℤ) ^ (M + 6) ∣ F.coeff 2) :
    ∃ v : ℤ, ∃ G' : ℤ[X], ¬ (3 : ℤ) ∣ 2 * v ∧ F.derivative =
      C (F.derivative.coeff 0) + C (2 * v) * 3 ^ (M + 5) * X + 3 ^ (M + 5 + 1) * (X ^ 2 * G') := by
  obtain ⟨v, hv3, hv⟩ := unit_of_exact h2 h6
  have hd1 : F.derivative.coeff 1 = (2 * v) * 3 ^ (M + 5) := by
    rw [coeff_derivative, show (1 + 1 : ℕ) = 2 from rfl, hv]; push_cast; ring
  have hdk : ∀ k, 2 ≤ k → (3 : ℤ) ^ (M + 5 + 1) ∣ F.derivative.coeff k := by
    intro k hk
    rw [coeff_derivative]
    exact dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow 3 (by omega)) (hF (k + 1))) _
  obtain ⟨G', hG'⟩ := taylorForm_of_coeff hd1 hdk
  have h2v : ¬ (3 : ℤ) ∣ 2 * v := by
    intro h; rcases (Int.prime_three.dvd_mul).1 h with h | h
    · norm_num at h
    · exact hv3 h
  exact ⟨v, G', h2v, hG'⟩

/-- The local quadratic form (`α = M + 5`) at every point. -/
theorem quadAt_localQuad_at {M : ℕ} {F : ℤ[X]} (hF : ShapeAt M F)
    (h2 : (3 : ℤ) ^ (M + 5) ∣ F.coeff 2) (h6 : ¬ (3 : ℤ) ^ (M + 6) ∣ F.coeff 2) (s₀ : ℤ) :
    ∃ u : ℤ, ∃ G : ℤ[X], ¬ (3 : ℤ) ∣ u ∧
      LocalQuad F (F.eval s₀) (F.derivative.eval s₀) u s₀ (M + 5) G := by
  obtain ⟨v, hv3, hv⟩ := unit_of_exact h2 h6
  obtain ⟨m, hm⟩ := shape_hasse_two_sub hF s₀
  have h2' : (hasseDeriv 2 F).eval s₀ = 3 ^ (M + 5) * (v + 3 * m) := by
    linear_combination hm + hv
  obtain ⟨G, hG⟩ := localQuad_of_taylor F s₀ h2' fun k hk =>
    dvd_trans (pow_dvd_pow 3 (by omega)) (shape_hasse_dvd hF k s₀)
  exact ⟨v + 3 * m, G, three_not_dvd_unit_add hv3, hG⟩

/-! ### Per pair -/

/-- The critical event at shift `M` and depth `K`. -/
def CritEventM (M e K : ℕ) (w w' : List ℕ) : Prop :=
  ∃ s₀ : ℤ, (3 : ℤ) ^ (K + (M + 5)) ∣ (pairPolyS e w w').derivative.eval s₀ ∧
    (3 : ℤ) ^ K ∣ (pairPolyS e w w').eval s₀

open Classical in
/-- **Per-pair bound in the shifted quadratic stratum.** -/
theorem quadAt_term_le {M e n : ℕ} {w w' : List ℕ} (hF : ShapeAt M (pairPolyS e w w'))
    (hq : ShiftQuad M e w w') :
    (3 : ℝ) ^ (n + 1) * diskCount e n w w' / 3 ^ n ≤
      3 ^ (M + 5) + ∑ K ∈ range (n + 2), 2 * (3 : ℝ) ^ ((K + (M + 5)) / 2 + 1) *
        (if CritEventM M e K w w' then 1 else 0) := by
  have hsum0 : (0 : ℝ) ≤ ∑ K ∈ range (n + 2), 2 * (3 : ℝ) ^ ((K + (M + 5)) / 2 + 1) *
      (if CritEventM M e K w w' then 1 else 0) :=
    sum_nonneg fun K _ => by split_ifs <;> positivity
  have hterm : ∀ K ∈ range (n + 2), CritEventM M e K w w' →
      2 * (3 : ℝ) ^ ((K + (M + 5)) / 2 + 1) ≤ ∑ K ∈ range (n + 2),
        2 * (3 : ℝ) ^ ((K + (M + 5)) / 2 + 1) * (if CritEventM M e K w w' then 1 else 0) := by
    intro K hK hev
    have := single_le_sum (f := fun K => 2 * (3 : ℝ) ^ ((K + (M + 5)) / 2 + 1) *
      (if CritEventM M e K w w' then 1 else 0)) (fun K _ => by split_ifs <;> positivity) hK
    simpa [hev] using this
  have h3n : (0 : ℝ) < 3 ^ n := by positivity
  have hval : (3 : ℝ) ^ (n + 1) * diskCount e n w w' / 3 ^ n = 3 * diskCount e n w w' := by
    field_simp; ring
  rw [hval]
  have hpos5 : (0 : ℝ) < 3 ^ (M + 5) := by positivity
  rcases Nat.lt_or_ge n (M + 5) with hn | hn
  · have hc : (diskCount e n w w' : ℝ) ≤ 3 ^ (M + 4) := by
      have := diskCount_le_pow e n w w'
      have h81 : 3 ^ n ≤ 3 ^ (M + 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast this.trans h81
    have : (3 : ℝ) * 3 ^ (M + 4) = 3 ^ (M + 5) := by ring
    linarith
  obtain ⟨v, G', h2v, hG'⟩ := quadAt_derivTaylor hF hq.2.1 hq.2.2
  have hc0 : (3 : ℤ) ^ (M + 5) ∣ (pairPolyS e w w').derivative.coeff 0 := by
    rw [coeff_derivative]; simpa using hq.1
  obtain ⟨s₀, hs₀⟩ := exists_root_of_taylor hG' h2v hc0 (n + 1)
  obtain ⟨u, G, hu, hLQ⟩ := quadAt_localQuad_at hF hq.2.1 hq.2.2 s₀
  have hl1 : (3 : ℤ) ^ (n + 1) ∣ (pairPolyS e w w').derivative.eval s₀ :=
    dvd_trans (pow_dvd_pow 3 (by omega)) hs₀
  rw [diskCount_eq_card_pairPolyS]
  by_cases hV : (3 : ℤ) ^ (n + 1) ∣ (pairPolyS e w w').eval s₀
  · have hc := card_roots_le_of_critical_deep hLQ hu (L := n + 1) (j := (n + 2 - (M + 5)) / 2)
      (by omega) (by omega) hV hl1 n
    have hev : CritEventM M e (n + 1) w w' :=
      ⟨s₀, dvd_trans (pow_dvd_pow 3 (by omega)) hs₀, hV⟩
    have hT := hterm (n + 1) (mem_range.2 (by omega)) hev
    have h1 : (((range (3 ^ n)).filter (fun s : ℕ => (3 : ℤ) ^ (n + 1) ∣
        (pairPolyS e w w').eval (s : ℤ))).card : ℝ) ≤ (3 : ℝ) ^ (n - (n + 2 - (M + 5)) / 2) := by
      exact_mod_cast hc
    have h2 : (3 : ℝ) * 3 ^ (n - (n + 2 - (M + 5)) / 2) ≤
        2 * (3 : ℝ) ^ ((n + 1 + (M + 5)) / 2 + 1) := by
      rw [← pow_succ']
      have : (3 : ℝ) ^ (n - (n + 2 - (M + 5)) / 2 + 1) ≤ (3 : ℝ) ^ ((n + 1 + (M + 5)) / 2 + 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [pow_pos (by norm_num : (0 : ℝ) < 3) ((n + 1 + (M + 5)) / 2 + 1)]
    linarith
  · obtain ⟨K', hK'n, hK'1, hK'2⟩ := exists_exact_val _ n hV
    rcases Nat.lt_or_ge K' (M + 5) with h5 | h5
    · rw [card_roots_eq_zero_of_critical hLQ hu (by omega) hK'1 hK'2 hl1 (Or.inl h5) n]
      push_cast; linarith
    obtain ⟨m, hm | hm⟩ : ∃ m, K' = M + 5 + 2 * m ∨ K' = M + 5 + 2 * m + 1 :=
      ⟨(K' - (M + 5)) / 2, by omega⟩
    · subst hm
      have hc := card_roots_le_of_critical hLQ hu (L := n + 1) (m := m) (by omega) hK'1 hK'2 hl1 n
      have hev : CritEventM M e (M + 5 + 2 * m) w w' :=
        ⟨s₀, dvd_trans (pow_dvd_pow 3 (by omega)) hs₀, hK'1⟩
      have hT := hterm (M + 5 + 2 * m) (mem_range.2 (by omega)) hev
      rw [show n - (n + 1 - (M + 5) - m) = M + 4 + m by omega] at hc
      have h1 : (((range (3 ^ n)).filter (fun s : ℕ => (3 : ℤ) ^ (n + 1) ∣
          (pairPolyS e w w').eval (s : ℤ))).card : ℝ) ≤ 2 * (3 : ℝ) ^ (M + 4 + m) := by
        exact_mod_cast hc
      have h2 : (3 : ℝ) * (2 * 3 ^ (M + 4 + m)) ≤
          2 * (3 : ℝ) ^ ((M + 5 + 2 * m + (M + 5)) / 2 + 1) := by
        rw [show (M + 5 + 2 * m + (M + 5)) / 2 + 1 = (M + 4 + m) + 2 by omega,
          pow_add _ (M + 4 + m) 2]
        have : (0 : ℝ) < 3 ^ (M + 4 + m) := by positivity
        nlinarith
      linarith
    · rw [card_roots_eq_zero_of_critical hLQ hu (by omega) hK'1 hK'2 hl1
        (Or.inr ⟨m, by omega⟩) n]
      push_cast; linarith

/-! ### The prefix steps -/

/-- **Digit determination at shift `M`.**  A pair with the shape at `M`, in `ShiftQuad M`, with an
approximate critical point `s₀` (`3^{K+M+5} ∣ F'(s₀)`, `3^K ∣ F(s₀)`, `K ≤ n + 1`) passes the steps
`CritStepA ((M+9)/2)` at `M + 3 ≤ k < K − 1`. -/
theorem quadAt_steps {M e n K : ℕ} {W W' : List ℕ} (hW : W.length = n) (hW' : W'.length = n)
    (hK : K ≤ n + 1) (hF : ShapeAt M (pairPolyS e W W')) (hq : ShiftQuad M e W W') {s₀ : ℤ}
    (h1 : (3 : ℤ) ^ (K + (M + 5)) ∣ (pairPolyS e W W').derivative.eval s₀)
    (h0 : (3 : ℤ) ^ K ∣ (pairPolyS e W W').eval s₀) :
    ∀ k, M + 3 ≤ k → k < K - 1 →
      CritStepA ((M + 9) / 2) e k (W.take (k + 1)) (W'.take (k + 1)) := by
  intro k hkM hkK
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
  set σ := critPtA ((M + 9) / 2) e k (W.take k) (W'.take k) with hσdef
  set β := (M + 9) / 2 + k / 2 with hβ
  have hjk : β ≤ k + 3 := by omega
  have hjK : β ≤ K + (M + 5) := by omega
  have hs₀F : (3 : ℤ) ^ β ∣ F.derivative.eval s₀ := dvd_trans (pow_dvd_pow 3 hjK) h1
  have hex : (3 : ℤ) ^ β ∣ Fk.derivative.eval s₀ := by
    have := dvd_sub hs₀F (dvd_trans (pow_dvd_pow 3 hjk) (hD s₀))
    simpa using this
  have hσk : (3 : ℤ) ^ β ∣ Fk.derivative.eval σ := critPtA_spec ⟨s₀, hex⟩
  have hσF : (3 : ℤ) ^ β ∣ F.derivative.eval σ := by
    have := dvd_add hσk (dvd_trans (pow_dvd_pow 3 hjk) (hD σ))
    simpa using this
  obtain ⟨v, G', h2v, hG'⟩ := quadAt_derivTaylor hF hq.2.1 hq.2.2
  have hclose : (3 : ℤ) ^ (β - (M + 5)) ∣ σ - s₀ :=
    dvd_sub_of_taylor_roots hG' h2v (by omega) hσF hs₀F
  obtain ⟨m, hm⟩ := hclose
  obtain ⟨u, G, -, hLQ⟩ := quadAt_localQuad_at hF hq.2.1 hq.2.2 s₀
  have hFσ : (3 : ℤ) ^ (k + 2) ∣ F.eval σ := by
    rw [hLQ σ, hm]
    refine dvd_add (dvd_add (dvd_add ?_ ?_) ?_) ?_
    · exact dvd_trans (pow_dvd_pow 3 hk2) h0
    · exact dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow 3 (by omega)) h1) _
    · exact dvd_trans (pow_dvd_pow 3 (show k + 2 ≤ M + 5 + 2 * (β - (M + 5)) by omega))
        ⟨u * m ^ 2, by ring⟩
    · exact dvd_trans (pow_dvd_pow 3 (show k + 2 ≤ M + 5 + 1 + 3 * (β - (M + 5)) by omega))
        ⟨m ^ 3 * G.eval σ, by ring⟩
  have hT3 := pairPolyS_snoc_dvd e (u := W.take k) (u' := W'.take k) (hpl.trans hpl'.symm)
    (W[k]'(by omega)) (W'[k]'(by omega)) σ
  rw [hpl] at hT3
  have hT1σ := hT1 σ
  rw [hl, hl'] at hT1σ
  unfold CritStepA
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

/-! ### The sub-recursion's quadratic stratum -/

open Classical in
/-- **The critical tail of the sub-recursion's quadratic stratum**: agreement on `L` letters, then
the critical steps from `L + 4` on. -/
theorem recQuadCritMass_le (e : ℕ) {n K L : ℕ} (he : 3 ^ (L + 2) ∣ e) (hK : K ≤ n + 1)
    (hLn : L < n) :
    (∑' p : (Fin n → ℕ) × (Fin n → ℕ), wt p.1 * wt p.2 *
      (if RecQuad L e (List.ofFn p.1) (List.ofFn p.2) ∧
          CritEventM (L + 1) e K (List.ofFn p.1) (List.ofFn p.2) then (1 : ℝ) else 0)) ≤
      (1 / 3) ^ L * (5 / 9) ^ (K - (L + 5)) := by
  set m := max (K - 1) L with hm
  have hmass := prefixMass_mix_le L (L + 4) (by omega) (CritStepA ((L + 1 + 9) / 2) e)
    (ρ := 5 / 9) (by norm_num) (fun k _ l l' hl hl' => critStepA_weight_le _ e k l l' hl hl')
    n m (by omega) (by omega)
  have hpw : (5 / 9 : ℝ) ^ (m - (L + 4)) ≤ (5 / 9) ^ (K - (L + 5)) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  refine le_trans ?_ (hmass.trans (mul_le_mul_of_nonneg_left hpw (by positivity)))
  unfold prefixMass
  refine Summable.tsum_le_tsum (fun p => ?_) (summable_wt_ite 1 (by norm_num) _)
    (summable_wt_ite 1 (by norm_num) _)
  have hw := mul_nonneg (wt_nonneg p.1) (wt_nonneg p.2)
  split_ifs with hE hP
  · exact le_rfl
  · obtain ⟨⟨hz, hq⟩, s₀, h1, h0⟩ := hE
    obtain ⟨hgen, -⟩ := rec_shape_of_zoomRec (n := n) he (by simp) (by simp) hz
    exact absurd (mixEv_of hz.1.1 fun k hk1 hk2 =>
      quadAt_steps (M := L + 1) (by simp) (by simp) hK hgen hq h1 h0 k (by omega) (by omega)) hP
  · simpa using hw
  · exact le_rfl

open Classical in
/-- **The sub-recursion's shift-`(L+1)` quadratic stratum carries `O(3^L)`**, for every gap with
`3^{L+2} ∣ e` and every depth. -/
@[blueprint (title := "Zoom sub-recursion: its shift-(L+1) quadratic stratum carries at most (729 + 486 (9/5)^5 27) 3^L")]
theorem diskCollOf_recQuad_le {e L : ℕ} (he : 3 ^ (L + 2) ∣ e) (n : ℕ) :
    diskCollOf (RecQuad L) e n ≤ (729 + 486 * (9 / 5) ^ 5 * 27) * 3 ^ L := by
  have hC0 : (0 : ℝ) ≤ (729 + 486 * (9 / 5) ^ 5 * 27) * 3 ^ L := by positivity
  rcases le_or_gt n L with hnL | hLn
  · unfold diskCollOf
    rw [tsum_congr fun p => by
      rw [if_neg (fun h => by
        have := (zoomLevel_decomp (n := n) (by simp) (by simp) h.1.1).1; omega), mul_zero],
      tsum_zero]
    exact hC0
  set ind : ℕ → (Fin n → ℕ) × (Fin n → ℕ) → ℝ := fun K p => wt p.1 * wt p.2 *
    (if RecQuad L e (List.ofFn p.1) (List.ofFn p.2) ∧
      CritEventM (L + 1) e K (List.ofFn p.1) (List.ofFn p.2) then (1 : ℝ) else 0) with hind
  set agr : (Fin n → ℕ) × (Fin n → ℕ) → ℝ := fun p => wt p.1 * wt p.2 *
    (if PrefixEv AgreeStep 0 L (List.ofFn p.1) (List.ofFn p.2) then (1 : ℝ) else 0) with hagr
  have hind0 : ∀ K p, 0 ≤ ind K p := fun K p => by
    simp only [hind]; have := wt_nonneg p.1; have := wt_nonneg p.2; split_ifs <;> positivity
  have hindle : ∀ K p, ind K p ≤ wt p.1 * wt p.2 := fun K p => by
    simp only [hind]; have := wt_nonneg p.1; have := wt_nonneg p.2
    split_ifs <;> nlinarith
  have hsind : ∀ K, Summable (ind K) := fun K =>
    Summable.of_nonneg_of_le (hind0 K) (hindle K) (hasSum_wt_prod n).summable
  have hagr0 : ∀ p, 0 ≤ agr p := fun p => by
    simp only [hagr]; have := wt_nonneg p.1; have := wt_nonneg p.2; split_ifs <;> positivity
  have hsagr : Summable agr := summable_wt_ite 1 (by norm_num) _
  have hpt : ∀ p : (Fin n → ℕ) × (Fin n → ℕ), wt p.1 * wt p.2 *
      (if RecQuad L e (List.ofFn p.1) (List.ofFn p.2) then
        (3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) / 3 ^ n else 0) ≤
      3 ^ (L + 6) * agr p +
        ∑ K ∈ range (n + 2), 2 * (3 : ℝ) ^ ((K + (L + 1 + 5)) / 2 + 1) * ind K p := by
    intro p
    have hw : 0 ≤ wt p.1 * wt p.2 := mul_nonneg (wt_nonneg _) (wt_nonneg _)
    have hs0 : 0 ≤ ∑ K ∈ range (n + 2), 2 * (3 : ℝ) ^ ((K + (L + 1 + 5)) / 2 + 1) * ind K p :=
      sum_nonneg fun K _ => mul_nonneg (by positivity) (hind0 K p)
    by_cases hq : RecQuad L e (List.ofFn p.1) (List.ofFn p.2)
    · rw [if_pos hq]
      obtain ⟨hgen, -⟩ := rec_shape_of_zoomRec (n := n) he (by simp) (by simp) hq.1
      have hb := quadAt_term_le (n := n) (M := L + 1) hgen hq.2
      have hag : agr p = wt p.1 * wt p.2 := by
        simp only [hagr]; rw [if_pos (prefixEv_of_take_eq le_rfl hq.1.1.1), mul_one]
      have heq : ∑ K ∈ range (n + 2), 2 * (3 : ℝ) ^ ((K + (L + 1 + 5)) / 2 + 1) * ind K p =
          wt p.1 * wt p.2 * ∑ K ∈ range (n + 2), 2 * (3 : ℝ) ^ ((K + (L + 1 + 5)) / 2 + 1) *
            (if CritEventM (L + 1) e K (List.ofFn p.1) (List.ofFn p.2) then 1 else 0) := by
        rw [mul_sum]
        refine sum_congr rfl fun K _ => ?_
        simp only [hind]
        by_cases hE : CritEventM (L + 1) e K (List.ofFn p.1) (List.ofFn p.2)
        · rw [if_pos hE, if_pos ⟨hq, hE⟩]; ring
        · rw [if_neg hE, if_neg (fun h => hE h.2)]; ring
      rw [heq, hag, show L + 6 = L + 1 + 5 by ring]
      calc _ ≤ wt p.1 * wt p.2 * (3 ^ (L + 1 + 5) + ∑ K ∈ range (n + 2),
            2 * (3 : ℝ) ^ ((K + (L + 1 + 5)) / 2 + 1) *
              (if CritEventM (L + 1) e K (List.ofFn p.1) (List.ofFn p.2) then 1 else 0)) :=
            mul_le_mul_of_nonneg_left hb hw
        _ = _ := by ring
    · rw [if_neg hq, mul_zero]
      have := hagr0 p
      positivity
  have hsR : Summable (fun p : (Fin n → ℕ) × (Fin n → ℕ) => 3 ^ (L + 6) * agr p +
      ∑ K ∈ range (n + 2), 2 * (3 : ℝ) ^ ((K + (L + 1 + 5)) / 2 + 1) * ind K p) :=
    (hsagr.mul_left _).add (summable_sum fun K _ => (hsind K).mul_left _)
  have hagrM : ∑' p, agr p ≤ (1 / 3) ^ L := by
    have := prefixMass_le AgreeStep 0 (by norm_num)
      (fun k _ l l' hl hl' => agreeStep_weight k l l' hl hl') n L hLn.le
    rw [Nat.sub_zero] at this
    exact this
  have hK : ∀ K ∈ range (n + 2), 2 * (3 : ℝ) ^ ((K + (L + 1 + 5)) / 2 + 1) * ∑' p, ind K p ≤
      486 * (9 / 5) ^ 5 * 3 ^ L * (75 / 81 : ℝ) ^ (K / 2) := by
    intro K hK
    have hKn : K ≤ n + 1 := by have := mem_range.1 hK; omega
    have hk : ∑' p, ind K p ≤ (1 / 3) ^ L * (5 / 9) ^ (K - (L + 5)) :=
      recQuadCritMass_le e he hKn hLn
    have hk0 : 0 ≤ ∑' p, ind K p := tsum_nonneg (hind0 K)
    have hA : (3 : ℝ) ^ ((K + (L + 1 + 5)) / 2 + 1) ≤ 243 * 3 ^ L * 3 ^ (K / 2) := by
      calc (3 : ℝ) ^ ((K + (L + 1 + 5)) / 2 + 1) ≤ 3 ^ (K / 2 + L + 5) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
        _ = 243 * 3 ^ L * 3 ^ (K / 2) := by rw [pow_add, pow_add]; ring
    have hB := five_ninths_pow_sub_le (L + 5) K
    have hCL : (9 / 5 : ℝ) ^ L ≤ 3 ^ L := pow_le_pow_left₀ (by norm_num) (by norm_num) L
    have h13 : (3 : ℝ) ^ L * (1 / 3) ^ L = 1 := by rw [← mul_pow]; norm_num
    have h75 : (75 / 81 : ℝ) ^ (K / 2) = 3 ^ (K / 2) * (25 / 81) ^ (K / 2) := by
      rw [← mul_pow]; norm_num
    have hm : (1 / 3 : ℝ) ^ L * (5 / 9) ^ (K - (L + 5)) ≤
        (1 / 3) ^ L * ((9 / 5) ^ (L + 5) * (25 / 81) ^ (K / 2)) :=
      mul_le_mul_of_nonneg_left hB (by positivity)
    calc 2 * (3 : ℝ) ^ ((K + (L + 1 + 5)) / 2 + 1) * ∑' p, ind K p
        ≤ 2 * (243 * 3 ^ L * 3 ^ (K / 2)) *
            ((1 / 3) ^ L * ((9 / 5) ^ (L + 5) * (25 / 81) ^ (K / 2))) :=
          mul_le_mul (by linarith) (hk.trans hm) hk0 (by positivity)
      _ = 486 * (9 / 5) ^ 5 * (9 / 5) ^ L * (75 / 81 : ℝ) ^ (K / 2) := by
          rw [h75]
          linear_combination (486 * (9 / 5 : ℝ) ^ 5 * (9 / 5) ^ L * 3 ^ (K / 2) *
            (25 / 81) ^ (K / 2)) * h13
      _ ≤ 486 * (9 / 5) ^ 5 * 3 ^ L * (75 / 81 : ℝ) ^ (K / 2) := by
          have : (0 : ℝ) ≤ (75 / 81 : ℝ) ^ (K / 2) := by positivity
          have h5 : (0 : ℝ) ≤ 486 * (9 / 5) ^ 5 := by positivity
          have := mul_le_mul_of_nonneg_left hCL h5
          nlinarith
  unfold diskCollOf
  calc _ ≤ ∑' p : (Fin n → ℕ) × (Fin n → ℕ), (3 ^ (L + 6) * agr p +
        ∑ K ∈ range (n + 2), 2 * (3 : ℝ) ^ ((K + (L + 1 + 5)) / 2 + 1) * ind K p) :=
        Summable.tsum_le_tsum hpt (summable_stratum_term (RecQuad L e) e n) hsR
    _ = 3 ^ (L + 6) * ∑' p, agr p +
        ∑ K ∈ range (n + 2), 2 * (3 : ℝ) ^ ((K + (L + 1 + 5)) / 2 + 1) * ∑' p, ind K p := by
        rw [Summable.tsum_add (hsagr.mul_left _) (summable_sum fun K _ => (hsind K).mul_left _),
          tsum_mul_left, Summable.tsum_finsetSum fun K _ => (hsind K).mul_left _]
        congr 1
        exact sum_congr rfl fun K _ => tsum_mul_left
    _ ≤ 3 ^ (L + 6) * (1 / 3) ^ L +
        ∑ K ∈ range (n + 2), 486 * (9 / 5) ^ 5 * 3 ^ L * (75 / 81 : ℝ) ^ (K / 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hagrM (by positivity)) (sum_le_sum hK)
    _ ≤ (729 + 486 * (9 / 5) ^ 5 * 27) * 3 ^ L := by
        rw [← mul_sum]
        have hs := sum_range_pow_half_le (x := 75 / 81) (by norm_num) (by norm_num) (n + 2)
        have h27 : (2 : ℝ) / (1 - 75 / 81) = 27 := by norm_num
        rw [h27] at hs
        have h1 : (3 : ℝ) ^ (L + 6) * (1 / 3) ^ L = 729 := by
          rw [pow_add, mul_comm, ← mul_assoc, ← mul_pow]; norm_num
        have h3L : (1 : ℝ) ≤ 3 ^ L := one_le_pow₀ (by norm_num)
        have hc : (0 : ℝ) ≤ 486 * (9 / 5) ^ 5 * 3 ^ L := by positivity
        have := mul_le_mul_of_nonneg_left hs hc
        nlinarith

/-- **`RecQuadBounded` holds** (lap 39): the sub-recursion's quadratic stratum is bounded by the
shift-abstract quadratic engine. -/
@[blueprint (title := "Zoom sub-recursion: the node RecQuadBounded holds (shift-abstract quadratic engine)")]
theorem recQuadBounded : RecQuadBounded :=
  ⟨729 + 486 * (9 / 5) ^ 5 * 27, fun e n L _ hL =>
    diskCollOf_recQuad_le ((pow_dvd_pow 3 hL).trans (Nat.ordProj_dvd e 3)) n⟩

/-- **Corollary (lap 39): objective B from `Cubic7Bounded`, the tied-level cancel class and the
sub-recursion's shift-`(L+1)` deep stratum.** -/
@[blueprint (title := "Objective B: DiskMeanBounded follows from Cubic7Bounded, the tied-level cancel-class bound and the sub-recursion's shifted deep stratum")]
theorem diskMeanBounded_of_cubic7_cancel_recDeep (hc : Cubic7Bounded) (ht : ZoomCancelBounded)
    (hd : RecDeepBounded) : DiskMeanBounded :=
  diskMeanBounded_of_cubic7_cancel_recQuadDeep hc ht recQuadBounded hd

end NormalNumbers.CollatzMirror.Sibling
