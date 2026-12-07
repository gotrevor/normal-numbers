/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.DeepQuad

/-!
# Quadratic-type Newton strata at height `α ∈ {6, 7}` (lane G, lap 33)

`QuadA α`: `3^α ∣ c_1`, `v_3(c_2) = α`, `3^α ∣ c_3` (the higher coefficients are automatically
divisible by `3^8 ⊇ 3^{α+1}`).  This is `DeepQuad` with the height as a parameter; `α = 7` is the
stratum carrying most of the very deep mass at `v_3(e) ≥ 2` (probe `vdeep.py`, `e = 27`:
`(v_3 c_3, v_3 c_2) = (8, 7)`).

**Theorem** (`diskCollQuadA_le`): for `6 ≤ α ≤ 7` the disk collision count restricted to `QuadA α`
is at most `3^9 + 486·(9/5)^8·27`, for every gap and depth.

Same proof as `DeepQuad.lean`: local cubic form at any point (`quadA_localCub_at`), far/near root
split (`card_roots_le_localCub`), per-pair bound `quadA_term_le`, and the prefix filter with steps
`2α − 7 ≤ k ≤ K − 2` (`critEventA_prefixEv`), mass `≤ (5/9)^{K−1−(2α−7)}` (`quadACritMass_le`).
-/

namespace NormalNumbers.CollatzMirror.Sibling

open Finset Polynomial
open NormalNumbers.CollatzMirror.Ratio (wt wt_nonneg)

/-- Quadratic-type stratum at height `α`. -/
def QuadA (α e : ℕ) (w w' : List ℕ) : Prop :=
  (3 : ℤ) ^ α ∣ (pairPolyS e w w').coeff 1 ∧ (3 : ℤ) ^ α ∣ (pairPolyS e w w').coeff 2 ∧
    ¬ (3 : ℤ) ^ (α + 1) ∣ (pairPolyS e w w').coeff 2 ∧ (3 : ℤ) ^ α ∣ (pairPolyS e w w').coeff 3

/-- `F^{[2]}(s) ≡ c_2 mod 3^{α+1}` when `3^α ∣ c_3`, `α ≤ 7`. -/
theorem hasseDeriv_two_pairPolyS_sub_of {α e : ℕ} (hα : α ≤ 7) (w w' : List ℕ)
    (h3 : (3 : ℤ) ^ α ∣ (pairPolyS e w w').coeff 3) (s : ℤ) :
    (3 : ℤ) ^ (α + 1) ∣ (hasseDeriv 2 (pairPolyS e w w')).eval s - (pairPolyS e w w').coeff 2 := by
  have : C ((3 : ℤ) ^ (α + 1)) ∣
      hasseDeriv 2 (pairPolyS e w w') - C ((pairPolyS e w w').coeff 2) := by
    refine (C_dvd_iff_dvd_coeff _ _).2 fun n => ?_
    rw [coeff_sub, hasseDeriv_coeff, coeff_C]
    rcases n with _ | n
    · simp
    · rw [if_neg (by omega), sub_zero]
      rcases n with _ | n
      · have h1 : (3 : ℤ) ∣ (((0 + 1 + 2).choose 2 : ℕ) : ℤ) := ⟨1, by decide⟩
        have h2 : (3 : ℤ) ^ α ∣ (pairPolyS e w w').coeff (0 + 1 + 2) := h3
        have := mul_dvd_mul h1 h2
        rwa [← pow_succ'] at this
      · exact dvd_mul_of_dvd_right
          (dvd_trans (pow_dvd_pow 3 (by omega))
            (three_pow_dvd_coeff_pairPolyS e (n + 1 + 1 + 2) w w')) _
  have h := C_dvd_eval this s
  simpa using h

/-- `3^α ∣ F^{[3]}(s)` when `3^α ∣ c_3`, `α ≤ 8`. -/
theorem hasseDeriv_three_dvd_of {α e : ℕ} (hα : α ≤ 8) (w w' : List ℕ)
    (h3 : (3 : ℤ) ^ α ∣ (pairPolyS e w w').coeff 3) (s : ℤ) :
    (3 : ℤ) ^ α ∣ (hasseDeriv 3 (pairPolyS e w w')).eval s := by
  refine C_dvd_eval ((C_dvd_iff_dvd_coeff _ _).2 fun n => ?_) s
  rw [hasseDeriv_coeff]
  rcases n with _ | n
  · exact dvd_mul_of_dvd_right (by simpa using h3) _
  · exact dvd_mul_of_dvd_right
      (dvd_trans (pow_dvd_pow 3 (by omega)) (three_pow_dvd_coeff_pairPolyS e (n + 1 + 3) w w')) _

theorem quadA_unit {α e : ℕ} {w w' : List ℕ} (hq : QuadA α e w w') :
    ∃ v : ℤ, ¬ (3 : ℤ) ∣ v ∧ (pairPolyS e w w').coeff 2 = 3 ^ α * v := by
  obtain ⟨_, ⟨v, hv⟩, h7, _⟩ := hq
  refine ⟨v, fun ⟨t, ht⟩ => h7 ⟨t, by rw [hv, ht]; ring⟩, hv⟩

/-- The derivative in Taylor form with slope valuation `α`. -/
theorem quadA_derivTaylor {α e : ℕ} (hα : α ≤ 7) {w w' : List ℕ} (hq : QuadA α e w w') :
    ∃ v : ℤ, ∃ G' : ℤ[X], ¬ (3 : ℤ) ∣ 2 * v ∧ (pairPolyS e w w').derivative =
      C ((pairPolyS e w w').derivative.coeff 0) + C (2 * v) * 3 ^ α * X +
        3 ^ (α + 1) * (X ^ 2 * G') := by
  obtain ⟨v, hv3, hv⟩ := quadA_unit hq
  have hd1 : (pairPolyS e w w').derivative.coeff 1 = (2 * v) * 3 ^ α := by
    rw [coeff_derivative, show (1 + 1 : ℕ) = 2 from rfl, hv]; push_cast; ring
  have hdk : ∀ k, 2 ≤ k → (3 : ℤ) ^ (α + 1) ∣ (pairPolyS e w w').derivative.coeff k := by
    intro k hk
    rw [coeff_derivative]
    rcases Nat.lt_or_ge k 3 with h | h
    · obtain rfl : k = 2 := by omega
      have h6 : (3 : ℤ) ^ α ∣ (pairPolyS e w w').coeff (2 + 1) := hq.2.2.2
      rw [show (((2 : ℕ) : ℤ) + 1) = 3 by norm_num, pow_succ]
      exact mul_dvd_mul h6 (dvd_refl 3)
    · exact dvd_mul_of_dvd_left
        (dvd_trans (pow_dvd_pow 3 (by omega)) (three_pow_dvd_coeff_pairPolyS e (k + 1) w w')) _
  obtain ⟨G', hG'⟩ := taylorForm_of_coeff hd1 hdk
  have h2v : ¬ (3 : ℤ) ∣ 2 * v := by
    intro h; rcases (Int.prime_three.dvd_mul).1 h with h | h
    · norm_num at h
    · exact hv3 h
  exact ⟨v, G', h2v, hG'⟩

/-- **Local cubic form at every point of the disk** (height `α`). -/
theorem quadA_localCub_at {α e : ℕ} (hα : α ≤ 7) {w w' : List ℕ} (hq : QuadA α e w w') (s₀ : ℤ) :
    ∃ u w₃ : ℤ, ∃ H : ℤ[X], ¬ (3 : ℤ) ∣ u ∧
      LocalCub (pairPolyS e w w') ((pairPolyS e w w').eval s₀)
        ((pairPolyS e w w').derivative.eval s₀) u w₃ s₀ α H := by
  obtain ⟨v, hv3, hv⟩ := quadA_unit hq
  obtain ⟨m, hm⟩ := hasseDeriv_two_pairPolyS_sub_of hα w w' hq.2.2.2 s₀
  have h2 : (hasseDeriv 2 (pairPolyS e w w')).eval s₀ = 3 ^ α * (v + 3 * m) := by
    rw [pow_succ] at hm
    linear_combination hm + hv
  obtain ⟨w₃, hw₃⟩ := hasseDeriv_three_dvd_of (by omega) w w' hq.2.2.2 s₀
  obtain ⟨H, hH⟩ := localCub_of_taylor (pairPolyS e w w') s₀ h2 hw₃ fun k hk =>
    dvd_trans (pow_dvd_pow 3 (by omega)) (hasseDeriv_pairPolyS_dvd e k w w' s₀)
  exact ⟨v + 3 * m, w₃, H, three_not_dvd_unit_add hv3, hH⟩

/-! ### Per pair -/

/-- The critical event at height `α` and depth `K`. -/
def CritEventA (α e K : ℕ) (w w' : List ℕ) : Prop :=
  ∃ s₀ : ℤ, (3 : ℤ) ^ (K + α) ∣ (pairPolyS e w w').derivative.eval s₀ ∧
    (3 : ℤ) ^ K ∣ (pairPolyS e w w').eval s₀

open Classical in
/-- **Per-pair bound in the stratum `QuadA α`.** -/
theorem quadA_term_le {α e n : ℕ} (hα6 : 6 ≤ α) (hα : α ≤ 7) {w w' : List ℕ}
    (hq : QuadA α e w w') :
    (3 : ℝ) ^ (n + 1) * diskCount e n w w' / 3 ^ n ≤
      3 ^ (α + 2) + ∑ K ∈ range (n + 2), 2 * (3 : ℝ) ^ ((K + α) / 2 + 1) *
        (if CritEventA α e K w w' then 1 else 0) := by
  have hsum0 : (0 : ℝ) ≤ ∑ K ∈ range (n + 2), 2 * (3 : ℝ) ^ ((K + α) / 2 + 1) *
      (if CritEventA α e K w w' then 1 else 0) :=
    sum_nonneg fun K _ => by split_ifs <;> positivity
  have hterm : ∀ K ∈ range (n + 2), CritEventA α e K w w' →
      2 * (3 : ℝ) ^ ((K + α) / 2 + 1) ≤ ∑ K ∈ range (n + 2), 2 * (3 : ℝ) ^ ((K + α) / 2 + 1) *
        (if CritEventA α e K w w' then 1 else 0) := by
    intro K hK hev
    have := single_le_sum (f := fun K => 2 * (3 : ℝ) ^ ((K + α) / 2 + 1) *
      (if CritEventA α e K w w' then 1 else 0)) (fun K _ => by split_ifs <;> positivity) hK
    simpa [hev] using this
  have h3n : (0 : ℝ) < 3 ^ n := by positivity
  have hval : (3 : ℝ) ^ (n + 1) * diskCount e n w w' / 3 ^ n = 3 * diskCount e n w w' := by
    field_simp; ring
  rw [hval]
  have hpow2 : (3 : ℝ) ^ (α + 2) = 27 * 3 ^ (α - 1) := by
    rw [show α + 2 = (α - 1) + 3 by omega, pow_add]; ring
  have hpos : (0 : ℝ) < 3 ^ (α - 1) := by positivity
  rcases Nat.lt_or_ge n (α + 2) with hn | hn
  · have hc : (diskCount e n w w' : ℝ) ≤ 3 ^ (α + 1) := by
      have := diskCount_le_pow e n w w'
      have h81 : 3 ^ n ≤ 3 ^ (α + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast this.trans h81
    have : (3 : ℝ) * 3 ^ (α + 1) = 3 ^ (α + 2) := by ring
    nlinarith
  obtain ⟨M, rfl⟩ : ∃ M, n = M + 1 := ⟨n - 1, by omega⟩
  obtain ⟨v, G', h2v, hG'⟩ := quadA_derivTaylor hα hq
  have hc0 : (3 : ℤ) ^ α ∣ (pairPolyS e w w').derivative.coeff 0 := by
    rw [coeff_derivative]; simpa using hq.1
  obtain ⟨s₀, hs₀⟩ := exists_root_of_taylor hG' h2v hc0 (M + 2)
  obtain ⟨u, w₃, H, hu, hF⟩ := quadA_localCub_at hα hq s₀
  have hl1 : (3 : ℤ) ^ (M + 1 + 1) ∣ (pairPolyS e w w').derivative.eval s₀ :=
    dvd_trans (pow_dvd_pow 3 (by omega)) hs₀
  obtain ⟨c, -, hLQ, hcard⟩ := card_roots_le_localCub hF hu (L := M + 1 + 1) (by omega) hl1 M
  rw [diskCount_eq_card_pairPolyS]
  rw [show M + 1 - (M + 1 + 1 - α) = α - 1 by omega] at hcard
  have hl3 : (3 : ℤ) ^ (M + 1 + 1) ∣ 3 * (pairPolyS e w w').derivative.eval s₀ :=
    dvd_mul_of_dvd_right hl1 3
  set Fn := (pairPolyS e w w').comp (C (c : ℤ) + C 3 * X) with hFn
  set near := ((range (3 ^ M)).filter (fun y : ℕ =>
    (3 : ℤ) ^ (M + 1 + 1) ∣ Fn.eval (y : ℤ))).card with hnear
  have hcardR : (((range (3 ^ (M + 1))).filter (fun s : ℕ => (3 : ℤ) ^ (M + 1 + 1) ∣
      (pairPolyS e w w').eval (s : ℤ))).card : ℝ) ≤ 2 * 3 ^ (α - 1) + near := by
    exact_mod_cast hcard
  suffices hN : (3 : ℝ) * near ≤ ∑ K ∈ range (M + 1 + 2), 2 * (3 : ℝ) ^ ((K + α) / 2 + 1) *
      (if CritEventA α e K w w' then 1 else 0) by
    nlinarith
  by_cases hV : (3 : ℤ) ^ (M + 1 + 1) ∣ (pairPolyS e w w').eval s₀
  · -- invisible critical value
    have hc := card_roots_le_of_critical_deep hLQ hu (L := M + 1 + 1) (j := (M + 1 - α) / 2)
      (by omega) (by omega) hV hl3 M
    have hev : CritEventA α e (M + 1 + 1) w w' :=
      ⟨s₀, dvd_trans (pow_dvd_pow 3 (by omega)) hs₀, hV⟩
    have hT := hterm (M + 1 + 1) (mem_range.2 (by omega)) hev
    have h1 : (near : ℝ) ≤ (3 : ℝ) ^ (M - (M + 1 - α) / 2) := by exact_mod_cast hc
    have h2 : (3 : ℝ) * 3 ^ (M - (M + 1 - α) / 2) ≤ 2 * (3 : ℝ) ^ ((M + 1 + 1 + α) / 2 + 1) := by
      rw [← pow_succ']
      have : (3 : ℝ) ^ (M - (M + 1 - α) / 2 + 1) ≤ (3 : ℝ) ^ ((M + 1 + 1 + α) / 2 + 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [pow_pos (by norm_num : (0 : ℝ) < 3) ((M + 1 + 1 + α) / 2 + 1)]
    linarith
  · obtain ⟨K', hK'n, hK'1, hK'2⟩ := exists_exact_val _ (M + 1) hV
    rcases Nat.lt_or_ge K' (α + 2) with h8 | h8
    · have := card_roots_eq_zero_of_critical hLQ hu (L := M + 1 + 1) (by omega) hK'1 hK'2 hl3
        (Or.inl h8) M
      have h0 : (near : ℝ) = 0 := by rw [hnear]; exact_mod_cast this
      rw [h0]; linarith
    obtain ⟨m, hm | hm⟩ : ∃ m, K' = α + 2 + 2 * m ∨ K' = α + 2 + 2 * m + 1 :=
      ⟨(K' - (α + 2)) / 2, by omega⟩
    · subst hm
      have hc := card_roots_le_of_critical hLQ hu (L := M + 1 + 1) (m := m) (by omega) hK'1 hK'2
        hl3 M
      have hev : CritEventA α e (α + 2 + 2 * m) w w' :=
        ⟨s₀, dvd_trans (pow_dvd_pow 3 (by omega)) hs₀, hK'1⟩
      have hT := hterm (α + 2 + 2 * m) (mem_range.2 (by omega)) hev
      rw [show M - (M + 1 + 1 - (α + 2) - m) = α + m by omega] at hc
      have h1 : (near : ℝ) ≤ 2 * (3 : ℝ) ^ (α + m) := by exact_mod_cast hc
      have h2 : (3 : ℝ) * (2 * 3 ^ (α + m)) ≤ 2 * (3 : ℝ) ^ ((α + 2 + 2 * m + α) / 2 + 1) := by
        rw [show (α + 2 + 2 * m + α) / 2 + 1 = (α + m) + 2 by omega, pow_add _ (α + m) 2]
        have : (0 : ℝ) < 3 ^ (α + m) := by positivity
        nlinarith
      linarith
    · have := card_roots_eq_zero_of_critical hLQ hu (L := M + 1 + 1) (by omega) hK'1 hK'2 hl3
        (Or.inr ⟨m, by omega⟩) M
      have h0 : (near : ℝ) = 0 := by rw [hnear]; exact_mod_cast this
      rw [h0]; linarith

/-! ### The critical value tail at height `α` -/

open Classical in
/-- The prefix critical point at height `α`. -/
noncomputable def critPtA (α e k : ℕ) (p p' : List ℕ) : ℤ :=
  if h : ∃ σ : ℤ, (3 : ℤ) ^ (α + k / 2) ∣ (pairPolyS e p p').derivative.eval σ then h.choose
  else 0

theorem critPtA_spec {α e k : ℕ} {p p' : List ℕ}
    (h : ∃ σ : ℤ, (3 : ℤ) ^ (α + k / 2) ∣ (pairPolyS e p p').derivative.eval σ) :
    (3 : ℤ) ^ (α + k / 2) ∣ (pairPolyS e p p').derivative.eval (critPtA α e k p p') := by
  unfold critPtA
  rw [dif_pos h]
  exact h.choose_spec

/-- The step at height `α`. -/
def CritStepA (α e k : ℕ) (l l' : List ℕ) : Prop :=
  (3 : ℤ) ^ (k + 2) ∣
    (pairPolyS e (l.take k) (l'.take k)).eval (critPtA α e k (l.take k) (l'.take k)) +
    3 ^ (k + 1) * ((-1) ^ letterSum l - (-1) ^ letterSum l')

open Classical in
theorem critStepA_weight_le (α e k : ℕ) (p p' : List ℕ) (hp : p.length = k)
    (hp' : p'.length = k) :
    ∑' q : ℕ × ℕ, letG q * (if CritStepA α e k (p ++ [q.1]) (p' ++ [q.2]) then (1 : ℝ) else 0)
      ≤ 5 / 9 := by
  set Xv : ℤ := (pairPolyS e p p').eval (critPtA α e k p p') with hXv
  have hstep : ∀ a b, CritStepA α e k (p ++ [a]) (p' ++ [b]) ↔ (3 : ℤ) ^ (k + 2) ∣ Xv +
      3 ^ (k + 1) * ((-1) ^ (letterSum p + (a + 1)) - (-1) ^ (letterSum p' + (b + 1))) := by
    intro a b
    unfold CritStepA
    rw [List.take_left' hp, List.take_left' hp', letterSum_append_single, letterSum_append_single]
  have e2 : (3 : ℤ) ^ (k + 2) = 3 ^ (k + 1) * 3 := by ring
  obtain ⟨g, hg⟩ : ∃ g : ℤ, ∀ a b, CritStepA α e k (p ++ [a]) (p' ++ [b]) →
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
        by_cases hc : CritStepA α e k (p ++ [q.1]) (p' ++ [q.2])
        · rw [if_pos hc, if_pos (hg q.1 q.2 hc)]
        · rw [if_neg hc, mul_zero]; split_ifs <;> positivity
    _ ≤ 5 / 9 := pairParity_le g _ _

/-- **Digit determination at height `α`**: the event passes the steps `2α − 7 ≤ k < K − 1`. -/
theorem critEventA_prefixEv {α e n K : ℕ} (hα6 : 6 ≤ α) (hα : α ≤ 7) {W W' : List ℕ}
    (hW : W.length = n) (hW' : W'.length = n) (hK : K ≤ n + 1) (hq : QuadA α e W W')
    (hE : CritEventA α e K W W') :
    PrefixEv (CritStepA α e) (2 * α - 7) (K - 1) W W' := by
  obtain ⟨s₀, h1, h0⟩ := hE
  intro k hk5 hkK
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
  set F := pairPolyS e W W' with hF
  set Fk := pairPolyS e (W.take k) (W'.take k) with hFk
  set σ := critPtA α e k (W.take k) (W'.take k) with hσdef
  have hjk : α + k / 2 ≤ k + 3 := by omega
  have hjK : α + k / 2 ≤ K + α := by omega
  have hs₀F : (3 : ℤ) ^ (α + k / 2) ∣ F.derivative.eval s₀ := dvd_trans (pow_dvd_pow 3 hjK) h1
  have hex : (3 : ℤ) ^ (α + k / 2) ∣ Fk.derivative.eval s₀ := by
    have := dvd_sub hs₀F (dvd_trans (pow_dvd_pow 3 hjk) (hD s₀))
    simpa using this
  have hσk : (3 : ℤ) ^ (α + k / 2) ∣ Fk.derivative.eval σ := critPtA_spec ⟨s₀, hex⟩
  have hσF : (3 : ℤ) ^ (α + k / 2) ∣ F.derivative.eval σ := by
    have := dvd_add hσk (dvd_trans (pow_dvd_pow 3 hjk) (hD σ))
    simpa using this
  obtain ⟨v, G', h2v, hG'⟩ := quadA_derivTaylor hα hq
  have hclose : (3 : ℤ) ^ (α + k / 2 - α) ∣ σ - s₀ :=
    dvd_sub_of_taylor_roots hG' h2v (by omega) hσF hs₀F
  rw [show α + k / 2 - α = k / 2 by omega] at hclose
  obtain ⟨m, hm⟩ := hclose
  obtain ⟨u, w₃, H, -, hLC⟩ := quadA_localCub_at hα hq s₀
  have hFσ : (3 : ℤ) ^ (k + 2) ∣ F.eval σ := by
    rw [hLC σ, hm]
    refine dvd_add (dvd_add (dvd_add (dvd_add ?_ ?_) ?_) ?_) ?_
    · exact dvd_trans (pow_dvd_pow 3 hk2) h0
    · exact dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow 3 (by omega)) h1) _
    · exact dvd_trans (pow_dvd_pow 3 (show k + 2 ≤ α + 2 * (k / 2) by omega))
        ⟨u * m ^ 2, by ring⟩
    · exact dvd_trans (pow_dvd_pow 3 (show k + 2 ≤ α + 3 * (k / 2) by omega))
        ⟨w₃ * m ^ 3, by ring⟩
    · exact dvd_trans (pow_dvd_pow 3 (show k + 2 ≤ α + 1 + 4 * (k / 2) by omega))
        ⟨m ^ 4 * H.eval σ, by ring⟩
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

open Classical in
/-- **The critical value tail at height `α`**: weight `≤ (5/9)^{K−1−(2α−7)}`. -/
theorem quadACritMass_le {α : ℕ} (hα6 : 6 ≤ α) (hα : α ≤ 7) (e : ℕ) {n K : ℕ} (hK : K ≤ n + 1) :
    (∑' p : (Fin n → ℕ) × (Fin n → ℕ), wt p.1 * wt p.2 *
      (if QuadA α e (List.ofFn p.1) (List.ofFn p.2) ∧
          CritEventA α e K (List.ofFn p.1) (List.ofFn p.2) then (1 : ℝ) else 0)) ≤
      (5 / 9) ^ (K - 1 - (2 * α - 7)) := by
  have hmass := prefixMass_le (CritStepA α e) (2 * α - 7) (ρ := 5 / 9) (by norm_num)
    (fun k _ l l' hl hl' => critStepA_weight_le α e k l l' hl hl') n (K - 1) (by omega)
  refine le_trans ?_ hmass
  unfold prefixMass
  refine Summable.tsum_le_tsum (fun p => ?_) (summable_wt_ite 1 (by norm_num) _)
    (summable_wt_ite 1 (by norm_num) _)
  have hw := mul_nonneg (wt_nonneg p.1) (wt_nonneg p.2)
  split_ifs with hE hP
  · exact le_rfl
  · exact absurd (critEventA_prefixEv hα6 hα (by simp) (by simp) hK hE.1 hE.2) hP
  · simpa using hw
  · exact le_rfl

/-! ### The stratum is bounded -/

open Classical in
/-- The disk collision count restricted to `QuadA α`. -/
noncomputable def diskCollQuadA (α e n : ℕ) : ℝ :=
  ∑' p : (Fin n → ℕ) × (Fin n → ℕ), wt p.1 * wt p.2 *
    (if QuadA α e (List.ofFn p.1) (List.ofFn p.2) then
      (3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) / 3 ^ n else 0)

theorem five_ninths_pow_sub_le (a K : ℕ) :
    (5 / 9 : ℝ) ^ (K - a) ≤ (9 / 5) ^ a * (25 / 81) ^ (K / 2) := by
  have h1 : (25 / 81 : ℝ) ^ (K / 2) = (5 / 9) ^ (2 * (K / 2)) := by rw [pow_mul]; norm_num
  rw [h1]
  have h2 : (5 / 9 : ℝ) ^ K ≤ (5 / 9) ^ (2 * (K / 2)) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h3 : (5 / 9 : ℝ) ^ (K - a) ≤ (9 / 5) ^ a * (5 / 9) ^ K := by
    rcases Nat.lt_or_ge K a with hKa | hKa
    · rw [show K - a = 0 by omega, pow_zero]
      have h4 : (5 / 9 : ℝ) ^ a ≤ (5 / 9) ^ K :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hKa.le
      have h5 : (9 / 5 : ℝ) ^ a * (5 / 9) ^ a ≤ (9 / 5) ^ a * (5 / 9) ^ K :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
      have h6 : (9 / 5 : ℝ) ^ a * (5 / 9) ^ a = 1 := by
        rw [← mul_pow]; norm_num
      linarith
    · have : (5 / 9 : ℝ) ^ K = (5 / 9) ^ (K - a) * (5 / 9) ^ a := by
        rw [← pow_add, Nat.sub_add_cancel hKa]
      rw [this]
      have h6 : (9 / 5 : ℝ) ^ a * (5 / 9) ^ a = 1 := by
        rw [← mul_pow]; norm_num
      apply le_of_eq
      linear_combination -(5 / 9 : ℝ) ^ (K - a) * h6
  calc (5 / 9 : ℝ) ^ (K - a) ≤ (9 / 5) ^ a * (5 / 9) ^ K := h3
    _ ≤ (9 / 5) ^ a * (5 / 9) ^ (2 * (K / 2)) := mul_le_mul_of_nonneg_left h2 (by positivity)

open Classical in
/-- **The quadratic-type stratum at height `α ∈ {6, 7}` is bounded** by an absolute constant, for
every gap and depth (unconditional). -/
@[blueprint (title := "Objective B: the quadratic-type Newton stratum QuadA alpha (alpha = 6, 7) of the disk collision count is bounded by an absolute constant")]
theorem diskCollQuadA_le {α : ℕ} (hα6 : 6 ≤ α) (hα : α ≤ 7) (e n : ℕ) :
    diskCollQuadA α e n ≤ 3 ^ 9 + 486 * (9 / 5) ^ 8 * 27 := by
  set ind : ℕ → (Fin n → ℕ) × (Fin n → ℕ) → ℝ := fun K p => wt p.1 * wt p.2 *
    (if QuadA α e (List.ofFn p.1) (List.ofFn p.2) ∧
      CritEventA α e K (List.ofFn p.1) (List.ofFn p.2) then (1 : ℝ) else 0) with hind
  have hind0 : ∀ K p, 0 ≤ ind K p := fun K p => by
    simp only [hind]; have := wt_nonneg p.1; have := wt_nonneg p.2; split_ifs <;> positivity
  have hindle : ∀ K p, ind K p ≤ wt p.1 * wt p.2 := fun K p => by
    simp only [hind]; have := wt_nonneg p.1; have := wt_nonneg p.2
    split_ifs <;> nlinarith
  have hsind : ∀ K, Summable (ind K) := fun K =>
    Summable.of_nonneg_of_le (hind0 K) (hindle K) (hasSum_wt_prod n).summable
  have h39 : (3 : ℝ) ^ (α + 2) ≤ 3 ^ 9 := pow_le_pow_right₀ (by norm_num) (by omega)
  have hpt : ∀ p : (Fin n → ℕ) × (Fin n → ℕ), wt p.1 * wt p.2 *
      (if QuadA α e (List.ofFn p.1) (List.ofFn p.2) then
        (3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) / 3 ^ n else 0) ≤
      3 ^ 9 * (wt p.1 * wt p.2) +
        ∑ K ∈ range (n + 2), 2 * (3 : ℝ) ^ ((K + α) / 2 + 1) * ind K p := by
    intro p
    have hw : 0 ≤ wt p.1 * wt p.2 := mul_nonneg (wt_nonneg _) (wt_nonneg _)
    have hs0 : 0 ≤ ∑ K ∈ range (n + 2), 2 * (3 : ℝ) ^ ((K + α) / 2 + 1) * ind K p :=
      sum_nonneg fun K _ => mul_nonneg (by positivity) (hind0 K p)
    by_cases hq : QuadA α e (List.ofFn p.1) (List.ofFn p.2)
    · rw [if_pos hq]
      have hb := quadA_term_le (n := n) hα6 hα hq
      have heq : ∑ K ∈ range (n + 2), 2 * (3 : ℝ) ^ ((K + α) / 2 + 1) * ind K p =
          wt p.1 * wt p.2 * ∑ K ∈ range (n + 2), 2 * (3 : ℝ) ^ ((K + α) / 2 + 1) *
            (if CritEventA α e K (List.ofFn p.1) (List.ofFn p.2) then 1 else 0) := by
        rw [mul_sum]
        refine sum_congr rfl fun K _ => ?_
        simp only [hind]
        by_cases hE : CritEventA α e K (List.ofFn p.1) (List.ofFn p.2)
        · rw [if_pos hE, if_pos ⟨hq, hE⟩]; ring
        · rw [if_neg hE, if_neg (fun h => hE h.2)]; ring
      rw [heq]
      calc _ ≤ wt p.1 * wt p.2 * (3 ^ (α + 2) + ∑ K ∈ range (n + 2),
            2 * (3 : ℝ) ^ ((K + α) / 2 + 1) *
              (if CritEventA α e K (List.ofFn p.1) (List.ofFn p.2) then 1 else 0)) :=
            mul_le_mul_of_nonneg_left hb hw
        _ ≤ wt p.1 * wt p.2 * (3 ^ 9 + ∑ K ∈ range (n + 2),
            2 * (3 : ℝ) ^ ((K + α) / 2 + 1) *
              (if CritEventA α e K (List.ofFn p.1) (List.ofFn p.2) then 1 else 0)) :=
            mul_le_mul_of_nonneg_left (by linarith) hw
        _ = _ := by ring
    · rw [if_neg hq, mul_zero]; nlinarith
  have hsR : Summable (fun p : (Fin n → ℕ) × (Fin n → ℕ) => 3 ^ 9 * (wt p.1 * wt p.2) +
      ∑ K ∈ range (n + 2), 2 * (3 : ℝ) ^ ((K + α) / 2 + 1) * ind K p) :=
    ((hasSum_wt_prod n).summable.mul_left _).add
      (summable_sum fun K _ => (hsind K).mul_left _)
  unfold diskCollQuadA
  calc _ ≤ ∑' p : (Fin n → ℕ) × (Fin n → ℕ), (3 ^ 9 * (wt p.1 * wt p.2) +
        ∑ K ∈ range (n + 2), 2 * (3 : ℝ) ^ ((K + α) / 2 + 1) * ind K p) :=
        Summable.tsum_le_tsum hpt (summable_stratum_term (QuadA α e) e n) hsR
    _ = 3 ^ 9 + ∑ K ∈ range (n + 2), 2 * (3 : ℝ) ^ ((K + α) / 2 + 1) * ∑' p, ind K p := by
        rw [Summable.tsum_add ((hasSum_wt_prod n).summable.mul_left _)
          (summable_sum fun K _ => (hsind K).mul_left _), tsum_mul_left,
          (hasSum_wt_prod n).tsum_eq, mul_one,
          Summable.tsum_finsetSum fun K _ => (hsind K).mul_left _]
        congr 1
        exact sum_congr rfl fun K _ => tsum_mul_left
    _ ≤ 3 ^ 9 + ∑ K ∈ range (n + 2), 486 * (9 / 5) ^ 8 * (75 / 81 : ℝ) ^ (K / 2) := by
        refine add_le_add le_rfl (sum_le_sum fun K hK => ?_)
        have hKn : K ≤ n + 1 := by have := mem_range.1 hK; omega
        have hk : ∑' p, ind K p ≤ (5 / 9) ^ (K - 1 - (2 * α - 7)) :=
          quadACritMass_le hα6 hα e hKn
        have hk8 : (5 / 9 : ℝ) ^ (K - 1 - (2 * α - 7)) ≤ (5 / 9) ^ (K - 8) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        have hpow : (3 : ℝ) ^ ((K + α) / 2 + 1) ≤ 243 * 3 ^ (K / 2) := by
          calc (3 : ℝ) ^ ((K + α) / 2 + 1) ≤ 3 ^ (K / 2 + 5) :=
                pow_le_pow_right₀ (by norm_num) (by omega)
            _ = 243 * 3 ^ (K / 2) := by rw [pow_add]; ring
        have hk0 : 0 ≤ ∑' p, ind K p := tsum_nonneg (hind0 K)
        calc 2 * (3 : ℝ) ^ ((K + α) / 2 + 1) * ∑' p, ind K p
            ≤ 2 * (243 * 3 ^ (K / 2)) * ((9 / 5) ^ 8 * (25 / 81) ^ (K / 2)) := by
              apply mul_le_mul (by linarith) ((hk.trans hk8).trans (five_ninths_pow_sub_le 8 K))
                hk0 (by positivity)
          _ = 486 * (9 / 5) ^ 8 * (75 / 81 : ℝ) ^ (K / 2) := by
              rw [show (75 / 81 : ℝ) = 3 * (25 / 81) by norm_num, mul_pow]; ring
    _ ≤ 3 ^ 9 + 486 * (9 / 5) ^ 8 * 27 := by
        rw [← mul_sum]
        have := sum_range_pow_half_le (x := 75 / 81) (by norm_num) (by norm_num) (n + 2)
        rw [show (2 : ℝ) / (1 - 75 / 81) = 27 by norm_num] at this
        have h0 : (0 : ℝ) ≤ 486 * (9 / 5) ^ 8 := by positivity
        nlinarith

end NormalNumbers.CollatzMirror.Sibling
