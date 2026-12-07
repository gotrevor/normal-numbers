/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.CritDigits

/-!
# The critical value tail of the quadratic stratum (lane G, lap 32)

**Theorem** (`quadCriticalTailUpTo`).  The node `QuadCriticalTailUpTo` holds: for word pairs of
`n` letters and `K ≤ n + 1`,

    P( QuadStratum ∧ ∃ s₀, 3^{K+5} ∣ F'(s₀) ∧ 3^K ∣ F(s₀) ) ≤ (5/9)^{K−4} ≤ (9/5)^4 (25/81)^{⌊K/2⌋},

with `F = pairPolyS e w w'`.  Hence `QuadStratumBounded` (`quadStratumBounded`), unconditionally.

Proof.  Write `F_k` for the disk polynomial of the `k`-letter prefixes.  For `3 ≤ k ≤ K − 2`:

* **Truncation** (`pairPolyS_append`): `F = F_k + 3^{k+1}·P(9X)`, so `F ≡ F_k mod 3^{k+1}` and
  `F' ≡ F_k' mod 3^{k+3}` pointwise; and `F_{k+1}(s) − F_k(s) ≡ 3^{k+1}((−1)^{A_{k+1}} −
  (−1)^{B_{k+1}}) mod 3^{k+2}` at every `s` (`pairPolyS_snoc_dvd`), `A_{k+1}` the letter sum.
* **Prefix critical point** (`critPt`): any `σ` with `3^{5+⌊k/2⌋} ∣ F_k'(σ)`, a function of the
  prefixes.  The event supplies one (`s₀`), and `F'` is in Taylor form with slope valuation `5`
  (`quadStratum_derivTaylor`), so `σ ≡ s₀ mod 3^{⌊k/2⌋}` (`dvd_sub_of_taylor_roots`).
* **Taylor congruence**: in local quadratic form at `s₀` (`quadStratum_localQuad_at`),
  `F(σ) ≡ F(s₀) ≡ 0 mod 3^{k+2}`.
* Hence `3^{k+2} ∣ F_k(σ) + 3^{k+1}((−1)^{A_{k+1}} − (−1)^{B_{k+1}})`: the step `CritStep e k`, a
  predicate on the `(k+1)`-letter prefixes whose fresh-letter weight is `≤ 5/9`
  (`critStep_weight_le`, from `pairParity_le`).  The prefix filter `prefixMass_le` multiplies the
  `K − 4` steps.
-/

namespace NormalNumbers.CollatzMirror.Sibling

open Finset Polynomial
open NormalNumbers.CollatzMirror.Ratio (wt wt_nonneg)

/-! ### Truncation of the disk polynomial -/

/-- **Splitting a word pair at a common length.** -/
theorem pairPolyS_append (e : ℕ) {u u' : List ℕ} (hl : u.length = u'.length) (t t' : List ℕ) :
    ∃ P : ℤ[X], pairPolyS e (u ++ t) (u' ++ t') =
      pairPolyS e u u' + C ((3 : ℤ) ^ (u.length + 1)) * P.comp (C 9 * X) := by
  obtain ⟨Q, hQ⟩ := wordVal_eq_one_add_three (X + C 2 : ℤ[X]) t
  obtain ⟨Q', hQ'⟩ := wordVal_eq_one_add_three (X + C 2 : ℤ[X]) t'
  refine ⟨(X + C 2) ^ letterSum u * Q - (X + C 2) ^ (2 * e) * (X + C 2) ^ letterSum u' * Q', ?_⟩
  have hY : pairPolyY e (u ++ t) (u' ++ t') = pairPolyY e u u' + C ((3 : ℤ) ^ (u.length + 1)) *
      ((X + C 2) ^ letterSum u * Q - (X + C 2) ^ (2 * e) * (X + C 2) ^ letterSum u' * Q') := by
    unfold pairPolyY
    rw [wordVal_append, wordVal_append, hQ, hQ', ← hl, C_pow, show (C (3 : ℤ)) = 3 from rfl]
    ring
  rw [pairPolyS_eq_comp, pairPolyS_eq_comp, hY, add_comp, mul_comp, C_comp]

theorem eval_pairPolyS_append_dvd (e : ℕ) {u u' : List ℕ} (hl : u.length = u'.length)
    (t t' : List ℕ) (s : ℤ) :
    (3 : ℤ) ^ (u.length + 1) ∣
      (pairPolyS e (u ++ t) (u' ++ t')).eval s - (pairPolyS e u u').eval s := by
  obtain ⟨P, hP⟩ := pairPolyS_append e hl t t'
  rw [hP, eval_add, eval_mul, eval_C]
  exact ⟨(P.comp (C 9 * X)).eval s, by ring⟩

theorem deriv_pairPolyS_append_dvd (e : ℕ) {u u' : List ℕ} (hl : u.length = u'.length)
    (t t' : List ℕ) (s : ℤ) :
    (3 : ℤ) ^ (u.length + 3) ∣
      (pairPolyS e (u ++ t) (u' ++ t')).derivative.eval s -
        (pairPolyS e u u').derivative.eval s := by
  obtain ⟨P, hP⟩ := pairPolyS_append e hl t t'
  rw [hP, derivative_add, derivative_C_mul, derivative_comp, derivative_C_mul_X]
  simp only [eval_add, eval_mul, eval_C]
  exact ⟨((derivative P).comp (C 9 * X)).eval s, by ring⟩

theorem eval_pairPolyS_take_dvd (e : ℕ) {k : ℕ} {W W' : List ℕ} (hk : k ≤ W.length)
    (hk' : k ≤ W'.length) (s : ℤ) :
    (3 : ℤ) ^ (k + 1) ∣ (pairPolyS e W W').eval s - (pairPolyS e (W.take k) (W'.take k)).eval s := by
  have h := eval_pairPolyS_append_dvd e (u := W.take k) (u' := W'.take k)
    (by rw [List.length_take_of_le hk, List.length_take_of_le hk']) (W.drop k) (W'.drop k) s
  rwa [List.take_append_drop, List.take_append_drop, List.length_take_of_le hk] at h

theorem deriv_pairPolyS_take_dvd (e : ℕ) {k : ℕ} {W W' : List ℕ} (hk : k ≤ W.length)
    (hk' : k ≤ W'.length) (s : ℤ) :
    (3 : ℤ) ^ (k + 3) ∣ (pairPolyS e W W').derivative.eval s -
      (pairPolyS e (W.take k) (W'.take k)).derivative.eval s := by
  have h := deriv_pairPolyS_append_dvd e (u := W.take k) (u' := W'.take k)
    (by rw [List.length_take_of_le hk, List.length_take_of_le hk']) (W.drop k) (W'.drop k) s
  rwa [List.take_append_drop, List.take_append_drop, List.length_take_of_le hk] at h

theorem letterSum_append_single (p : List ℕ) (a : ℕ) :
    letterSum (p ++ [a]) = letterSum p + (a + 1) := by
  simp [letterSum, List.sum_append]

/-- **One more letter**: at every point of the disk, the new digit of the pair polynomial is the
parity increment `(−1)^{A_{k+1}} − (−1)^{B_{k+1}}`. -/
theorem pairPolyS_snoc_dvd (e : ℕ) {u u' : List ℕ} (hl : u.length = u'.length) (a b : ℕ)
    (s : ℤ) :
    (3 : ℤ) ^ (u.length + 2) ∣ (pairPolyS e (u ++ [a]) (u' ++ [b])).eval s -
      (pairPolyS e u u').eval s - 3 ^ (u.length + 1) *
        ((-1) ^ (letterSum u + (a + 1)) - (-1) ^ (letterSum u' + (b + 1))) := by
  have hr : ∀ m : ℕ, (3 : ℤ) ∣ (2 + 9 * s) ^ m - (-1) ^ m := fun m =>
    dvd_trans ⟨1 + 3 * s, by ring⟩ (sub_dvd_pow_sub_pow (2 + 9 * s) (-1) m)
  obtain ⟨x, hx⟩ := hr (letterSum u + (a + 1))
  obtain ⟨y, hy⟩ := hr (2 * e + (letterSum u' + (b + 1)))
  have hneg : (-1 : ℤ) ^ (2 * e + (letterSum u' + (b + 1))) = (-1) ^ (letterSum u' + (b + 1)) := by
    rw [pow_add, pow_mul]; norm_num
  rw [eval_pairPolyS, eval_pairPolyS, wordVal_append, wordVal_append, ← hl]
  simp only [wordVal, mul_one]
  refine ⟨x - y, ?_⟩
  linear_combination (3 : ℤ) ^ (u.length + 1) * hx - (3 : ℤ) ^ (u.length + 1) * hy -
    (3 : ℤ) ^ (u.length + 1) * hneg

/-! ### The quadratic stratum at an arbitrary point -/

theorem quadStratum_derivTaylor {e : ℕ} {w w' : List ℕ} (hq : QuadStratum e w w') :
    ∃ v : ℤ, ∃ G' : ℤ[X], ¬ (3 : ℤ) ∣ 2 * v ∧ (pairPolyS e w w').derivative =
      C ((pairPolyS e w w').derivative.coeff 0) + C (2 * v) * 3 ^ 5 * X +
        3 ^ (5 + 1) * (X ^ 2 * G') := by
  obtain ⟨_, ⟨v, hv⟩, h6⟩ := hq
  have hv3 : ¬ (3 : ℤ) ∣ v := by
    intro ⟨t, ht⟩; apply h6; exact ⟨t, by rw [hv, ht]; ring⟩
  have hd1 : (pairPolyS e w w').derivative.coeff 1 = (2 * v) * 3 ^ 5 := by
    rw [coeff_derivative, show (1 + 1 : ℕ) = 2 from rfl, hv]; push_cast; ring
  have hdk : ∀ k, 2 ≤ k → (3 : ℤ) ^ (5 + 1) ∣ (pairPolyS e w w').derivative.coeff k := by
    intro k hk
    rw [coeff_derivative]
    exact dvd_mul_of_dvd_left
      (dvd_trans (pow_dvd_pow 3 (by omega)) (three_pow_dvd_coeff_pairPolyS e (k + 1) w w')) _
  obtain ⟨G', hG'⟩ := taylorForm_of_coeff hd1 hdk
  have h2v : ¬ (3 : ℤ) ∣ 2 * v := by
    intro h; rcases (Int.prime_three.dvd_mul).1 h with h | h
    · norm_num at h
    · exact hv3 h
  exact ⟨v, G', h2v, hG'⟩

theorem quadStratum_localQuad_at {e : ℕ} {w w' : List ℕ} (hq : QuadStratum e w w') (s₀ : ℤ) :
    ∃ u : ℤ, ∃ G : ℤ[X], ¬ (3 : ℤ) ∣ u ∧
      LocalQuad (pairPolyS e w w') ((pairPolyS e w w').eval s₀)
        ((pairPolyS e w w').derivative.eval s₀) u s₀ 5 G := by
  obtain ⟨_, ⟨v, hv⟩, h6⟩ := hq
  have hv3 : ¬ (3 : ℤ) ∣ v := by
    intro ⟨t, ht⟩; apply h6; exact ⟨t, by rw [hv, ht]; ring⟩
  obtain ⟨m, hm⟩ := hasseDeriv_two_pairPolyS_sub e w w' s₀
  have h2 : (hasseDeriv 2 (pairPolyS e w w')).eval s₀ = 3 ^ 5 * (v + 3 * m) := by
    linear_combination hm + hv
  have hu : ¬ (3 : ℤ) ∣ v + 3 * m := three_not_dvd_unit_add hv3
  obtain ⟨G, hG⟩ := localQuad_of_taylor (pairPolyS e w w') s₀ h2 fun k hk =>
    dvd_trans (pow_dvd_pow 3 (by omega)) (hasseDeriv_pairPolyS_dvd e k w w' s₀)
  exact ⟨v + 3 * m, G, hu, hG⟩

/-! ### The step predicate -/

open Classical in
/-- **The prefix critical point**: some `σ` with `3^{5+⌊k/2⌋} ∣ F_k'(σ)`, a function of the
`k`-letter prefixes only. -/
noncomputable def critPt (e k : ℕ) (p p' : List ℕ) : ℤ :=
  if h : ∃ σ : ℤ, (3 : ℤ) ^ (5 + k / 2) ∣ (pairPolyS e p p').derivative.eval σ then h.choose
  else 0

theorem critPt_spec {e k : ℕ} {p p' : List ℕ}
    (h : ∃ σ : ℤ, (3 : ℤ) ^ (5 + k / 2) ∣ (pairPolyS e p p').derivative.eval σ) :
    (3 : ℤ) ^ (5 + k / 2) ∣ (pairPolyS e p p').derivative.eval (critPt e k p p') := by
  unfold critPt
  rw [dif_pos h]
  exact h.choose_spec

/-- **The step**: on `(k+1)`-letter prefixes `l, l'`, digit `k + 1` of the critical value vanishes. -/
def CritStep (e k : ℕ) (l l' : List ℕ) : Prop :=
  (3 : ℤ) ^ (k + 2) ∣ (pairPolyS e (l.take k) (l'.take k)).eval (critPt e k (l.take k) (l'.take k)) +
    3 ^ (k + 1) * ((-1) ^ letterSum l - (-1) ^ letterSum l')

open Classical in
/-- **Each step has fresh-letter weight `≤ 5/9`.** -/
theorem critStep_weight_le (e k : ℕ) (p p' : List ℕ) (hp : p.length = k) (hp' : p'.length = k) :
    ∑' q : ℕ × ℕ, letG q * (if CritStep e k (p ++ [q.1]) (p' ++ [q.2]) then (1 : ℝ) else 0)
      ≤ 5 / 9 := by
  set Xv : ℤ := (pairPolyS e p p').eval (critPt e k p p') with hXv
  have hstep : ∀ a b, CritStep e k (p ++ [a]) (p' ++ [b]) ↔ (3 : ℤ) ^ (k + 2) ∣ Xv +
      3 ^ (k + 1) * ((-1) ^ (letterSum p + (a + 1)) - (-1) ^ (letterSum p' + (b + 1))) := by
    intro a b
    unfold CritStep
    rw [List.take_left' hp, List.take_left' hp', letterSum_append_single, letterSum_append_single]
  have e2 : (3 : ℤ) ^ (k + 2) = 3 ^ (k + 1) * 3 := by ring
  obtain ⟨g, hg⟩ : ∃ g : ℤ, ∀ a b, CritStep e k (p ++ [a]) (p' ++ [b]) →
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
        by_cases hc : CritStep e k (p ++ [q.1]) (p' ++ [q.2])
        · rw [if_pos hc, if_pos (hg q.1 q.2 hc)]
        · rw [if_neg hc, mul_zero]; split_ifs <;> positivity
    _ ≤ 5 / 9 := pairParity_le g _ _

/-! ### The event passes every step -/

/-- **Digit determination.**  A pair in the quadratic stratum with an approximate critical point
`s₀` (`3^{K+5} ∣ F'(s₀)`, `3^K ∣ F(s₀)`, `K ≤ n + 1`) passes the steps `3 ≤ k < K − 1`. -/
theorem critEvent_prefixEv {e n K : ℕ} {W W' : List ℕ} (hW : W.length = n) (hW' : W'.length = n)
    (hK : K ≤ n + 1) (hq : QuadStratum e W W') {s₀ : ℤ}
    (h1 : (3 : ℤ) ^ (K + 5) ∣ (pairPolyS e W W').derivative.eval s₀)
    (h0 : (3 : ℤ) ^ K ∣ (pairPolyS e W W').eval s₀) :
    PrefixEv (CritStep e) 3 (K - 1) W W' := by
  intro k hk3 hkK
  have hk2 : k + 2 ≤ K := by omega
  have hkn : k + 1 ≤ n := by omega
  have hpl : (W.take k).length = k := List.length_take_of_le (by omega)
  have hpl' : (W'.take k).length = k := List.length_take_of_le (by omega)
  -- the (k+1)-letter prefixes
  have hl : W.take (k + 1) = W.take k ++ [W[k]'(by omega)] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]; rfl
  have hl' : W'.take (k + 1) = W'.take k ++ [W'[k]'(by omega)] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]; rfl
  -- truncation congruences
  have hT1 : ∀ x : ℤ, (3 : ℤ) ^ (k + 2) ∣ (pairPolyS e W W').eval x -
      (pairPolyS e (W.take (k + 1)) (W'.take (k + 1))).eval x := fun x =>
    eval_pairPolyS_take_dvd e (by omega) (by omega) x
  have hD : ∀ x : ℤ, (3 : ℤ) ^ (k + 3) ∣ (pairPolyS e W W').derivative.eval x -
      (pairPolyS e (W.take k) (W'.take k)).derivative.eval x := fun x =>
    deriv_pairPolyS_take_dvd e (by omega) (by omega) x
  set F := pairPolyS e W W' with hF
  set Fk := pairPolyS e (W.take k) (W'.take k) with hFk
  set σ := critPt e k (W.take k) (W'.take k) with hσdef
  have hjk : 5 + k / 2 ≤ k + 3 := by omega
  have hjK : 5 + k / 2 ≤ K + 5 := by omega
  -- the prefix critical point exists and is congruent to `s₀`
  have hs₀F : (3 : ℤ) ^ (5 + k / 2) ∣ F.derivative.eval s₀ := dvd_trans (pow_dvd_pow 3 hjK) h1
  have hex : (3 : ℤ) ^ (5 + k / 2) ∣ Fk.derivative.eval s₀ := by
    have := dvd_sub hs₀F (dvd_trans (pow_dvd_pow 3 hjk) (hD s₀))
    simpa using this
  have hσk : (3 : ℤ) ^ (5 + k / 2) ∣ Fk.derivative.eval σ := critPt_spec ⟨s₀, hex⟩
  have hσF : (3 : ℤ) ^ (5 + k / 2) ∣ F.derivative.eval σ := by
    have := dvd_add hσk (dvd_trans (pow_dvd_pow 3 hjk) (hD σ))
    simpa using this
  obtain ⟨v, G', h2v, hG'⟩ := quadStratum_derivTaylor hq
  have hclose : (3 : ℤ) ^ (5 + k / 2 - 5) ∣ σ - s₀ :=
    dvd_sub_of_taylor_roots hG' h2v (by omega) hσF hs₀F
  rw [show 5 + k / 2 - 5 = k / 2 by omega] at hclose
  obtain ⟨m, hm⟩ := hclose
  -- the Taylor congruence `F(σ) ≡ F(s₀) ≡ 0`
  obtain ⟨u, G, -, hLQ⟩ := quadStratum_localQuad_at hq s₀
  have hFσ : (3 : ℤ) ^ (k + 2) ∣ F.eval σ := by
    rw [hLQ σ, hm]
    refine dvd_add (dvd_add (dvd_add ?_ ?_) ?_) ?_
    · exact dvd_trans (pow_dvd_pow 3 hk2) h0
    · exact dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow 3 (by omega)) h1) _
    · exact dvd_trans (pow_dvd_pow 3 (show k + 2 ≤ 5 + 2 * (k / 2) by omega))
        ⟨u * m ^ 2, by ring⟩
    · exact dvd_trans (pow_dvd_pow 3 (show k + 2 ≤ 5 + 1 + 3 * (k / 2) by omega))
        ⟨m ^ 3 * G.eval σ, by ring⟩
  -- one more letter
  have hT3 := pairPolyS_snoc_dvd e (u := W.take k) (u' := W'.take k) (hpl.trans hpl'.symm)
    (W[k]'(by omega)) (W'[k]'(by omega)) σ
  rw [hpl] at hT3
  have hT1σ := hT1 σ
  rw [hl, hl'] at hT1σ
  unfold CritStep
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

/-! ### The tail bound -/

open Classical in
/-- **The critical value tail, `K ≤ n + 1`**: weight `≤ (5/9)^{K−4}`. -/
theorem quadCritMass_le (e : ℕ) {n K : ℕ} (hK : K ≤ n + 1) :
    (∑' p : (Fin n → ℕ) × (Fin n → ℕ), wt p.1 * wt p.2 *
      (if QuadStratum e (List.ofFn p.1) (List.ofFn p.2) ∧ ∃ s₀ : ℤ,
          (3 : ℤ) ^ (K + 5) ∣ (pairPolyS e (List.ofFn p.1) (List.ofFn p.2)).derivative.eval s₀ ∧
          (3 : ℤ) ^ K ∣ (pairPolyS e (List.ofFn p.1) (List.ofFn p.2)).eval s₀
        then (1 : ℝ) else 0)) ≤ (5 / 9) ^ (K - 4) := by
  have hmass := prefixMass_le (CritStep e) 3 (ρ := 5 / 9) (by norm_num)
    (fun k _ l l' hl hl' => critStep_weight_le e k l l' hl hl') n (K - 1) (by omega)
  rw [show K - 1 - 3 = K - 4 by omega] at hmass
  refine le_trans ?_ hmass
  unfold prefixMass
  refine Summable.tsum_le_tsum (fun p => ?_) (summable_wt_ite 1 (by norm_num) _)
    (summable_wt_ite 1 (by norm_num) _)
  have hw := mul_nonneg (wt_nonneg p.1) (wt_nonneg p.2)
  split_ifs with hE hP
  · exact le_rfl
  · obtain ⟨hq, s₀, h1, h0⟩ := hE
    exact absurd (critEvent_prefixEv (by simp) (by simp) hK hq h1 h0) hP
  · simpa using hw
  · exact le_rfl

/-- **`QuadCriticalTailUpTo` holds**, with `C = (9/5)^4`, `κ = 25/81` (`3κ = 25/27 < 1`). -/
@[blueprint (title := "Objective B: the critical value of the quadratic stratum vanishes mod 3^K with probability at most (5/9)^(K-4), by first-letter parity through a prefix filter")]
theorem quadCriticalTailUpTo : QuadCriticalTailUpTo := by
  refine ⟨(9 / 5) ^ 4, 25 / 81, by norm_num, by norm_num, fun e n K _ hK => ?_⟩
  refine (quadCritMass_le e hK).trans ?_
  have h1 : (25 / 81 : ℝ) ^ (K / 2) = (5 / 9) ^ (2 * (K / 2)) := by rw [pow_mul]; norm_num
  rw [h1]
  have h2 : (5 / 9 : ℝ) ^ K ≤ (5 / 9) ^ (2 * (K / 2)) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h3 : (5 / 9 : ℝ) ^ (K - 4) ≤ (9 / 5) ^ 4 * (5 / 9) ^ K := by
    rcases Nat.lt_or_ge K 4 with hK4 | hK4
    · rw [show K - 4 = 0 by omega, pow_zero]
      have h4 : (5 / 9 : ℝ) ^ 4 ≤ (5 / 9) ^ K :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hK4.le
      have h5 : (9 / 5 : ℝ) ^ 4 * (5 / 9) ^ 4 ≤ (9 / 5) ^ 4 * (5 / 9) ^ K :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
      have h6 : (9 / 5 : ℝ) ^ 4 * (5 / 9) ^ 4 = 1 := by norm_num
      linarith
    · have : (5 / 9 : ℝ) ^ K = (5 / 9) ^ (K - 4) * (5 / 9) ^ 4 := by
        rw [← pow_add, Nat.sub_add_cancel hK4]
      rw [this]
      apply le_of_eq
      ring
  calc (5 / 9 : ℝ) ^ (K - 4) ≤ (9 / 5) ^ 4 * (5 / 9) ^ K := h3
    _ ≤ (9 / 5) ^ 4 * (5 / 9) ^ (2 * (K / 2)) := mul_le_mul_of_nonneg_left h2 (by positivity)

/-- **The quadratic Newton stratum is bounded** (unconditional). -/
@[blueprint (title := "Objective B: the quadratic Newton stratum of the degenerate gaps is bounded, unconditionally")]
theorem quadStratumBounded : QuadStratumBounded :=
  quadStratumBounded_of_tailUpTo quadCriticalTailUpTo

/-- **`DegenerateGapBounded` now rests on the deep stratum alone.** -/
theorem degenerateGapBounded_of_deep (hd : DeepStratumBounded) : DegenerateGapBounded :=
  degenerateGapBounded_of_strata quadStratumBounded hd

/-- **`DiskMeanBounded` now rests on the deep stratum alone.** -/
theorem diskMeanBounded_of_deep (hd : DeepStratumBounded) : DiskMeanBounded :=
  diskMeanBounded_of_strata quadStratumBounded hd

end NormalNumbers.CollatzMirror.Sibling
