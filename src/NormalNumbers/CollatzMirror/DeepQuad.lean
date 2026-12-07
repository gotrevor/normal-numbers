/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.LocalCubic

/-!
# The quadratic part of the deep Newton stratum is bounded (lane G, lap 33)

The deep stratum `DeepStratum` (`3^6 ∣ c_1`, `3^6 ∣ c_2`) of the degenerate gaps splits by the
quadratic coefficient:

* `DeepQuad`: `v_3(c_2) = 6` exactly.  Then `F'' = 2c_2 + 6c_3 s + ⋯` has valuation exactly `6` on
  the whole disk (`3^6 ∣ c_3` always), so `F'` has a unique critical point and at any point the
  disk polynomial is in **local cubic form** with `α = 6` (`deepQuad_localCub_at`): the cubic
  coefficient has valuation `≥ 6` (exactly `6` when `v_3(e) = 1`), equal to the quadratic one.
* `VeryDeep`: `3^7 ∣ c_2` (an inflection point lies in the disk when `v_3(e) = 1`).

**Theorem** (`diskCollDeepQuad_le`): the disk collision count restricted to `DeepQuad` is bounded by
an absolute constant, for every gap `e` and depth `n`.

Per pair (`deepQuad_term_le`): at an approximate critical point the roots are the far roots (one
class per residue mod 3, simple with `v_3 F' = 6`: contribution `≤ 1458`) and the near roots, which
behave as a local quadratic with `α = 8` in the variable `y = (s − c)/3` (`card_roots_le_localCub`).
The near contribution is governed by the critical value: `≤ 2·3^{(K+6)/2+1}` on the event
`CritEvent6 K` (`3^{K+6} ∣ F'(s₀)`, `3^K ∣ F(s₀)`).

The tail (`deepQuadCritMass_le`): `P(DeepQuad ∧ CritEvent6 K) ≤ (5/9)^{K−6}` for `K ≤ n + 1`, by the
lap-32 prefix filter run with `α = 6` (steps `5 ≤ k ≤ K − 2`; the prefix critical point
`critPt6` is any `σ` with `3^{6+⌊k/2⌋} ∣ F_k'(σ)`, congruent to `s₀` mod `3^{⌊k/2⌋}`).

What remains of `DeepStratumBounded` is the node `VeryDeepBounded` (edge
`deepStratumBounded_of_veryDeep`).
-/

namespace NormalNumbers.CollatzMirror.Sibling

open Finset Polynomial
open NormalNumbers.CollatzMirror.Ratio (wt wt_nonneg)

/-- The quadratic part of the deep stratum: `3^6 ∣ c_1`, `v_3(c_2) = 6`. -/
def DeepQuad (e : ℕ) (w w' : List ℕ) : Prop :=
  (3 : ℤ) ^ 6 ∣ (pairPolyS e w w').coeff 1 ∧ (3 : ℤ) ^ 6 ∣ (pairPolyS e w w').coeff 2 ∧
    ¬ (3 : ℤ) ^ 7 ∣ (pairPolyS e w w').coeff 2

/-- The rest of the deep stratum: `3^6 ∣ c_1`, `3^7 ∣ c_2`. -/
def VeryDeep (e : ℕ) (w w' : List ℕ) : Prop :=
  (3 : ℤ) ^ 6 ∣ (pairPolyS e w w').coeff 1 ∧ (3 : ℤ) ^ 7 ∣ (pairPolyS e w w').coeff 2

/-- `F^{[2]}(s) ≡ c_2 mod 3^7` (the next coefficient is `3 c_3` with `3^6 ∣ c_3`). -/
theorem hasseDeriv_two_pairPolyS_sub_seven (e : ℕ) (w w' : List ℕ) (s : ℤ) :
    (3 : ℤ) ^ 7 ∣ (hasseDeriv 2 (pairPolyS e w w')).eval s - (pairPolyS e w w').coeff 2 := by
  have : C ((3 : ℤ) ^ 7) ∣ hasseDeriv 2 (pairPolyS e w w') - C ((pairPolyS e w w').coeff 2) := by
    refine (C_dvd_iff_dvd_coeff _ _).2 fun n => ?_
    rw [coeff_sub, hasseDeriv_coeff, coeff_C]
    rcases n with _ | n
    · simp
    · rw [if_neg (by omega), sub_zero]
      rcases n with _ | n
      · have h1 : (3 : ℤ) ∣ (((0 + 1 + 2).choose 2 : ℕ) : ℤ) := ⟨1, by decide⟩
        have h2 : (3 : ℤ) ^ 6 ∣ (pairPolyS e w w').coeff (0 + 1 + 2) :=
          dvd_trans (pow_dvd_pow 3 (by norm_num)) (three_pow_dvd_coeff_pairPolyS e (0 + 1 + 2) w w')
        have := mul_dvd_mul h1 h2
        rwa [show (3 : ℤ) * 3 ^ 6 = 3 ^ 7 by norm_num] at this
      · exact dvd_mul_of_dvd_right
          (dvd_trans (pow_dvd_pow 3 (by omega))
            (three_pow_dvd_coeff_pairPolyS e (n + 1 + 1 + 2) w w')) _
  have h := C_dvd_eval this s
  simpa using h

theorem deepQuad_unit {e : ℕ} {w w' : List ℕ} (hq : DeepQuad e w w') :
    ∃ v : ℤ, ¬ (3 : ℤ) ∣ v ∧ (pairPolyS e w w').coeff 2 = 3 ^ 6 * v := by
  obtain ⟨_, ⟨v, hv⟩, h7⟩ := hq
  refine ⟨v, fun ⟨t, ht⟩ => h7 ⟨t, by rw [hv, ht]; ring⟩, hv⟩

/-- The derivative in Taylor form with slope valuation `6`. -/
theorem deepQuad_derivTaylor {e : ℕ} {w w' : List ℕ} (hq : DeepQuad e w w') :
    ∃ v : ℤ, ∃ G' : ℤ[X], ¬ (3 : ℤ) ∣ 2 * v ∧ (pairPolyS e w w').derivative =
      C ((pairPolyS e w w').derivative.coeff 0) + C (2 * v) * 3 ^ 6 * X +
        3 ^ (6 + 1) * (X ^ 2 * G') := by
  obtain ⟨v, hv3, hv⟩ := deepQuad_unit hq
  have hd1 : (pairPolyS e w w').derivative.coeff 1 = (2 * v) * 3 ^ 6 := by
    rw [coeff_derivative, show (1 + 1 : ℕ) = 2 from rfl, hv]; push_cast; ring
  have hdk : ∀ k, 2 ≤ k → (3 : ℤ) ^ (6 + 1) ∣ (pairPolyS e w w').derivative.coeff k := by
    intro k hk
    rw [coeff_derivative]
    rcases Nat.lt_or_ge k 3 with h | h
    · obtain rfl : k = 2 := by omega
      have h6 : (3 : ℤ) ^ 6 ∣ (pairPolyS e w w').coeff (2 + 1) :=
        dvd_trans (pow_dvd_pow 3 (by norm_num)) (three_pow_dvd_coeff_pairPolyS e (2 + 1) w w')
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

/-- **Local cubic form at every point of the disk** (`α = 6`). -/
theorem deepQuad_localCub_at {e : ℕ} {w w' : List ℕ} (hq : DeepQuad e w w') (s₀ : ℤ) :
    ∃ u w₃ : ℤ, ∃ H : ℤ[X], ¬ (3 : ℤ) ∣ u ∧
      LocalCub (pairPolyS e w w') ((pairPolyS e w w').eval s₀)
        ((pairPolyS e w w').derivative.eval s₀) u w₃ s₀ 6 H := by
  obtain ⟨v, hv3, hv⟩ := deepQuad_unit hq
  obtain ⟨m, hm⟩ := hasseDeriv_two_pairPolyS_sub_seven e w w' s₀
  have h2 : (hasseDeriv 2 (pairPolyS e w w')).eval s₀ = 3 ^ 6 * (v + 3 * m) := by
    linear_combination hm + hv
  obtain ⟨w₃, hw₃⟩ := hasseDeriv_pairPolyS_dvd e 3 w w' s₀
  have h3 : (hasseDeriv 3 (pairPolyS e w w')).eval s₀ = 3 ^ 6 * w₃ := by rw [hw₃]
  obtain ⟨H, hH⟩ := localCub_of_taylor (pairPolyS e w w') s₀ h2 h3 fun k hk =>
    dvd_trans (pow_dvd_pow 3 (by omega)) (hasseDeriv_pairPolyS_dvd e k w w' s₀)
  exact ⟨v + 3 * m, w₃, H, three_not_dvd_unit_add hv3, hH⟩

/-! ### Per pair -/

/-- The critical event of the deep quadratic stratum at depth `K`. -/
def CritEvent6 (e K : ℕ) (w w' : List ℕ) : Prop :=
  ∃ s₀ : ℤ, (3 : ℤ) ^ (K + 6) ∣ (pairPolyS e w w').derivative.eval s₀ ∧
    (3 : ℤ) ^ K ∣ (pairPolyS e w w').eval s₀

open Classical in
/-- **Per-pair bound in the deep quadratic stratum.** -/
theorem deepQuad_term_le {e n : ℕ} {w w' : List ℕ} (hq : DeepQuad e w w') :
    (3 : ℝ) ^ (n + 1) * diskCount e n w w' / 3 ^ n ≤
      6561 + ∑ K ∈ range (n + 2), 2 * (3 : ℝ) ^ ((K + 6) / 2 + 1) *
        (if CritEvent6 e K w w' then 1 else 0) := by
  have hsum0 : (0 : ℝ) ≤ ∑ K ∈ range (n + 2), 2 * (3 : ℝ) ^ ((K + 6) / 2 + 1) *
      (if CritEvent6 e K w w' then 1 else 0) :=
    sum_nonneg fun K _ => by split_ifs <;> positivity
  have hterm : ∀ K ∈ range (n + 2), CritEvent6 e K w w' →
      2 * (3 : ℝ) ^ ((K + 6) / 2 + 1) ≤ ∑ K ∈ range (n + 2), 2 * (3 : ℝ) ^ ((K + 6) / 2 + 1) *
        (if CritEvent6 e K w w' then 1 else 0) := by
    intro K hK hev
    have := single_le_sum (f := fun K => 2 * (3 : ℝ) ^ ((K + 6) / 2 + 1) *
      (if CritEvent6 e K w w' then 1 else 0)) (fun K _ => by split_ifs <;> positivity) hK
    simpa [hev] using this
  have h3n : (0 : ℝ) < 3 ^ n := by positivity
  have hval : (3 : ℝ) ^ (n + 1) * diskCount e n w w' / 3 ^ n = 3 * diskCount e n w w' := by
    field_simp; ring
  rw [hval]
  rcases Nat.lt_or_ge n 8 with hn | hn
  · have hc : (diskCount e n w w' : ℝ) ≤ 2187 := by
      have := diskCount_le_pow e n w w'
      have h81 : 3 ^ n ≤ 2187 := by
        calc 3 ^ n ≤ 3 ^ 7 := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ = 2187 := by norm_num
      exact_mod_cast this.trans h81
    linarith
  obtain ⟨M, rfl⟩ : ∃ M, n = M + 1 := ⟨n - 1, by omega⟩
  obtain ⟨v, G', h2v, hG'⟩ := deepQuad_derivTaylor hq
  have hc0 : (3 : ℤ) ^ 6 ∣ (pairPolyS e w w').derivative.coeff 0 := by
    rw [coeff_derivative]; simpa using hq.1
  obtain ⟨s₀, hs₀⟩ := exists_root_of_taylor hG' h2v hc0 (M + 2)
  obtain ⟨u, w₃, H, hu, hF⟩ := deepQuad_localCub_at hq s₀
  have hl1 : (3 : ℤ) ^ (M + 1 + 1) ∣ (pairPolyS e w w').derivative.eval s₀ :=
    dvd_trans (pow_dvd_pow 3 (by omega)) hs₀
  obtain ⟨c, -, hLQ, hcard⟩ := card_roots_le_localCub hF hu (L := M + 1 + 1) (by omega) hl1 M
  rw [diskCount_eq_card_pairPolyS]
  rw [show M + 1 - (M + 1 + 1 - 6) = 5 by omega] at hcard
  have hl3 : (3 : ℤ) ^ (M + 1 + 1) ∣ 3 * (pairPolyS e w w').derivative.eval s₀ :=
    dvd_mul_of_dvd_right hl1 3
  set Fn := (pairPolyS e w w').comp (C (c : ℤ) + C 3 * X) with hFn
  set near := ((range (3 ^ M)).filter (fun y : ℕ =>
    (3 : ℤ) ^ (M + 1 + 1) ∣ Fn.eval (y : ℤ))).card with hnear
  have hcardR : (((range (3 ^ (M + 1))).filter (fun s : ℕ => (3 : ℤ) ^ (M + 1 + 1) ∣
      (pairPolyS e w w').eval (s : ℤ))).card : ℝ) ≤ 2 * 3 ^ 5 + near := by exact_mod_cast hcard
  suffices hN : (3 : ℝ) * near ≤ 5103 + ∑ K ∈ range (M + 1 + 2), 2 * (3 : ℝ) ^ ((K + 6) / 2 + 1) *
      (if CritEvent6 e K w w' then 1 else 0) by
    linarith
  by_cases hV : (3 : ℤ) ^ (M + 1 + 1) ∣ (pairPolyS e w w').eval s₀
  · -- invisible critical value
    have hc := card_roots_le_of_critical_deep hLQ hu (L := M + 1 + 1) (j := (M + 1 - 6) / 2)
      (by omega) (by omega) hV hl3 M
    have hev : CritEvent6 e (M + 1 + 1) w w' :=
      ⟨s₀, dvd_trans (pow_dvd_pow 3 (by omega)) hs₀, hV⟩
    have hT := hterm (M + 1 + 1) (mem_range.2 (by omega)) hev
    have h1 : (near : ℝ) ≤ (3 : ℝ) ^ (M - (M + 1 - 6) / 2) := by exact_mod_cast hc
    have h2 : (3 : ℝ) * 3 ^ (M - (M + 1 - 6) / 2) ≤ 2 * (3 : ℝ) ^ ((M + 1 + 1 + 6) / 2 + 1) := by
      rw [← pow_succ']
      have : (3 : ℝ) ^ (M - (M + 1 - 6) / 2 + 1) ≤ (3 : ℝ) ^ ((M + 1 + 1 + 6) / 2 + 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [pow_pos (by norm_num : (0 : ℝ) < 3) ((M + 1 + 1 + 6) / 2 + 1)]
    linarith
  · obtain ⟨K', hK'n, hK'1, hK'2⟩ := exists_exact_val _ (M + 1) hV
    rcases Nat.lt_or_ge K' (6 + 2) with h8 | h8
    · have := card_roots_eq_zero_of_critical hLQ hu (L := M + 1 + 1) (by omega) hK'1 hK'2 hl3
        (Or.inl h8) M
      have h0 : (near : ℝ) = 0 := by rw [hnear]; exact_mod_cast this
      rw [h0]; linarith
    obtain ⟨m, hm | hm⟩ : ∃ m, K' = 6 + 2 + 2 * m ∨ K' = 6 + 2 + 2 * m + 1 :=
      ⟨(K' - 8) / 2, by omega⟩
    · subst hm
      have hc := card_roots_le_of_critical hLQ hu (L := M + 1 + 1) (m := m) (by omega) hK'1 hK'2
        hl3 M
      have hev : CritEvent6 e (6 + 2 + 2 * m) w w' :=
        ⟨s₀, dvd_trans (pow_dvd_pow 3 (by omega)) hs₀, hK'1⟩
      have hT := hterm (6 + 2 + 2 * m) (mem_range.2 (by omega)) hev
      rw [show M - (M + 1 + 1 - (6 + 2) - m) = 6 + m by omega] at hc
      have h1 : (near : ℝ) ≤ 2 * (3 : ℝ) ^ (6 + m) := by exact_mod_cast hc
      have h2 : (3 : ℝ) * (2 * 3 ^ (6 + m)) ≤ 2 * (3 : ℝ) ^ ((6 + 2 + 2 * m + 6) / 2 + 1) := by
        rw [show (6 + 2 + 2 * m + 6) / 2 + 1 = (6 + m) + 2 by omega, pow_add _ (6 + m) 2]
        have : (0 : ℝ) < 3 ^ (6 + m) := by positivity
        nlinarith
      linarith
    · have := card_roots_eq_zero_of_critical hLQ hu (L := M + 1 + 1) (by omega) hK'1 hK'2 hl3
        (Or.inr ⟨m, by omega⟩) M
      have h0 : (near : ℝ) = 0 := by rw [hnear]; exact_mod_cast this
      rw [h0]; linarith

/-! ### The critical value tail with `α = 6` -/

open Classical in
/-- **The prefix critical point** (`α = 6`): some `σ` with `3^{6+⌊k/2⌋} ∣ F_k'(σ)`. -/
noncomputable def critPt6 (e k : ℕ) (p p' : List ℕ) : ℤ :=
  if h : ∃ σ : ℤ, (3 : ℤ) ^ (6 + k / 2) ∣ (pairPolyS e p p').derivative.eval σ then h.choose
  else 0

theorem critPt6_spec {e k : ℕ} {p p' : List ℕ}
    (h : ∃ σ : ℤ, (3 : ℤ) ^ (6 + k / 2) ∣ (pairPolyS e p p').derivative.eval σ) :
    (3 : ℤ) ^ (6 + k / 2) ∣ (pairPolyS e p p').derivative.eval (critPt6 e k p p') := by
  unfold critPt6
  rw [dif_pos h]
  exact h.choose_spec

/-- **The step** (`α = 6`). -/
def CritStep6 (e k : ℕ) (l l' : List ℕ) : Prop :=
  (3 : ℤ) ^ (k + 2) ∣
    (pairPolyS e (l.take k) (l'.take k)).eval (critPt6 e k (l.take k) (l'.take k)) +
    3 ^ (k + 1) * ((-1) ^ letterSum l - (-1) ^ letterSum l')

open Classical in
theorem critStep6_weight_le (e k : ℕ) (p p' : List ℕ) (hp : p.length = k) (hp' : p'.length = k) :
    ∑' q : ℕ × ℕ, letG q * (if CritStep6 e k (p ++ [q.1]) (p' ++ [q.2]) then (1 : ℝ) else 0)
      ≤ 5 / 9 := by
  set Xv : ℤ := (pairPolyS e p p').eval (critPt6 e k p p') with hXv
  have hstep : ∀ a b, CritStep6 e k (p ++ [a]) (p' ++ [b]) ↔ (3 : ℤ) ^ (k + 2) ∣ Xv +
      3 ^ (k + 1) * ((-1) ^ (letterSum p + (a + 1)) - (-1) ^ (letterSum p' + (b + 1))) := by
    intro a b
    unfold CritStep6
    rw [List.take_left' hp, List.take_left' hp', letterSum_append_single, letterSum_append_single]
  have e2 : (3 : ℤ) ^ (k + 2) = 3 ^ (k + 1) * 3 := by ring
  obtain ⟨g, hg⟩ : ∃ g : ℤ, ∀ a b, CritStep6 e k (p ++ [a]) (p' ++ [b]) →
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
        by_cases hc : CritStep6 e k (p ++ [q.1]) (p' ++ [q.2])
        · rw [if_pos hc, if_pos (hg q.1 q.2 hc)]
        · rw [if_neg hc, mul_zero]; split_ifs <;> positivity
    _ ≤ 5 / 9 := pairParity_le g _ _

/-- **Digit determination** (`α = 6`): the event passes the steps `5 ≤ k < K − 1`. -/
theorem critEvent6_prefixEv {e n K : ℕ} {W W' : List ℕ} (hW : W.length = n)
    (hW' : W'.length = n) (hK : K ≤ n + 1) (hq : DeepQuad e W W') (hE : CritEvent6 e K W W') :
    PrefixEv (CritStep6 e) 5 (K - 1) W W' := by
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
  set σ := critPt6 e k (W.take k) (W'.take k) with hσdef
  have hjk : 6 + k / 2 ≤ k + 3 := by omega
  have hjK : 6 + k / 2 ≤ K + 6 := by omega
  have hs₀F : (3 : ℤ) ^ (6 + k / 2) ∣ F.derivative.eval s₀ := dvd_trans (pow_dvd_pow 3 hjK) h1
  have hex : (3 : ℤ) ^ (6 + k / 2) ∣ Fk.derivative.eval s₀ := by
    have := dvd_sub hs₀F (dvd_trans (pow_dvd_pow 3 hjk) (hD s₀))
    simpa using this
  have hσk : (3 : ℤ) ^ (6 + k / 2) ∣ Fk.derivative.eval σ := critPt6_spec ⟨s₀, hex⟩
  have hσF : (3 : ℤ) ^ (6 + k / 2) ∣ F.derivative.eval σ := by
    have := dvd_add hσk (dvd_trans (pow_dvd_pow 3 hjk) (hD σ))
    simpa using this
  obtain ⟨v, G', h2v, hG'⟩ := deepQuad_derivTaylor hq
  have hclose : (3 : ℤ) ^ (6 + k / 2 - 6) ∣ σ - s₀ :=
    dvd_sub_of_taylor_roots hG' h2v (by omega) hσF hs₀F
  rw [show 6 + k / 2 - 6 = k / 2 by omega] at hclose
  obtain ⟨m, hm⟩ := hclose
  obtain ⟨u, w₃, H, -, hLC⟩ := deepQuad_localCub_at hq s₀
  have hFσ : (3 : ℤ) ^ (k + 2) ∣ F.eval σ := by
    rw [hLC σ, hm]
    refine dvd_add (dvd_add (dvd_add (dvd_add ?_ ?_) ?_) ?_) ?_
    · exact dvd_trans (pow_dvd_pow 3 hk2) h0
    · exact dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow 3 (by omega)) h1) _
    · exact dvd_trans (pow_dvd_pow 3 (show k + 2 ≤ 6 + 2 * (k / 2) by omega))
        ⟨u * m ^ 2, by ring⟩
    · exact dvd_trans (pow_dvd_pow 3 (show k + 2 ≤ 6 + 3 * (k / 2) by omega))
        ⟨w₃ * m ^ 3, by ring⟩
    · exact dvd_trans (pow_dvd_pow 3 (show k + 2 ≤ 6 + 1 + 4 * (k / 2) by omega))
        ⟨m ^ 4 * H.eval σ, by ring⟩
  have hT3 := pairPolyS_snoc_dvd e (u := W.take k) (u' := W'.take k) (hpl.trans hpl'.symm)
    (W[k]'(by omega)) (W'[k]'(by omega)) σ
  rw [hpl] at hT3
  have hT1σ := hT1 σ
  rw [hl, hl'] at hT1σ
  unfold CritStep6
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
/-- **The critical value tail of the deep quadratic stratum**: weight `≤ (5/9)^{K−6}`. -/
@[blueprint (title := "Objective B: the critical value of the deep quadratic stratum (v_3 c_2 = 6) vanishes mod 3^K with probability at most (5/9)^(K-6)")]
theorem deepQuadCritMass_le (e : ℕ) {n K : ℕ} (hK : K ≤ n + 1) :
    (∑' p : (Fin n → ℕ) × (Fin n → ℕ), wt p.1 * wt p.2 *
      (if DeepQuad e (List.ofFn p.1) (List.ofFn p.2) ∧
          CritEvent6 e K (List.ofFn p.1) (List.ofFn p.2) then (1 : ℝ) else 0)) ≤
      (5 / 9) ^ (K - 6) := by
  have hmass := prefixMass_le (CritStep6 e) 5 (ρ := 5 / 9) (by norm_num)
    (fun k _ l l' hl hl' => critStep6_weight_le e k l l' hl hl') n (K - 1) (by omega)
  rw [show K - 1 - 5 = K - 6 by omega] at hmass
  refine le_trans ?_ hmass
  unfold prefixMass
  refine Summable.tsum_le_tsum (fun p => ?_) (summable_wt_ite 1 (by norm_num) _)
    (summable_wt_ite 1 (by norm_num) _)
  have hw := mul_nonneg (wt_nonneg p.1) (wt_nonneg p.2)
  split_ifs with hE hP
  · exact le_rfl
  · exact absurd (critEvent6_prefixEv (by simp) (by simp) hK hE.1 hE.2) hP
  · simpa using hw
  · exact le_rfl

/-! ### The deep quadratic stratum is bounded -/

open Classical in
/-- The disk collision count restricted to the deep quadratic stratum. -/
noncomputable def diskCollDeepQuad (e n : ℕ) : ℝ :=
  ∑' p : (Fin n → ℕ) × (Fin n → ℕ), wt p.1 * wt p.2 *
    (if DeepQuad e (List.ofFn p.1) (List.ofFn p.2) then
      (3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) / 3 ^ n else 0)

open Classical in
/-- The disk collision count restricted to the very deep stratum. -/
noncomputable def diskCollVeryDeep (e n : ℕ) : ℝ :=
  ∑' p : (Fin n → ℕ) × (Fin n → ℕ), wt p.1 * wt p.2 *
    (if VeryDeep e (List.ofFn p.1) (List.ofFn p.2) then
      (3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) / 3 ^ n else 0)

theorem five_ninths_pow_sub_six_le (K : ℕ) :
    (5 / 9 : ℝ) ^ (K - 6) ≤ (9 / 5) ^ 6 * (25 / 81) ^ (K / 2) := by
  have h1 : (25 / 81 : ℝ) ^ (K / 2) = (5 / 9) ^ (2 * (K / 2)) := by rw [pow_mul]; norm_num
  rw [h1]
  have h2 : (5 / 9 : ℝ) ^ K ≤ (5 / 9) ^ (2 * (K / 2)) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h3 : (5 / 9 : ℝ) ^ (K - 6) ≤ (9 / 5) ^ 6 * (5 / 9) ^ K := by
    rcases Nat.lt_or_ge K 6 with hK6 | hK6
    · rw [show K - 6 = 0 by omega, pow_zero]
      have h4 : (5 / 9 : ℝ) ^ 6 ≤ (5 / 9) ^ K :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hK6.le
      have h5 : (9 / 5 : ℝ) ^ 6 * (5 / 9) ^ 6 ≤ (9 / 5) ^ 6 * (5 / 9) ^ K :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
      have h6 : (9 / 5 : ℝ) ^ 6 * (5 / 9) ^ 6 = 1 := by norm_num
      linarith
    · have : (5 / 9 : ℝ) ^ K = (5 / 9) ^ (K - 6) * (5 / 9) ^ 6 := by
        rw [← pow_add, Nat.sub_add_cancel hK6]
      rw [this]
      apply le_of_eq
      ring
  calc (5 / 9 : ℝ) ^ (K - 6) ≤ (9 / 5) ^ 6 * (5 / 9) ^ K := h3
    _ ≤ (9 / 5) ^ 6 * (5 / 9) ^ (2 * (K / 2)) := mul_le_mul_of_nonneg_left h2 (by positivity)

open Classical in
/-- **The deep quadratic stratum is bounded**, by an absolute constant, for every gap and depth
(unconditional). -/
@[blueprint (title := "Objective B: the deep quadratic Newton stratum (3^6 | c_1, v_3 c_2 = 6) of the disk collision count is bounded by an absolute constant, unconditionally")]
theorem diskCollDeepQuad_le (e n : ℕ) :
    diskCollDeepQuad e n ≤ 6561 + 162 * (9 / 5) ^ 6 * 27 := by
  set ind : ℕ → (Fin n → ℕ) × (Fin n → ℕ) → ℝ := fun K p => wt p.1 * wt p.2 *
    (if DeepQuad e (List.ofFn p.1) (List.ofFn p.2) ∧
      CritEvent6 e K (List.ofFn p.1) (List.ofFn p.2) then (1 : ℝ) else 0) with hind
  have hind0 : ∀ K p, 0 ≤ ind K p := fun K p => by
    simp only [hind]; have := wt_nonneg p.1; have := wt_nonneg p.2; split_ifs <;> positivity
  have hindle : ∀ K p, ind K p ≤ wt p.1 * wt p.2 := fun K p => by
    simp only [hind]; have := wt_nonneg p.1; have := wt_nonneg p.2
    split_ifs <;> nlinarith
  have hsind : ∀ K, Summable (ind K) := fun K =>
    Summable.of_nonneg_of_le (hind0 K) (hindle K) (hasSum_wt_prod n).summable
  have hpt : ∀ p : (Fin n → ℕ) × (Fin n → ℕ), wt p.1 * wt p.2 *
      (if DeepQuad e (List.ofFn p.1) (List.ofFn p.2) then
        (3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) / 3 ^ n else 0) ≤
      6561 * (wt p.1 * wt p.2) +
        ∑ K ∈ range (n + 2), 2 * (3 : ℝ) ^ ((K + 6) / 2 + 1) * ind K p := by
    intro p
    have hw : 0 ≤ wt p.1 * wt p.2 := mul_nonneg (wt_nonneg _) (wt_nonneg _)
    have hs0 : 0 ≤ ∑ K ∈ range (n + 2), 2 * (3 : ℝ) ^ ((K + 6) / 2 + 1) * ind K p :=
      sum_nonneg fun K _ => mul_nonneg (by positivity) (hind0 K p)
    by_cases hq : DeepQuad e (List.ofFn p.1) (List.ofFn p.2)
    · rw [if_pos hq]
      have hb := deepQuad_term_le (n := n) hq
      have heq : ∑ K ∈ range (n + 2), 2 * (3 : ℝ) ^ ((K + 6) / 2 + 1) * ind K p =
          wt p.1 * wt p.2 * ∑ K ∈ range (n + 2), 2 * (3 : ℝ) ^ ((K + 6) / 2 + 1) *
            (if CritEvent6 e K (List.ofFn p.1) (List.ofFn p.2) then 1 else 0) := by
        rw [mul_sum]
        refine sum_congr rfl fun K _ => ?_
        simp only [hind]
        by_cases hE : CritEvent6 e K (List.ofFn p.1) (List.ofFn p.2)
        · rw [if_pos hE, if_pos ⟨hq, hE⟩]; ring
        · rw [if_neg hE, if_neg (fun h => hE h.2)]; ring
      rw [heq]
      calc _ ≤ wt p.1 * wt p.2 * (6561 + ∑ K ∈ range (n + 2),
            2 * (3 : ℝ) ^ ((K + 6) / 2 + 1) *
              (if CritEvent6 e K (List.ofFn p.1) (List.ofFn p.2) then 1 else 0)) :=
            mul_le_mul_of_nonneg_left hb hw
        _ = _ := by ring
    · rw [if_neg hq, mul_zero]; nlinarith
  have hsR : Summable (fun p : (Fin n → ℕ) × (Fin n → ℕ) => 6561 * (wt p.1 * wt p.2) +
      ∑ K ∈ range (n + 2), 2 * (3 : ℝ) ^ ((K + 6) / 2 + 1) * ind K p) :=
    ((hasSum_wt_prod n).summable.mul_left 6561).add
      (summable_sum fun K _ => (hsind K).mul_left _)
  unfold diskCollDeepQuad
  calc _ ≤ ∑' p : (Fin n → ℕ) × (Fin n → ℕ), (6561 * (wt p.1 * wt p.2) +
        ∑ K ∈ range (n + 2), 2 * (3 : ℝ) ^ ((K + 6) / 2 + 1) * ind K p) :=
        Summable.tsum_le_tsum hpt (summable_stratum_term (DeepQuad e) e n) hsR
    _ = 6561 + ∑ K ∈ range (n + 2), 2 * (3 : ℝ) ^ ((K + 6) / 2 + 1) * ∑' p, ind K p := by
        rw [Summable.tsum_add ((hasSum_wt_prod n).summable.mul_left 6561)
          (summable_sum fun K _ => (hsind K).mul_left _), tsum_mul_left,
          (hasSum_wt_prod n).tsum_eq, mul_one,
          Summable.tsum_finsetSum fun K _ => (hsind K).mul_left _]
        congr 1
        exact sum_congr rfl fun K _ => tsum_mul_left
    _ ≤ 6561 + ∑ K ∈ range (n + 2), 162 * (9 / 5) ^ 6 * (75 / 81 : ℝ) ^ (K / 2) := by
        refine add_le_add le_rfl (sum_le_sum fun K hK => ?_)
        have hKn : K ≤ n + 1 := by have := mem_range.1 hK; omega
        have hk : ∑' p, ind K p ≤ (5 / 9) ^ (K - 6) := deepQuadCritMass_le e hKn
        have hk0 : 0 ≤ ∑' p, ind K p := tsum_nonneg (hind0 K)
        have hpow : (3 : ℝ) ^ ((K + 6) / 2 + 1) = 81 * 3 ^ (K / 2) := by
          rw [show (K + 6) / 2 + 1 = K / 2 + 4 by omega, pow_add]; ring
        calc 2 * (3 : ℝ) ^ ((K + 6) / 2 + 1) * ∑' p, ind K p
            ≤ 2 * (81 * 3 ^ (K / 2)) * ((9 / 5) ^ 6 * (25 / 81) ^ (K / 2)) := by
              rw [hpow]
              exact mul_le_mul_of_nonneg_left (hk.trans (five_ninths_pow_sub_six_le K))
                (by positivity)
          _ = 162 * (9 / 5) ^ 6 * (75 / 81 : ℝ) ^ (K / 2) := by
              rw [show (75 / 81 : ℝ) = 3 * (25 / 81) by norm_num, mul_pow]; ring
    _ ≤ 6561 + 162 * (9 / 5) ^ 6 * 27 := by
        rw [← mul_sum]
        have := sum_range_pow_half_le (x := 75 / 81) (by norm_num) (by norm_num) (n + 2)
        rw [show (2 : ℝ) / (1 - 75 / 81) = 27 by norm_num] at this
        have h0 : (0 : ℝ) ≤ 162 * (9 / 5) ^ 6 := by positivity
        nlinarith

/-! ### What remains: the very deep stratum -/

open Classical in
theorem diskCollDeep_term_le_split (e n : ℕ) (p : (Fin n → ℕ) × (Fin n → ℕ)) :
    wt p.1 * wt p.2 * (if DeepStratum e (List.ofFn p.1) (List.ofFn p.2) then
      (3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) / 3 ^ n else 0) ≤
    wt p.1 * wt p.2 * (if DeepQuad e (List.ofFn p.1) (List.ofFn p.2) then
      (3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) / 3 ^ n else 0) +
    wt p.1 * wt p.2 * (if VeryDeep e (List.ofFn p.1) (List.ofFn p.2) then
      (3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) / 3 ^ n else 0) := by
  have hq0 := stratum_term_nonneg (DeepQuad e (List.ofFn p.1) (List.ofFn p.2)) e n p
  have hv0 := stratum_term_nonneg (VeryDeep e (List.ofFn p.1) (List.ofFn p.2)) e n p
  by_cases hd : DeepStratum e (List.ofFn p.1) (List.ofFn p.2)
  · by_cases h7 : (3 : ℤ) ^ 7 ∣ (pairPolyS e (List.ofFn p.1) (List.ofFn p.2)).coeff 2
    · rw [if_pos hd, if_neg (fun h => h.2.2 h7), if_pos ⟨hd.1, h7⟩, mul_zero]; linarith
    · rw [if_pos hd, if_pos ⟨hd.1, hd.2, h7⟩, if_neg (fun h => h7 h.2), mul_zero]; linarith
  · rw [if_neg hd, mul_zero]; linarith

open Classical in
/-- `diskCollDeep ≤ diskCollDeepQuad + diskCollVeryDeep`. -/
theorem diskCollDeep_le_split (e n : ℕ) :
    diskCollDeep e n ≤ diskCollDeepQuad e n + diskCollVeryDeep e n := by
  unfold diskCollDeep diskCollDeepQuad diskCollVeryDeep
  have hsq := summable_stratum_term (DeepQuad e) e n
  have hsv := summable_stratum_term (VeryDeep e) e n
  rw [← Summable.tsum_add hsq hsv]
  exact Summable.tsum_le_tsum (diskCollDeep_term_le_split e n)
    (summable_stratum_term (DeepStratum e) e n) (hsq.add hsv)

/-- **Open node (lap 33): the very deep stratum is bounded.**  `VeryDeep`: `3^6 ∣ c_1`,
`3^7 ∣ c_2`.  For `v_3(e) = 1` the cubic coefficient has valuation exactly `6`
(`newton_height`), so `F''` has a unique simple zero `t` in the disk (an inflection point) and the
local form at `t` is `V + W x + 3^6 u x³ + 3^8 x⁴(⋯)`: a triple cluster needs both `W` and `V`
small, i.e. joint digits of `(F', F)` at a prefix-determined inflection point (the step weight of a
value digit together with a derivative digit is `≤ Σ_j 4^{−j}(64/63)² ≈ 0.344` by the bijection
`A mod 6 ↦ ((−1)^A, A(−1)^{A−1} mod 3)`).  For `v_3(e) ≥ 2` the Weierstrass degree can reach
`3^{v_3(e)}`.

Probe (`experiments/collatz_mirror/sibling_l2/deep.py`, `n = 9`, 100k pairs, lap 33): very deep
mass `0.000` (`e = 3`), `0.211` (`e = 9`), `1.487` (`e = 27`); the deep quadratic part (now a
theorem) carries `0.022`, `0.277`, `0.015`.  Split by `(v_3 c_3, v_3 c_2)` (`vdeep.py`, seed 2):
`e = 9`: `(7, 7)` carries `0.219` of `0.233` (max contribution `729`: the linear signature
`v_3 c_1 = 6`); `e = 27`: `(8, 7)` `1.305` (max `13122`), `(8, 8)` `0.270`, `(9, 7)` `0.029`;
`e = 3`: every very deep pair has `v_3 c_3 = 6` and contributed `0`.  Next layer (plan): `Lin6`
(`v_3 c_1 = 6`; `F'` has valuation `6` on the disk, `≤ 3^6` roots), `Q_7` (`v_3 c_2 = 7`,
`3^7 ∣ c_1, c_3`: this file at `α = 7`), `Cubic7` (`v_3 c_3 = 6`, only `v_3 e = 1`), `Deep8`
(`3^7 ∣ c_1`, `3^8 ∣ c_2`). -/
def VeryDeepBounded : Prop := ∃ C : ℝ, ∀ e n : ℕ, 3 ∣ e → diskCollVeryDeep e n ≤ C * (e + 1)

/-- **Edge: the deep stratum rests on its very deep part.** -/
@[blueprint (title := "Objective B: DeepStratumBounded follows from VeryDeepBounded (the deep quadratic part is bounded unconditionally)")]
theorem deepStratumBounded_of_veryDeep (h : VeryDeepBounded) : DeepStratumBounded := by
  obtain ⟨C, hC⟩ := h
  refine ⟨6561 + 162 * (9 / 5) ^ 6 * 27 + |C|, fun e n he => ?_⟩
  have he1 : (1 : ℝ) ≤ e + 1 := by have : (0 : ℝ) ≤ e := e.cast_nonneg; linarith
  have h1 := diskCollDeep_le_split e n
  have h2 := diskCollDeepQuad_le e n
  have h3 := hC e n he
  have hCa : C * (e + 1) ≤ |C| * (e + 1) :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
  have hB : (0 : ℝ) ≤ 6561 + 162 * (9 / 5) ^ 6 * 27 := by positivity
  nlinarith

/-- **`DiskMeanBounded` now rests on the very deep stratum alone.** -/
theorem diskMeanBounded_of_veryDeep (h : VeryDeepBounded) : DiskMeanBounded :=
  diskMeanBounded_of_deep (deepStratumBounded_of_veryDeep h)

end NormalNumbers.CollatzMirror.Sibling
