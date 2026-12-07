/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.CubicCritLoc

/-!
# `Cubic7`: the class-local critical steps (lane G, lap 42)

At the critical level `l` of the inflection form, `G'` has two critical points near `t`, in the
classes `t ± 3^l y_c + 3^{l+1} ℤ`.  In one class ball `B = t + 3^l c + 3^{l+1} ℤ`, `G'` is linear
with slope valuation `8 + 2l` in the ball variable (`G^{[2]}` has exact valuation `7 + l` on `B`),
so two points of `B` where `3^N ∣ G'` are congruent mod `3^{N − 7 − l}`
(`cubic_critBall_close`).

The critical step at `k` reads the value of `F_{k+1}` at a prefix point `σ_k`: a point of the
ball around the prefix inflection point `InflPt e k + 3^l c` where `3^{k+3} ∣ F_k'`.  If the pair
has a critical point `s₀ ∈ B` of depth `K` (`CritEvLoc`), then for `5 + 2l ≤ k`,
`8 + 3l ≤ 2k`, `k + 2 ≤ K`, the prefix point is within `3^{k−4−l}` of `s₀` and
`3^{k+2} ∣ F_{k+1}(σ_k)` (`cubic_critSteps`).  The step has fresh-letter weight `≤ 5/9`
(`valStepAt_weight_le`, for any prefix-determined point).
-/

namespace NormalNumbers.CollatzMirror.Sibling

open Finset Polynomial

/-! ### The value step at a prefix-determined point -/

/-- The value step at the point `pt k (prefix)` read from the `k`-prefixes. -/
def ValStepAt (pt : ℕ → List ℕ → List ℕ → ℤ) (e k : ℕ) (l l' : List ℕ) : Prop :=
  (3 : ℤ) ^ (k + 2) ∣ (pairPolyS e l l').eval (pt k (l.take k) (l'.take k))

open Classical in
/-- **The value step at any prefix-determined point has weight `≤ 5/9`.** -/
theorem valStepAt_weight_le (pt : ℕ → List ℕ → List ℕ → ℤ) (e k : ℕ) (p p' : List ℕ)
    (hp : p.length = k) (hp' : p'.length = k) :
    ∑' q : ℕ × ℕ, letG q * (if ValStepAt pt e k (p ++ [q.1]) (p' ++ [q.2]) then (1 : ℝ) else 0)
      ≤ 5 / 9 := by
  set σ := pt k p p' with hσ
  have hstep : ∀ a b, ValStepAt pt e k (p ++ [a]) (p' ++ [b]) → (3 : ℤ) ^ (k + 2) ∣
      (pairPolyS e p p').eval σ +
      3 ^ (k + 1) * ((-1) ^ (letterSum p + (a + 1)) - (-1) ^ (letterSum p' + (b + 1))) := by
    intro a b h
    unfold ValStepAt at h
    rw [List.take_left' hp, List.take_left' hp', ← hσ] at h
    have hs := pairPolyS_snoc_dvd e (u := p) (u' := p') (hp.trans hp'.symm) a b σ
    rw [hp] at hs
    have key : (pairPolyS e p p').eval σ +
        3 ^ (k + 1) * ((-1) ^ (letterSum p + (a + 1)) - (-1) ^ (letterSum p' + (b + 1))) =
        (pairPolyS e (p ++ [a]) (p' ++ [b])).eval σ -
        ((pairPolyS e (p ++ [a]) (p' ++ [b])).eval σ - (pairPolyS e p p').eval σ -
          3 ^ (k + 1) * ((-1) ^ (letterSum p + (a + 1)) - (-1) ^ (letterSum p' + (b + 1)))) := by
      ring
    rw [key]; exact dvd_sub h hs
  have e2 : (3 : ℤ) ^ (k + 2) = 3 ^ (k + 1) * 3 := by ring
  by_cases hX : (3 : ℤ) ^ (k + 1) ∣ (pairPolyS e p p').eval σ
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

/-! ### The prefix inflection point is close to `t` -/

/-- **The prefix inflection point approximates `t`.**  Shape at `M`, `v_3 c_3 = M + 6`,
`3^P ∣ F^{[2]}(t)`, `M + 2 ≤ k`, `k + 5 ≤ P`, `k ≤ n`: `3^{k+5−(M+7)} ∣ InflPt e k − t`. -/
theorem inflPt_close {M e n P : ℕ} {W W' : List ℕ} (hW : W.length = n) (hW' : W'.length = n)
    (hF : ShapeAt M (pairPolyS e W W')) (h3 : ¬ (3 : ℤ) ^ (M + 7) ∣ (pairPolyS e W W').coeff 3)
    {t : ℤ} (hP : (3 : ℤ) ^ P ∣ (hasseDeriv 2 (pairPolyS e W W')).eval t) (k : ℕ)
    (hkM : M + 2 ≤ k) (hkP : k + 5 ≤ P) (hkn : k ≤ n) :
    (3 : ℤ) ^ (k + 5 - (M + 7)) ∣ InflPt e k (W.take k) (W'.take k) - t := by
  set F := pairPolyS e W W' with hFdef
  set σ := InflPt e k (W.take k) (W'.take k) with hσdef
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
  exact dvd_sub_of_taylor_roots hG hu (by omega) hσF htP

/-! ### Critical points in a class ball -/

section Ball

variable {G : ℤ[X]}

/-- **`G^{[2]}` has exact valuation `7 + l` on the class ball `t + 3^l c + 3^{l+1} ℤ`.** -/
theorem cubic_hasse_two_ball (hG : CubicShape G) {t c z : ℤ} {l : ℕ} (hc : ¬ (3 : ℤ) ∣ c)
    (hP : (3 : ℤ) ^ (8 + l) ∣ (hasseDeriv 2 G).eval t) :
    ∃ v : ℤ, ¬ (3 : ℤ) ∣ v ∧
      (hasseDeriv 2 G).eval (t + 3 ^ l * c + 3 ^ (l + 1) * z) = 3 ^ (7 + l) * v := by
  obtain ⟨u₀, hu₀3, hu₀⟩ := hG.unit
  obtain ⟨q, hq⟩ := hG.hasse_three_sub t
  have h3t : (hasseDeriv 3 G).eval t = 3 ^ 6 * (u₀ + 3 * q) := by
    linear_combination hq + hu₀
  obtain ⟨r, hr, hexp⟩ := eval_add_taylor_trunc (hasseDeriv 2 G) t (3 ^ l * (c + 3 * z)) 2
    (d := (3 : ℤ) ^ 8) fun j hj => by
      rw [hasseDeriv_hasseDeriv_eval]
      exact dvd_mul_of_dvd_right (hG.hasse_dvd_eight (by omega) t) _
  obtain ⟨r', rfl⟩ := hr
  obtain ⟨g, hg⟩ := hP
  have hpt : t + 3 ^ l * c + 3 ^ (l + 1) * z = t + 3 ^ l * (c + 3 * z) := by ring
  refine ⟨(u₀ + 3 * q) * (c + 3 * z) + 3 * (g + 3 ^ l * (c + 3 * z) ^ 2 * r'), ?_, ?_⟩
  · refine three_not_dvd_unit_add ?_
    intro h
    rcases (Int.prime_three.dvd_mul).1 h with h' | h'
    · exact three_not_dvd_unit_add hu₀3 h'
    · exact three_not_dvd_unit_add hc h'
  · rw [hpt, hexp]
    simp only [sum_range_succ, sum_range_zero, zero_add, hasseDeriv_zero, LinearMap.id_apply,
      pow_zero, mul_one, pow_one]
    rw [hasseDeriv_hasseDeriv_eval, show (1 + 2 : ℕ) = 3 from rfl, h3t, hg]
    norm_num [Nat.choose]
    ring

/-- **Critical points in one class ball are close.**  If `σ, s₀` lie in the ball
`t + 3^l c + 3^{l+1} ℤ` (`3 ∤ c`, `3^{8+l} ∣ G^{[2]}(t)`) and `3^N ∣ G'` at both, `8 + 2l ≤ N`,
then `3^{N − 7 − l} ∣ σ − s₀`. -/
theorem cubic_critBall_close (hG : CubicShape G) {t c z σ : ℤ} {l N : ℕ} (hc : ¬ (3 : ℤ) ∣ c)
    (hP : (3 : ℤ) ^ (8 + l) ∣ (hasseDeriv 2 G).eval t)
    (hσ : (3 : ℤ) ^ (l + 1) ∣ σ - (t + 3 ^ l * c + 3 ^ (l + 1) * z)) (hN : 8 + 2 * l ≤ N)
    (h1 : (3 : ℤ) ^ N ∣ G.derivative.eval σ)
    (h2 : (3 : ℤ) ^ N ∣ G.derivative.eval (t + 3 ^ l * c + 3 ^ (l + 1) * z)) :
    (3 : ℤ) ^ (N - 7 - l) ∣ σ - (t + 3 ^ l * c + 3 ^ (l + 1) * z) := by
  set s₀ := t + 3 ^ l * c + 3 ^ (l + 1) * z with hs₀
  obtain ⟨v, hv3, hv⟩ := cubic_hasse_two_ball hG (z := z) hc hP
  rw [← hs₀] at hv
  obtain ⟨w, hw⟩ := hσ
  set D := G.derivative.comp (C s₀ + C ((3 : ℤ) ^ (l + 1)) * X) with hD
  have hDc : ∀ j, D.coeff j = (hasseDeriv j G.derivative).eval s₀ * (3 ^ (l + 1)) ^ j :=
    fun j => coeff_comp_affine _ _ _ j
  have hHd : ∀ j, (hasseDeriv j G.derivative).eval s₀ =
      ((j + 1).choose j : ℤ) * (hasseDeriv (j + 1) G).eval s₀ := by
    intro j
    rw [← hasseDeriv_one, hasseDeriv_hasseDeriv_eval]
  have hD1 : D.coeff 1 = (2 * v) * 3 ^ (8 + 2 * l) := by
    rw [hDc, hHd, show (1 + 1 : ℕ) = 2 from rfl, hv]
    norm_num [Nat.choose]
    ring
  have hDk : ∀ j, 2 ≤ j → (3 : ℤ) ^ (8 + 2 * l + 1) ∣ D.coeff j := by
    intro j hj
    rw [hDc, hHd]
    rcases Nat.lt_or_ge j 3 with hj3 | hj3
    · obtain rfl : j = 2 := by omega
      rw [show (2 + 1 : ℕ) = 3 from rfl]
      have h6 := hG.hasse_three_dvd s₀
      have : (3 : ℤ) ^ (8 + 2 * l + 1) = 3 * 3 ^ 6 * (3 ^ (l + 1)) ^ 2 := by ring
      rw [this]
      refine mul_dvd_mul (mul_dvd_mul ⟨1, by norm_num [Nat.choose]⟩ h6) dvd_rfl
    · have h8 := hG.hasse_dvd_eight (show 4 ≤ j + 1 by omega) s₀
      have hpow : (3 : ℤ) ^ (8 + 2 * l + 1) ∣ 3 ^ 8 * (3 ^ (l + 1)) ^ j := by
        rw [← pow_mul, ← pow_add]; exact pow_dvd_pow 3 (by nlinarith)
      exact dvd_trans hpow (by
        exact mul_dvd_mul (dvd_mul_of_dvd_right h8 _) dvd_rfl)
  have hu2 : ¬ (3 : ℤ) ∣ 2 * v := by
    intro h
    rcases (Int.prime_three.dvd_mul).1 h with h' | h'
    · norm_num at h'
    · exact hv3 h'
  obtain ⟨Gt, hGt⟩ := taylorForm_of_coeff hD1 hDk
  have hev : ∀ y : ℤ, D.eval y = G.derivative.eval (s₀ + 3 ^ (l + 1) * y) := fun y => by
    simp [hD, eval_comp]
  have hw' : σ = s₀ + 3 ^ (l + 1) * w := by linear_combination hw
  have hr1 : (3 : ℤ) ^ N ∣ D.eval w := by rw [hev, ← hw']; exact h1
  have hr2 : (3 : ℤ) ^ N ∣ D.eval 0 := by rw [hev]; simpa using h2
  obtain ⟨m, hm⟩ := dvd_sub_of_taylor_roots hGt hu2 hN hr1 hr2
  refine ⟨m, ?_⟩
  rw [hw, sub_zero] at *
  rw [hm, ← mul_assoc, ← pow_add]
  congr 2
  omega

end Ball

/-! ### The class-local prefix critical point and the critical steps -/

open Classical in
/-- The class-local prefix critical point: a point of the ball `InflPt e k + 3^l c + 3^{l+1} ℤ`
where `3^{k+3} ∣ F_k'`, if there is one. -/
noncomputable def CritPtC (e l : ℕ) (c : ℤ) (k : ℕ) (p p' : List ℕ) : ℤ :=
  if h : ∃ σ : ℤ, (3 : ℤ) ^ (l + 1) ∣ σ - (InflPt e k p p' + 3 ^ l * c) ∧
      (3 : ℤ) ^ (k + 3) ∣ (pairPolyS e p p').derivative.eval σ then h.choose else 0

theorem critPtC_spec {e l : ℕ} {c : ℤ} {k : ℕ} {p p' : List ℕ}
    (h : ∃ σ : ℤ, (3 : ℤ) ^ (l + 1) ∣ σ - (InflPt e k p p' + 3 ^ l * c) ∧
      (3 : ℤ) ^ (k + 3) ∣ (pairPolyS e p p').derivative.eval σ) :
    (3 : ℤ) ^ (l + 1) ∣ CritPtC e l c k p p' - (InflPt e k p p' + 3 ^ l * c) ∧
      (3 : ℤ) ^ (k + 3) ∣ (pairPolyS e p p').derivative.eval (CritPtC e l c k p p') := by
  unfold CritPtC
  rw [dif_pos h]
  exact h.choose_spec

/-- **The class-local critical steps.**  A pair of `CubicShape` with an approximate inflection
point `t` (`3^P ∣ F^{[2]}(t)`) and a critical point `s₀ = t + 3^l c + 3^{l+1} z` of depth `K`
(`3^{K+8+2l} ∣ F'(s₀)`, `3^K ∣ F(s₀)`) passes the value step at the class-local prefix critical
point for every `k` with `5 + 2l ≤ k`, `8 + 3l ≤ 2k`, `k + 2 ≤ K`, `k + 5 ≤ P`, `k < n`. -/
theorem cubic_critSteps {e n K l P : ℕ} {W W' : List ℕ} (hW : W.length = n)
    (hW' : W'.length = n) (hG : CubicShape (pairPolyS e W W')) {t c z : ℤ} (hc : ¬ (3 : ℤ) ∣ c)
    (hP : (3 : ℤ) ^ P ∣ (hasseDeriv 2 (pairPolyS e W W')).eval t)
    (h1 : (3 : ℤ) ^ (K + (8 + 2 * l)) ∣
      (pairPolyS e W W').derivative.eval (t + 3 ^ l * c + 3 ^ (l + 1) * z))
    (h0 : (3 : ℤ) ^ K ∣ (pairPolyS e W W').eval (t + 3 ^ l * c + 3 ^ (l + 1) * z))
    (k : ℕ) (hk1 : 5 + 2 * l ≤ k) (hk2 : 8 + 3 * l ≤ 2 * k) (hkK : k + 2 ≤ K)
    (hkP : k + 5 ≤ P) (hkn : k < n) :
    ValStepAt (CritPtC e l c) e k (W.take (k + 1)) (W'.take (k + 1)) := by
  set F := pairPolyS e W W' with hFdef
  set s₀ := t + 3 ^ l * c + 3 ^ (l + 1) * z with hs₀
  have htk : (W.take (k + 1)).take k = W.take k := by rw [List.take_take]; congr 1; omega
  have htk' : (W'.take (k + 1)).take k = W'.take k := by rw [List.take_take]; congr 1; omega
  unfold ValStepAt
  rw [htk, htk']
  set τ := InflPt e k (W.take k) (W'.take k) with hτdef
  have hτ : (3 : ℤ) ^ (k - 2) ∣ τ - t := by
    have := inflPt_close (M := 0) hW hW' hG.1 hG.2.2.2 hP k (by omega) hkP (by omega)
    rwa [show k + 5 - (0 + 7) = k - 2 by omega] at this
  have hτl : (3 : ℤ) ^ (l + 1) ∣ τ - t := dvd_trans (pow_dvd_pow 3 (by omega)) hτ
  have hT1 : ∀ s, (3 : ℤ) ^ (k + 3) ∣ F.derivative.eval s -
      (pairPolyS e (W.take k) (W'.take k)).derivative.eval s := fun s => by
    have := deriv_pairPolyS_take_dvd e (k := k) (W := W) (W' := W') (by omega) (by omega) s
    simpa [← hFdef] using this
  have h1k : (3 : ℤ) ^ (k + 3) ∣ F.derivative.eval s₀ :=
    dvd_trans (pow_dvd_pow 3 (by omega)) h1
  -- the prefix critical point exists (`s₀` is one)
  have hex : ∃ σ : ℤ, (3 : ℤ) ^ (l + 1) ∣ σ - (τ + 3 ^ l * c) ∧
      (3 : ℤ) ^ (k + 3) ∣ (pairPolyS e (W.take k) (W'.take k)).derivative.eval σ := by
    refine ⟨s₀, ?_, ?_⟩
    · have : s₀ - (τ + 3 ^ l * c) = -(τ - t) + 3 ^ (l + 1) * z := by rw [hs₀]; ring
      rw [this]; exact dvd_add (dvd_neg.2 hτl) (dvd_mul_right _ _)
    · have := dvd_sub h1k (hT1 s₀)
      simpa using this
  obtain ⟨hσc, hσk⟩ := critPtC_spec hex
  set σ := CritPtC e l c k (W.take k) (W'.take k) with hσdef
  have hσball : (3 : ℤ) ^ (l + 1) ∣ σ - s₀ := by
    have : σ - s₀ = (σ - (τ + 3 ^ l * c)) + (τ - t) - 3 ^ (l + 1) * z := by rw [hs₀]; ring
    rw [this]
    exact dvd_sub (dvd_add hσc hτl) (dvd_mul_right _ _)
  have hσF : (3 : ℤ) ^ (k + 3) ∣ F.derivative.eval σ := by
    have := dvd_add hσk (hT1 σ)
    simpa using this
  have hP8 : (3 : ℤ) ^ (8 + l) ∣ (hasseDeriv 2 F).eval t := dvd_trans (pow_dvd_pow 3 (by omega)) hP
  have hclose := cubic_critBall_close hG hc hP8 hσball (N := k + 3) (by omega) hσF h1k
  obtain ⟨m, hm⟩ := hclose
  set δ := k + 3 - 7 - l with hδ
  have hx : σ = s₀ + 3 ^ δ * m := by linear_combination hm
  -- the value at `σ`
  obtain ⟨v, -, hv⟩ := cubic_hasse_two_ball hG (z := z) hc hP8
  rw [← hs₀] at hv
  have hH2 : (3 : ℤ) ^ (7 + l) ∣ (hasseDeriv 2 F).eval s₀ := ⟨v, hv⟩
  have hH3 := hG.hasse_three_dvd s₀
  have hH4 : ∀ j, 4 ≤ j → (3 : ℤ) ^ 8 ∣ (hasseDeriv j F).eval s₀ := fun j hj =>
    hG.hasse_dvd_eight hj s₀
  have hFσ : (3 : ℤ) ^ (k + 2) ∣ F.eval σ := by
    obtain ⟨r, hr, hFx⟩ := eval_add_taylor_trunc F s₀ (3 ^ δ * m) 4 (d := (3 : ℤ) ^ 8) hH4
    rw [hx, hFx]
    simp only [sum_range_succ, sum_range_zero, zero_add, hasseDeriv_zero, LinearMap.id_apply,
      hasseDeriv_one, pow_zero, mul_one, pow_one]
    refine dvd_add (dvd_add (dvd_add (dvd_add ?_ ?_) ?_) ?_) ?_
    · exact dvd_trans (pow_dvd_pow 3 (by omega)) h0
    · have := dvd_term_pow (m := m) (j := 1) h1 rfl (show k + 2 ≤ K + (8 + 2 * l) + δ * 1 by omega)
      simpa using this
    · exact dvd_term_pow (m := m) (j := 2) hH2 rfl (show k + 2 ≤ 7 + l + δ * 2 by omega)
    · exact dvd_term_pow (m := m) (j := 3) hH3 rfl (show k + 2 ≤ 6 + δ * 3 by omega)
    · rw [mul_comm]; exact dvd_term_pow (m := m) (j := 4) hr rfl (show k + 2 ≤ 8 + δ * 4 by omega)
  have h2 := eval_pairPolyS_take_dvd e (k := k + 1) (W := W) (W' := W') (by omega) (by omega) σ
  simp only [← hFdef] at h2
  have := dvd_sub hFσ h2
  simpa using this

end NormalNumbers.CollatzMirror.Sibling
