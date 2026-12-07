/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.NewtonHeight
import NormalNumbers.CollatzMirror.QuadraticCount

/-!
# The quadratic stratum: every pair has a critical point in local quadratic form (lane G, lap 31)

For a word pair with disk polynomial `F = pairPolyS e w w'` (coefficients `c_k`, `3^{2k} ∣ c_k`),
the **quadratic stratum** is `3^5 ∣ c_1`, `v_3(c_2) = 5`: the Newton polygon on the disk has its
last minimal vertex at index `2` (for `v_3(e) = 1` the only alternatives are index `1`, done by
`card_roots_le_of_taylor`, and index `3`, by `newton_height`).

* `exists_root_of_taylor` (Hensel lifting in Taylor form): `c + 3^t u s + 3^{t+1} s² G(s)` with
  `3 ∤ u`, `3^t ∣ c` has roots mod every `3^{t+L}`.
* `localQuad_of_taylor`: Taylor expansion at `s₀` gives the local form `LocalQuad` as soon as the
  second Hasse derivative at `s₀` is `3^α u` and the higher ones are divisible by `3^{α+1}`.
* `quadStratum_localQuad` (**critical points exist**): a pair in the quadratic stratum has, for
  every `L`, an integer `s₀` with `3^L ∣ F'(s₀)` at which `F` is in local quadratic form with
  `α = 5`.  So `card_roots_le_of_critical` applies: the pair's disk contribution is at most
  `2·3^{(K+5)/2}` where `K` is the valuation of its critical value `F(s₀)`.

What is left for the quadratic stratum is probabilistic: the critical value tail
`QuadCriticalTail` (open node below; English proof by first-letter parity in its docstring).
-/

namespace NormalNumbers.CollatzMirror.Sibling

open Finset Polynomial
open NormalNumbers.CollatzMirror.Ratio (wt wt_nonneg)

theorem three_dvd_one_sub_sq {u : ℤ} (hu : ¬ (3 : ℤ) ∣ u) : (3 : ℤ) ∣ 1 - u ^ 2 := by
  have hr : u % 3 = 1 ∨ u % 3 = 2 := by omega
  obtain ⟨a, ha⟩ : ∃ a, u = 3 * a + u % 3 := ⟨u / 3, by omega⟩
  rcases hr with hr | hr <;> rw [hr] at ha
  · exact ⟨-(3 * a ^ 2 + 2 * a), by rw [ha]; ring⟩
  · exact ⟨-(3 * a ^ 2 + 4 * a + 1), by rw [ha]; ring⟩

/-- **Hensel lifting in Taylor form.**  If `F = c + 3^t u s + 3^{t+1} s² G(s)` with `3 ∤ u` and
`3^t ∣ c`, then `F` has a root mod `3^{t+L}` for every `L`. -/
theorem exists_root_of_taylor {F : ℤ[X]} {t : ℕ} {c u : ℤ} {G : ℤ[X]}
    (hF : F = C c + C u * 3 ^ t * X + 3 ^ (t + 1) * (X ^ 2 * G)) (hu : ¬ (3 : ℤ) ∣ u)
    (hc : (3 : ℤ) ^ t ∣ c) (L : ℕ) : ∃ s : ℤ, (3 : ℤ) ^ (t + L) ∣ F.eval s := by
  induction L with
  | zero => exact ⟨0, by rw [DiskTaylor.eval hF]; simpa using hc⟩
  | succ L ih =>
    obtain ⟨s, k, hk⟩ := ih
    obtain ⟨q, hq⟩ := Polynomial.sub_dvd_eval_sub (s + 3 ^ L * (-(k * u))) s (X ^ 2 * G)
    obtain ⟨w, hw⟩ := three_dvd_one_sub_sq hu
    refine ⟨s + 3 ^ L * (-(k * u)), ⟨k * w - k * u * q, ?_⟩⟩
    have e0 := DiskTaylor.eval hF s
    have e1 := DiskTaylor.eval hF (s + 3 ^ L * (-(k * u)))
    simp only [eval_mul, eval_pow, eval_X] at hq
    rw [e1]
    have h1 : (3 : ℤ) ^ (t + (L + 1)) = 3 ^ t * 3 ^ L * 3 := by ring
    have h2 : (3 : ℤ) ^ (t + L) = 3 ^ t * 3 ^ L := by ring
    have h3 : (3 : ℤ) ^ (t + 1) = 3 ^ t * 3 := by ring
    rw [h2] at hk
    rw [h1, h3]
    rw [h3] at e0
    linear_combination -e0 + hk + 3 ^ t * 3 * hq + (3 ^ t * 3 ^ L * k) * hw

/-- A polynomial whose linear coefficient is `3^t u` and whose higher coefficients are divisible
by `3^{t+1}` is in Taylor form. -/
theorem taylorForm_of_coeff {P : ℤ[X]} {t : ℕ} {u : ℤ} (h1 : P.coeff 1 = u * 3 ^ t)
    (hk : ∀ k, 2 ≤ k → (3 : ℤ) ^ (t + 1) ∣ P.coeff k) :
    ∃ G : ℤ[X], P = C (P.coeff 0) + C u * 3 ^ t * X + 3 ^ (t + 1) * (X ^ 2 * G) := by
  set R := P - (C (P.coeff 0) + C u * 3 ^ t * X) with hRdef
  have h3t : ((3 : ℤ[X]) ^ t) = C (3 ^ t) := by simp
  have hRc : ∀ d, R.coeff d = if d < 2 then 0 else P.coeff d := by
    intro d
    rw [hRdef, h3t, mul_comm (C u) (C _), ← map_mul]
    simp only [coeff_sub, coeff_add, coeff_C, coeff_C_mul_X]
    rcases d with _ | _ | d <;> simp [h1, mul_comm]
  have hX : X ^ 2 ∣ R := X_pow_dvd_iff.2 fun d hd => by rw [hRc, if_pos hd]
  obtain ⟨R', hR'⟩ := hX
  have hC : C ((3 : ℤ) ^ (t + 1)) ∣ R' := (C_dvd_iff_dvd_coeff _ _).2 fun i => by
    have : R'.coeff i = R.coeff (i + 2) := by rw [hR', coeff_X_pow_mul]
    rw [this, hRc, if_neg (by omega)]; exact hk _ (by omega)
  obtain ⟨G, hG⟩ := hC
  refine ⟨G, ?_⟩
  have : P = C (P.coeff 0) + C u * 3 ^ t * X + R := by rw [hRdef]; ring
  refine this.trans ?_
  rw [hR', hG, map_pow, show (C (3 : ℤ)) = 3 from rfl]; ring

/-- **The local quadratic form from the Taylor expansion at `s₀`.** -/
theorem localQuad_of_taylor (F : ℤ[X]) (s₀ : ℤ) {α : ℕ} {u : ℤ}
    (h2 : (hasseDeriv 2 F).eval s₀ = 3 ^ α * u)
    (hk : ∀ k, 3 ≤ k → (3 : ℤ) ^ (α + 1) ∣ (hasseDeriv k F).eval s₀) :
    ∃ G : ℤ[X], LocalQuad F (F.eval s₀) (F.derivative.eval s₀) u s₀ α G := by
  set T := taylor s₀ F with hT
  set R := T - (C (F.eval s₀) + C (F.derivative.eval s₀) * X + C (3 ^ α * u) * X ^ 2) with hRdef
  have hR0 : ∀ d, d < 3 → R.coeff d = 0 := by
    intro d hd
    simp only [hRdef, coeff_sub, coeff_add, coeff_C, coeff_C_mul_X, coeff_C_mul_X_pow]
    interval_cases d
    · simp [hT, taylor_coeff_zero]
    · simp [hT, taylor_coeff_one]
    · simp [hT, taylor_coeff, h2]
  have hR3 : ∀ d, 3 ≤ d → R.coeff d = T.coeff d := by
    intro d hd
    have h1 : d ≠ 0 := by omega
    have h2' : d ≠ 1 := by omega
    have h3 : d ≠ 2 := by omega
    simp only [hRdef, coeff_sub, coeff_add, coeff_C, coeff_C_mul, coeff_X, coeff_X_pow]
    rw [if_neg h1, if_neg (Ne.symm h2'), if_neg h3]; ring
  have hX : X ^ 3 ∣ R := X_pow_dvd_iff.2 fun d hd => hR0 d hd
  obtain ⟨R', hR'⟩ := hX
  have hC : C ((3 : ℤ) ^ (α + 1)) ∣ R' := (C_dvd_iff_dvd_coeff _ _).2 fun i => by
    have : R'.coeff i = R.coeff (i + 3) := by rw [hR', coeff_X_pow_mul]
    rw [this, hR3 _ (by omega), hT, taylor_coeff]; exact hk _ (by omega)
  obtain ⟨G', hG'⟩ := hC
  refine ⟨G'.comp (X - C s₀), fun s => ?_⟩
  have hev : F.eval s = T.eval (s - s₀) := by rw [hT, taylor_eval, sub_add_cancel]
  have hTe : T = C (F.eval s₀) + C (F.derivative.eval s₀) * X + C (3 ^ α * u) * X ^ 2 +
      X ^ 3 * (C (3 ^ (α + 1)) * G') := by
    rw [← hG', ← hR', hRdef]; ring
  rw [hev, hTe]
  simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow, eval_sub, eval_comp]
  ring

/-! ### The disk polynomial -/

theorem C_dvd_eval {P : ℤ[X]} {a : ℤ} (h : C a ∣ P) (s : ℤ) : a ∣ P.eval s := by
  obtain ⟨Q, rfl⟩ := h; rw [eval_mul, eval_C]; exact dvd_mul_right _ _

/-- Every Hasse derivative `F^{[k]}` of the disk polynomial is divisible by `3^{2k}`. -/
theorem hasseDeriv_pairPolyS_dvd (e k : ℕ) (w w' : List ℕ) (s : ℤ) :
    (3 : ℤ) ^ (2 * k) ∣ (hasseDeriv k (pairPolyS e w w')).eval s := by
  refine C_dvd_eval ((C_dvd_iff_dvd_coeff _ _).2 fun n => ?_) s
  rw [hasseDeriv_coeff]
  exact dvd_mul_of_dvd_right
    (dvd_trans (pow_dvd_pow 3 (by omega)) (three_pow_dvd_coeff_pairPolyS e (n + k) w w')) _

/-- `F^{[2]}(s) ≡ c_2 mod 3^6`. -/
theorem hasseDeriv_two_pairPolyS_sub (e : ℕ) (w w' : List ℕ) (s : ℤ) :
    (3 : ℤ) ^ 6 ∣ (hasseDeriv 2 (pairPolyS e w w')).eval s - (pairPolyS e w w').coeff 2 := by
  have : C ((3 : ℤ) ^ 6) ∣ hasseDeriv 2 (pairPolyS e w w') - C ((pairPolyS e w w').coeff 2) := by
    refine (C_dvd_iff_dvd_coeff _ _).2 fun n => ?_
    rw [coeff_sub, hasseDeriv_coeff, coeff_C]
    rcases n with _ | n
    · simp
    · rw [if_neg (by omega), sub_zero]
      exact dvd_mul_of_dvd_right
        (dvd_trans (pow_dvd_pow 3 (by omega)) (three_pow_dvd_coeff_pairPolyS e (n + 1 + 2) w w')) _
  have h := C_dvd_eval this s
  simpa using h

/-- The quadratic stratum: `3^5 ∣ c_1` and `v_3(c_2) = 5`. -/
def QuadStratum (e : ℕ) (w w' : List ℕ) : Prop :=
  (3 : ℤ) ^ 5 ∣ (pairPolyS e w w').coeff 1 ∧ (3 : ℤ) ^ 5 ∣ (pairPolyS e w w').coeff 2 ∧
    ¬ (3 : ℤ) ^ 6 ∣ (pairPolyS e w w').coeff 2

/-- **Critical points exist in the quadratic stratum.**  For every `L` there is an integer `s₀`
with `3^L ∣ F'(s₀)` at which the disk polynomial is in local quadratic form with `α = 5`. -/
@[blueprint (title := "Quadratic stratum: every such word pair has an approximate critical point on the disk at which its collision polynomial is in local quadratic form (alpha = 5)")]
theorem quadStratum_localQuad {e : ℕ} {w w' : List ℕ} (hq : QuadStratum e w w') (L : ℕ) :
    ∃ s₀ u : ℤ, ∃ G : ℤ[X], ¬ (3 : ℤ) ∣ u ∧
      (3 : ℤ) ^ L ∣ (pairPolyS e w w').derivative.eval s₀ ∧
      LocalQuad (pairPolyS e w w') ((pairPolyS e w w').eval s₀)
        ((pairPolyS e w w').derivative.eval s₀) u s₀ 5 G := by
  obtain ⟨h1, ⟨v, hv⟩, h6⟩ := hq
  have hv3 : ¬ (3 : ℤ) ∣ v := by
    intro ⟨t, ht⟩; apply h6; exact ⟨t, by rw [hv, ht]; ring⟩
  -- the derivative is in Taylor form with `t = 5`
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
  have hc0 : (3 : ℤ) ^ 5 ∣ (pairPolyS e w w').derivative.coeff 0 := by
    rw [coeff_derivative]; simpa using h1
  obtain ⟨s₀, hs₀⟩ := exists_root_of_taylor hG' h2v hc0 L
  -- the second Hasse derivative at `s₀`
  obtain ⟨m, hm⟩ := hasseDeriv_two_pairPolyS_sub e w w' s₀
  have h2 : (hasseDeriv 2 (pairPolyS e w w')).eval s₀ = 3 ^ 5 * (v + 3 * m) := by
    linear_combination hm + hv
  have hu : ¬ (3 : ℤ) ∣ v + 3 * m := three_not_dvd_unit_add hv3
  obtain ⟨G, hG⟩ := localQuad_of_taylor (pairPolyS e w w') s₀ h2 fun k hk =>
    dvd_trans (pow_dvd_pow 3 (by omega)) (hasseDeriv_pairPolyS_dvd e k w w' s₀)
  exact ⟨s₀, v + 3 * m, G, hu, dvd_trans (pow_dvd_pow 3 (by omega)) hs₀, hG⟩

end NormalNumbers.CollatzMirror.Sibling
