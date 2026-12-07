/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.CubicJoint

/-!
# Root counts at an inflection point (lane G, lap 34)

In the cubic stratum `Cubic7` the disk polynomial has, at an (approximate) inflection point `t`,
the **inflection form**
`F(s) = V + W x + Q x² + 3^6 u x³ + 3^8 x⁴ H(s)`, `x = s − t`, `3 ∤ u`, `Q ≡ 0` to high order.
Write `ω = v_3(W)`.  The roots split by the level `λ = v_3(x)`:

* **inner** (`ω + 1 ≤ 6 + 2λ`): `W` dominates the difference quotient, so all inner roots are
  congruent mod `3^{N−ω}` (`dvd_sub_of_inner`);
* **cubic-dominated level** (`8 + 2λ ≤ ω`): in one class `x ≡ c·3^λ mod 3^{λ+1}` (`c = 1, 2`) the
  difference quotient is `3^{7+2λ}·(u (c + 3 * k₁) (c + 3 * k₂) + 3⋯)`, so the class is simple mod `3^{N−7−2λ}`
  (`dvd_sub_of_level`), and a root exists only if `v_3(V) = 6 + 3λ` (`val_V_of_level`);
* **slope-dominated level** (`ω ≤ 6 + 2λ`, same class): simple mod `3^{N−ω}`
  (`dvd_sub_of_wclass`);
* the **critical level** `ω = 7 + 2λ` (two critical points at level `λ`) is not handled here.

Every root offset is either inner or lies in one of the classes (`level_cover`).
-/

namespace NormalNumbers.CollatzMirror.Sibling

open Finset Polynomial

/-- The local form at an inflection point. -/
def InflForm (F : ℤ[X]) (V W Q u t : ℤ) (H : ℤ[X]) : Prop :=
  ∀ s : ℤ, F.eval s = V + W * (s - t) + Q * (s - t) ^ 2 + 3 ^ 6 * u * (s - t) ^ 3 +
    3 ^ 8 * ((s - t) ^ 4 * H.eval s)

/-- **The inflection form from the Taylor expansion at `t`.** -/
theorem inflForm_of_taylor (F : ℤ[X]) (t : ℤ) {u : ℤ}
    (h3 : (hasseDeriv 3 F).eval t = 3 ^ 6 * u)
    (hk : ∀ k, 4 ≤ k → (3 : ℤ) ^ 8 ∣ (hasseDeriv k F).eval t) :
    ∃ H : ℤ[X], InflForm F (F.eval t) (F.derivative.eval t) ((hasseDeriv 2 F).eval t) u t H := by
  set T := taylor t F with hT
  set R := T - (C (F.eval t) + C (F.derivative.eval t) * X + C ((hasseDeriv 2 F).eval t) * X ^ 2 +
    C (3 ^ 6 * u) * X ^ 3) with hRdef
  have hR0 : ∀ d, d < 4 → R.coeff d = 0 := by
    intro d hd
    simp only [hRdef, coeff_sub, coeff_add, coeff_C, coeff_C_mul_X, coeff_C_mul_X_pow]
    interval_cases d
    · simp [hT, taylor_coeff_zero]
    · simp [hT, taylor_coeff_one]
    · simp [hT, taylor_coeff]
    · simp [hT, taylor_coeff, h3]
  have hR4 : ∀ d, 4 ≤ d → R.coeff d = T.coeff d := by
    intro d hd
    have h1 : d ≠ 0 := by omega
    have h2' : d ≠ 1 := by omega
    have h3' : d ≠ 2 := by omega
    have h4 : d ≠ 3 := by omega
    simp only [hRdef, coeff_sub, coeff_add, coeff_C, coeff_C_mul, coeff_X, coeff_X_pow]
    rw [if_neg h1, if_neg (Ne.symm h2'), if_neg h3', if_neg h4]; ring
  have hX : X ^ 4 ∣ R := X_pow_dvd_iff.2 fun d hd => hR0 d hd
  obtain ⟨R', hR'⟩ := hX
  have hC : C ((3 : ℤ) ^ 8) ∣ R' := (C_dvd_iff_dvd_coeff _ _).2 fun i => by
    have : R'.coeff i = R.coeff (i + 4) := by rw [hR', coeff_X_pow_mul]
    rw [this, hR4 _ (by omega), hT, taylor_coeff]; exact hk _ (by omega)
  obtain ⟨G', hG'⟩ := hC
  refine ⟨G'.comp (X - C t), fun s => ?_⟩
  have hev : F.eval s = T.eval (s - t) := by rw [hT, taylor_eval, sub_add_cancel]
  have hTe : T = C (F.eval t) + C (F.derivative.eval t) * X + C ((hasseDeriv 2 F).eval t) * X ^ 2 +
      C (3 ^ 6 * u) * X ^ 3 + X ^ 4 * (C (3 ^ 8) * G') := by
    rw [← hG', ← hR', hRdef]; ring
  rw [hev, hTe]
  simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow, eval_sub, eval_comp]
  ring

section Infl

variable {F H : ℤ[X]} {V W Q u t : ℤ}

/-- **Difference identity** at an inflection point. -/
theorem inflForm_sub (hF : InflForm F V W Q u t H) (s₁ s₂ : ℤ) :
    ∃ q : ℤ, F.eval s₁ - F.eval s₂ = (s₁ - s₂) * (W + Q * ((s₁ - t) + (s₂ - t)) +
      3 ^ 6 * u * ((s₁ - t) ^ 2 + (s₁ - t) * (s₂ - t) + (s₂ - t) ^ 2) +
      3 ^ 8 * (((s₁ - t) ^ 3 + (s₁ - t) ^ 2 * (s₂ - t) + (s₁ - t) * (s₂ - t) ^ 2 + (s₂ - t) ^ 3) *
        H.eval s₁ + (s₂ - t) ^ 4 * q)) := by
  obtain ⟨q, hq⟩ := Polynomial.sub_dvd_eval_sub s₁ s₂ H
  refine ⟨q, ?_⟩
  rw [hF s₁, hF s₂]
  linear_combination (3 ^ 8 * (s₂ - t) ^ 4) * hq

/-- A difference quotient `3^γ B` with `3 ∤ B` makes two roots mod `3^N` congruent mod `3^{N−γ}`. -/
theorem dvd_sub_of_bracket {N γ : ℕ} (hγ : γ ≤ N) {a b d B : ℤ} (ha : (3 : ℤ) ^ N ∣ a)
    (hb : (3 : ℤ) ^ N ∣ b) (hdiff : a - b = d * (3 ^ γ * B)) (hB : ¬ (3 : ℤ) ∣ B) :
    (3 : ℤ) ^ (N - γ) ∣ d := by
  have hN : (3 : ℤ) ^ N = 3 ^ γ * 3 ^ (N - γ) := by rw [← pow_add]; congr 1; omega
  have h1 : (3 : ℤ) ^ γ * 3 ^ (N - γ) ∣ 3 ^ γ * (d * B) := by
    rw [← hN, show (3 : ℤ) ^ γ * (d * B) = a - b by rw [hdiff]; ring]; exact dvd_sub ha hb
  have h2 := (mul_dvd_mul_iff_left (by positivity : (3 : ℤ) ^ γ ≠ 0)).1 h1
  exact (((Int.prime_three.coprime_iff_not_dvd).2 hB).pow_left).dvd_of_dvd_mul_right h2

/-- **Inner roots are simple.**  If `v_3(W) = ω`, `3^{ω+1} ∣ Q` and both root offsets are divisible
by `3^λ` with `ω + 1 ≤ 6 + 2λ`, the roots are congruent mod `3^{N−ω}`. -/
theorem dvd_sub_of_inner (hF : InflForm F V W Q u t H) {ω N l : ℕ} {w₀ : ℤ}
    (hW : W = 3 ^ ω * w₀) (hw₀ : ¬ (3 : ℤ) ∣ w₀) (hQ : (3 : ℤ) ^ (ω + 1) ∣ Q)
    (hl : ω + 1 ≤ 6 + 2 * l) (hωN : ω ≤ N) {s₁ s₂ : ℤ} (h1 : (3 : ℤ) ^ N ∣ F.eval s₁)
    (h2 : (3 : ℤ) ^ N ∣ F.eval s₂) (hx1 : (3 : ℤ) ^ l ∣ s₁ - t) (hx2 : (3 : ℤ) ^ l ∣ s₂ - t) :
    (3 : ℤ) ^ (N - ω) ∣ s₁ - s₂ := by
  obtain ⟨q, hq⟩ := inflForm_sub hF s₁ s₂
  obtain ⟨a, ha⟩ := hx1
  obtain ⟨b, hb⟩ := hx2
  obtain ⟨Q', hQ'⟩ := hQ
  obtain ⟨d, hd⟩ : ∃ d, 6 + 2 * l = ω + 1 + d := ⟨6 + 2 * l - (ω + 1), by omega⟩
  obtain ⟨d', hd'⟩ : ∃ d', 8 + 3 * l = ω + 1 + d' := ⟨8 + 3 * l - (ω + 1), by omega⟩
  set r : ℤ := Q' * (s₁ - t + (s₂ - t)) + 3 ^ d * (u * (a ^ 2 + a * b + b ^ 2)) +
    3 ^ d' * ((a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3) * H.eval s₁ + 3 ^ l * b ^ 4 * q) with hr
  have hbr : W + Q * ((s₁ - t) + (s₂ - t)) +
      3 ^ 6 * u * ((s₁ - t) ^ 2 + (s₁ - t) * (s₂ - t) + (s₂ - t) ^ 2) +
      3 ^ 8 * (((s₁ - t) ^ 3 + (s₁ - t) ^ 2 * (s₂ - t) + (s₁ - t) * (s₂ - t) ^ 2 + (s₂ - t) ^ 3) *
        H.eval s₁ + (s₂ - t) ^ 4 * q) = 3 ^ ω * (w₀ + 3 * r) := by
    have e6 : (3 : ℤ) ^ 6 * 3 ^ (2 * l) = 3 ^ ω * 3 * 3 ^ d := by
      rw [show (3 : ℤ) ^ ω * 3 * 3 ^ d = 3 ^ (ω + 1 + d) by ring, ← hd]; ring
    have e8 : (3 : ℤ) ^ 8 * 3 ^ (3 * l) = 3 ^ ω * 3 * 3 ^ d' := by
      rw [show (3 : ℤ) ^ ω * 3 * 3 ^ d' = 3 ^ (ω + 1 + d') by ring, ← hd']; ring
    rw [hr, hW, hQ', ha, hb]
    have p2 : ((3 : ℤ) ^ l) ^ 2 = 3 ^ (2 * l) := by rw [← pow_mul, mul_comm]
    have p3 : ((3 : ℤ) ^ l) ^ 3 = 3 ^ (3 * l) := by rw [← pow_mul, mul_comm]
    have p4 : ((3 : ℤ) ^ l) ^ 4 = 3 ^ (3 * l) * 3 ^ l := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    linear_combination (u * (a ^ 2 + a * b + b ^ 2)) * e6 +
      ((a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3) * H.eval s₁ + 3 ^ l * b ^ 4 * q) * e8 +
      (3 ^ 6 * u * (a ^ 2 + a * b + b ^ 2)) * p2 +
      (3 ^ 8 * (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3) * H.eval s₁) * p3 +
      (3 ^ 8 * b ^ 4 * q) * p4
  rw [hbr] at hq
  exact dvd_sub_of_bracket hωN h1 h2 hq (three_not_dvd_unit_add hw₀)

/-- **Cubic-dominated level: one class is simple.**  If `3^{8+2λ} ∣ W, Q` and both offsets are
`≡ c·3^λ mod 3^{λ+1}` with `3 ∤ c`, the difference quotient is `3^{7+2λ}(u c² + 3⋯)`. -/
theorem dvd_sub_of_level (hF : InflForm F V W Q u t H) (hu : ¬ (3 : ℤ) ∣ u) {l N : ℕ} {c : ℤ}
    (hc : ¬ (3 : ℤ) ∣ c) (hW : (3 : ℤ) ^ (8 + 2 * l) ∣ W) (hQ : (3 : ℤ) ^ (8 + 2 * l) ∣ Q)
    (hN : 7 + 2 * l ≤ N) {s₁ s₂ : ℤ} (h1 : (3 : ℤ) ^ N ∣ F.eval s₁) (h2 : (3 : ℤ) ^ N ∣ F.eval s₂)
    (hc1 : (3 : ℤ) ^ (l + 1) ∣ s₁ - t - c * 3 ^ l) (hc2 : (3 : ℤ) ^ (l + 1) ∣ s₂ - t - c * 3 ^ l) :
    (3 : ℤ) ^ (N - (7 + 2 * l)) ∣ s₁ - s₂ := by
  obtain ⟨q, hq⟩ := inflForm_sub hF s₁ s₂
  obtain ⟨k₁, hk₁⟩ := hc1
  obtain ⟨k₂, hk₂⟩ := hc2
  obtain ⟨W', hW'⟩ := hW
  obtain ⟨Q', hQ'⟩ := hQ
  have ha : s₁ - t = 3 ^ l * (c + 3 * k₁) := by linear_combination hk₁
  have hb : s₂ - t = 3 ^ l * (c + 3 * k₂) := by linear_combination hk₂
  set r : ℤ := W' + Q' * (s₁ - t + (s₂ - t)) + u * (c * (k₁ + k₂) + (k₁ ^ 2 + k₁ * k₂ + k₂ ^ 2)) +
    3 ^ l * (((c + 3 * k₁) ^ 3 + (c + 3 * k₁) ^ 2 * (c + 3 * k₂) + (c + 3 * k₁) * (c + 3 * k₂) ^ 2 + (c + 3 * k₂) ^ 3) * H.eval s₁ + 3 ^ l * (c + 3 * k₂) ^ 4 * q) with hr
  have hbr : W + Q * ((s₁ - t) + (s₂ - t)) +
      3 ^ 6 * u * ((s₁ - t) ^ 2 + (s₁ - t) * (s₂ - t) + (s₂ - t) ^ 2) +
      3 ^ 8 * (((s₁ - t) ^ 3 + (s₁ - t) ^ 2 * (s₂ - t) + (s₁ - t) * (s₂ - t) ^ 2 + (s₂ - t) ^ 3) *
        H.eval s₁ + (s₂ - t) ^ 4 * q) = 3 ^ (7 + 2 * l) * (u * c ^ 2 + 3 * r) := by
    rw [hr, hW', hQ', ha, hb]
    ring
  have hB : ¬ (3 : ℤ) ∣ u * c ^ 2 := by
    intro h
    rcases (Int.prime_three.dvd_mul).1 h with h | h
    · exact hu h
    · exact hc (Int.prime_three.dvd_of_dvd_pow h)
  rw [hbr] at hq
  exact dvd_sub_of_bracket hN h1 h2 hq (three_not_dvd_unit_add hB)

/-- **Slope-dominated class: simple.**  If `v_3(W) = ω ≤ 6 + 2λ`, `3^{ω+1} ∣ Q` and both offsets
are `≡ c·3^λ mod 3^{λ+1}`, the roots are congruent mod `3^{N−ω}`. -/
theorem dvd_sub_of_wclass (hF : InflForm F V W Q u t H) {ω l N : ℕ} {w₀ c : ℤ}
    (hW : W = 3 ^ ω * w₀) (hw₀ : ¬ (3 : ℤ) ∣ w₀) (hQ : (3 : ℤ) ^ (ω + 1) ∣ Q)
    (hl : ω ≤ 6 + 2 * l) (hωN : ω ≤ N) {s₁ s₂ : ℤ} (h1 : (3 : ℤ) ^ N ∣ F.eval s₁)
    (h2 : (3 : ℤ) ^ N ∣ F.eval s₂)
    (hc1 : (3 : ℤ) ^ (l + 1) ∣ s₁ - t - c * 3 ^ l) (hc2 : (3 : ℤ) ^ (l + 1) ∣ s₂ - t - c * 3 ^ l) :
    (3 : ℤ) ^ (N - ω) ∣ s₁ - s₂ := by
  obtain ⟨q, hq⟩ := inflForm_sub hF s₁ s₂
  obtain ⟨k₁, hk₁⟩ := hc1
  obtain ⟨k₂, hk₂⟩ := hc2
  obtain ⟨Q', hQ'⟩ := hQ
  have ha : s₁ - t = 3 ^ l * (c + 3 * k₁) := by linear_combination hk₁
  have hb : s₂ - t = 3 ^ l * (c + 3 * k₂) := by linear_combination hk₂
  obtain ⟨d, hd⟩ : ∃ d, 7 + 2 * l = ω + 1 + d := ⟨7 + 2 * l - (ω + 1), by omega⟩
  set r : ℤ := Q' * (s₁ - t + (s₂ - t)) + 3 ^ d * (u * (c ^ 2 + 3 * c * (k₁ + k₂) +
      3 * (k₁ ^ 2 + k₁ * k₂ + k₂ ^ 2))) +
    3 ^ d * (3 * 3 ^ l * (((c + 3 * k₁) ^ 3 + (c + 3 * k₁) ^ 2 * (c + 3 * k₂) + (c + 3 * k₁) * (c + 3 * k₂) ^ 2 + (c + 3 * k₂) ^ 3) * H.eval s₁ +
      3 ^ l * (c + 3 * k₂) ^ 4 * q)) with hr
  have e7 : (3 : ℤ) ^ (2 * l) * 3 ^ 7 = 3 ^ ω * 3 * 3 ^ d := by
    rw [show (3 : ℤ) ^ ω * 3 * 3 ^ d = 3 ^ (ω + 1 + d) by ring, ← hd]; ring
  have hbr : W + Q * ((s₁ - t) + (s₂ - t)) +
      3 ^ 6 * u * ((s₁ - t) ^ 2 + (s₁ - t) * (s₂ - t) + (s₂ - t) ^ 2) +
      3 ^ 8 * (((s₁ - t) ^ 3 + (s₁ - t) ^ 2 * (s₂ - t) + (s₁ - t) * (s₂ - t) ^ 2 + (s₂ - t) ^ 3) *
        H.eval s₁ + (s₂ - t) ^ 4 * q) = 3 ^ ω * (w₀ + 3 * r) := by
    rw [hr, hW, hQ', ha, hb]
    linear_combination (u * (c ^ 2 + 3 * c * (k₁ + k₂) + 3 * (k₁ ^ 2 + k₁ * k₂ + k₂ ^ 2)) +
      3 * 3 ^ l * (((c + 3 * k₁) ^ 3 + (c + 3 * k₁) ^ 2 * (c + 3 * k₂) + (c + 3 * k₁) * (c + 3 * k₂) ^ 2 + (c + 3 * k₂) ^ 3) * H.eval s₁ +
        3 ^ l * (c + 3 * k₂) ^ 4 * q)) * e7
  rw [hbr] at hq
  exact dvd_sub_of_bracket hωN h1 h2 hq (three_not_dvd_unit_add hw₀)

/-- **The value at a root.**  If every term of the inflection form beyond `V` is divisible by `3^m`
at a root mod `3^N`, `m ≤ N`, then `3^m ∣ V`. -/
theorem dvd_V_of_infl_root (hF : InflForm F V W Q u t H) {m N : ℕ} (hmN : m ≤ N) {s : ℤ}
    (hs : (3 : ℤ) ^ N ∣ F.eval s) (h1 : (3 : ℤ) ^ m ∣ W * (s - t)) (h2 : (3 : ℤ) ^ m ∣ Q * (s - t) ^ 2)
    (h3 : (3 : ℤ) ^ m ∣ 3 ^ 6 * u * (s - t) ^ 3) (h4 : (3 : ℤ) ^ m ∣ 3 ^ 8 * ((s - t) ^ 4 * H.eval s)) :
    (3 : ℤ) ^ m ∣ V := by
  have hV : V = F.eval s - W * (s - t) - Q * (s - t) ^ 2 - 3 ^ 6 * u * (s - t) ^ 3 -
      3 ^ 8 * ((s - t) ^ 4 * H.eval s) := by rw [hF s]; ring
  rw [hV]
  exact dvd_sub (dvd_sub (dvd_sub (dvd_sub (dvd_trans (pow_dvd_pow 3 hmN) hs) h1) h2) h3) h4

/-- **A cubic-dominated level carries a root only if `v_3(V) = 6 + 3λ`.** -/
theorem val_V_of_level (hF : InflForm F V W Q u t H) (hu : ¬ (3 : ℤ) ∣ u) {l N : ℕ} {c : ℤ}
    (hc : ¬ (3 : ℤ) ∣ c) (hW : (3 : ℤ) ^ (8 + 2 * l) ∣ W) (hQ : (3 : ℤ) ^ (8 + 2 * l) ∣ Q)
    (hN : 7 + 3 * l ≤ N) {s : ℤ} (hs : (3 : ℤ) ^ N ∣ F.eval s)
    (hc1 : (3 : ℤ) ^ (l + 1) ∣ s - t - c * 3 ^ l) :
    (3 : ℤ) ^ (6 + 3 * l) ∣ V ∧ ¬ (3 : ℤ) ^ (7 + 3 * l) ∣ V := by
  obtain ⟨k, hk⟩ := hc1
  obtain ⟨W', hW'⟩ := hW
  obtain ⟨Q', hQ'⟩ := hQ
  have ha : s - t = 3 ^ l * (c + 3 * k) := by linear_combination hk
  set y := c + 3 * k
  obtain ⟨d, hd⟩ : ∃ d, 8 + 3 * l = 7 + 3 * l + 1 + d := ⟨0, by omega⟩
  set R : ℤ := W' * y * 3 ^ 0 + Q' * 3 ^ l * y ^ 2 + 3 ^ l * y ^ 4 * H.eval s with hR
  have hrep : F.eval s = V + 3 ^ (6 + 3 * l) * (u * y ^ 3) + 3 ^ (7 + 3 * l) * (3 * R) := by
    rw [hF s, ha, hR, hW', hQ']
    ring
  have hs' : (3 : ℤ) ^ (7 + 3 * l) ∣ F.eval s := dvd_trans (pow_dvd_pow 3 hN) hs
  have hy : ¬ (3 : ℤ) ∣ y := three_not_dvd_unit_add hc
  constructor
  · have : V = F.eval s - 3 ^ (6 + 3 * l) * (u * y ^ 3) - 3 ^ (7 + 3 * l) * (3 * R) := by
      rw [hrep]; ring
    rw [this]
    refine dvd_sub (dvd_sub (dvd_trans (pow_dvd_pow 3 (by omega)) hs') (dvd_mul_right _ _))
      (dvd_trans (pow_dvd_pow 3 (by omega)) (dvd_mul_right _ _))
  · intro hV
    have h1 : (3 : ℤ) ^ (7 + 3 * l) ∣ 3 ^ (6 + 3 * l) * (u * y ^ 3) := by
      have : 3 ^ (6 + 3 * l) * (u * y ^ 3) = F.eval s - V - 3 ^ (7 + 3 * l) * (3 * R) := by
        rw [hrep]; ring
      rw [this]; exact dvd_sub (dvd_sub hs' hV) (dvd_mul_right _ _)
    rw [show (7 + 3 * l) = (6 + 3 * l) + 1 by ring, pow_succ] at h1
    have h2 := (mul_dvd_mul_iff_left (by positivity : (3 : ℤ) ^ (6 + 3 * l) ≠ 0)).1 h1
    rcases (Int.prime_three.dvd_mul).1 h2 with h | h
    · exact hu h
    · exact hy (Int.prime_three.dvd_of_dvd_pow h)

/-- **Level cover.**  Every offset is divisible by `3^{l₀}` or lies in a class
`x ≡ c·3^λ mod 3^{λ+1}`, `λ < l₀`, `c ∈ {1, 2}`. -/
theorem level_cover (x : ℤ) : ∀ l₀ : ℕ, (3 : ℤ) ^ l₀ ∣ x ∨
    ∃ l < l₀, ∃ c : ℤ, (c = 1 ∨ c = 2) ∧ (3 : ℤ) ^ (l + 1) ∣ x - c * 3 ^ l
  | 0 => Or.inl (by simp)
  | l₀ + 1 => by
    rcases level_cover x l₀ with ⟨a, ha⟩ | ⟨l, hl, c, hc, hd⟩
    · have h3 : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
      rcases h3 with h | h | h
      · left
        have e : a = 3 * (a / 3) := by omega
        exact ⟨a / 3, by rw [ha, pow_succ]; conv_lhs => rw [e]
                         ring⟩
      · right; refine ⟨l₀, by omega, 1, Or.inl rfl, ⟨a / 3, ?_⟩⟩
        rw [ha, pow_succ]
        have : a = 3 * (a / 3) + 1 := by omega
        conv_lhs => rw [this]
        ring
      · right; refine ⟨l₀, by omega, 2, Or.inr rfl, ⟨a / 3, ?_⟩⟩
        rw [ha, pow_succ]
        have : a = 3 * (a / 3) + 2 := by omega
        conv_lhs => rw [this]
        ring
    · exact Or.inr ⟨l, by omega, c, hc, hd⟩

end Infl

/-! ### Counting -/

/-- Roots below `3^M` mod `3^N`. -/
def rootSet (F : ℤ[X]) (M N : ℕ) : Finset ℕ :=
  (range (3 ^ M)).filter (fun s : ℕ => (3 : ℤ) ^ N ∣ F.eval (s : ℤ))

/-- Inner roots: offset divisible by `3^{l₀}`. -/
def innerSet (F : ℤ[X]) (t : ℤ) (M N l₀ : ℕ) : Finset ℕ :=
  (range (3 ^ M)).filter (fun s : ℕ => (3 : ℤ) ^ N ∣ F.eval (s : ℤ) ∧ (3 : ℤ) ^ l₀ ∣ (s : ℤ) - t)

/-- Roots in the class `x ≡ c·3^λ mod 3^{λ+1}`. -/
def levelSet (F : ℤ[X]) (t : ℤ) (M N l : ℕ) (c : ℤ) : Finset ℕ :=
  (range (3 ^ M)).filter (fun s : ℕ => (3 : ℤ) ^ N ∣ F.eval (s : ℤ) ∧
    (3 : ℤ) ^ (l + 1) ∣ (s : ℤ) - t - c * 3 ^ l)

/-- **The cover**: every root is inner or in a level class. -/
theorem card_rootSet_le_cover (F : ℤ[X]) (t : ℤ) (M N l₀ : ℕ) :
    (rootSet F M N).card ≤ (innerSet F t M N l₀).card +
      ∑ l ∈ range l₀, ((levelSet F t M N l 1).card + (levelSet F t M N l 2).card) := by
  have hsub : rootSet F M N ⊆ innerSet F t M N l₀ ∪
      (range l₀).biUnion (fun l => levelSet F t M N l 1 ∪ levelSet F t M N l 2) := by
    intro s hs
    obtain ⟨hsr, hsF⟩ := mem_filter.1 hs
    rcases level_cover ((s : ℤ) - t) l₀ with h | ⟨l, hl, c, hc, hd⟩
    · exact mem_union_left _ (mem_filter.2 ⟨hsr, hsF, h⟩)
    · refine mem_union_right _ (mem_biUnion.2 ⟨l, mem_range.2 hl, ?_⟩)
      rcases hc with rfl | rfl
      · exact mem_union_left _ (mem_filter.2 ⟨hsr, hsF, hd⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨hsr, hsF, hd⟩)
  calc (rootSet F M N).card ≤ (innerSet F t M N l₀ ∪
        (range l₀).biUnion (fun l => levelSet F t M N l 1 ∪ levelSet F t M N l 2)).card :=
        card_le_card hsub
    _ ≤ (innerSet F t M N l₀).card +
        ((range l₀).biUnion (fun l => levelSet F t M N l 1 ∪ levelSet F t M N l 2)).card :=
        card_union_le _ _
    _ ≤ _ := by
        refine Nat.add_le_add_left (card_biUnion_le.trans (sum_le_sum fun l _ => ?_)) _
        exact card_union_le _ _

/-- Pairwise congruence mod `3^j` (over `ℤ`) bounds a set below `3^M` by `3^{M−j}`. -/
theorem card_le_of_int_dvd {S : Finset ℕ} {M j : ℕ} (hS : S ⊆ range (3 ^ M))
    (h : ∀ s ∈ S, ∀ s' ∈ S, (3 : ℤ) ^ j ∣ (s : ℤ) - s') : S.card ≤ 3 ^ (M - j) := by
  refine card_le_of_modEq_pow hS fun s hs s' hs' => ?_
  have : s ≡ s' [MOD 3 ^ j] := by
    rw [Nat.modEq_iff_dvd]; push_cast; rw [← neg_sub]; exact dvd_neg.2 (h s hs s' hs')
  exact this

theorem card_le_ite {S : Finset ℕ} {P : Prop} [Decidable P] {B : ℕ} (h1 : S.card ≤ B)
    (h2 : S.Nonempty → P) : S.card ≤ if P then B else 0 := by
  split_ifs with hP
  · exact h1
  · rw [Nat.le_zero, card_eq_zero]
    by_contra hne
    exact hP (h2 (nonempty_iff_ne_empty.2 hne))

theorem dvd_max_of_dvd {d : ℤ} {a b : ℕ} (ha : (3 : ℤ) ^ a ∣ d) (hb : (3 : ℤ) ^ b ∣ d) :
    (3 : ℤ) ^ max a b ∣ d := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; exact hb
  · rw [max_eq_left h]; exact ha

theorem levelSet_sub_dvd {F : ℤ[X]} {t : ℤ} {M N l : ℕ} {c : ℤ} {s s' : ℕ}
    (hs : s ∈ levelSet F t M N l c) (hs' : s' ∈ levelSet F t M N l c) :
    (3 : ℤ) ^ (l + 1) ∣ (s : ℤ) - s' := by
  have h1 := (mem_filter.1 hs).2.2
  have h2 := (mem_filter.1 hs').2.2
  have := dvd_sub h1 h2
  rwa [show (s : ℤ) - t - c * 3 ^ l - ((s' : ℤ) - t - c * 3 ^ l) = (s : ℤ) - s' by ring] at this

theorem levelSet_off_dvd {F : ℤ[X]} {t : ℤ} {M N l : ℕ} {c : ℤ} {s : ℕ}
    (hs : s ∈ levelSet F t M N l c) : (3 : ℤ) ^ l ∣ (s : ℤ) - t := by
  obtain ⟨k, hk⟩ := (mem_filter.1 hs).2.2
  exact ⟨c + 3 * k, by linear_combination hk⟩

section Count

variable {F H : ℤ[X]} {V W Q u t : ℤ}

/-- **Inner count.**  With `3^ω ∣ W`, `W` exact unless `ω = N`, `ω + 1 ≤ 6 + 2l₀`: the inner roots
number at most `3^{M − max(N−ω, l₀)}`, and exist only if `3^{min(N, ω+l₀)} ∣ V`. -/
theorem card_innerSet_le (hF : InflForm F V W Q u t H) {ω N M l₀ : ℕ} (hωN : ω ≤ N)
    (hW : (3 : ℤ) ^ ω ∣ W) (hWex : ω < N → ¬ (3 : ℤ) ^ (ω + 1) ∣ W)
    (hQ : (3 : ℤ) ^ (N + 8) ∣ Q) (hl : ω + 1 ≤ 6 + 2 * l₀) :
    (innerSet F t M N l₀).card ≤
      if (3 : ℤ) ^ (min N (ω + l₀)) ∣ V then 3 ^ (M - max (N - ω) l₀) else 0 := by
  refine card_le_ite (card_le_of_int_dvd (filter_subset _ _) fun s hs s' hs' => ?_) ?_
  · obtain ⟨-, h1, hx1⟩ := mem_filter.1 hs
    obtain ⟨-, h2, hx2⟩ := mem_filter.1 hs'
    have hl₀ : (3 : ℤ) ^ l₀ ∣ (s : ℤ) - s' := by
      have := dvd_sub hx1 hx2
      rwa [show (s : ℤ) - t - ((s' : ℤ) - t) = (s : ℤ) - s' by ring] at this
    refine dvd_max_of_dvd ?_ hl₀
    rcases Nat.lt_or_ge ω N with hlt | hge
    · obtain ⟨w₀, hw₀⟩ := hW
      have hw3 : ¬ (3 : ℤ) ∣ w₀ := by
        rintro ⟨k, hk⟩; exact hWex hlt ⟨k, by rw [hw₀, hk]; ring⟩
      exact dvd_sub_of_inner hF hw₀ hw3 (dvd_trans (pow_dvd_pow 3 (by omega)) hQ) hl hωN h1 h2
        hx1 hx2
    · rw [show N - ω = 0 by omega, pow_zero]; exact one_dvd _
  · rintro ⟨s, hs⟩
    obtain ⟨-, h1, ⟨a, ha⟩⟩ := mem_filter.1 hs
    obtain ⟨w', hw'⟩ := hW
    obtain ⟨q', hq'⟩ := hQ
    refine dvd_V_of_infl_root hF (min_le_left _ _) h1 ?_ ?_ ?_ ?_
    · refine dvd_trans (pow_dvd_pow 3 (min_le_right _ _)) ⟨w' * a, ?_⟩
      rw [hw', ha]; ring
    · refine dvd_trans (pow_dvd_pow 3 ((min_le_left _ _).trans (by omega : N ≤ N + 8)))
        ⟨q' * ((s : ℤ) - t) ^ 2, ?_⟩
      rw [hq']; ring
    · refine dvd_trans (pow_dvd_pow 3 ((min_le_right _ _).trans (by omega : ω + l₀ ≤ 6 + 3 * l₀)))
        ⟨u * a ^ 3, ?_⟩
      rw [ha]; ring
    · refine dvd_trans (pow_dvd_pow 3 ((min_le_right _ _).trans (by omega : ω + l₀ ≤ 8 + 4 * l₀)))
        ⟨a ^ 4 * H.eval (s : ℤ), ?_⟩
      rw [ha]; ring

/-- **Cubic-dominated level count.** -/
theorem card_levelSet_le (hF : InflForm F V W Q u t H) (hu : ¬ (3 : ℤ) ∣ u) {ω N M l : ℕ} {c : ℤ}
    (hc : ¬ (3 : ℤ) ∣ c) (hW : (3 : ℤ) ^ ω ∣ W) (hωl : 8 + 2 * l ≤ ω)
    (hQ : (3 : ℤ) ^ (N + 8) ∣ Q) :
    (levelSet F t M N l c).card ≤
      if (3 : ℤ) ^ (min N (6 + 3 * l)) ∣ V then 3 ^ (M - max (N - (7 + 2 * l)) (l + 1)) else 0 := by
  have hW8 : (3 : ℤ) ^ (8 + 2 * l) ∣ W := dvd_trans (pow_dvd_pow 3 hωl) hW
  refine card_le_ite (card_le_of_int_dvd (filter_subset _ _) fun s hs s' hs' => ?_) ?_
  · refine dvd_max_of_dvd ?_ (levelSet_sub_dvd hs hs')
    rcases Nat.lt_or_ge N (7 + 2 * l) with hN | hN
    · rw [show N - (7 + 2 * l) = 0 by omega, pow_zero]; exact one_dvd _
    · exact dvd_sub_of_level hF hu hc hW8 (dvd_trans (pow_dvd_pow 3 (by omega)) hQ) hN
        (mem_filter.1 hs).2.1 (mem_filter.1 hs').2.1 (mem_filter.1 hs).2.2 (mem_filter.1 hs').2.2
  · rintro ⟨s, hs⟩
    have h1 := (mem_filter.1 hs).2.1
    obtain ⟨a, ha⟩ := levelSet_off_dvd hs
    obtain ⟨w', hw'⟩ := hW8
    obtain ⟨q', hq'⟩ := hQ
    refine dvd_V_of_infl_root hF (min_le_left _ _) h1 ?_ ?_ ?_ ?_
    · refine dvd_trans (pow_dvd_pow 3 ((min_le_right _ _).trans
        (by omega : 6 + 3 * l ≤ 8 + 2 * l + l))) ⟨w' * a, ?_⟩
      rw [hw', ha]; ring
    · refine dvd_trans (pow_dvd_pow 3 ((min_le_left _ _).trans (by omega : N ≤ N + 8)))
        ⟨q' * ((s : ℤ) - t) ^ 2, ?_⟩
      rw [hq']; ring
    · refine dvd_trans (pow_dvd_pow 3 (min_le_right _ _)) ⟨u * a ^ 3, ?_⟩
      rw [ha]; ring
    · refine dvd_trans (pow_dvd_pow 3 ((min_le_right _ _).trans
        (by omega : 6 + 3 * l ≤ 8 + 4 * l))) ⟨a ^ 4 * H.eval (s : ℤ), ?_⟩
      rw [ha]; ring

/-- **Slope-dominated class count.** -/
theorem card_wclass_le (hF : InflForm F V W Q u t H) {ω N M l : ℕ} {c : ℤ} (hωN : ω ≤ N)
    (hW : (3 : ℤ) ^ ω ∣ W) (hWex : ω < N → ¬ (3 : ℤ) ^ (ω + 1) ∣ W) (hωl : ω ≤ 6 + 2 * l)
    (hQ : (3 : ℤ) ^ (N + 8) ∣ Q) :
    (levelSet F t M N l c).card ≤
      if (3 : ℤ) ^ (min N (ω + l)) ∣ V then 3 ^ (M - max (N - ω) (l + 1)) else 0 := by
  refine card_le_ite (card_le_of_int_dvd (filter_subset _ _) fun s hs s' hs' => ?_) ?_
  · refine dvd_max_of_dvd ?_ (levelSet_sub_dvd hs hs')
    rcases Nat.lt_or_ge ω N with hlt | hge
    · obtain ⟨w₀, hw₀⟩ := hW
      have hw3 : ¬ (3 : ℤ) ∣ w₀ := by
        rintro ⟨k, hk⟩; exact hWex hlt ⟨k, by rw [hw₀, hk]; ring⟩
      exact dvd_sub_of_wclass hF hw₀ hw3 (dvd_trans (pow_dvd_pow 3 (by omega)) hQ) hωl hωN
        (mem_filter.1 hs).2.1 (mem_filter.1 hs').2.1 (mem_filter.1 hs).2.2 (mem_filter.1 hs').2.2
    · rw [show N - ω = 0 by omega, pow_zero]; exact one_dvd _
  · rintro ⟨s, hs⟩
    have h1 := (mem_filter.1 hs).2.1
    obtain ⟨a, ha⟩ := levelSet_off_dvd hs
    obtain ⟨w', hw'⟩ := hW
    obtain ⟨q', hq'⟩ := hQ
    refine dvd_V_of_infl_root hF (min_le_left _ _) h1 ?_ ?_ ?_ ?_
    · refine dvd_trans (pow_dvd_pow 3 (min_le_right _ _)) ⟨w' * a, ?_⟩
      rw [hw', ha]; ring
    · refine dvd_trans (pow_dvd_pow 3 ((min_le_left _ _).trans (by omega : N ≤ N + 8)))
        ⟨q' * ((s : ℤ) - t) ^ 2, ?_⟩
      rw [hq']; ring
    · refine dvd_trans (pow_dvd_pow 3 ((min_le_right _ _).trans
        (by omega : ω + l ≤ 6 + 3 * l))) ⟨u * a ^ 3, ?_⟩
      rw [ha]; ring
    · refine dvd_trans (pow_dvd_pow 3 ((min_le_right _ _).trans
        (by omega : ω + l ≤ 8 + 4 * l))) ⟨a ^ 4 * H.eval (s : ℤ), ?_⟩
      rw [ha]; ring

end Count

end NormalNumbers.CollatzMirror.Sibling
