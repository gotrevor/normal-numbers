/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.ConeDecay
import NormalNumbers.MeasureET

/-!
# The base-2 orbit of the mirror measure at a fixed time: every polynomial rate

Lane G, review lap 22.

`fixedTime_equidist_uncond` (lap 9): for every mirror measure `μ`,
`μ{x : fract(2^t x) ∈ [u,v)} → v − u` as `t → ∞`, with no rate.  Here
**`|μ{fract(2^t x) ∈ [u,v)} − (v − u)| ≤ C_A (t+1)^{-A}` for every `A`, one constant for every
mirror measure and every interval** (`mirror_fixedTime_rate`).

Route.  The Weyl sums are `‖∫ e(k fract(2^t x)) dμ‖ = ‖ν̂(k 2^t/3)‖`
(`norm_measWeyl_mirror`).  Write `k = 3^s c`, `3 ∤ c`: if `s = 0`,
`‖ν̂(c2^t/3)‖ ≤ 2‖ν̂(c2^{t+1})‖ + ‖ν̂(c2^t)‖` and the twisted axis decay applies
(`exists_norm_nuHat_two_pow_le_pow`); if `s ≥ 1`, `ν̂(k2^t/3) = ν̂(c 2^t 3^{s-1})` lies in the cone
`16(s-1) < t` as long as `k < 3^{t/16}` (`exists_norm_nuHat_cone_le_pow`).  Erdős–Turán for the
measure (`PrimeModel.Quant.meas_err`) with `H = (t+1)^{3A}`, `δ = (t+1)^{-A}/2` finishes; small `t`
are absorbed in the constant.
-/

namespace NormalNumbers.CollatzMirror

open MeasureTheory Finset
open NormalNumbers.ConjecturePoolCollatzFourier

/-- **Every rate for `ν̂(k 2^t/3)`, `1 ≤ k < 3^{t/16}`.** -/
theorem exists_norm_nuHat_div_three_le_pow (A : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {ν : Measure ℝ}, IsTwoMapMeasure ν → ∀ t k : ℕ, 1 ≤ k → k < 3 ^ (t / 16) →
      ‖nuHat ν ((k : ℝ) * 2 ^ t / 3)‖ ≤ C / ((t : ℝ) + 1) ^ A := by
  obtain ⟨C₂, hC₂, h2⟩ := exists_norm_nuHat_two_pow_le_pow A
  obtain ⟨C₃, hC₃, h3⟩ := exists_norm_nuHat_cone_le_pow A
  refine ⟨3 * C₂ + C₃, by positivity, fun {ν} hν t k hk hkt => ?_⟩
  have htA : (0 : ℝ) < ((t : ℝ) + 1) ^ A := by positivity
  obtain ⟨s, c, hc, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : k ≠ 0) 3 (by norm_num)
  have hc0 : 0 < c := Nat.pos_of_ne_zero (by rintro rfl; simp at hk)
  have hs : s < t / 16 := by
    have h1 : 3 ^ s ≤ 3 ^ s * c := Nat.le_mul_of_pos_right _ hc0
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp (lt_of_le_of_lt h1 hkt)
  rcases s with _ | s
  · have h := norm_nuHat_sixth_le hν ((c : ℝ) * 2 ^ (t + 1))
    rw [show (c : ℝ) * 2 ^ (t + 1) / 6 = (c : ℝ) * 2 ^ t / 3 by rw [pow_succ]; ring,
      show (c : ℝ) * 2 ^ (t + 1) / 2 = (c : ℝ) * 2 ^ t by rw [pow_succ]; ring] at h
    have hk' : (((3 ^ 0 * c : ℕ) : ℝ)) = (c : ℝ) := by simp
    rw [hk']
    refine h.trans ?_
    have ha := h2 hν c hc (t + 1)
    have hb := h2 hν c hc t
    have hmono : C₂ / (((t + 1 : ℕ) : ℝ) + 1) ^ A ≤ C₂ / ((t : ℝ) + 1) ^ A :=
      div_le_div_of_nonneg_left hC₂ htA (pow_le_pow_left₀ (by positivity) (by push_cast; linarith) A)
    calc 2 * ‖nuHat ν ((c : ℝ) * 2 ^ (t + 1))‖ + ‖nuHat ν ((c : ℝ) * 2 ^ t)‖
        ≤ 2 * (C₂ / ((t : ℝ) + 1) ^ A) + C₂ / ((t : ℝ) + 1) ^ A := by linarith
      _ = 3 * C₂ / ((t : ℝ) + 1) ^ A := by ring
      _ ≤ (3 * C₂ + C₃) / ((t : ℝ) + 1) ^ A :=
          div_le_div_of_nonneg_right (by linarith) htA.le
  · have h := h3 hν c hc t s (by omega)
    have e : (((3 ^ (s + 1) * c : ℕ) : ℝ)) * 2 ^ t / 3 = (c : ℝ) * 2 ^ t * 3 ^ s := by
      push_cast; ring
    rw [e]
    exact h.trans (div_le_div_of_nonneg_right (by linarith) htA.le)

/-- Polynomials lose to `3^{t/16}`. -/
theorem exists_pow_lt_three_pow (P : ℕ) : ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t → (t + 1) ^ P < 3 ^ (t / 16) := by
  obtain ⟨D, hD⟩ := exists_pow_mul_geom_le (P + 1) (r := 1 / 3) (by norm_num) (by norm_num)
  set N : ℕ := ⌈(16 : ℝ) ^ P * D⌉₊ with hN
  refine ⟨16 * (N + 1), fun t ht => ?_⟩
  set q := t / 16 with hq
  have hqN : N + 1 ≤ q := by omega
  have hqR : (16 : ℝ) ^ P * D < (q : ℝ) + 1 := by
    have h1 : (16 : ℝ) ^ P * D ≤ N := Nat.le_ceil _
    have h2 : (N : ℝ) + 1 ≤ q := by exact_mod_cast hqN
    linarith
  have ht16 : (t : ℝ) + 1 ≤ 16 * ((q : ℝ) + 1) := by
    have : t + 1 ≤ 16 * (q + 1) := by omega
    exact_mod_cast this
  have h3q : (0 : ℝ) < 3 ^ q := by positivity
  have hDq := hD q
  -- `(q+1)^P ≤ D 3^q/(q+1)`
  have hq1 : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have hkey : ((q : ℝ) + 1) ^ P * ((q : ℝ) + 1) ≤ D * 3 ^ q := by
    have : ((q : ℝ) + 1) ^ (P + 1) * (1 / 3 : ℝ) ^ q * 3 ^ q = ((q : ℝ) + 1) ^ P * ((q : ℝ) + 1) := by
      rw [one_div_pow, pow_succ]; field_simp
    rw [← this]
    exact mul_le_mul_of_nonneg_right hDq h3q.le
  have hreal : (((t + 1) ^ P : ℕ) : ℝ) < ((3 ^ q : ℕ) : ℝ) := by
    push_cast
    have hD0 : 0 ≤ D := by
      have := hD 0; simp at this; linarith
    calc ((t : ℝ) + 1) ^ P ≤ (16 * ((q : ℝ) + 1)) ^ P := pow_le_pow_left₀ (by positivity) ht16 P
      _ = 16 ^ P * ((q : ℝ) + 1) ^ P := by rw [mul_pow]
      _ < 3 ^ q := by
          by_cases hP : ((q : ℝ) + 1) ^ P * ((q : ℝ) + 1) = 0
          · have : ((q : ℝ) + 1) ^ P = 0 := by
              rcases mul_eq_zero.mp hP with h | h
              · exact h
              · linarith
            rw [this, mul_zero]; exact h3q
          · have hpos : (0 : ℝ) < ((q : ℝ) + 1) ^ P := by positivity
            have h16 : (0 : ℝ) < 16 ^ P := by positivity
            -- `16^P (q+1)^P (q+1) ≤ 16^P D 3^q < (q+1) 3^q`
            have h1 : 16 ^ P * ((q : ℝ) + 1) ^ P * ((q : ℝ) + 1) ≤ 16 ^ P * D * 3 ^ q := by
              rw [mul_assoc, mul_assoc]
              exact mul_le_mul_of_nonneg_left (by linarith [hkey]) h16.le
            have h2 : 16 ^ P * D * 3 ^ q < ((q : ℝ) + 1) * 3 ^ q :=
              mul_lt_mul_of_pos_right hqR h3q
            nlinarith
  exact_mod_cast hreal

/-- `e(k·fract z) = e(k z)`. -/
theorem exp_mul_fract (k : ℤ) (z : ℝ) :
    Complex.exp (2 * Real.pi * Complex.I * (k : ℝ) * (Int.fract z : ℝ))
      = Complex.exp (2 * Real.pi * Complex.I * (k : ℝ) * z) := by
  rw [Int.fract, show 2 * (Real.pi : ℂ) * Complex.I * ((k : ℝ) : ℂ) * (((z - ⌊z⌋ : ℝ)) : ℂ)
      = 2 * Real.pi * Complex.I * (k : ℝ) * z - ((k * ⌊z⌋ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
      push_cast; ring, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]

/-- The Weyl sums of the mirror measure at a fixed time are twisted values of `ν̂`. -/
theorem norm_measWeyl_mirror {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) (t : ℕ) (k : ℤ) :
    ‖PrimeModel.Quant.measWeyl (ν.map hMap) (fun x => Int.fract (2 ^ t * x)) k‖
      = ‖nuHat ν ((k : ℝ) * 2 ^ t / 3)‖ := by
  unfold PrimeModel.Quant.measWeyl
  rw [integral_map (by unfold hMap; fun_prop) (by
    apply Measurable.aestronglyMeasurable
    exact Measurable.cexp (Measurable.const_mul
      (Complex.measurable_ofReal.comp ((measurable_const.mul measurable_id).fract)) _))]
  simp_rw [exp_mul_fract]
  have hfac : (fun y : ℝ => Complex.exp (2 * Real.pi * Complex.I * (k : ℝ) * ((2 ^ t * hMap y : ℝ))))
      = fun y : ℝ => Complex.exp (2 * Real.pi * Complex.I * (((k : ℝ) * 2 ^ t / 3 : ℝ) : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (((k : ℝ) * 2 ^ t / 3 : ℝ) : ℂ) * y) := by
    funext y
    rw [← Complex.exp_add]
    congr 1
    unfold hMap
    push_cast
    ring
  rw [hfac, integral_const_mul, norm_mul]
  have hph : ‖Complex.exp (2 * Real.pi * Complex.I * (((k : ℝ) * 2 ^ t / 3 : ℝ) : ℂ))‖ = 1 := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (((k : ℝ) * 2 ^ t / 3 : ℝ) : ℂ)
        = ((2 * Real.pi * ((k : ℝ) * 2 ^ t / 3) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [hph, one_mul]
  rfl

/-- **The fixed-time law of the mirror's base-2 orbit, every rate.**  For every `A` one constant
`C_A` with `|μ{x : fract(2^t x) ∈ [u,v)} − (v − u)| ≤ C_A/(t+1)^A` for every mirror measure `μ`,
every time `t` and every `[u,v) ⊆ [0,1]`. -/
@[blueprint (title := "Collatz mirror: the base-2 orbit of the mirror measure equidistributes at fixed time t with discrepancy faster than every power of t")]
theorem mirror_fixedTime_rate (A : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {μ : Measure ℝ}, IsMirrorMeasure μ →
    ∀ t : ℕ, ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
      |(μ {x | Int.fract (2 ^ t * x) ∈ Set.Ico u v}).toReal - (v - u)| ≤ C / ((t : ℝ) + 1) ^ A := by
  obtain ⟨C₁, hC₁, hW⟩ := exists_norm_nuHat_div_three_le_pow (4 * A)
  obtain ⟨t₀, ht₀⟩ := exists_pow_lt_three_pow (3 * A)
  refine ⟨2 + 2 * C₁ + ((t₀ : ℝ) + 1) ^ A, by positivity, ?_⟩
  intro μ hμ t u v hu huv hv
  obtain ⟨ν, hν, rfl⟩ := hμ
  letI : IsProbabilityMeasure ν := hν.1
  letI : IsProbabilityMeasure (ν.map hMap) :=
    inferInstance
  have htA : (0 : ℝ) < ((t : ℝ) + 1) ^ A := by positivity
  have hC0 : 0 ≤ 2 + 2 * C₁ := by positivity
  rcases lt_or_ge t t₀ with hsmall | hbig
  · -- small times: the discrepancy is at most `1`
    have hm0 : 0 ≤ ((ν.map hMap) {x | Int.fract (2 ^ t * x) ∈ Set.Ico u v}).toReal := ENNReal.toReal_nonneg
    have hm1 : ((ν.map hMap) {x | Int.fract (2 ^ t * x) ∈ Set.Ico u v}).toReal ≤ 1 := by
      have := prob_le_one (μ := ν.map hMap) (s := {x | Int.fract (2 ^ t * x) ∈ Set.Ico u v})
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)
    have h1 : |((ν.map hMap) {x | Int.fract (2 ^ t * x) ∈ Set.Ico u v}).toReal - (v - u)| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    have h2 : (1 : ℝ) ≤ ((t₀ : ℝ) + 1) ^ A / ((t : ℝ) + 1) ^ A := by
      rw [le_div_iff₀ htA, one_mul]
      have htt : (t : ℝ) + 1 ≤ (t₀ : ℝ) + 1 := by
        have : (t : ℝ) ≤ t₀ := by exact_mod_cast hsmall.le
        linarith
      exact pow_le_pow_left₀ (by positivity) htt A
    refine h1.trans (h2.trans (div_le_div_of_nonneg_right (by linarith) htA.le))
  · -- Erdős–Turán with `H = (t+1)^{3A}`, `δ = (t+1)^{-A}/2`
    set H : ℕ := (t + 1) ^ (3 * A) with hH
    have hHt : H < 3 ^ (t / 16) := ht₀ t hbig
    set δ : ℝ := 1 / (2 * ((t : ℝ) + 1) ^ A) with hδ
    have hδ0 : 0 < δ := by positivity
    have hone : (1 : ℝ) ≤ ((t : ℝ) + 1) ^ A := one_le_pow₀ (by linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)])
    have hδ2 : δ ≤ 1 / 2 := by
      rw [hδ]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hf : Measurable (fun x : ℝ => Int.fract (2 ^ t * x)) := (measurable_const.mul measurable_id).fract
    have hf01 : ∀ x : ℝ, 0 ≤ Int.fract (2 ^ t * x) ∧ Int.fract (2 ^ t * x) < 1 :=
      fun x => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    have hET := PrimeModel.Quant.meas_err (ν.map hMap) hf hf01 H hδ0 hδ2 hu huv hv
    -- the three terms
    have hT1 : 2 * δ = 1 / ((t : ℝ) + 1) ^ A := by rw [hδ]; field_simp
    have hHR : ((H : ℕ) : ℝ) = ((t : ℝ) + 1) ^ (3 * A) := by rw [hH]; push_cast; ring
    have hT2 : 1 / (4 * δ ^ 2 * ((H : ℝ) + 1)) ≤ 1 / ((t : ℝ) + 1) ^ A := by
      have h4 : 4 * δ ^ 2 = 1 / (((t : ℝ) + 1) ^ A) ^ 2 := by rw [hδ]; field_simp; ring
      rw [h4, hHR]
      rw [div_le_div_iff₀ (by positivity) htA, one_mul, one_mul]
      have hpow : ((t : ℝ) + 1) ^ (3 * A) = (((t : ℝ) + 1) ^ A) ^ 3 := by rw [← pow_mul]; ring_nf
      rw [hpow]
      have hX := htA
      set X := ((t : ℝ) + 1) ^ A
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
      nlinarith
    have hT3 : 2 * ∑ k ∈ Icc 1 H,
        ‖PrimeModel.Quant.measWeyl (ν.map hMap) (fun x => Int.fract (2 ^ t * x)) (k : ℤ)‖ /
          (Real.pi * k) ≤ 2 * C₁ / ((t : ℝ) + 1) ^ A := by
      have hterm : ∀ k ∈ Icc 1 H,
          ‖PrimeModel.Quant.measWeyl (ν.map hMap) (fun x => Int.fract (2 ^ t * x)) (k : ℤ)‖ /
            (Real.pi * k) ≤ C₁ / ((t : ℝ) + 1) ^ (4 * A) := by
        intro k hk
        obtain ⟨hk1, hkH⟩ := mem_Icc.mp hk
        rw [norm_measWeyl_mirror hν t k]
        have hw := hW hν t k hk1 (lt_of_le_of_lt hkH hHt)
        have hk' : ((k : ℤ) : ℝ) = (k : ℝ) := by push_cast; rfl
        rw [hk']
        have hpk : (1 : ℝ) ≤ Real.pi * k := by
          have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
          nlinarith [Real.pi_gt_three]
        calc ‖nuHat ν ((k : ℝ) * 2 ^ t / 3)‖ / (Real.pi * k) ≤ ‖nuHat ν ((k : ℝ) * 2 ^ t / 3)‖ :=
              div_le_self (norm_nonneg _) hpk
          _ ≤ _ := hw
      refine (mul_le_mul_of_nonneg_left (sum_le_sum hterm) (by norm_num)).trans ?_
      rw [sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel, hHR]
      have hpow : ((t : ℝ) + 1) ^ (4 * A) = ((t : ℝ) + 1) ^ (3 * A) * ((t : ℝ) + 1) ^ A := by
        rw [← pow_add]; ring_nf
      rw [hpow]
      have : (0 : ℝ) < ((t : ℝ) + 1) ^ (3 * A) := by positivity
      field_simp
      rfl
    have hsum : 2 * δ + 1 / (4 * δ ^ 2 * ((H : ℝ) + 1)) + 2 * ∑ k ∈ Icc 1 H,
        ‖PrimeModel.Quant.measWeyl (ν.map hMap) (fun x => Int.fract (2 ^ t * x)) (k : ℤ)‖ /
          (Real.pi * k) ≤ (2 + 2 * C₁) / ((t : ℝ) + 1) ^ A := by
      rw [hT1]
      have := add_le_add (add_le_add (le_refl (1 / ((t : ℝ) + 1) ^ A)) hT2) hT3
      refine this.trans (le_of_eq ?_)
      ring
    refine hET.trans (hsum.trans ?_)
    have ht0 : (0 : ℝ) ≤ ((t₀ : ℝ) + 1) ^ A := by positivity
    exact div_le_div_of_nonneg_right (by linarith) htA.le

end NormalNumbers.CollatzMirror
