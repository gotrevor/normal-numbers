/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.OffRayEnvelope
import NormalNumbers.CollatzMirror.TwelveRate

/-!
# Every `{2,3}`-smooth base except the powers of `12` is a fast base

Lane G, lap 24.  The fixed-time law of the mirror measure in base `b`, `fract(b^t x)`, has
Weyl coefficients `ν̂(k b^t/3)`.  For `b = 2^p 3^q` these sit on the lattice ray of slope `(p, q)`,
shifted by the `2,3`-parts of `k`.  The off-ray envelope (`exists_norm_nuHat_offray_le`) gives every
rate off the drift ray `x = 2y`, i.e. whenever `p ≠ 2q`:

**`mirror_fixedTime_smooth_rate`**: for `p ≠ 2q` and every `A` there is one `C` with
`|μ{fract((2^p 3^q)^t x) ∈ [u,v)} − (v − u)| ≤ C (t+1)^{-A}` for every mirror measure `μ`, every
`t` and every `[u,v) ⊆ [0,1]`.

With `mirror_fixedTime_twelve_rate` (`log t/√t` in base 12) and `exists_lower_bound_twelve_weyl`
(first Weyl coefficient `≥ c/√t` in base 12 when `K ≠ 0`), the powers of `12` are the only
candidates for slow `{2,3}`-smooth bases, and base 12 is slow exactly when the drift constant is
nonzero.
-/

namespace NormalNumbers.CollatzMirror

open MeasureTheory Finset
open NormalNumbers.ConjecturePoolCollatzFourier

/-- **Erdős–Turán for a general scale sequence.**  If the Weyl sums `ν̂(k a_t/3)`, `1 ≤ k ≤ (t+1)^{3A}`,
are `≤ C₁ (t+1)^{-4A}` for `t ≥ t₀`, the fixed-time law of `fract(a_t x)` has discrepancy
`O((t+1)^{-A})`, uniformly over mirror measures. -/
theorem fixedTime_rate_of_weyl (A : ℕ) (a : ℕ → ℝ) {C₁ : ℝ} (hC₁ : 0 ≤ C₁) (t₀ : ℕ)
    (hW : ∀ {ν : Measure ℝ}, IsTwoMapMeasure ν → ∀ t : ℕ, t₀ ≤ t → ∀ k : ℕ, 1 ≤ k →
      k ≤ (t + 1) ^ (3 * A) → ‖nuHat ν ((k : ℝ) * a t / 3)‖ ≤ C₁ / ((t : ℝ) + 1) ^ (4 * A)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {μ : Measure ℝ}, IsMirrorMeasure μ →
      ∀ t : ℕ, ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
        |(μ {x | Int.fract (a t * x) ∈ Set.Ico u v}).toReal - (v - u)| ≤ C / ((t : ℝ) + 1) ^ A := by
  refine ⟨2 + 2 * C₁ + ((t₀ : ℝ) + 1) ^ A, by positivity, ?_⟩
  intro μ hμ t u v hu huv hv
  obtain ⟨ν, hν, rfl⟩ := hμ
  letI : IsProbabilityMeasure ν := hν.1
  letI : IsProbabilityMeasure (ν.map hMap) :=
    inferInstance
  have htA : (0 : ℝ) < ((t : ℝ) + 1) ^ A := by positivity
  have hC0 : 0 ≤ 2 + 2 * C₁ := by positivity
  rcases lt_or_ge t t₀ with hsmall | hbig
  · have hm0 : 0 ≤ ((ν.map hMap) {x | Int.fract (a t * x) ∈ Set.Ico u v}).toReal :=
      ENNReal.toReal_nonneg
    have hm1 : ((ν.map hMap) {x | Int.fract (a t * x) ∈ Set.Ico u v}).toReal ≤ 1 := by
      have := prob_le_one (μ := ν.map hMap) (s := {x | Int.fract (a t * x) ∈ Set.Ico u v})
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)
    have h1 : |((ν.map hMap) {x | Int.fract (a t * x) ∈ Set.Ico u v}).toReal - (v - u)| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    have h2 : (1 : ℝ) ≤ ((t₀ : ℝ) + 1) ^ A / ((t : ℝ) + 1) ^ A := by
      rw [le_div_iff₀ htA, one_mul]
      have htt : (t : ℝ) + 1 ≤ (t₀ : ℝ) + 1 := by
        have : (t : ℝ) ≤ t₀ := by exact_mod_cast hsmall.le
        linarith
      exact pow_le_pow_left₀ (by positivity) htt A
    refine h1.trans (h2.trans (div_le_div_of_nonneg_right (by linarith) htA.le))
  · set H : ℕ := (t + 1) ^ (3 * A) with hH
    set δ : ℝ := 1 / (2 * ((t : ℝ) + 1) ^ A) with hδ
    have hδ0 : 0 < δ := by positivity
    have hone : (1 : ℝ) ≤ ((t : ℝ) + 1) ^ A :=
      one_le_pow₀ (by linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)])
    have hδ2 : δ ≤ 1 / 2 := by
      rw [hδ]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hf : Measurable (fun x : ℝ => Int.fract (a t * x)) :=
      (measurable_const.mul measurable_id).fract
    have hf01 : ∀ x : ℝ, 0 ≤ Int.fract (a t * x) ∧ Int.fract (a t * x) < 1 :=
      fun x => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    have hET := PrimeModel.Quant.meas_err (ν.map hMap) hf hf01 H hδ0 hδ2 hu huv hv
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
        ‖PrimeModel.Quant.measWeyl (ν.map hMap) (fun x => Int.fract (a t * x)) (k : ℤ)‖ /
          (Real.pi * k) ≤ 2 * C₁ / ((t : ℝ) + 1) ^ A := by
      have hterm : ∀ k ∈ Icc 1 H,
          ‖PrimeModel.Quant.measWeyl (ν.map hMap) (fun x => Int.fract (a t * x)) (k : ℤ)‖ /
            (Real.pi * k) ≤ C₁ / ((t : ℝ) + 1) ^ (4 * A) := by
        intro k hk
        obtain ⟨hk1, hkH⟩ := mem_Icc.mp hk
        rw [norm_measWeyl_mirror_scale hν (a t) k]
        have hw := hW hν t hbig k hk1 hkH
        have hk' : ((k : ℤ) : ℝ) = (k : ℝ) := by push_cast; rfl
        rw [hk']
        have hpk : (1 : ℝ) ≤ Real.pi * k := by
          have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
          nlinarith [Real.pi_gt_three]
        calc ‖nuHat ν ((k : ℝ) * a t / 3)‖ / (Real.pi * k) ≤ ‖nuHat ν ((k : ℝ) * a t / 3)‖ :=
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
        ‖PrimeModel.Quant.measWeyl (ν.map hMap) (fun x => Int.fract (a t * x)) (k : ℤ)‖ /
          (Real.pi * k) ≤ (2 + 2 * C₁) / ((t : ℝ) + 1) ^ A := by
      rw [hT1]
      have := add_le_add (add_le_add (le_refl (1 / ((t : ℝ) + 1) ^ A)) hT2) hT3
      refine this.trans (le_of_eq ?_)
      ring
    refine hET.trans (hsum.trans ?_)
    have ht0 : (0 : ℝ) ≤ ((t₀ : ℝ) + 1) ^ A := by positivity
    exact div_le_div_of_nonneg_right (by linarith) htA.le

/-- `a + 2s + 2 < t/2` once `2^a, 3^s ≤ k ≤ (t+1)^P` and `t` is large. -/
theorem valuations_small {P t₁ : ℕ} (ht₁ : ∀ t : ℕ, t₁ ≤ t → (t + 1) ^ (3 * P + 2) < 3 ^ (t / 16))
    {t a s K : ℕ} (ht : t₁ ≤ t) (ht1 : 1 ≤ t) (h2a : 2 ^ a ≤ K) (h3s : 3 ^ s ≤ K)
    (hK : K ≤ (t + 1) ^ P) : a + 2 * s + 2 < t / 2 := by
  have h1 : 2 ^ (a + 2 * s + 2) ≤ 4 * K ^ 3 := by
    have h49 : 4 ^ s ≤ (3 ^ s) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]
      exact Nat.pow_le_pow_left (by norm_num) s
    calc 2 ^ (a + 2 * s + 2) = 4 * (2 ^ a * 4 ^ s) := by
          rw [pow_add, pow_add, pow_mul]; norm_num; ring
      _ ≤ 4 * (K * K ^ 2) :=
          Nat.mul_le_mul_left 4 (Nat.mul_le_mul h2a (h49.trans (Nat.pow_le_pow_left h3s 2)))
      _ = 4 * K ^ 3 := by ring
  have h2 : 4 * K ^ 3 ≤ (t + 1) ^ (3 * P + 2) := by
    have hK3 : K ^ 3 ≤ (t + 1) ^ (3 * P) := by
      rw [mul_comm, pow_mul]
      exact Nat.pow_le_pow_left hK 3
    have h4 : 4 ≤ (t + 1) ^ 2 := by nlinarith
    rw [pow_add, mul_comm 4]
    exact Nat.mul_le_mul hK3 h4
  have h3 := ht₁ t ht
  have h4 : 3 ^ (t / 16) ≤ 2 ^ (t / 2) := by
    calc 3 ^ (t / 16) ≤ 4 ^ (t / 16) := Nat.pow_le_pow_left (by norm_num) _
      _ = 2 ^ (2 * (t / 16)) := by rw [pow_mul]; norm_num
      _ ≤ 2 ^ (t / 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  by_contra hcon
  simp only [not_lt] at hcon
  have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hcon
  omega

/-- **The Weyl sums of a smooth base off the drift ray.**  For `q ≥ 1`, `p ≠ 2q` and every `A`,
`P`: `‖ν̂(k (2^p 3^q)^t/3)‖ ≤ C (t+1)^{-A}` for all large `t` and `1 ≤ k ≤ (t+1)^P`, one constant
for every two-map measure. -/
theorem exists_norm_nuHat_smooth_le (A P p q : ℕ) (hq : 1 ≤ q) (hpq : p ≠ 2 * q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ t₀ : ℕ, ∀ {ν : Measure ℝ}, IsTwoMapMeasure ν → ∀ t : ℕ, t₀ ≤ t →
      ∀ k : ℕ, 1 ≤ k → k ≤ (t + 1) ^ P →
        ‖nuHat ν ((k : ℝ) * ((2 : ℝ) ^ p * 3 ^ q) ^ t / 3)‖ ≤ C / ((t : ℝ) + 1) ^ A := by
  obtain ⟨C₀, hC₀, hE⟩ := exists_norm_nuHat_offray_le A
  obtain ⟨t₁, ht₁⟩ := exists_pow_lt_three_pow (3 * P + 2)
  refine ⟨C₀ * (8 * ((p : ℝ) + q + 2)) ^ A, by positivity, max t₁ 1,
    fun {ν} hν t ht k hk1 hkP => ?_⟩
  have ht1 : 1 ≤ t := le_of_max_le_right ht
  have htt : t₁ ≤ t := le_of_max_le_left ht
  obtain ⟨a, k', hk2, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : k ≠ 0) 2 (by norm_num)
  have hk'0 : k' ≠ 0 := by rintro rfl; simp at hk1
  obtain ⟨s, c, hc3, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk'0 3 (by norm_num)
  have hc2 : ¬ 2 ∣ c := fun h => hk2 (Dvd.dvd.mul_left h _)
  have hc0 : c ≠ 0 := by rintro rfl; simp at hk1
  have h2a : 2 ^ a ≤ 2 ^ a * (3 ^ s * c) :=
    Nat.le_mul_of_pos_right _ (Nat.mul_pos (by positivity) (Nat.pos_of_ne_zero hc0))
  have h3s : 3 ^ s ≤ 2 ^ a * (3 ^ s * c) :=
    (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hc0)).trans
      (Nat.le_mul_of_pos_left _ (by positivity))
  have hsmall := valuations_small ht₁ htt ht1 h2a h3s hkP
  -- the lattice point
  have hqt : 1 ≤ q * t := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  obtain ⟨y, hy⟩ : ∃ y, q * t + s = y + 1 := ⟨q * t + s - 1, by omega⟩
  have e : (((2 ^ a * (3 ^ s * c) : ℕ) : ℝ)) * ((2 : ℝ) ^ p * 3 ^ q) ^ t / 3
      = (c : ℝ) * 2 ^ (p * t + a) * 3 ^ y := by
    have h3 : (3 : ℝ) ^ (q * t) * 3 ^ s = 3 ^ y * 3 := by rw [← pow_add, hy, pow_succ]
    push_cast
    rw [mul_pow, ← pow_mul, ← pow_mul, pow_add]
    linear_combination ((c : ℝ) * 2 ^ a * 2 ^ (p * t) / 3) * h3
  rw [e]
  have hmain := hE hν c hc2 hc3 (p * t + a) y
  -- real bookkeeping
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht1
  have hsm : (a : ℝ) + 2 * s + 2 ≤ (t : ℝ) / 2 := by
    have h1 : ((a + 2 * s + 2 : ℕ) : ℝ) ≤ ((t / 2 : ℕ) : ℝ) := by exact_mod_cast hsmall.le
    have h2 : ((t / 2 : ℕ) : ℝ) ≤ (t : ℝ) / 2 := Nat.cast_div_le
    push_cast at h1
    linarith
  have hyR : (y : ℝ) = q * t + s - 1 := by
    have : ((q * t + s : ℕ) : ℝ) = ((y + 1 : ℕ) : ℝ) := by rw [hy]
    push_cast at this
    linarith
  have hxR : (((p * t + a : ℕ) : ℝ)) = p * t + a := by push_cast; ring
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hsq : ((t : ℝ) + 1) ^ 2 ≤ 8 * ((((p * t + a : ℕ) : ℝ) - 2 * y) ^ 2 + 1) := by
    rw [hxR, hyR]
    have hX : ((t : ℝ) / 2) ^ 2 ≤ ((p : ℝ) * t + a - 2 * (q * t + s - 1)) ^ 2 := by
      rcases Nat.lt_or_gt_of_ne hpq with hlt | hgt
      · have hpq' : (p : ℝ) + 1 ≤ 2 * q := by exact_mod_cast (by omega : p + 1 ≤ 2 * q)
        have hm := mul_le_mul_of_nonneg_right hpq' (by linarith : (0 : ℝ) ≤ t)
        have hneg : (t : ℝ) / 2 ≤ -((p : ℝ) * t + a - 2 * (q * t + s - 1)) := by nlinarith
        exact (pow_le_pow_left₀ (by linarith) hneg 2).trans (le_of_eq (neg_sq _))
      · have hpq' : 2 * (q : ℝ) + 1 ≤ p := by exact_mod_cast (by omega : 2 * q + 1 ≤ p)
        have hm := mul_le_mul_of_nonneg_right hpq' (by linarith : (0 : ℝ) ≤ t)
        have hpos : (t : ℝ) / 2 ≤ (p : ℝ) * t + a - 2 * (q * t + s - 1) := by nlinarith
        exact pow_le_pow_left₀ (by linarith) hpos 2
    nlinarith
  have hN : ((p * t + a : ℕ) : ℝ) + y + 1 ≤ ((p : ℝ) + q + 2) * ((t : ℝ) + 1) := by
    rw [hxR, hyR]
    nlinarith
  -- conclude
  have htA : (0 : ℝ) < ((t : ℝ) + 1) ^ A := by positivity
  rw [le_div_iff₀ htA]
  set F := ‖nuHat ν ((c : ℝ) * 2 ^ (p * t + a) * 3 ^ y)‖ with hF
  set D := (((p * t + a : ℕ) : ℝ) - 2 * y) ^ 2 + 1 with hD
  have hF0 : 0 ≤ F := norm_nonneg _
  have key : F * ((t : ℝ) + 1) ^ A * ((t : ℝ) + 1) ^ A
      ≤ C₀ * (8 * ((p : ℝ) + q + 2)) ^ A * ((t : ℝ) + 1) ^ A := by
    calc F * ((t : ℝ) + 1) ^ A * ((t : ℝ) + 1) ^ A = F * (((t : ℝ) + 1) ^ 2) ^ A := by
          rw [mul_assoc, ← mul_pow, ← pow_two]
      _ ≤ F * ((8 : ℝ) ^ A * D ^ A) := by
          rw [← mul_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsq A) hF0
      _ = 8 ^ A * (F * D ^ A) := by ring
      _ ≤ 8 ^ A * (C₀ * (((p * t + a : ℕ) : ℝ) + y + 1) ^ A) :=
          mul_le_mul_of_nonneg_left hmain (by positivity)
      _ ≤ 8 ^ A * (C₀ * ((((p : ℝ) + q + 2) * ((t : ℝ) + 1)) ^ A)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hC₀) (by positivity)
          exact pow_le_pow_left₀ (by positivity) hN A
      _ = C₀ * (8 * ((p : ℝ) + q + 2)) ^ A * ((t : ℝ) + 1) ^ A := by rw [mul_pow, mul_pow]; ring
  exact le_of_mul_le_mul_right key htA

/-- **Every `{2,3}`-smooth base except the powers of `12` is fast.**  For `p ≠ 2q` and every `A`,
one constant `C` with `|μ{fract((2^p 3^q)^t x) ∈ [u,v)} − (v − u)| ≤ C (t+1)^{-A}` for every mirror
measure `μ`, every `t` and every `[u,v) ⊆ [0,1]`. -/
@[blueprint (title := "Collatz mirror: in every base 2^p 3^q other than a power of 12, the fixed-time law of the mirror equidistributes faster than every power of t")]
theorem mirror_fixedTime_smooth_rate (A p q : ℕ) (hpq : p ≠ 2 * q) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {μ : Measure ℝ}, IsMirrorMeasure μ → ∀ t : ℕ, ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
      |(μ {x | Int.fract (((2 : ℝ) ^ p * 3 ^ q) ^ t * x) ∈ Set.Ico u v}).toReal - (v - u)|
        ≤ C / ((t : ℝ) + 1) ^ A := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · -- `b = 2^p`, `p ≥ 1`: the base-2 law at time `p t`
    have hp : 1 ≤ p := by omega
    obtain ⟨C, hC, h⟩ := mirror_fixedTime_rate A
    refine ⟨C, hC, fun {μ} hμ t u v hu huv hv => ?_⟩
    have hb : ((2 : ℝ) ^ p * 3 ^ (0 : ℕ)) ^ t = 2 ^ (p * t) := by rw [pow_zero, mul_one, ← pow_mul]
    rw [hb]
    refine (h hμ (p * t) u v hu huv hv).trans ?_
    have ht : (t : ℝ) + 1 ≤ ((p * t : ℕ) : ℝ) + 1 := by
      have : t ≤ p * t := Nat.le_mul_of_pos_left t hp
      have : (t : ℝ) ≤ ((p * t : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    exact div_le_div_of_nonneg_left hC (by positivity) (pow_le_pow_left₀ (by positivity) ht A)
  · obtain ⟨C₁, hC₁, t₀, hW⟩ := exists_norm_nuHat_smooth_le (4 * A) (3 * A) p q hq hpq
    exact fixedTime_rate_of_weyl A (fun t => ((2 : ℝ) ^ p * 3 ^ q) ^ t) hC₁ t₀
      (fun hν t ht k hk1 hkH => hW hν t ht k hk1 hkH)

end NormalNumbers.CollatzMirror
