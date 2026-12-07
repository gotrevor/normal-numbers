/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.TwistLattice
import NormalNumbers.CollatzMirror.FixedTimeRate
import NormalNumbers.CollatzMirror.FourierDriftTwist

/-!
# Base 12 is the slow base: the drift constant as a statistical observable

Lane G, lap 23.  In base 2 the mirror measure's fixed-time law `fract(2^t x)` equidistributes
faster than every power of `t` (`mirror_fixedTime_rate`).  In base 12 the Weyl sums
`ν̂(k 12^t/3) = ν̂(c 2^{2t+a} 3^{t-1+s})` sit on the drift ray of the lattice walk, where the
uniform lattice law (`exists_norm_nuHat_twist_lattice_le`) gives only `t^{-1/2}`, and the drift law
says this is the truth when the drift constant is nonzero:

* **`mirror_fixedTime_twelve_rate`**: `|μ{fract(12^t x) ∈ [u,v)} − (v − u)| ≤ C(1 + log(t+1))/√(t+1)`
  for every mirror measure, every `t` and every `[u,v) ⊆ [0,1]` (Erdős–Turán with `H = (t+1)^2`);
* **`exists_lower_bound_twelve_weyl`**: if `K = driftConstant ν ≠ 0`, the first Weyl coefficient of
  the base-12 fixed-time law is `≥ c/√t` for all large `t` (`K_4 = K` by
  `driftTwist_two_mul`).

So the crux `K ≠ 0` is equivalent to a slow (`≍ t^{-1/2}`) first Fourier coefficient in base 12.
-/

namespace NormalNumbers.CollatzMirror

open MeasureTheory Finset Filter Topology
open NormalNumbers.ConjecturePoolCollatzFourier

/-- The Weyl sums of the mirror measure at a fixed scale `a` are twisted values of `ν̂`. -/
theorem norm_measWeyl_mirror_scale {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) (a : ℝ) (k : ℤ) :
    ‖PrimeModel.Quant.measWeyl (ν.map hMap) (fun x => Int.fract (a * x)) k‖
      = ‖nuHat ν ((k : ℝ) * a / 3)‖ := by
  unfold PrimeModel.Quant.measWeyl
  rw [integral_map (by unfold hMap; fun_prop) (by
    apply Measurable.aestronglyMeasurable
    exact Measurable.cexp (Measurable.const_mul
      (Complex.measurable_ofReal.comp ((measurable_const.mul measurable_id).fract)) _))]
  simp_rw [exp_mul_fract]
  have hfac : (fun y : ℝ => Complex.exp (2 * Real.pi * Complex.I * (k : ℝ) * ((a * hMap y : ℝ))))
      = fun y : ℝ => Complex.exp (2 * Real.pi * Complex.I * (((k : ℝ) * a / 3 : ℝ) : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (((k : ℝ) * a / 3 : ℝ) : ℂ) * y) := by
    funext y
    rw [← Complex.exp_add]
    congr 1
    unfold hMap
    push_cast
    ring
  rw [hfac, integral_const_mul, norm_mul]
  have hph : ‖Complex.exp (2 * Real.pi * Complex.I * (((k : ℝ) * a / 3 : ℝ) : ℂ))‖ = 1 := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (((k : ℝ) * a / 3 : ℝ) : ℂ)
        = ((2 * Real.pi * ((k : ℝ) * a / 3) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [hph, one_mul]
  rfl

/-- The base-12 Weyl sums at `t ≥ 1` are on the lattice: `≤ C/√(t+1)` uniformly in `k ≥ 1`. -/
theorem exists_norm_nuHat_twelve_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ {ν : Measure ℝ}, IsTwoMapMeasure ν →
    ∀ t k : ℕ, 1 ≤ k → ‖nuHat ν ((k : ℝ) * 12 ^ (t + 1) / 3)‖ ≤ C / √((t : ℝ) + 2) := by
  obtain ⟨C, hC0, hL⟩ := exists_norm_nuHat_twist_lattice_le
  refine ⟨C, hC0, fun {ν} hν t k hk => ?_⟩
  obtain ⟨a, k', hk2, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : k ≠ 0) 2 (by norm_num)
  have hk'0 : k' ≠ 0 := by rintro rfl; simp at hk
  obtain ⟨s, c, hc3, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk'0 3 (by norm_num)
  have hc2 : ¬ 2 ∣ c := fun h => hk2 (Dvd.dvd.mul_left h _)
  have e : (((2 ^ a * (3 ^ s * c) : ℕ) : ℝ)) * 12 ^ (t + 1) / 3
      = (c : ℝ) * 2 ^ (2 * (t + 1) + a) * 3 ^ (t + s) := by
    push_cast
    rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, mul_pow, ← pow_mul]
    ring
  rw [e]
  refine (hL hν c hc2 hc3 _ _).trans ?_
  have ht : (0 : ℝ) < (t : ℝ) + 2 := by positivity
  refine div_le_div_of_nonneg_left hC0 (Real.sqrt_pos.2 ht) (Real.sqrt_le_sqrt ?_)
  push_cast
  linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t), (Nat.cast_nonneg a : (0 : ℝ) ≤ a)]

/-- **Base 12: the fixed-time law of the mirror converges at rate `log t/√t`.**  One constant for
every mirror measure, every time and every interval. -/
@[blueprint (title := "Collatz mirror: in base 12 the mirror measure's fixed-time law has discrepancy O(log t / sqrt t)")]
theorem mirror_fixedTime_twelve_rate : ∃ C : ℝ, 0 ≤ C ∧ ∀ {μ : Measure ℝ}, IsMirrorMeasure μ →
    ∀ t : ℕ, ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
      |(μ {x | Int.fract (12 ^ t * x) ∈ Set.Ico u v}).toReal - (v - u)|
        ≤ C * (1 + Real.log ((t : ℝ) + 1)) / √((t : ℝ) + 1) := by
  obtain ⟨CL, hCL, hW⟩ := exists_norm_nuHat_twelve_le
  refine ⟨3 + 4 * CL, by positivity, ?_⟩
  intro μ hμ t u v hu huv hv
  obtain ⟨ν, hν, rfl⟩ := hμ
  letI : IsProbabilityMeasure ν := hν.1
  letI : IsProbabilityMeasure (ν.map hMap) :=
    inferInstance
  have htp : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hs : (0 : ℝ) < √((t : ℝ) + 1) := Real.sqrt_pos.2 htp
  have hs1 : (1 : ℝ) ≤ √((t : ℝ) + 1) := by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (t : ℝ) + 1 by
      linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)])
  have hlog0 : 0 ≤ Real.log ((t : ℝ) + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)])
  have hm0 : 0 ≤ ((ν.map hMap) {x | Int.fract (12 ^ t * x) ∈ Set.Ico u v}).toReal :=
    ENNReal.toReal_nonneg
  have hm1 : ((ν.map hMap) {x | Int.fract (12 ^ t * x) ∈ Set.Ico u v}).toReal ≤ 1 := by
    have := prob_le_one (μ := ν.map hMap) (s := {x | Int.fract (12 ^ t * x) ∈ Set.Ico u v})
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)
  rcases t with _ | t
  · -- `t = 0`: the discrepancy is at most `1`
    have h1 : |((ν.map hMap) {x | Int.fract (12 ^ 0 * x) ∈ Set.Ico u v}).toReal - (v - u)| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    refine h1.trans ?_
    simp only [Nat.cast_zero, zero_add, Real.log_one, add_zero, mul_one, Real.sqrt_one, div_one]
    linarith
  -- Erdős–Turán with `H = (t+2)^2`, `δ = 1/(2√(t+2))`
  set T : ℝ := ((t + 1 : ℕ) : ℝ) + 1 with hT
  have hT1 : (1 : ℝ) ≤ T := by rw [hT]; push_cast; linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
  set H : ℕ := (t + 2) ^ 2 with hH
  have hHR : (H : ℝ) = T ^ 2 := by rw [hH, hT]; push_cast; ring
  set δ : ℝ := 1 / (2 * √T) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ2 : δ ≤ 1 / 2 := by
    rw [hδ]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hf : Measurable (fun x : ℝ => Int.fract (12 ^ (t + 1) * x)) :=
    (measurable_const.mul measurable_id).fract
  have hf01 : ∀ x : ℝ, 0 ≤ Int.fract (12 ^ (t + 1) * x) ∧ Int.fract (12 ^ (t + 1) * x) < 1 :=
    fun x => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hET := PrimeModel.Quant.meas_err (ν.map hMap) hf hf01 H hδ0 hδ2 hu huv hv
  have hsT : √T * √T = T := Real.mul_self_sqrt (by linarith)
  have hsT1 : 1 ≤ √T := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt hT1
  have hT2 : 2 * δ = 1 / √T := by rw [hδ]; field_simp
  have hT3 : 1 / (4 * δ ^ 2 * ((H : ℝ) + 1)) ≤ 1 / √T := by
    have h4 : 4 * δ ^ 2 = 1 / T := by
      rw [hδ, div_pow, mul_pow, Real.sq_sqrt (by linarith)]; field_simp; ring
    rw [h4, hHR, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have : √T ≤ T := by nlinarith
    calc √T ≤ T := this
      _ ≤ 1 / T * (T ^ 2 + 1) := by rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by linarith)]; nlinarith
      _ = 1 * (1 / T * (T ^ 2 + 1)) := (one_mul _).symm
  have hharm : ∑ k ∈ Icc 1 H, 1 / (k : ℝ) ≤ 1 + 2 * Real.log T := by
    have hh := harmonic_le_one_add_log H
    have heq : ∑ k ∈ Icc 1 H, 1 / (k : ℝ) = (harmonic H : ℝ) := by
      rw [harmonic_eq_sum_Icc]; push_cast; simp [one_div]
    rw [heq]
    refine hh.trans ?_
    rw [hHR, Real.log_pow]
    push_cast
    linarith
  have hT4 : 2 * ∑ k ∈ Icc 1 H,
      ‖PrimeModel.Quant.measWeyl (ν.map hMap) (fun x => Int.fract (12 ^ (t + 1) * x)) (k : ℤ)‖ /
        (Real.pi * k) ≤ 2 * CL * (1 + 2 * Real.log T) / √T := by
    have hterm : ∀ k ∈ Icc 1 H,
        ‖PrimeModel.Quant.measWeyl (ν.map hMap) (fun x => Int.fract (12 ^ (t + 1) * x)) (k : ℤ)‖ /
          (Real.pi * k) ≤ CL / √T * (1 / (k : ℝ)) := by
      intro k hk
      obtain ⟨hk1, -⟩ := mem_Icc.mp hk
      rw [norm_measWeyl_mirror_scale hν]
      have hk' : ((k : ℤ) : ℝ) = (k : ℝ) := by push_cast; rfl
      rw [hk']
      have hw := hW hν t k hk1
      have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
      have hpk : (k : ℝ) ≤ Real.pi * k := by nlinarith [Real.pi_gt_three]
      calc ‖nuHat ν ((k : ℝ) * 12 ^ (t + 1) / 3)‖ / (Real.pi * k)
          ≤ ‖nuHat ν ((k : ℝ) * 12 ^ (t + 1) / 3)‖ / k :=
            div_le_div_of_nonneg_left (norm_nonneg _) hkpos hpk
        _ ≤ CL / √((t : ℝ) + 2) / k := div_le_div_of_nonneg_right hw hkpos.le
        _ ≤ CL / √T / k := by
            refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_left hCL
              (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_le_sqrt ?_)) hkpos.le
            rw [hT]; push_cast; linarith
        _ = CL / √T * (1 / (k : ℝ)) := by ring
    calc 2 * ∑ k ∈ Icc 1 H, _ ≤ 2 * ∑ k ∈ Icc 1 H, CL / √T * (1 / (k : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_le_sum hterm) (by norm_num)
      _ = 2 * (CL / √T) * ∑ k ∈ Icc 1 H, 1 / (k : ℝ) := by rw [← mul_sum]; ring
      _ ≤ 2 * (CL / √T) * (1 + 2 * Real.log T) :=
          mul_le_mul_of_nonneg_left hharm (by positivity)
      _ = 2 * CL * (1 + 2 * Real.log T) / √T := by ring
  have hlogT : 0 ≤ Real.log T := Real.log_nonneg hT1
  refine hET.trans ?_
  rw [hT2]
  have hsum : 1 / √T + 1 / (4 * δ ^ 2 * ((H : ℝ) + 1)) + 2 * ∑ k ∈ Icc 1 H,
      ‖PrimeModel.Quant.measWeyl (ν.map hMap) (fun x => Int.fract (12 ^ (t + 1) * x)) (k : ℤ)‖ /
        (Real.pi * k) ≤ (2 + 2 * CL * (1 + 2 * Real.log T)) / √T := by
    have := add_le_add (add_le_add (le_refl (1 / √T)) hT3) hT4
    refine this.trans (le_of_eq ?_)
    ring
  refine hsum.trans ?_
  rw [div_le_div_iff_of_pos_right (Real.sqrt_pos.2 (by linarith))]
  nlinarith

/-- **Base 12, lower bound**: if the drift constant is nonzero, the first Weyl coefficient of the
base-12 fixed-time law of the mirror is `≥ c/√t` for all large `t`. -/
@[blueprint (title := "Collatz mirror: if the drift constant K is nonzero, the base-12 fixed-time law of the mirror has first Fourier coefficient at least c/sqrt t")]
theorem exists_lower_bound_twelve_weyl {ν : Measure ℝ} (hν : IsTwoMapMeasure ν)
    (hK : driftConstant ν ≠ 0) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℕ in atTop,
      c / √(t : ℝ) ≤
        ‖PrimeModel.Quant.measWeyl (ν.map hMap) (fun x => Int.fract (12 ^ t * x)) 1‖ := by
  have h4 : driftTwist ν 4 = driftConstant ν := by
    rw [show (4 : ℤ) = 2 * 2 by norm_num, driftTwist_two_mul hν (by norm_num),
      show (2 : ℤ) = 2 * 1 by norm_num, driftTwist_two_mul hν (by norm_num), driftTwist_one]
  obtain ⟨c, hc, hev⟩ := exists_lower_bound_nuHat_twist hν (K := 4) (by norm_num) (by rw [h4]; exact hK)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine ⟨c, hc, eventually_atTop.2 ⟨N + 2, fun t ht => ?_⟩⟩
  obtain ⟨a, rfl⟩ : ∃ a, t = a + 1 := ⟨t - 1, by omega⟩
  have hlow := hN a (by omega)
  rw [norm_measWeyl_mirror_scale hν]
  have e : (((1 : ℤ) : ℝ)) * 12 ^ (a + 1) / 3 = ((4 : ℤ) : ℝ) * 2 ^ (2 * a) * 3 ^ a := by
    push_cast
    rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, mul_pow, ← pow_mul]
    ring
  rw [e]
  refine le_trans ?_ hlow
  have ha : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  refine div_le_div_of_nonneg_left hc.le (Real.sqrt_pos.2 ha) (Real.sqrt_le_sqrt ?_)
  push_cast; linarith

end NormalNumbers.CollatzMirror
