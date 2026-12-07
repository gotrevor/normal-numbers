/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.FourierDualDrift
import NormalNumbers.CollatzMirror.FourierThreeCesaro

/-!
# The drift law of the two-map measure, with no hypothesis

Lane G, lap 5.  The `3^y` side of the exit formula on `(2a, a)` is a sum by parts of
`ν̂(3^y/2)` against the differences of the binomial weights `wy a`, which are `O((j+1)/a)` and
have tail `Σ_{j ≥ J} ≤ √(πa)/(J+1)` (`wy_sub_succ_le`, `succ_mul_wy_le`).  So Cesàro decay of
`‖ν̂(3^y/2)‖` suffices (`tendsto_wy_sum_nuHat_three_pow_of_cesaro`), and the Cesàro decay is
proved (`FourierThreeCesaro.tendsto_cesaro_nuHat_three_pow_half`).  With
`summable_nuHat_two_pow` this removes the Li–Sahlsten citation from the drift law:

    √(π a) ν̂(12^a) → ½ Σ_x ν̂(2^x) - ½ ν̂(1/2)      (`tendsto_sqrt_mul_nuHat_twelve_pow`)

for every two-map measure `ν`.
-/

namespace NormalNumbers.CollatzMirror

open MeasureTheory Filter Topology Finset
open BinomialLocal

/-- The differences of the `3^y` exit weights are `O((j+1)/a)`. -/
theorem wy_sub_succ_le (a j : ℕ) (hj : j < a) :
    wy a j - wy a (j + 1) ≤ 2 * √Real.pi * ((j : ℝ) + 1) / ((a : ℝ) + 1) := by
  have hc := Nat.choose_succ_right_eq (2 * a) (a - j - 1)
  rw [show a - j - 1 + 1 = a - j by omega, show 2 * a - (a - j - 1) = a + j + 1 by omega] at hc
  have hcR : ((2 * a).choose (a - j) : ℝ) * ((a - j : ℕ) : ℝ) =
      ((2 * a).choose (a - j - 1) : ℝ) * ((a + j + 1 : ℕ) : ℝ) := by exact_mod_cast hc
  have hdiff : wy a j - wy a (j + 1) = wy a j * ((2 * (j : ℝ) + 1) / ((a : ℝ) + j + 1)) := by
    unfold wy
    rw [show a - (j + 1) = a - j - 1 by omega]
    have hpos : (0 : ℝ) < (a : ℝ) + j + 1 := by positivity
    have e : ((2 * a).choose (a - j - 1) : ℝ) = ((2 * a).choose (a - j) : ℝ) *
        ((a - j : ℕ) : ℝ) / ((a : ℝ) + j + 1) := by
      rw [hcR]; push_cast; field_simp
    rw [e]
    have hcast : ((a - j : ℕ) : ℝ) = (a : ℝ) - j := by
      rw [Nat.cast_sub (by omega)]
    rw [hcast]
    field_simp
    ring
  rw [hdiff]
  have hw := wy_le a j
  have hw0 := wy_nonneg a j
  have hfrac : (2 * (j : ℝ) + 1) / ((a : ℝ) + j + 1) ≤ 2 * ((j : ℝ) + 1) / ((a : ℝ) + 1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (0 : ℝ) ≤ j := by positivity
    nlinarith
  have hfrac0 : 0 ≤ (2 * (j : ℝ) + 1) / ((a : ℝ) + j + 1) := by positivity
  calc wy a j * ((2 * (j : ℝ) + 1) / ((a : ℝ) + j + 1))
      ≤ √Real.pi * (2 * ((j : ℝ) + 1) / ((a : ℝ) + 1)) := mul_le_mul hw hfrac hfrac0 (by positivity)
    _ = 2 * √Real.pi * ((j : ℝ) + 1) / ((a : ℝ) + 1) := by ring

/-- The `3^y` exit weights are small past `J`: `(J + 1) wy a J ≤ √(π a)`. -/
theorem succ_mul_wy_le (a J : ℕ) (hJ : J ≤ a) : ((J : ℝ) + 1) * wy a J ≤ √(Real.pi * a) := by
  have hanti : Antitone (wy a) := antitone_nat_of_succ_le (wy_succ_le a)
  have h1 : ((J : ℝ) + 1) * wy a J ≤ ∑ j ∈ range (J + 1), wy a j := by
    calc ((J : ℝ) + 1) * wy a J = ∑ j ∈ range (J + 1), wy a J := by simp
      _ ≤ ∑ j ∈ range (J + 1), wy a j :=
        Finset.sum_le_sum fun j hj => hanti (by rw [mem_range] at hj; omega)
  refine h1.trans ?_
  have hsum : ∑ j ∈ range (J + 1), ((2 * a).choose (a - j) : ℝ) ≤ 2 ^ (2 * a) := by
    have himg : ∑ j ∈ range (J + 1), ((2 * a).choose (a - j) : ℝ) =
        ∑ i ∈ (range (J + 1)).image (fun j => a - j), ((2 * a).choose i : ℝ) := by
      rw [Finset.sum_image]
      intro x hx y hy hxy
      simp only [coe_range, Set.mem_Iio] at hx hy
      simp only at hxy
      omega
    rw [himg]
    calc ∑ i ∈ (range (J + 1)).image (fun j => a - j), ((2 * a).choose i : ℝ)
        ≤ ∑ i ∈ range (2 * a + 1), ((2 * a).choose i : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => by
            simp only [mem_image, mem_range] at hi ⊢
            omega) (fun _ _ _ => by positivity)
      _ = 2 ^ (2 * a) := by exact_mod_cast Nat.sum_range_choose (2 * a)
  unfold wy
  rw [← Finset.sum_div, ← Finset.mul_sum, div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg _)

/-- **The `3^y` side of the drift ray under Cesàro decay.** -/
theorem tendsto_wy_sum_nuHat_three_pow_of_cesaro {ν : Measure ℝ} (hν : IsTwoMapMeasure ν)
    (hC : Tendsto (fun T : ℕ => (∑ y ∈ range T, ‖nuHat ν ((3 : ℝ) ^ y / 2)‖) / T) atTop (𝓝 0)) :
    Tendsto (fun a : ℕ => ∑ j ∈ range a, (wy a (j + 1) : ℂ) * nuHat ν ((3 : ℝ) ^ (j + 1)))
      atTop (𝓝 (-((1 / 2 : ℂ) * nuHat ν (1 / 2)))) := by
  set H : ℕ → ℂ := fun y => nuHat ν ((3 : ℝ) ^ y / 2) with hH
  set d : ℕ → ℕ → ℝ := fun a j => wy a j - wy a (j + 1) with hd
  have hHle : ∀ y, ‖H y‖ ≤ 1 := fun y => NormalNumbers.ConjecturePoolCollatzFourier.norm_nuHat_le_one hν _
  have hsplit : ∀ a, ∑ j ∈ range a, (wy a (j + 1) : ℂ) * nuHat ν ((3 : ℝ) ^ (j + 1))
      = (1 / 2 : ℂ) * ((wy a a : ℂ) * H a - (wy a 0 : ℂ) * H 0
          + ∑ j ∈ range a, (d a j : ℂ) * H j) := by
    intro a
    have e1 : ∀ j ∈ range a, (wy a (j + 1) : ℂ) * nuHat ν ((3 : ℝ) ^ (j + 1))
        = (1 / 2 : ℂ) * (((wy a (j + 1) : ℂ) * H (j + 1) - (wy a j : ℂ) * H j)
          + (d a j : ℂ) * H j) := by
      intro j _
      rw [nuHat_three_pow_succ hν]
      simp only [hH, hd]
      push_cast
      ring
    have htel : ∑ j ∈ range a, ((wy a (j + 1) : ℂ) * H (j + 1) - (wy a j : ℂ) * H j)
        = (wy a a : ℂ) * H a - (wy a 0 : ℂ) * H 0 :=
      Finset.sum_range_sub (fun j => (wy a j : ℂ) * H j) a
    rw [sum_congr rfl e1, ← mul_sum, sum_add_distrib, htel]
  simp_rw [hsplit]
  -- the corner term
  have hHb : Tendsto (fun a => (wy a a : ℂ) * H a) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun a : ℕ => √Real.pi / √(a : ℝ)) atTop (𝓝 0) := by
      have := (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
        tendsto_natCast_atTop_atTop)).const_mul √Real.pi
      rw [mul_zero] at this
      refine this.congr (fun a => ?_)
      simp [div_eq_mul_inv]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    filter_upwards [eventually_ge_atTop 1] with a ha
    have hapos : (0 : ℝ) < a := by exact_mod_cast ha
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (wy_nonneg a a)]
    have h1 := succ_mul_wy_le a a le_rfl
    have h2 := hHle a
    have hw : wy a a ≤ √Real.pi / √(a : ℝ) := by
      rw [Real.sqrt_mul Real.pi_pos.le] at h1
      have hs : (0 : ℝ) < √(a : ℝ) := Real.sqrt_pos.mpr hapos
      rw [le_div_iff₀ hs]
      have hsa : √(a : ℝ) * √(a : ℝ) = a := Real.mul_self_sqrt hapos.le
      have hw0 := wy_nonneg a a
      nlinarith [Real.sqrt_nonneg Real.pi]
    calc wy a a * ‖H a‖ ≤ wy a a * 1 := mul_le_mul_of_nonneg_left h2 (wy_nonneg a a)
      _ ≤ √Real.pi / √(a : ℝ) := by rw [mul_one]; exact hw
  have hH0 : Tendsto (fun a => (wy a 0 : ℂ) * H 0) atTop (𝓝 (H 0)) := by
    have := ((tendsto_wy 0).ofReal).mul_const (H 0)
    simpa using this
  -- the Toeplitz step under Cesaro decay
  have hT : Tendsto (fun a => ∑ j ∈ range a, (d a j : ℂ) * H j) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt (2 * √Real.pi / ε)
    have hK1 : 1 ≤ K := by
      have : (0 : ℝ) ≤ 2 * √Real.pi / ε := by positivity
      have : (0 : ℝ) < K := lt_of_le_of_lt this hK
      exact_mod_cast this
    set J : ℕ → ℕ := fun a => K * (Nat.sqrt a + 1) with hJ
    have hJt : Tendsto J atTop atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro b
      refine ⟨b * b, fun a ha => ?_⟩
      have : b ≤ Nat.sqrt a := Nat.le_sqrt.mpr ha
      simp only [hJ]
      nlinarith
    have hCJ := (Metric.tendsto_atTop.mp (hC.comp hJt)) (ε / (2 * (8 * √Real.pi * K ^ 2 + 1)))
      (by positivity)
    obtain ⟨A, hA⟩ := hCJ
    refine ⟨A + 1, fun a ha => ?_⟩
    rw [dist_zero_right]
    have hapos : (0 : ℝ) < (a : ℝ) + 1 := by positivity
    set s := Nat.sqrt a with hs
    have hs2 : s ^ 2 ≤ a := Nat.sqrt_le' a
    have hs3 : a < (s + 1) ^ 2 := Nat.lt_succ_sqrt' a
    have hCes := hA a (by omega)
    simp only [Function.comp_apply, Real.dist_eq, sub_zero] at hCes
    have hJpos : (0 : ℝ) < (J a : ℝ) := by
      have : 0 < J a := by simp only [hJ]; positivity
      exact_mod_cast this
    have hCes' : (∑ y ∈ range (J a), ‖H y‖) ≤ (J a : ℝ) * (ε / (2 * (8 * √Real.pi * K ^ 2 + 1))) := by
      have h0 : 0 ≤ (∑ y ∈ range (J a), ‖H y‖) / (J a : ℝ) :=
        div_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) hJpos.le
      rw [abs_of_nonneg h0, div_lt_iff₀ hJpos] at hCes
      linarith
    -- bound each term
    have hterm : ∀ j ∈ range a, ‖(d a j : ℂ) * H j‖ ≤
        (if j < J a then 2 * √Real.pi * (J a : ℝ) / ((a : ℝ) + 1) * ‖H j‖ else d a j) := by
      intro j hj
      rw [mem_range] at hj
      have hd0 : 0 ≤ d a j := by simp only [hd]; linarith [wy_succ_le a j]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hd0]
      split_ifs with hjJ
      · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        refine (wy_sub_succ_le a j hj).trans ?_
        have : (j : ℝ) + 1 ≤ J a := by exact_mod_cast hjJ
        gcongr
      · calc d a j * ‖H j‖ ≤ d a j * 1 := mul_le_mul_of_nonneg_left (hHle j) hd0
          _ = d a j := mul_one _
    have hsum := (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    -- head
    have hhead : ∑ j ∈ (range a).filter (fun j => j < J a),
        (if j < J a then 2 * √Real.pi * (J a : ℝ) / ((a : ℝ) + 1) * ‖H j‖ else d a j)
        ≤ 2 * √Real.pi * (J a : ℝ) / ((a : ℝ) + 1) * ∑ y ∈ range (J a), ‖H y‖ := by
      rw [Finset.sum_congr rfl (fun j hj => if_pos (Finset.mem_filter.mp hj).2), ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_)
        (fun _ _ _ => norm_nonneg _)) (by positivity)
      simp only [mem_filter, mem_range] at hj ⊢; exact hj.2
    -- tail
    have htail : ∑ j ∈ (range a).filter (fun j => ¬ j < J a),
        (if j < J a then 2 * √Real.pi * (J a : ℝ) / ((a : ℝ) + 1) * ‖H j‖ else d a j)
        ≤ √Real.pi / K := by
      rw [Finset.sum_congr rfl (fun j hj => if_neg (Finset.mem_filter.mp hj).2)]
      by_cases hJa : J a ≤ a
      · have hfilt : (range a).filter (fun j => ¬ j < J a) = Finset.Ico (J a) a := by
          ext j; simp only [mem_filter, mem_range, mem_Ico]; omega
        rw [hfilt, Finset.sum_Ico_eq_sum_range]
        have htel : ∑ k ∈ range (a - J a), d a (J a + k) = wy a (J a) - wy a a := by
          have := Finset.sum_range_sub' (fun k => wy a (J a + k)) (a - J a)
          simp only [hd]
          rw [show J a + (a - J a) = a by omega, add_zero] at this
          rw [← this]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [show J a + k + 1 = J a + (k + 1) by ring]
        rw [htel]
        have h1 := succ_mul_wy_le a (J a) hJa
        have hw0 := wy_nonneg a a
        have hJ1 : (0 : ℝ) < (J a : ℝ) + 1 := by positivity
        have hwJ : wy a (J a) ≤ √(Real.pi * a) / ((J a : ℝ) + 1) := by
          rw [le_div_iff₀ hJ1]; linarith
        have hfin : √(Real.pi * a) / ((J a : ℝ) + 1) ≤ √Real.pi / K := by
          rw [Real.sqrt_mul Real.pi_pos.le, div_le_div_iff₀ hJ1 (by exact_mod_cast hK1)]
          have hsa : √(a : ℝ) ≤ (s : ℝ) + 1 := by
            rw [Real.sqrt_le_left (by positivity)]
            have : (a : ℝ) < ((s : ℝ) + 1) ^ 2 := by exact_mod_cast hs3
            linarith
          have hJs : (J a : ℝ) = K * ((s : ℝ) + 1) := by simp only [hJ, hs]; push_cast; ring
          rw [hJs]
          have hpi := Real.sqrt_nonneg Real.pi
          have hK0 : (0 : ℝ) ≤ K := by positivity
          have h5 : √(a : ℝ) * K ≤ K * ((s : ℝ) + 1) + 1 := by nlinarith
          calc √Real.pi * √(a : ℝ) * K = √Real.pi * (√(a : ℝ) * K) := by ring
            _ ≤ √Real.pi * (K * ((s : ℝ) + 1) + 1) := mul_le_mul_of_nonneg_left h5 hpi
        linarith
      · have hfilt : (range a).filter (fun j => ¬ j < J a) = ∅ := by
          ext j; simp only [mem_filter, mem_range, Finset.notMem_empty, iff_false]; omega
        rw [hfilt, Finset.sum_empty]
        positivity
    -- combine
    have hJ2 : (J a : ℝ) ^ 2 ≤ 2 * K ^ 2 * ((a : ℝ) + 1) := by
      have hJs : (J a : ℝ) = K * ((s : ℝ) + 1) := by simp only [hJ, hs]; push_cast; ring
      rw [hJs]
      have : ((s : ℝ)) ^ 2 ≤ a := by exact_mod_cast hs2
      nlinarith [sq_nonneg ((s : ℝ) - 1)]
    have hheadb : 2 * √Real.pi * (J a : ℝ) / ((a : ℝ) + 1) * ∑ y ∈ range (J a), ‖H y‖ ≤ ε / 2 := by
      have hpi := Real.sqrt_nonneg Real.pi
      calc 2 * √Real.pi * (J a : ℝ) / ((a : ℝ) + 1) * ∑ y ∈ range (J a), ‖H y‖
          ≤ 2 * √Real.pi * (J a : ℝ) / ((a : ℝ) + 1) *
              ((J a : ℝ) * (ε / (2 * (8 * √Real.pi * K ^ 2 + 1)))) :=
            mul_le_mul_of_nonneg_left hCes' (by positivity)
        _ = 2 * √Real.pi * ((J a : ℝ) ^ 2 / ((a : ℝ) + 1)) *
              (ε / (2 * (8 * √Real.pi * K ^ 2 + 1))) := by ring
        _ ≤ 2 * √Real.pi * (2 * K ^ 2) * (ε / (2 * (8 * √Real.pi * K ^ 2 + 1))) := by
            gcongr
            rw [div_le_iff₀ hapos]; exact hJ2
        _ ≤ ε / 2 := by
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
            have h0 : 0 ≤ √Real.pi * (K : ℝ) ^ 2 * ε := by positivity
            nlinarith
    have hKb : √Real.pi / K < ε / 2 := by
      have hKpos : (0 : ℝ) < K := by exact_mod_cast hK1
      rw [div_lt_iff₀ hKpos]
      rw [div_lt_iff₀ hε] at hK
      linarith
    have hsplitR := (Finset.sum_filter_add_sum_filter_not (range a) (fun j => j < J a)
      (fun i => if i < J a then 2 * √Real.pi * (J a : ℝ) / ((a : ℝ) + 1) * ‖H i‖ else d a i)).symm
    linarith
  have hlim := ((hHb.sub hH0).add hT).const_mul (1 / 2 : ℂ)
  have hH0v : H 0 = nuHat ν (1 / 2) := by simp [hH]
  have hval : -((1 / 2 : ℂ) * nuHat ν (1 / 2)) = (1 / 2 : ℂ) * (0 - H 0 + 0) := by
    rw [hH0v]; ring
  rw [hval]
  exact hlim

/-- **The drift law from the `2^x` axis and Cesàro decay on the `3^y` side.** -/
theorem tendsto_sqrt_mul_nuHat_drift_of_cesaro {ν : Measure ℝ} (hν : IsTwoMapMeasure ν)
    (hC : Tendsto (fun T : ℕ => (∑ y ∈ range T, ‖nuHat ν ((3 : ℝ) ^ y / 2)‖) / T) atTop (𝓝 0))
    (hS : Summable fun x : ℕ => ‖nuHat ν ((2 : ℝ) ^ x)‖) :
    Tendsto (fun a : ℕ => (Real.sqrt (Real.pi * a) : ℂ) * nuHat ν ((2 : ℝ) ^ (2 * a) * 3 ^ a))
      atTop (𝓝 ((1 / 2 : ℂ) * ∑' x : ℕ, nuHat ν ((2 : ℝ) ^ x)
        - (1 / 2 : ℂ) * nuHat ν (1 / 2))) := by
  set X : ℕ → ℂ := fun j => nuHat ν ((2 : ℝ) ^ j) with hX
  set f : ℕ → ℕ → ℂ := fun a j => if j < 2 * a then (wx a j : ℂ) * X j else 0 with hf
  have hsplit : ∀ a : ℕ, 1 ≤ a → (Real.sqrt (Real.pi * a) : ℂ) * nuHat ν ((2 : ℝ) ^ (2 * a) * 3 ^ a)
      = ∑' j, f a j + ∑ j ∈ range a, (wy a (j + 1) : ℂ) * nuHat ν ((3 : ℝ) ^ (j + 1)) := by
    intro a ha
    rw [nuHat_exit_formula hν (2 * a) a (by omega) ha, mul_add,
      tsum_eq_sum (s := Finset.range (2 * a)) (fun j hj => by simp [hf] at hj ⊢; omega),
      sum_Icc_one_eq_sum_range, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Finset.mem_range] at hj
      simp only [hf, if_pos hj, wx, hX]
      push_cast
      ring
    · refine Finset.sum_congr rfl fun j hj => ?_
      simp only [wy]
      push_cast
      ring
  have hfl : Tendsto (fun a => ∑' j, f a j) atTop (𝓝 (∑' j, (1 / 2 : ℂ) * X j)) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun j => Real.sqrt Real.pi * ‖X j‖)
      (hS.mul_left _) (fun j => ?_) (Eventually.of_forall fun a j => ?_)
    · have h := ((tendsto_wx j).ofReal).mul_const (X j)
      push_cast at h
      refine h.congr' (eventually_atTop.mpr ⟨j + 1, fun a ha => ?_⟩)
      simp only [hf, if_pos (show j < 2 * a by omega)]
    · simp only [hf]
      split_ifs with hj
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (wx_nonneg a j)]
        exact mul_le_mul_of_nonneg_right (wx_le a j hj) (norm_nonneg _)
      · simp only [norm_zero]; positivity
  have hlim := hfl.add (tendsto_wy_sum_nuHat_three_pow_of_cesaro hν hC)
  rw [tsum_mul_left, ← sub_eq_add_neg] at hlim
  exact hlim.congr' (eventually_atTop.mpr ⟨1, fun a ha => (hsplit a ha).symm⟩)

/-- **The drift law of the Collatz two-map measure.**  For every two-map measure `ν`,
`√(π a) ν̂(12^a) → ½ Σ_x ν̂(2^x) - ½ ν̂(1/2)`.  No cited input. -/
@[blueprint (title := "Collatz mirror: the drift law √(πa) ν̂(12^a) → ½Σν̂(2^x) − ½ν̂(1/2), unconditional")]
theorem tendsto_sqrt_mul_nuHat_twelve_pow {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) :
    Tendsto (fun a : ℕ => (Real.sqrt (Real.pi * a) : ℂ) * nuHat ν ((2 : ℝ) ^ (2 * a) * 3 ^ a))
      atTop (𝓝 ((1 / 2 : ℂ) * ∑' x : ℕ, nuHat ν ((2 : ℝ) ^ x)
        - (1 / 2 : ℂ) * nuHat ν (1 / 2))) :=
  tendsto_sqrt_mul_nuHat_drift_of_cesaro hν
    (NormalNumbers.ConjecturePoolCollatzFourier.tendsto_cesaro_nuHat_three_pow_half hν)
    (NormalNumbers.ConjecturePoolCollatzFourier.summable_nuHat_two_pow hν)

/-- **The `a^{-1/2}` lower bound on the drift ray**, given only `K ≠ 0`. -/
theorem exists_lower_bound_nuHat_twelve_pow {ν : Measure ℝ} (hν : IsTwoMapMeasure ν)
    (hK : ∑' x : ℕ, nuHat ν ((2 : ℝ) ^ x) ≠ nuHat ν (1 / 2)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ a : ℕ in atTop,
      c / Real.sqrt a ≤ ‖nuHat ν ((2 : ℝ) ^ (2 * a) * 3 ^ a)‖ := by
  have hK0 : (1 / 2 : ℂ) * ∑' x : ℕ, nuHat ν ((2 : ℝ) ^ x) - (1 / 2 : ℂ) * nuHat ν (1 / 2) ≠ 0 := by
    intro h0
    apply hK
    linear_combination 2 * h0
  set K := (1 / 2 : ℂ) * ∑' x : ℕ, nuHat ν ((2 : ℝ) ^ x) - (1 / 2 : ℂ) * nuHat ν (1 / 2)
  have hKp : 0 < ‖K‖ := norm_pos_iff.mpr hK0
  have hπ : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hlim := (tendsto_sqrt_mul_nuHat_twelve_pow hν).norm
  refine ⟨‖K‖ / 2 / Real.sqrt Real.pi, by positivity, ?_⟩
  filter_upwards [hlim.eventually_const_lt (half_lt_self hKp), eventually_ge_atTop 1] with a h ha
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr (by exact_mod_cast ha)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sqrt_mul Real.pi_pos.le] at h
  rw [div_le_iff₀ hsa, div_le_iff₀ hπ]
  linarith

end NormalNumbers.CollatzMirror
