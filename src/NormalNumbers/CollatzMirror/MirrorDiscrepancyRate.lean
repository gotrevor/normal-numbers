/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.IntegerNormalRate

/-!
# Almost every Collatz mirror has power-rate discrepancy in every base

Lane G, review lap 21.

`ae_absolutelyNormal_mirror_uncond` (lap 14): `μ`-almost every point of a mirror measure is
normal in every base.  Here the base-`b` orbit of `μ`-almost every `x` has discrepancy
`O_x(N^{-γ_b})` over all intervals (`ae_mirror_discrepancy_rate`), with `γ_b > 0` independent
of `μ` and of `x`; `ae_mirror_discrepancy_rate_all` takes every base at once.

Route (Gál–Koksma shape, from the power-saving second moment of lap 20).
* **Grid.**  `measure_weyl_large_le` gives `μ{‖W_L(h)‖ ≥ η} ≤ C(|h|+1)^P L^{-δ}/η²`.  On the grid
  `L = j^Q`, `η = 1/j`, `1 ≤ h ≤ j²`, the union has measure `O(j^{2P+4-Qδ}) = O(j^{-2})` once
  `Qδ ≥ 2P + 6`; Borel–Cantelli (`ae_weyl_grid`).
* **Interpolation.**  For `j^Q ≤ N < (j+1)^Q`, `‖W_N(h)‖ ≤ ‖W_{j^Q}(h)‖ + ((j+1)^Q - j^Q)/j^Q
  ≤ (1 + Q 2^{Q-1})/j` (`norm_weylAvg_le_of_le`, `pow_succ_sub_pow_le`).
* **Erdős–Turán** (`PrimeModel.Quant.visit_err`) with `H = t³`, `δ' = 1/(2t)`, `t⁴ ≤ j`:
  discrepancy `≤ 2/t + t³ ε` (`discrepancy_le_of_weyl`), so `O(1/t) = O(N^{-1/(4Q)})`
  (`discrepancy_grid_le`).
-/

namespace NormalNumbers.CollatzMirror

open MeasureTheory Filter Topology Finset
open NormalNumbers.QSpanCriterion

/-! ### Deterministic steps -/

/-- `(j+1)^Q - j^Q ≤ Q 2^{Q-1} j^{Q-1}` for `j ≥ 1`. -/
theorem pow_succ_sub_pow_le (Q : ℕ) {j : ℝ} (hj : 1 ≤ j) :
    (j + 1) ^ Q - j ^ Q ≤ Q * 2 ^ (Q - 1) * j ^ (Q - 1) := by
  have h := geom_sum₂_mul_add (1 : ℝ) j Q
  rw [mul_one, add_comm (1 : ℝ) j] at h
  have hj0 : 0 ≤ j := by linarith
  have hterm : ∀ i ∈ range Q, (j + 1) ^ i * j ^ (Q - 1 - i) ≤ 2 ^ (Q - 1) * j ^ (Q - 1) := by
    intro i hi
    have hiQ : i ≤ Q - 1 := by have := mem_range.mp hi; omega
    have h1 : (j + 1) ^ i ≤ (2 * j) ^ i := pow_le_pow_left₀ (by linarith) (by linarith) i
    have h2 : (2 : ℝ) ^ i ≤ 2 ^ (Q - 1) := pow_le_pow_right₀ (by norm_num) hiQ
    calc (j + 1) ^ i * j ^ (Q - 1 - i) ≤ (2 * j) ^ i * j ^ (Q - 1 - i) := by gcongr
      _ = 2 ^ i * j ^ (Q - 1) := by
          rw [mul_pow, mul_assoc, ← pow_add, Nat.add_sub_cancel' hiQ]
      _ ≤ 2 ^ (Q - 1) * j ^ (Q - 1) := by gcongr
  have hs := sum_le_sum hterm
  rw [sum_const, card_range, nsmul_eq_mul] at hs
  have : (j + 1) ^ Q - j ^ Q = ∑ i ∈ range Q, (j + 1) ^ i * j ^ (Q - 1 - i) := by linarith
  rw [this]
  linarith

/-- **Interpolation.**  From a Weyl bound at `M` to one at `N ≥ M`. -/
theorem norm_weylAvg_le_of_le (b : ℕ) (x : ℝ) (h : ℤ) {M N : ℕ} (hM : 0 < M) (hMN : M ≤ N)
    {ε : ℝ} (hW : ‖weylAvg b x h M‖ ≤ ε) :
    ‖weylAvg b x h N‖ ≤ ε + ((N : ℝ) - M) / M := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans hW
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hNR : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le hM hMN)
  have hMN' : (M : ℝ) ≤ N := by exact_mod_cast hMN
  unfold weylAvg at hW ⊢
  rw [norm_div, Complex.norm_natCast] at hW ⊢
  rw [div_le_iff₀ hMR] at hW
  rw [← Finset.sum_range_add_sum_Ico _ hMN]
  have hI : ‖∑ k ∈ Ico M N, DecayAeNormal.ee (h * (b : ℝ) ^ k * x)‖ ≤ (N : ℝ) - M := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp only [DecayAeNormal.norm_ee, sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
    rw [Nat.cast_sub hMN]
  have hadd := norm_add_le (∑ k ∈ range M, DecayAeNormal.ee (h * (b : ℝ) ^ k * x))
    (∑ k ∈ Ico M N, DecayAeNormal.ee (h * (b : ℝ) ^ k * x))
  rw [div_le_iff₀ hNR]
  have h1 : ε * M ≤ ε * N := mul_le_mul_of_nonneg_left hMN' hε
  have h2 : (N : ℝ) - M ≤ ((N : ℝ) - M) / M * N := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hMR]
    nlinarith
  nlinarith

/-- **Erdős–Turán with `H = t³`, `δ' = 1/(2t)`.** -/
theorem discrepancy_le_of_weyl (b : ℕ) (x : ℝ) {N t : ℕ} (hN : 0 < N) (ht : 1 ≤ t) {ε : ℝ}
    (hW : ∀ k ∈ Icc 1 (t ^ 3), ‖weylAvg b x (k : ℤ) N‖ ≤ ε) {u v : ℝ} (hu : 0 ≤ u)
    (huv : u ≤ v) (hv : v ≤ 1) :
    |(visitCount (orbit b x) u v N : ℝ) / N - (v - u)| ≤ 2 / t + (t : ℝ) ^ 3 * ε := by
  have hu' : ∀ k, 0 ≤ orbit b x k ∧ orbit b x k < 1 :=
    fun k => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have ht0 : (0 : ℝ) < t := by linarith
  have hδ : (0 : ℝ) < 1 / (2 * t) := by positivity
  have hδ2 : 1 / (2 * (t : ℝ)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hET := PrimeModel.Quant.visit_err (t ^ 3) (orbit b x) hu' hδ hδ2 hu huv hv N hN
  have hF : 2 * ∑ k ∈ Icc 1 (t ^ 3), ‖NormalNumbers.fourierMean (orbit b x) (k : ℤ) N‖ /
      (Real.pi * k) ≤ (t : ℝ) ^ 3 * ε := by
    have hη : 0 ≤ ε := (norm_nonneg _).trans (hW 1 (by simp; exact Nat.one_le_pow _ _ ht))
    have hterm : ∀ k ∈ Icc 1 (t ^ 3), ‖NormalNumbers.fourierMean (orbit b x) (k : ℤ) N‖ /
        (Real.pi * k) ≤ ε / 2 := by
      intro k hk
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (mem_Icc.mp hk).1
      have hpi : 3 ≤ Real.pi := Real.pi_gt_three.le
      rw [fourierMean_orbit_eq, div_le_iff₀ (by positivity)]
      have h1 := hW k hk
      have h2 : (2 : ℝ) ≤ Real.pi * k := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h2 hη]
    calc 2 * ∑ k ∈ Icc 1 (t ^ 3), ‖NormalNumbers.fourierMean (orbit b x) (k : ℤ) N‖ /
          (Real.pi * k)
        ≤ 2 * ∑ _k ∈ Icc 1 (t ^ 3), ε / 2 := by have := sum_le_sum hterm; linarith
      _ = (t : ℝ) ^ 3 * ε := by rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; push_cast; ring
  have he : 4 * (1 / (2 * (t : ℝ))) ^ 2 * (((t ^ 3 : ℕ) : ℝ) + 1) =
      ((t : ℝ) ^ 3 + 1) / (t : ℝ) ^ 2 := by
    push_cast; field_simp; ring
  have hmid : 1 / (4 * (1 / (2 * (t : ℝ))) ^ 2 * (((t ^ 3 : ℕ) : ℝ) + 1)) ≤ 1 / t := by
    rw [he, one_div_div, div_le_div_iff₀ (by positivity) ht0]
    nlinarith [pow_pos ht0 3]
  have h2δ : 2 * (1 / (2 * (t : ℝ))) = 1 / t := by field_simp
  have h2t : (2 : ℝ) / t = 1 / t + 1 / t := by ring
  rw [h2δ] at hET
  linarith

/-- **Deterministic step on the grid.**  Weyl means below `1/j` at `L = j^Q` for `1 ≤ h ≤ j²`
give discrepancy `O(1/t)` for `j^Q ≤ N < (j+1)^Q` and `t⁴ ≤ j`. -/
theorem discrepancy_grid_le (b : ℕ) (x : ℝ) (Q : ℕ) {j t N : ℕ} (ht : 1 ≤ t) (htj : t ^ 4 ≤ j)
    (hjN : j ^ Q ≤ N) (hNj : N < (j + 1) ^ Q)
    (hW : ∀ h ∈ Icc 1 (j ^ 2), ‖weylAvg b x (h : ℤ) (j ^ Q)‖ < 1 / j) {u v : ℝ} (hu : 0 ≤ u)
    (huv : u ≤ v) (hv : v ≤ 1) :
    |(visitCount (orbit b x) u v N : ℝ) / N - (v - u)| ≤ (4 + 2 * Q * 2 ^ Q) / t := by
  have hQ : 1 ≤ Q := by
    rcases Nat.eq_zero_or_pos Q with rfl | h
    · simp at hjN hNj; omega
    · exact h
  have ht4 : 1 ≤ t ^ 4 := Nat.one_le_pow _ _ ht
  have hj : 1 ≤ j := le_trans ht4 htj
  have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hj0 : (0 : ℝ) < j := by linarith
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have ht0 : (0 : ℝ) < t := by linarith
  have hM : 0 < j ^ Q := Nat.pow_pos hj
  have hN : 0 < N := lt_of_lt_of_le hM hjN
  set c : ℝ := 1 + Q * 2 ^ (Q - 1) with hc
  -- the gap of the grid
  have hgap : ((N : ℝ) - (j ^ Q : ℕ)) / (j ^ Q : ℕ) ≤ Q * 2 ^ (Q - 1) / j := by
    have hNle : (N : ℝ) ≤ ((j : ℝ) + 1) ^ Q := by
      have : N ≤ (j + 1) ^ Q := hNj.le
      exact_mod_cast this
    have hp := pow_succ_sub_pow_le Q hjR
    push_cast
    have hjQ : (j : ℝ) ^ Q = (j : ℝ) ^ (Q - 1) * j := by
      rw [← pow_succ, Nat.sub_add_cancel hQ]
    rw [div_le_div_iff₀ (by positivity) hj0, hjQ]
    have : ((N : ℝ) - (j : ℝ) ^ (Q - 1) * j) ≤ Q * 2 ^ (Q - 1) * (j : ℝ) ^ (Q - 1) := by
      rw [← hjQ]; linarith
    nlinarith [pow_pos hj0 (Q - 1)]
  -- Weyl means at `N`
  have hWN : ∀ k ∈ Icc 1 (t ^ 3), ‖weylAvg b x (k : ℤ) N‖ ≤ c / j := by
    intro k hk
    have hk2 : k ∈ Icc 1 (j ^ 2) := by
      refine mem_Icc.mpr ⟨(mem_Icc.mp hk).1, ?_⟩
      calc k ≤ t ^ 3 := (mem_Icc.mp hk).2
        _ ≤ t ^ 4 := Nat.pow_le_pow_right ht (by norm_num)
        _ ≤ j := htj
        _ ≤ j ^ 2 := Nat.le_self_pow (by norm_num) _
    have h1 := norm_weylAvg_le_of_le b x (k : ℤ) hM hjN (hW k hk2).le
    refine h1.trans ?_
    rw [hc, add_div]
    linarith
  have hD := discrepancy_le_of_weyl b x hN ht hWN hu huv hv
  refine hD.trans ?_
  have hc0 : 0 ≤ c := by positivity
  have ht3 : (t : ℝ) ^ 3 * (c / j) ≤ c / t := by
    have : (t : ℝ) ^ 4 ≤ j := by exact_mod_cast htj
    rw [← mul_div_assoc, div_le_div_iff₀ hj0 ht0]
    nlinarith
  have hQ2 : c ≤ 2 + 2 * Q * 2 ^ Q := by
    have : (2 : ℝ) ^ Q = 2 ^ (Q - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hQ]
    rw [hc, this]
    nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) (Q - 1), (Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)]
  have : 2 / (t : ℝ) + c / t ≤ (4 + 2 * Q * 2 ^ Q) / t := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) ht0.le
  linarith

/-! ### Borel–Cantelli on the grid -/

/-- **Leaf (Borel–Cantelli).**  Almost surely, eventually in `j`, the Weyl means at `L = j^Q`
are below `1/j` for every `1 ≤ h ≤ j²`. -/
theorem ae_weyl_grid {b : ℕ} (hb : 2 ≤ b) :
    ∃ Q : ℕ, 1 ≤ Q ∧ ∀ μ : Measure ℝ, IsMirrorMeasure μ → ∀ᵐ x ∂μ, ∀ᶠ j : ℕ in atTop,
      ∀ h : ℕ, h ∈ Icc 1 (j ^ 2) → ‖weylAvg b x (h : ℤ) (j ^ Q)‖ < 1 / (j : ℝ) := by
  obtain ⟨C, δ, P, hC0, hδ, hW⟩ := measure_weyl_large_le hb
  set Q : ℕ := ⌈(2 * P + 6 : ℝ) / δ⌉₊ + 1 with hQdef
  have hQδ : (2 * P + 6 : ℝ) ≤ Q * δ := by
    have h1 : (2 * P + 6 : ℝ) / δ ≤ ⌈(2 * P + 6 : ℝ) / δ⌉₊ := Nat.le_ceil _
    have h2 : ((⌈(2 * P + 6 : ℝ) / δ⌉₊ : ℕ) : ℝ) ≤ Q := by simp [hQdef]
    rw [div_le_iff₀ hδ] at h1
    nlinarith
  refine ⟨Q, by omega, ?_⟩
  intro μ hμ
  have hprob : IsProbabilityMeasure μ := by
    obtain ⟨ν, hν, rfl⟩ := hμ
    have : IsProbabilityMeasure ν := hν.1
    have hm : Measurable hMap := by unfold hMap; fun_prop
    exact inferInstance
  set s : ℕ → Set ℝ := fun j => ⋃ h ∈ Icc 1 (j ^ 2),
    {x | 1 / (j : ℝ) ≤ ‖weylAvg b x (h : ℤ) (j ^ Q)‖} with hsdef
  set K : ℝ := 1 + 4 * C * 2 ^ P with hK
  have hK1 : 1 ≤ K := by
    have : 0 ≤ 4 * C * 2 ^ P := by positivity
    linarith
  have hK0 : 0 ≤ K := by linarith
  have hbound : ∀ j, μ (s j) ≤ ENNReal.ofReal (K / ((j : ℝ) + 1) ^ 2) := by
    intro j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · refine prob_le_one.trans ?_
      have : K / (((0 : ℕ) : ℝ) + 1) ^ 2 = K := by simp
      rw [this]
      exact ENNReal.one_le_ofReal.mpr hK1
    · rw [← ofReal_measureReal (measure_ne_top μ _)]
      refine ENNReal.ofReal_le_ofReal ?_
      refine (measureReal_biUnion_finset_le _ _).trans ?_
      have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj
      have hj0 : (0 : ℝ) < j := by linarith
      have hterm : ∀ h ∈ Icc 1 (j ^ 2),
          μ.real {x | 1 / (j : ℝ) ≤ ‖weylAvg b x (h : ℤ) (j ^ Q)‖} ≤ C * 2 ^ P / (j : ℝ) ^ 4 := by
        intro h hh
        have hh1 := (mem_Icc.mp hh).1
        have hh2 := (mem_Icc.mp hh).2
        have hbd := hW μ hμ (h : ℤ) (by omega) (j ^ Q) (Nat.one_le_pow _ _ hj) (1 / j)
          (by positivity)
        refine hbd.trans ?_
        rw [Int.natAbs_natCast]
        have hA : ((h : ℝ) + 1) ^ P ≤ 2 ^ P * (j : ℝ) ^ (2 * P) := by
          have : (h : ℝ) + 1 ≤ 2 * (j : ℝ) ^ 2 := by
            have e1 : (h : ℝ) ≤ (j : ℝ) ^ 2 := by exact_mod_cast hh2
            nlinarith
          calc ((h : ℝ) + 1) ^ P ≤ (2 * (j : ℝ) ^ 2) ^ P := by gcongr
            _ = 2 ^ P * (j : ℝ) ^ (2 * P) := by rw [mul_pow, ← pow_mul]
        have hB : (((j ^ Q : ℕ) : ℝ)) ^ (-δ) ≤ ((j : ℝ) ^ (2 * P + 6))⁻¹ := by
          rw [Nat.cast_pow, ← Real.rpow_natCast_mul hj0.le]
          refine (Real.rpow_le_rpow_of_exponent_le hjR (show (Q : ℝ) * -δ ≤ -(2 * P + 6 : ℝ)
            by nlinarith)).trans (le_of_eq ?_)
          rw [Real.rpow_neg hj0.le, show (2 * P + 6 : ℝ) = ((2 * P + 6 : ℕ) : ℝ) by push_cast; ring,
            Real.rpow_natCast]
        have hB0 : 0 ≤ (((j ^ Q : ℕ) : ℝ)) ^ (-δ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
        have hdiv : C * ((h : ℝ) + 1) ^ P * (((j ^ Q : ℕ) : ℝ)) ^ (-δ) / (1 / (j : ℝ)) ^ 2 =
            C * ((h : ℝ) + 1) ^ P * (((j ^ Q : ℕ) : ℝ)) ^ (-δ) * (j : ℝ) ^ 2 := by
          field_simp
        rw [hdiv]
        calc C * ((h : ℝ) + 1) ^ P * (((j ^ Q : ℕ) : ℝ)) ^ (-δ) * (j : ℝ) ^ 2
            ≤ C * (2 ^ P * (j : ℝ) ^ (2 * P)) * ((j : ℝ) ^ (2 * P + 6))⁻¹ * (j : ℝ) ^ 2 := by
              gcongr
          _ = C * 2 ^ P / (j : ℝ) ^ 4 := by
              field_simp
              ring
      refine (sum_le_sum hterm).trans ?_
      rw [sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
      push_cast
      have hL : (j : ℝ) ^ 2 * (C * 2 ^ P / (j : ℝ) ^ 4) = C * 2 ^ P / (j : ℝ) ^ 2 := by
        field_simp
      rw [hL, div_le_div_iff₀ (by positivity) (by positivity)]
      have hjj : ((j : ℝ) + 1) ^ 2 ≤ 4 * (j : ℝ) ^ 2 := by nlinarith
      have hC2 : 0 ≤ C * 2 ^ P := by positivity
      rw [hK]
      nlinarith [mul_le_mul_of_nonneg_left hjj hC2, pow_pos hj0 2]
  have hsumm : Summable fun j : ℕ => K / ((j : ℝ) + 1) ^ 2 := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))
    have h' : Summable fun j : ℕ => 1 / ((j : ℝ) + 1) ^ 2 := by simpa using this
    exact (h'.mul_left K).congr fun j => by ring
  have hfin : ∑' j, μ (s j) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := ∑' j : ℕ, K / ((j : ℝ) + 1) ^ 2)) ?_
    rw [ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hsumm]
    exact ENNReal.tsum_le_tsum hbound
  filter_upwards [ae_eventually_notMem hfin] with x hx
  filter_upwards [hx] with j hj
  intro h hh
  simp only [hsdef, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hj
  exact hj h hh

/-! ### The headline -/

/-- **Almost every Collatz mirror has power-rate discrepancy in base `b`.**  For every base
`b ≥ 2` there is `γ > 0` such that for every mirror measure `μ` and `μ`-almost every `x`,
`|#{n < N : b^n x mod 1 ∈ [u, v)}/N - (v - u)| ≤ C_x N^{-γ}` for every `N ≥ 1` and every
`[u, v) ⊆ [0, 1]`. -/
@[blueprint (title := "Almost every Collatz mirror has power-rate discrepancy in every base")]
theorem ae_mirror_discrepancy_rate (b : ℕ) (hb : 2 ≤ b) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ μ : Measure ℝ, IsMirrorMeasure μ → ∀ᵐ x ∂μ, ∃ C : ℝ,
      ∀ N : ℕ, 0 < N → ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
        |(visitCount (orbit b x) u v N : ℝ) / N - (v - u)| ≤ C * (N : ℝ) ^ (-γ) := by
  obtain ⟨Q, hQ, hG⟩ := ae_weyl_grid hb
  have h4Q : (4 * Q : ℕ) ≠ 0 := by omega
  set γ : ℝ := ((4 * Q : ℕ) : ℝ)⁻¹ with hγ
  have hγ0 : 0 < γ := inv_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero h4Q)
  refine ⟨γ, hγ0, fun μ hμ => ?_⟩
  filter_upwards [hG μ hμ] with x hx
  obtain ⟨j₁, hj₁⟩ := eventually_atTop.mp hx
  set j₀ := max j₁ 1 with hj₀
  set C₀ : ℝ := 4 + 2 * Q * 2 ^ Q with hC₀
  set M₀ : ℕ := (j₀ + 1) ^ Q with hM₀
  refine ⟨2 * C₀ + (M₀ : ℝ) ^ γ, fun N hN u v hu huv hv => ?_⟩
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hNγ : 0 < (N : ℝ) ^ (-γ) := Real.rpow_pos_of_pos hNR _
  have hC₀0 : 0 ≤ C₀ := by positivity
  have hM₀γ : 0 ≤ (M₀ : ℝ) ^ γ := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hone : (N : ℝ) ^ γ * (N : ℝ) ^ (-γ) = 1 := by
    rw [← Real.rpow_add hNR]; simp
  have hex : ∃ j, N < (j + 1) ^ Q := ⟨N, by
    calc N < N + 1 := by omega
      _ ≤ (N + 1) ^ Q := Nat.le_self_pow (by omega) _⟩
  set j := Nat.find hex with hjdef
  have hNj : N < (j + 1) ^ Q := Nat.find_spec hex
  have hjN : j ^ Q ≤ N := by
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · rw [h0, zero_pow (by omega)]; exact Nat.zero_le _
    · have := Nat.find_min hex (show j - 1 < j by omega)
      rw [Nat.sub_add_cancel hpos] at this
      exact not_lt.mp this
  by_cases hjj : j₀ ≤ j
  · have hj1 : 1 ≤ j := le_trans (le_max_right _ _) hjj
    have hWj := hj₁ j (le_trans (le_max_left _ _) hjj)
    set t := Nat.sqrt (Nat.sqrt j) with ht
    have ht1 : 1 ≤ t := Nat.sqrt_pos.mpr (Nat.sqrt_pos.mpr hj1)
    have ht4 : t ^ 4 ≤ j := by
      have h1 : t ^ 2 ≤ Nat.sqrt j := Nat.sqrt_le' _
      have h2 : Nat.sqrt j ^ 2 ≤ j := Nat.sqrt_le' _
      calc t ^ 4 = (t ^ 2) ^ 2 := by ring
        _ ≤ Nat.sqrt j ^ 2 := Nat.pow_le_pow_left h1 2
        _ ≤ j := h2
    have hjt : j + 1 ≤ (t + 1) ^ 4 := by
      have h1 : Nat.sqrt j < (t + 1) ^ 2 := Nat.lt_succ_sqrt' _
      have h2 : j < (Nat.sqrt j + 1) ^ 2 := Nat.lt_succ_sqrt' _
      have h3 : (Nat.sqrt j + 1) ^ 2 ≤ ((t + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left h1 2
      calc j + 1 ≤ (Nat.sqrt j + 1) ^ 2 := h2
        _ ≤ ((t + 1) ^ 2) ^ 2 := h3
        _ = (t + 1) ^ 4 := by ring
    have hD := discrepancy_grid_le b x Q ht1 ht4 hjN hNj hWj hu huv hv
    have hN2t : (N : ℝ) ≤ (2 * (t : ℝ)) ^ (4 * Q) := by
      have : N ≤ (2 * t) ^ (4 * Q) := by
        calc N ≤ (j + 1) ^ Q := hNj.le
          _ ≤ ((t + 1) ^ 4) ^ Q := Nat.pow_le_pow_left hjt Q
          _ ≤ ((2 * t) ^ 4) ^ Q := Nat.pow_le_pow_left (Nat.pow_le_pow_left (by omega) 4) Q
          _ = (2 * t) ^ (4 * Q) := by rw [← pow_mul]
      exact_mod_cast this
    have htR : (0 : ℝ) < t := by exact_mod_cast ht1
    have hNγ' : (N : ℝ) ^ γ ≤ 2 * t := by
      calc (N : ℝ) ^ γ ≤ ((2 * (t : ℝ)) ^ (4 * Q)) ^ γ := Real.rpow_le_rpow hNR.le hN2t hγ0.le
        _ = 2 * t := by
          rw [hγ]
          exact Real.pow_rpow_inv_natCast (by positivity) h4Q
    have h1t : 1 / (t : ℝ) ≤ 2 * (N : ℝ) ^ (-γ) := by
      rw [div_le_iff₀ htR]
      nlinarith [mul_le_mul_of_nonneg_right hNγ' hNγ.le]
    refine hD.trans ?_
    calc (4 + 2 * (Q : ℝ) * 2 ^ Q) / t = C₀ * (1 / t) := by rw [hC₀]; ring
      _ ≤ C₀ * (2 * (N : ℝ) ^ (-γ)) := mul_le_mul_of_nonneg_left h1t hC₀0
      _ ≤ (2 * C₀ + (M₀ : ℝ) ^ γ) * (N : ℝ) ^ (-γ) := by nlinarith
  · have hjlt : j + 1 ≤ j₀ := by omega
    have hNM : (N : ℝ) ≤ M₀ := by
      have : N ≤ M₀ := by
        calc N ≤ (j + 1) ^ Q := hNj.le
          _ ≤ (j₀ + 1) ^ Q := Nat.pow_le_pow_left (by omega) Q
      exact_mod_cast this
    have hV : (visitCount (orbit b x) u v N : ℝ) ≤ N := by
      have : visitCount (orbit b x) u v N ≤ N := by
        unfold visitCount
        exact (Finset.card_filter_le _ _).trans (Finset.card_range N).le
      exact_mod_cast this
    have hV0 : (0 : ℝ) ≤ (visitCount (orbit b x) u v N : ℝ) / N := by positivity
    have hV1 : (visitCount (orbit b x) u v N : ℝ) / N ≤ 1 := by
      rw [div_le_one hNR]; exact hV
    have hd1 : |(visitCount (orbit b x) u v N : ℝ) / N - (v - u)| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    have hNγM : (N : ℝ) ^ γ ≤ (M₀ : ℝ) ^ γ := Real.rpow_le_rpow hNR.le hNM hγ0.le
    refine hd1.trans ?_
    nlinarith [mul_le_mul_of_nonneg_right hNγM hNγ.le]

/-- **Every base at once.**  One exponent `γ_b > 0` per base, and `μ`-almost every `x` has
discrepancy `O_{x,b}(N^{-γ_b})` in every base `b ≥ 2`. -/
theorem ae_mirror_discrepancy_rate_all :
    ∃ γ : ℕ → ℝ, (∀ b, 0 < γ b) ∧ ∀ μ : Measure ℝ, IsMirrorMeasure μ → ∀ᵐ x ∂μ,
      ∀ b : ℕ, 2 ≤ b → ∃ C : ℝ, ∀ N : ℕ, 0 < N → ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
        |(visitCount (orbit b x) u v N : ℝ) / N - (v - u)| ≤ C * (N : ℝ) ^ (-γ b) := by
  have H : ∀ b : ℕ, ∃ γ : ℝ, 0 < γ ∧ (2 ≤ b → ∀ μ : Measure ℝ, IsMirrorMeasure μ →
      ∀ᵐ x ∂μ, ∃ C : ℝ, ∀ N : ℕ, 0 < N → ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
        |(visitCount (orbit b x) u v N : ℝ) / N - (v - u)| ≤ C * (N : ℝ) ^ (-γ)) := by
    intro b
    by_cases hb : 2 ≤ b
    · obtain ⟨γ, hγ, h⟩ := ae_mirror_discrepancy_rate b hb
      exact ⟨γ, hγ, fun _ => h⟩
    · exact ⟨1, one_pos, fun h => absurd h hb⟩
  choose γ hγ hγμ using H
  refine ⟨γ, hγ, fun μ hμ => ?_⟩
  rw [ae_all_iff]
  intro b
  by_cases hb : 2 ≤ b
  · filter_upwards [hγμ b hb μ hμ] with x hx _ using hx
  · exact Eventually.of_forall fun x h => absurd h hb

end NormalNumbers.CollatzMirror
