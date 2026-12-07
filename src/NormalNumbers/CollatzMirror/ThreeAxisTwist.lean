/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.ThreeAxisDecayPow

/-!
# The twisted `3^y` axis at every polynomial rate

Lane G, lap 23.  The lap-5 cosine majorant of `ν̂(3^N/2^M)` (`FourierThreeAxis`) and the lap-6
path reversal (`thD_le_tsum_budH`) carry a multiplicative twist `w ∈ ℤ` verbatim: every phase is
multiplied by `w`, and the budget walk is then started at `2w·3^{c+1}/2^{M+D}`.  For odd `w` the
start has an odd numerator, which is all `budgetDecay_pow` asks.  So
**`‖ν̂(w·3^y)‖ ≤ C_A (y+1)^{-A}` for every odd `w`, one constant for every two-map `ν`**
(`exists_norm_nuHat_twist_three_pow_le_pow`), the `3^y` twin of the twisted `2^x` axis
(`exists_norm_nuHat_two_pow_le_pow`).

The definitions `thFz`, `pairTz`, `thWz`, `thDz` and their lemmas are the lap-5/6 ones with the
twist inserted (copied, the frozen files untouched).
-/

namespace NormalNumbers.ConjecturePoolCollatzFourier

open MeasureTheory Filter Topology Finset
open NormalNumbers.CollatzMirror

noncomputable def thFz (ν : Measure ℝ) (w : ℤ) (N M : ℕ) : ℂ := nuHat ν ((w : ℝ) * (3 : ℝ) ^ N / 2 ^ M)

theorem norm_thFz_le_one (w : ℤ) {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) (N M : ℕ) :
    ‖thFz ν w N M‖ ≤ 1 := norm_nuHat_le_one hν _

/-- **One step** of the self-similarity equation at `ξ = 3^{N+1}/2^M`. -/
theorem thFz_succ (w : ℤ) {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) (N M : ℕ) :
    thFz ν w (N + 1) M = (1 / 2 : ℂ) * thFz ν w (N + 1) (M + 1)
      + (1 / 2 : ℂ) * ex ((w : ℝ) * (3 : ℝ) ^ N / 2 ^ (M + 1)) * thFz ν w N (M + 1) := by
  unfold thFz
  rw [nuHat_selfSimilar hν]
  have h1 : (w : ℝ) * (3 : ℝ) ^ (N + 1) / 2 ^ M / 2 = (w : ℝ) * (3 : ℝ) ^ (N + 1) / 2 ^ (M + 1) := by
    rw [pow_succ (2 : ℝ) M]; field_simp
  have h2 : (w : ℝ) * (3 : ℝ) ^ (N + 1) / 2 ^ M / 6 = (w : ℝ) * (3 : ℝ) ^ N / 2 ^ (M + 1) := by
    rw [pow_succ (2 : ℝ) M, pow_succ (3 : ℝ) N]; field_simp; ring
  rw [h1, h2]
  rfl

/-- The halvings unrolled `n` times. -/
theorem thFz_unroll (w : ℤ) {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) (N M : ℕ) : ∀ n : ℕ,
    thFz ν w (N + 1) M = ∑ g ∈ range n, (1 / 2 : ℂ) ^ (g + 1) *
        ex ((w : ℝ) * (3 : ℝ) ^ N / 2 ^ (M + g + 1)) * thFz ν w N (M + g + 1)
      + (1 / 2 : ℂ) ^ n * thFz ν w (N + 1) (M + n) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih, sum_range_succ, thFz_succ w hν N (M + n)]
    rw [show M + n + 1 = M + (n + 1) by omega]
    ring

/-- **The halvings summed**: one level of the `3^N` walk as a series. -/
theorem hasSum_thFz (w : ℤ) {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) (N M : ℕ) :
    HasSum (fun g : ℕ => (1 / 2 : ℂ) ^ (g + 1) *
      ex ((w : ℝ) * (3 : ℝ) ^ N / 2 ^ (M + g + 1)) * thFz ν w N (M + g + 1)) (thFz ν w (N + 1) M) := by
  have hb : ∀ g : ℕ, ‖(1 / 2 : ℂ) ^ (g + 1) * ex ((w : ℝ) * (3 : ℝ) ^ N / 2 ^ (M + g + 1)) *
      thFz ν w N (M + g + 1)‖ ≤ (1 / 2 : ℝ) ^ (g + 1) := by
    intro g
    rw [norm_mul, norm_mul, norm_ex, norm_pow]
    have := norm_thFz_le_one w hν N (M + g + 1)
    have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [h2, mul_one]
    exact mul_le_of_le_one_right (by positivity) this
  have hs : Summable (fun g : ℕ => (1 / 2 : ℂ) ^ (g + 1) *
      ex ((w : ℝ) * (3 : ℝ) ^ N / 2 ^ (M + g + 1)) * thFz ν w N (M + g + 1)) := by
    refine Summable.of_norm_bounded ?_ hb
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
      (add_left_injective 1)
  refine (hs.hasSum_iff_tendsto_nat).mpr ?_
  have hrem : Tendsto (fun n : ℕ => (1 / 2 : ℂ) ^ n * thFz ν w (N + 1) (M + n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n : ℕ => (1 / 2 : ℝ) ^ n) (fun n => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    rw [norm_mul, norm_pow]
    have := norm_thFz_le_one w hν (N + 1) (M + n)
    have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [h2]
    exact mul_le_of_le_one_right (by positivity) this
  have := (tendsto_const_nhds (x := thFz ν w (N + 1) M)).sub hrem
  rw [sub_zero] at this
  refine this.congr (fun n => ?_)
  rw [thFz_unroll w hν N M n]
  ring

/-- The pair family: first halving gap `p.1`, second `p.2`. -/
noncomputable def pairTz (ν : Measure ℝ) (w : ℤ) (N M : ℕ) (p : ℕ × ℕ) : ℂ :=
  (1 / 2 : ℂ) ^ (p.1 + 1) * ex ((w : ℝ) * (3 : ℝ) ^ (N + 1) / 2 ^ (M + p.1 + 1)) *
    ((1 / 2 : ℂ) ^ (p.2 + 1) * ex ((w : ℝ) * (3 : ℝ) ^ N / 2 ^ (M + p.1 + 1 + p.2 + 1)) *
      thFz ν w N (M + p.1 + 1 + p.2 + 1))

theorem hasSum_pairTz (w : ℤ) {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) (N M : ℕ) :
    HasSum (pairTz ν w N M) (thFz ν w (N + 2) M) := by
  have hb : ∀ p : ℕ × ℕ, ‖pairTz ν w N M p‖ ≤ (1 / 2 : ℝ) ^ (p.1 + 1) * (1 / 2 : ℝ) ^ (p.2 + 1) := by
    intro p
    unfold pairTz
    simp only [norm_mul, norm_pow, norm_ex, mul_one]
    have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [h2]
    have := norm_thFz_le_one w hν N (M + p.1 + 1 + p.2 + 1)
    have h0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (p.1 + 1) * (1 / 2 : ℝ) ^ (p.2 + 1) := by positivity
    nlinarith
  have hgeo : Summable (fun g : ℕ => (1 / 2 : ℝ) ^ (g + 1)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
      (add_left_injective 1)
  have hs : Summable (pairTz ν w N M) :=
    Summable.of_norm_bounded (hgeo.mul_of_nonneg hgeo (fun _ => by positivity)
      (fun _ => by positivity)) hb
  have hfib : ∀ g1 : ℕ, HasSum (fun g2 : ℕ => pairTz ν w N M (g1, g2))
      ((1 / 2 : ℂ) ^ (g1 + 1) * ex ((w : ℝ) * (3 : ℝ) ^ (N + 1) / 2 ^ (M + g1 + 1)) *
        thFz ν w (N + 1) (M + g1 + 1)) := by
    intro g1
    have h := (hasSum_thFz w hν N (M + g1 + 1)).mul_left
      ((1 / 2 : ℂ) ^ (g1 + 1) * ex ((w : ℝ) * (3 : ℝ) ^ (N + 1) / 2 ^ (M + g1 + 1)))
    have hf : (fun g2 : ℕ => pairTz ν w N M (g1, g2)) = fun i : ℕ =>
        (1 / 2 : ℂ) ^ (g1 + 1) * ex ((w : ℝ) * (3 : ℝ) ^ (N + 1) / 2 ^ (M + g1 + 1)) *
          ((1 / 2 : ℂ) ^ (i + 1) * ex ((w : ℝ) * (3 : ℝ) ^ N / 2 ^ (M + g1 + 1 + i + 1)) *
            thFz ν w N (M + g1 + 1 + i + 1)) := by
      funext g2
      simp only [pairTz]
    rw [hf]
    exact h
  have h1 := hs.hasSum.prod_fiberwise hfib
  have h2 := hasSum_thFz w hν (N + 1) M
  rw [show N + 1 + 1 = N + 2 by omega] at h2
  rw [← h1.unique h2]
  exact hs.hasSum

/-- **Two levels, grouped by the total gap** (Tao's pairing on the `3^N` side). -/
theorem hasSum_thFz_two (w : ℤ) {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) (N M : ℕ) :
    HasSum (fun n : ℕ => (1 / 2 : ℂ) ^ (n + 2) * ex ((w : ℝ) * (3 : ℝ) ^ N / 2 ^ (M + n + 2)) *
      thFz ν w N (M + n + 2) * ∑ k ∈ range (n + 1), ex ((w : ℝ) * (3 : ℝ) ^ (N + 1) / 2 ^ (M + k + 1)))
      (thFz ν w (N + 2) M) := by
  have h := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.mpr
    (hasSum_pairTz w hν N M)
  have h2 := h.sigma (fun n => hasSum_fintype _)
  convert h2 using 1
  funext n
  symm
  simp only [Function.comp_apply, Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd_apply]
  rw [Finset.sum_coe_sort (antidiagonal n) (pairTz ν w N M)]
  rw [show (∑ k ∈ range (n + 1), ex ((w : ℝ) * (3 : ℝ) ^ (N + 1) / 2 ^ (M + k + 1))) =
      ∑ p ∈ antidiagonal n, ex ((w : ℝ) * (3 : ℝ) ^ (N + 1) / 2 ^ (M + p.1 + 1)) from
    (Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a _ => ex ((w : ℝ) * (3 : ℝ) ^ (N + 1) / 2 ^ (M + a + 1))) n).symm]
  rw [mul_sum]
  refine sum_congr rfl (fun p hp => ?_)
  obtain ⟨a, b⟩ := p
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  subst hp
  unfold pairTz
  dsimp only
  rw [show M + a + 1 + b + 1 = M + (a + b) + 2 by ring]
  ring

/-- The pair weight: `n + 1` free terms, the top two combined into a cosine. -/
noncomputable def thWz (w : ℤ) (N M n : ℕ) : ℝ :=
  if n = 0 then 1
  else 2 * |Real.cos (Real.pi * ((w : ℝ) * (3 : ℝ) ^ (N + 1) / 2 ^ (M + n + 1)))| + ((n - 1 : ℕ) : ℝ)

theorem thWz_nonneg (w : ℤ) (N M n : ℕ) : 0 ≤ thWz w N M n := by
  unfold thWz; split_ifs <;> positivity

theorem thWz_le (w : ℤ) (N M n : ℕ) : thWz w N M n ≤ (n : ℝ) + 1 := by
  unfold thWz
  split_ifs with h
  · subst h; norm_num
  · have := Real.abs_cos_le_one (Real.pi * ((w : ℝ) * (3 : ℝ) ^ (N + 1) / 2 ^ (M + n + 1)))
    have h1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [h1]
    linarith

/-- **The free sum is bounded by the pair weight** (Tao's Lemma 7.2 on the `3^N` side). -/
theorem norm_freeThreew_le (w : ℤ) (N M n : ℕ) :
    ‖∑ k ∈ range (n + 1), ex ((w : ℝ) * (3 : ℝ) ^ (N + 1) / 2 ^ (M + k + 1))‖ ≤ thWz w N M n := by
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    simp [thWz, norm_ex]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [sum_range_succ, sum_range_succ, add_assoc]
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = (w : ℝ) * (3 : ℝ) ^ (N + 1) / 2 ^ (M + m + 1 + 1) := ⟨_, rfl⟩
  have h2z : (w : ℝ) * (3 : ℝ) ^ (N + 1) / 2 ^ (M + m + 1) = z + z := by
    rw [hz, pow_succ (2 : ℝ) (M + m + 1)]; field_simp; ring
  have h1z : (w : ℝ) * (3 : ℝ) ^ (N + 1) / 2 ^ (M + (m + 1) + 1) = z := by
    rw [hz, show M + (m + 1) + 1 = M + m + 1 + 1 by ring]
  have hsplit : ex (z + z) = ex z * ex z := by
    unfold ex; rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [h2z, h1z, hsplit, show ex z * ex z + ex z = ex z * (1 + ex z) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_ex, one_mul, norm_one_add_ex']
  have hrest : ‖∑ k ∈ range m, ex ((w : ℝ) * (3 : ℝ) ^ (N + 1) / 2 ^ (M + k + 1))‖ ≤ m := by
    refine (norm_sum_le _ _).trans ?_
    simp [norm_ex]
  unfold thWz
  rw [if_neg (by omega), h1z]
  simp only [Nat.add_sub_cancel]
  linarith

/-- **The `3^N` cosine walk** (majorant of `‖ν̂(3^{2t+c}/2^M)‖`). -/
noncomputable def thDz (w : ℤ) (c : ℕ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | t + 1, M => ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 2) * thWz w (2 * t + c) M n * thDz w c t (M + n + 2)

theorem thDz_zero (w : ℤ) (c M : ℕ) : thDz w c 0 M = 1 := by rw [thDz]

theorem thDz_succ (w : ℤ) (c t M : ℕ) : thDz w c (t + 1) M =
    ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 2) * thWz w (2 * t + c) M n * thDz w c t (M + n + 2) := by
  rw [thDz]

/-- `0 ≤ thD ≤ 1`, and the defining series is summable. -/
theorem thDz_bounds (w : ℤ) (c : ℕ) : ∀ t M : ℕ, 0 ≤ thDz w c t M ∧ thDz w c t M ≤ 1 ∧
    Summable (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 2) * thWz w (2 * t + c) M n * thDz w c t (M + n + 2)) := by
  intro t
  induction t with
  | zero =>
    intro M
    refine ⟨by rw [thDz_zero w]; norm_num, by rw [thDz_zero w], ?_⟩
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) summable_half_pow_succ
    · rw [thDz_zero w, mul_one]
      exact mul_nonneg (by positivity) (thWz_nonneg w _ _ _)
    rw [thDz_zero w, mul_one]
    exact mul_le_mul_of_nonneg_left (thWz_le w _ _ _) (by positivity)
  | succ t ih =>
    have hle : ∀ M n, (1 / 2 : ℝ) ^ (n + 2) * thWz w (2 * t + c) M n * thDz w c t (M + n + 2) ≤
        (1 / 2 : ℝ) ^ (n + 2) * ((n : ℝ) + 1) := by
      intro M n
      have h1 := thWz_le w (2 * t + c) M n
      have h2 := (ih (M + n + 2)).2.1
      have h3 := (ih (M + n + 2)).1
      have h4 := thWz_nonneg w (2 * t + c) M n
      calc (1 / 2 : ℝ) ^ (n + 2) * thWz w (2 * t + c) M n * thDz w c t (M + n + 2)
          ≤ (1 / 2 : ℝ) ^ (n + 2) * thWz w (2 * t + c) M n * 1 := by gcongr
        _ ≤ (1 / 2 : ℝ) ^ (n + 2) * ((n : ℝ) + 1) := by rw [mul_one]; gcongr
    have hnn : ∀ M n, 0 ≤ (1 / 2 : ℝ) ^ (n + 2) * thWz w (2 * t + c) M n * thDz w c t (M + n + 2) :=
      fun M n => mul_nonneg (mul_nonneg (by positivity) (thWz_nonneg w _ _ _)) (ih _).1
    have hval : ∀ M, 0 ≤ thDz w c (t + 1) M ∧ thDz w c (t + 1) M ≤ 1 := by
      intro M
      rw [thDz_succ w]
      refine ⟨tsum_nonneg (hnn M), ?_⟩
      calc ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 2) * thWz w (2 * t + c) M n * thDz w c t (M + n + 2)
          ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 2) * ((n : ℝ) + 1) :=
            (ih M).2.2.tsum_le_tsum (hle M) summable_half_pow_succ
        _ = 1 := tsum_half_pow_succ
    intro M
    refine ⟨(hval M).1, (hval M).2, ?_⟩
    refine Summable.of_nonneg_of_le
      (fun n => mul_nonneg (mul_nonneg (by positivity) (thWz_nonneg w _ _ _)) (hval _).1)
      (fun n => ?_) summable_half_pow_succ
    have h1 := thWz_le w (2 * (t + 1) + c) M n
    have h2 := (hval (M + n + 2)).2
    have h3 := (hval (M + n + 2)).1
    have h4 := thWz_nonneg w (2 * (t + 1) + c) M n
    calc (1 / 2 : ℝ) ^ (n + 2) * thWz w (2 * (t + 1) + c) M n * thDz w c (t + 1) (M + n + 2)
        ≤ (1 / 2 : ℝ) ^ (n + 2) * thWz w (2 * (t + 1) + c) M n * 1 := by gcongr
      _ ≤ (1 / 2 : ℝ) ^ (n + 2) * ((n : ℝ) + 1) := by rw [mul_one]; gcongr

/-- **The majorant**: `‖ν̂(3^{2t+c}/2^M)‖ ≤ thDz w c t M`. -/
theorem norm_thFz_le_thDz (w : ℤ) {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) (c : ℕ) :
    ∀ t M : ℕ, ‖thFz ν w (2 * t + c) M‖ ≤ thDz w c t M := by
  intro t
  induction t with
  | zero =>
    intro M
    rw [thDz_zero w]
    exact norm_thFz_le_one w hν _ _
  | succ t ih =>
    intro M
    have hS := hasSum_thFz_two w hν (2 * t + c) M
    rw [show 2 * t + c + 2 = 2 * (t + 1) + c by ring] at hS
    rw [← hS.tsum_eq, thDz_succ w]
    refine tsum_of_norm_bounded (thDz_bounds w c t M).2.2.hasSum (fun n => ?_)
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_ex, mul_one]
    have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [h2]
    have e1 := ih (M + n + 2)
    have e2 := norm_freeThreew_le w (2 * t + c) M n
    have e3 := norm_nonneg (thFz ν w (2 * t + c) (M + n + 2))
    have e4 := thWz_nonneg w (2 * t + c) M n
    have hA : (1 / 2 : ℝ) ^ (n + 2) * ‖thFz ν w (2 * t + c) (M + n + 2)‖ ≤
        (1 / 2 : ℝ) ^ (n + 2) * thDz w c t (M + n + 2) :=
      mul_le_mul_of_nonneg_left e1 (by positivity)
    have hB := mul_le_mul hA e2 (norm_nonneg _)
      (mul_nonneg (by positivity) (thDz_bounds w c t (M + n + 2)).1)
    calc (1 / 2 : ℝ) ^ (n + 2) * ‖thFz ν w (2 * t + c) (M + n + 2)‖ *
          ‖∑ k ∈ range (n + 1), ex ((w : ℝ) * (3 : ℝ) ^ (2 * t + c + 1) / 2 ^ (M + k + 1))‖
        ≤ (1 / 2 : ℝ) ^ (n + 2) * thDz w c t (M + n + 2) * thWz w (2 * t + c) M n := hB
      _ = (1 / 2 : ℝ) ^ (n + 2) * thWz w (2 * t + c) M n * thDz w c t (M + n + 2) := by ring

/-- The twisted `3^y/2` axis is bounded by the twisted walks. -/
theorem norm_nuHat_twist_three_pow_half_le (w : ℤ) {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) (y : ℕ) :
    ‖nuHat ν ((w : ℝ) * (3 : ℝ) ^ y / 2)‖ ≤ thDz w 0 (y / 2) 1 + thDz w 1 (y / 2) 1 := by
  have hy : y = 2 * (y / 2) + y % 2 := (Nat.div_add_mod y 2).symm
  have h := norm_thFz_le_thDz w hν (y % 2) (y / 2) 1
  rw [← hy] at h
  have h' : ‖nuHat ν ((w : ℝ) * (3 : ℝ) ^ y / 2)‖ ≤ thDz w (y % 2) (y / 2) 1 := by
    simpa [thFz] using h
  have h0 := (thDz_bounds w 0 (y / 2) 1).1
  have h1 := (thDz_bounds w 1 (y / 2) 1).1
  rcases Nat.mod_two_eq_zero_or_one y with hm | hm
  · rw [hm] at h'; linarith
  · rw [hm] at h'; linarith


theorem thWz_le_realWgt (w : ℤ) (N M n : ℕ) :
    thWz w N M n ≤ realWgt (2 * (w : ℝ) * 3 ^ (N + 1) / 2 ^ (M + (n + 2))) (n + 2) := by
  rcases n with _ | _ | n
  · simp [thWz, realWgt]
  · have hph : (2 : ℝ) * (w : ℝ) * 3 ^ (N + 1) / 2 ^ (M + (0 + 1 + 2)) = (w : ℝ) * (3 : ℝ) ^ (N + 1) / 2 ^ (M + (0 + 1) + 1) := by
      rw [show M + (0 + 1 + 2) = (M + (0 + 1) + 1) + 1 by omega, pow_succ]
      field_simp
      ring
    unfold thWz realWgt
    rw [if_neg (by omega), if_pos (by omega), hph]
    simp
  · have h1 := thWz_le w N M (n + 1 + 1)
    have h2 : realWgt (2 * (w : ℝ) * 3 ^ (N + 1) / 2 ^ (M + (n + 1 + 1 + 2))) (n + 1 + 1 + 2) =
        ((n + 1 + 1 : ℕ) : ℝ) + 1 := by
      unfold realWgt
      rw [if_neg (by omega), show n + 1 + 1 + 2 - 1 = (n + 1 + 1) + 1 by omega]
      push_cast; ring
    rw [h2]; exact h1

/-- **Path reversal**: the top-down cosine majorant of `ν̂(3^{2t+c}/2^M)` is the bottom-up budget
walk summed over the final exponent `M + D`. -/
theorem thDz_le_tsum_budH (w : ℤ) (c t M : ℕ) :
    thDz w c t M ≤ ∑' D : ℕ, budH t D (2 * (w : ℝ) * 3 ^ (c + 1) / 2 ^ (M + D)) := by
  induction t generalizing M with
  | zero =>
    rw [thDz_zero w, tsum_eq_single 0 (fun D hD => by rw [budH_zero, if_neg hD]), budH_zero,
      if_pos rfl]
  | succ t ih =>
    set F : ℕ → ℕ → ℝ := fun b k => (1 / 2 : ℝ) ^ b *
      realWgt (2 * (w : ℝ) * 3 ^ (2 * t + c + 1) / 2 ^ (M + b)) b *
      budH t k (2 * (w : ℝ) * 3 ^ (c + 1) / 2 ^ (M + b + k)) with hF
    have hF0 : ∀ b k, 0 ≤ F b k := fun b k =>
      mul_nonneg (mul_nonneg (by positivity) (realWgt_nonneg _ _)) (budH_nonneg _ _ _)
    have hdiag : ∀ D, budH (t + 1) D (2 * (w : ℝ) * 3 ^ (c + 1) / 2 ^ (M + D)) =
        ∑ b ∈ range (D + 1), F b (D - b) := by
      intro D
      rw [budH_last, ← Finset.sum_range_reflect]
      refine sum_congr rfl fun b hb => ?_
      rw [mem_range] at hb
      simp only [hF]
      have e1 : D + 1 - 1 - b = D - b := by omega
      have e2 : D - (D - b) = b := by omega
      have e3 : M + b + (D - b) = M + D := by omega
      have e4 : (9 : ℝ) ^ t * 2 ^ (D - b) * (2 * (w : ℝ) * 3 ^ (c + 1) / 2 ^ (M + D)) =
          2 * (w : ℝ) * 3 ^ (2 * t + c + 1) / 2 ^ (M + b) := by
        have h2 : (2 : ℝ) ^ (M + D) = 2 ^ (M + b) * 2 ^ (D - b) := by
          rw [← pow_add]; congr 1; omega
        have h3 : (3 : ℝ) ^ (2 * t + c + 1) = 9 ^ t * 3 ^ (c + 1) := by
          rw [show 2 * t + c + 1 = 2 * t + (c + 1) by ring, pow_add, pow_mul]; norm_num
        rw [h2, h3]
        field_simp
      rw [e1, e2, e3, e4]
      ring
    have hsumm1 : Summable (fun D => budH (t + 1) D (2 * (w : ℝ) * 3 ^ (c + 1) / 2 ^ (M + D))) :=
      summable_budH _ _
    rw [thDz_succ w]
    refine Real.tsum_le_of_sum_range_le
      (fun n => mul_nonneg (mul_nonneg (by positivity) (thWz_nonneg w _ _ _))
        (thDz_bounds w c t _).1) (fun L => ?_)
    have hin : ∀ n, Summable (fun k => F (n + 2) k) := fun n =>
      (summable_budH t (fun k => 2 * (w : ℝ) * 3 ^ (c + 1) / 2 ^ (M + (n + 2) + k))).mul_left _
    calc ∑ n ∈ range L, (1 / 2 : ℝ) ^ (n + 2) * thWz w (2 * t + c) M n * thDz w c t (M + n + 2)
        ≤ ∑ n ∈ range L, ∑' k, F (n + 2) k := by
          refine sum_le_sum fun n _ => ?_
          rw [show M + n + 2 = M + (n + 2) by omega]
          simp only [hF]
          rw [tsum_mul_left]
          have hw := thWz_le_realWgt w (2 * t + c) M n
          have hd := ih (M + (n + 2))
          have h0 := (thDz_bounds w c t (M + (n + 2))).1
          exact mul_le_mul (mul_le_mul_of_nonneg_left hw (by positivity)) hd h0
            (mul_nonneg (by positivity) (realWgt_nonneg _ _))
      _ = ∑' k, ∑ n ∈ range L, F (n + 2) k := (Summable.tsum_finsetSum fun n _ => hin n).symm
      _ ≤ ∑' D, budH (t + 1) D (2 * (w : ℝ) * 3 ^ (c + 1) / 2 ^ (M + D)) := by
          refine Real.tsum_le_of_sum_range_le (fun k => sum_nonneg fun n _ => hF0 _ _)
            (fun K => ?_)
          set P := L + 2 + K
          set H : ℕ → ℝ := fun b => ∑ k ∈ range (P - b), F b k with hH
          have hH0 : ∀ b, 0 ≤ H b := fun b => sum_nonneg fun k _ => hF0 _ _
          calc ∑ k ∈ range K, ∑ n ∈ range L, F (n + 2) k
              = ∑ n ∈ range L, ∑ k ∈ range K, F (n + 2) k := Finset.sum_comm
            _ ≤ ∑ n ∈ range L, H (n + 2) := by
                refine sum_le_sum fun n hn => ?_
                rw [mem_range] at hn
                exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
                  (fun k _ _ => hF0 _ _)
            _ ≤ ∑ b ∈ range (L + 2), H b := by
                rw [sum_range_succ', sum_range_succ']
                have := hH0 0; have := hH0 (0 + 1)
                linarith
            _ ≤ ∑ b ∈ range P, H b :=
                sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
                  (fun b _ _ => hH0 b)
            _ = ∑ D ∈ range P, ∑ b ∈ range (D + 1), F b (D - b) :=
                (Finset.sum_range_diag_flip P F).symm
            _ = ∑ D ∈ range P, budH (t + 1) D (2 * (w : ℝ) * 3 ^ (c + 1) / 2 ^ (M + D)) := by
                simp_rw [hdiag]
            _ ≤ _ := hsumm1.sum_le_tsum _ (fun D _ => budH_nonneg _ _ _)

/-! ## Every rate -/

/-- The twisted three-walk at every rate, for odd twists. -/
theorem thDz_le_pow (A : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℤ, Odd w → ∀ c t : ℕ,
    thDz w c t 1 ≤ C / ((t : ℝ) + 1) ^ A := by
  obtain ⟨C, hC1, hC⟩ := budgetDecay_pow (A + 2)
  have hS : Summable (fun D : ℕ => 1 / ((D : ℝ) + 1) ^ 2) := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))
    simpa [Nat.cast_add, Nat.cast_one] using this
  set S : ℝ := ∑' D : ℕ, 1 / ((D : ℝ) + 1) ^ 2 with hSdef
  have hS0 : 0 ≤ S := tsum_nonneg fun D => by positivity
  refine ⟨C * S, mul_nonneg (by linarith) hS0, fun w hw c t => ?_⟩
  have hodd : Odd (w * (3 : ℤ) ^ (c + 1)) := hw.mul (Odd.pow (by decide))
  have hphase : ∀ D : ℕ, (2 : ℝ) * (w : ℝ) * 3 ^ (c + 1) / 2 ^ (1 + D) =
      ((w * (3 : ℤ) ^ (c + 1) : ℤ) : ℝ) / 2 ^ D := by
    intro D; push_cast; rw [pow_add]; field_simp; ring
  have htp : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hterm : ∀ D : ℕ, budH t D (2 * (w : ℝ) * 3 ^ (c + 1) / 2 ^ (1 + D)) ≤
      (C / ((t : ℝ) + 1) ^ A) * (1 / ((D : ℝ) + 1) ^ 2) := by
    intro D
    by_cases hD : D < 2 * t
    · rw [budH_eq_zero_of_lt hD]; positivity
    · push_neg at hD
      rw [hphase]
      have h1 : budH t D (((w * (3 : ℤ) ^ (c + 1) : ℤ) : ℝ) / 2 ^ D) ≤
          budG D (((w * (3 : ℤ) ^ (c + 1) : ℤ) : ℝ) / 2 ^ D) :=
        (single_le_sum (f := fun s => budH s D (((w * (3 : ℤ) ^ (c + 1) : ℤ) : ℝ) / 2 ^ D))
          (fun s _ => budH_nonneg _ _ _) (mem_range.2 (Nat.lt_succ_self t))).trans
          (sum_range_budH_le_budG (t + 1) D _)
      refine h1.trans ((hC D _ hodd).trans ?_)
      have ht : (t : ℝ) + 1 ≤ (D : ℝ) + 1 := by exact_mod_cast (by omega : t + 1 ≤ D + 1)
      rw [pow_add, div_mul_div_comm, mul_one]
      apply div_le_div_of_nonneg_left (by linarith) (by positivity)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ htp.le ht A) (by positivity)
  calc thDz w c t 1 ≤ ∑' D : ℕ, budH t D (2 * (w : ℝ) * 3 ^ (c + 1) / 2 ^ (1 + D)) :=
        thDz_le_tsum_budH w c t 1
    _ ≤ ∑' D : ℕ, (C / ((t : ℝ) + 1) ^ A) * (1 / ((D : ℝ) + 1) ^ 2) :=
        Summable.tsum_le_tsum hterm (summable_budH t _) (hS.mul_left _)
    _ = C * S / ((t : ℝ) + 1) ^ A := by rw [tsum_mul_left, ← hSdef]; ring

/-- `e(w 3^y/2) = -1` for odd `w`. -/
theorem exp_twist_three_pow_half {w : ℤ} (hw : Odd w) (y : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * ((((w : ℝ) * 3 ^ y / 2 : ℝ)) : ℂ)) = -1 := by
  obtain ⟨k, hk⟩ : Odd (w * (3 : ℤ) ^ y) := hw.mul (Odd.pow (by decide))
  have hr : (w : ℝ) * 3 ^ y / 2 = (k : ℝ) + 1 / 2 := by
    have : ((w * (3 : ℤ) ^ y : ℤ) : ℝ) = 2 * k + 1 := by exact_mod_cast hk
    push_cast at this
    rw [this]
    ring
  rw [hr]
  push_cast
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((k : ℂ) + 1 / 2)
      = k * (2 * Real.pi * Complex.I) + Real.pi * Complex.I by ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I, one_mul]

/-- The twisted `3^y` axis is a difference, for odd `w`. -/
theorem nuHat_twist_three_pow_succ {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) {w : ℤ} (hw : Odd w)
    (y : ℕ) : nuHat ν ((w : ℝ) * 3 ^ (y + 1)) = (1 / 2 : ℂ) * nuHat ν ((w : ℝ) * 3 ^ (y + 1) / 2)
      - (1 / 2 : ℂ) * nuHat ν ((w : ℝ) * 3 ^ y / 2) := by
  rw [nuHat_selfSimilar hν]
  have h6 : (w : ℝ) * 3 ^ (y + 1) / 6 = (w : ℝ) * 3 ^ y / 2 := by rw [pow_succ]; ring
  rw [h6]
  rw [exp_twist_three_pow_half hw]
  ring

/-- **Every rate on the twisted `3^y` axis**: for every `A` one constant `C_A` with
`‖ν̂(w·3^y)‖ ≤ C_A (y+1)^{-A}` for every two-map `ν`, every odd `w` and every `y`. -/
@[blueprint (title := "Collatz mirror: on every odd-twisted 3^y axis the two-map transform decays faster than every power of y, uniformly in the twist")]
theorem exists_norm_nuHat_twist_three_pow_le_pow (A : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {ν : Measure ℝ}, IsTwoMapMeasure ν → ∀ w : ℤ, Odd w → ∀ y : ℕ,
      ‖nuHat ν ((w : ℝ) * 3 ^ y)‖ ≤ C / ((y : ℝ) + 1) ^ A := by
  obtain ⟨C, hC0, hC⟩ := thDz_le_pow A
  have hhalf : ∀ {ν : Measure ℝ}, IsTwoMapMeasure ν → ∀ w : ℤ, Odd w → ∀ y : ℕ,
      ‖nuHat ν ((w : ℝ) * 3 ^ y / 2)‖ ≤ 2 * (2 ^ A * C) / ((y : ℝ) + 1) ^ A := by
    intro ν hν w hw y
    refine (norm_nuHat_twist_three_pow_half_le w hν y).trans ?_
    have hyp : (0 : ℝ) < (y : ℝ) + 1 := by positivity
    have hh : C / (((y / 2 : ℕ) : ℝ) + 1) ^ A ≤ 2 ^ A * C / ((y : ℝ) + 1) ^ A := by
      refine div_pow_le_of_le_mul A (by positivity) hyp (by norm_num) hC0 ?_
      have : y + 1 ≤ 2 * (y / 2 + 1) := by omega
      exact_mod_cast this
    have h0 := (hC w hw 0 (y / 2)).trans hh
    have h1 := (hC w hw 1 (y / 2)).trans hh
    calc thDz w 0 (y / 2) 1 + thDz w 1 (y / 2) 1 ≤ 2 ^ A * C / ((y : ℝ) + 1) ^ A +
          2 ^ A * C / ((y : ℝ) + 1) ^ A := add_le_add h0 h1
      _ = 2 * (2 ^ A * C) / ((y : ℝ) + 1) ^ A := by ring
  set C' : ℝ := 2 * (2 ^ A * C) with hC'
  have hC'0 : 0 ≤ C' := by positivity
  refine ⟨1 + 2 ^ A * C', by positivity, fun {ν} hν w hw y => ?_⟩
  rcases y with _ | y
  · simp only [pow_zero, mul_one, CharP.cast_eq_zero, zero_add, one_pow, div_one]
    have := norm_nuHat_le_one hν (w : ℝ)
    have : 0 ≤ 2 ^ A * C' := by positivity
    linarith
  · rw [nuHat_twist_three_pow_succ hν hw]
    have hyp : (0 : ℝ) < (y : ℝ) + 1 := by positivity
    have hyp2 : (0 : ℝ) < ((y + 1 : ℕ) : ℝ) + 1 := by positivity
    have ha := hhalf hν w hw (y + 1)
    have hb := hhalf hν w hw y
    have hmono : C' / (((y + 1 : ℕ) : ℝ) + 1) ^ A ≤ C' / ((y : ℝ) + 1) ^ A :=
      div_le_div_of_nonneg_left hC'0 (pow_pos hyp _)
        (pow_le_pow_left₀ hyp.le (by push_cast; linarith) A)
    have hshift : C' / ((y : ℝ) + 1) ^ A ≤ 2 ^ A * C' / (((y + 1 : ℕ) : ℝ) + 1) ^ A :=
      div_pow_le_of_le_mul A hyp hyp2 (by norm_num) hC'0 (by push_cast; linarith)
    have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    calc ‖(1 / 2 : ℂ) * nuHat ν ((w : ℝ) * 3 ^ (y + 1) / 2) -
          (1 / 2 : ℂ) * nuHat ν ((w : ℝ) * 3 ^ y / 2)‖
        ≤ 1 / 2 * ‖nuHat ν ((w : ℝ) * 3 ^ (y + 1) / 2)‖ +
            1 / 2 * ‖nuHat ν ((w : ℝ) * 3 ^ y / 2)‖ := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul, norm_mul, h2]
      _ ≤ C' / ((y : ℝ) + 1) ^ A := by linarith
      _ ≤ 2 ^ A * C' / (((y + 1 : ℕ) : ℝ) + 1) ^ A := hshift
      _ ≤ (1 + 2 ^ A * C') / (((y + 1 : ℕ) : ℝ) + 1) ^ A :=
          div_le_div_of_nonneg_right (by linarith) (pow_pos hyp2 _).le

end NormalNumbers.ConjecturePoolCollatzFourier
