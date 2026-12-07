/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.FourierThreeBudget
import NormalNumbers.CollatzMirror.FourierTwist
-- v4.36 port: the v4.33.1 padicValNat-valued lemma statements
import NormalNumbers.PadicValNatBridge

/-!
# The `3^y` axis twisted by an odd integer, with one constant

Lane G, lap 11.  Base-3 normality of almost every mirror (DEL) needs `Σ_y ‖ν̂(K 3^y)‖` bounded
uniformly in the integer `K`, up to a cost in `v_2(K)`.

The lap-5/6/7 chain for `ν̂(3^N/2^M)` uses the phase `3^N` only through the self-similarity
equation, Tao's pairing, and the path reversal, all of which are linear in the phase.  With a
real multiplier `w` (`thFw`, `thWw`, `thDw`) every step goes through verbatim, and the path
reversal lands the budget walk at `2 w 3^{c+1}/2^{M+D}`.  For `w = u` an odd integer this is the
dyadic start `u 3^{c+1}/2^D` at `M = 1`, where `budgetDecay` holds with one constant for every odd
numerator.  So

    Σ_{t<T} thDw u 0 t 1 ≤ S := Σ'_D C/(D+1)^A        (every odd `u`, `sum_thDw_le`),

and from there `Σ_{y<N} ‖ν̂(u 3^y/2)‖ ≤ 2S` (the odd `y` use the odd twist `3u`),
`Σ_{y<N} ‖ν̂(u 3^y)‖ ≤ 1 + 2S`, and a `2`-adic lift (`ν̂(2ξ)` is an average of `ν̂(ξ)` and
`ν̂(ξ/3)` in norm) costs `1` per factor `2`:

    Σ_{m<N} ‖ν̂(K 3^m/3)‖ ≤ M + v_2(K)       (every integer `K ≠ 0`,
                                              `exists_uniform_sum_nuHat_int_three_pow_div_three`).
-/

namespace NormalNumbers.ConjecturePoolCollatzFourier

open MeasureTheory Filter Topology Finset
open NormalNumbers.CollatzMirror

/-! ## The twisted `3^N` walk -/

/-- `F_w(N, M) = ν̂(w 3^N / 2^M)`. -/
noncomputable def thFw (ν : Measure ℝ) (w : ℝ) (N M : ℕ) : ℂ := nuHat ν (w * 3 ^ N / 2 ^ M)

theorem norm_thFw_le_one {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) (w : ℝ) (N M : ℕ) :
    ‖thFw ν w N M‖ ≤ 1 := norm_nuHat_le_one hν _

theorem thFw_succ {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) (w : ℝ) (N M : ℕ) :
    thFw ν w (N + 1) M = (1 / 2 : ℂ) * thFw ν w (N + 1) (M + 1)
      + (1 / 2 : ℂ) * ex (w * 3 ^ N / 2 ^ (M + 1)) * thFw ν w N (M + 1) := by
  unfold thFw
  rw [nuHat_selfSimilar hν]
  have h1 : w * (3 : ℝ) ^ (N + 1) / 2 ^ M / 2 = w * (3 : ℝ) ^ (N + 1) / 2 ^ (M + 1) := by
    rw [pow_succ (2 : ℝ) M]; field_simp
  have h2 : w * (3 : ℝ) ^ (N + 1) / 2 ^ M / 6 = w * (3 : ℝ) ^ N / 2 ^ (M + 1) := by
    rw [pow_succ (2 : ℝ) M, pow_succ (3 : ℝ) N]; field_simp; ring
  rw [h1, h2]
  rfl

theorem thFw_unroll {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) (w : ℝ) (N M : ℕ) : ∀ n : ℕ,
    thFw ν w (N + 1) M = ∑ g ∈ range n, (1 / 2 : ℂ) ^ (g + 1) *
        ex (w * 3 ^ N / 2 ^ (M + g + 1)) * thFw ν w N (M + g + 1)
      + (1 / 2 : ℂ) ^ n * thFw ν w (N + 1) (M + n) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih, sum_range_succ, thFw_succ hν w N (M + n)]
    rw [show M + n + 1 = M + (n + 1) by omega]
    ring

theorem hasSum_thFw {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) (w : ℝ) (N M : ℕ) :
    HasSum (fun g : ℕ => (1 / 2 : ℂ) ^ (g + 1) *
      ex (w * 3 ^ N / 2 ^ (M + g + 1)) * thFw ν w N (M + g + 1)) (thFw ν w (N + 1) M) := by
  have hb : ∀ g : ℕ, ‖(1 / 2 : ℂ) ^ (g + 1) * ex (w * 3 ^ N / 2 ^ (M + g + 1)) *
      thFw ν w N (M + g + 1)‖ ≤ (1 / 2 : ℝ) ^ (g + 1) := by
    intro g
    rw [norm_mul, norm_mul, norm_ex, norm_pow]
    have := norm_thFw_le_one hν w N (M + g + 1)
    have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [h2, mul_one]
    exact mul_le_of_le_one_right (by positivity) this
  have hs : Summable (fun g : ℕ => (1 / 2 : ℂ) ^ (g + 1) *
      ex (w * 3 ^ N / 2 ^ (M + g + 1)) * thFw ν w N (M + g + 1)) := by
    refine Summable.of_norm_bounded ?_ hb
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
      (add_left_injective 1)
  refine (hs.hasSum_iff_tendsto_nat).mpr ?_
  have hrem : Tendsto (fun n : ℕ => (1 / 2 : ℂ) ^ n * thFw ν w (N + 1) (M + n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n : ℕ => (1 / 2 : ℝ) ^ n) (fun n => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    rw [norm_mul, norm_pow]
    have := norm_thFw_le_one hν w (N + 1) (M + n)
    have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [h2]
    exact mul_le_of_le_one_right (by positivity) this
  have := (tendsto_const_nhds (x := thFw ν w (N + 1) M)).sub hrem
  rw [sub_zero] at this
  refine this.congr (fun n => ?_)
  rw [thFw_unroll hν w N M n]
  ring

/-- The twisted pair family. -/
noncomputable def pairTw (ν : Measure ℝ) (w : ℝ) (N M : ℕ) (p : ℕ × ℕ) : ℂ :=
  (1 / 2 : ℂ) ^ (p.1 + 1) * ex (w * 3 ^ (N + 1) / 2 ^ (M + p.1 + 1)) *
    ((1 / 2 : ℂ) ^ (p.2 + 1) * ex (w * 3 ^ N / 2 ^ (M + p.1 + 1 + p.2 + 1)) *
      thFw ν w N (M + p.1 + 1 + p.2 + 1))

theorem hasSum_pairTw {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) (w : ℝ) (N M : ℕ) :
    HasSum (pairTw ν w N M) (thFw ν w (N + 2) M) := by
  have hb : ∀ p : ℕ × ℕ, ‖pairTw ν w N M p‖ ≤
      (1 / 2 : ℝ) ^ (p.1 + 1) * (1 / 2 : ℝ) ^ (p.2 + 1) := by
    intro p
    unfold pairTw
    simp only [norm_mul, norm_pow, norm_ex, mul_one]
    have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [h2]
    have := norm_thFw_le_one hν w N (M + p.1 + 1 + p.2 + 1)
    have h0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (p.1 + 1) * (1 / 2 : ℝ) ^ (p.2 + 1) := by positivity
    nlinarith
  have hgeo : Summable (fun g : ℕ => (1 / 2 : ℝ) ^ (g + 1)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
      (add_left_injective 1)
  have hs : Summable (pairTw ν w N M) :=
    Summable.of_norm_bounded (hgeo.mul_of_nonneg hgeo (fun _ => by positivity)
      (fun _ => by positivity)) hb
  have hfib : ∀ g1 : ℕ, HasSum (fun g2 : ℕ => pairTw ν w N M (g1, g2))
      ((1 / 2 : ℂ) ^ (g1 + 1) * ex (w * 3 ^ (N + 1) / 2 ^ (M + g1 + 1)) *
        thFw ν w (N + 1) (M + g1 + 1)) := by
    intro g1
    have h := (hasSum_thFw hν w N (M + g1 + 1)).mul_left
      ((1 / 2 : ℂ) ^ (g1 + 1) * ex (w * 3 ^ (N + 1) / 2 ^ (M + g1 + 1)))
    have hf : (fun g2 : ℕ => pairTw ν w N M (g1, g2)) = fun i : ℕ =>
        (1 / 2 : ℂ) ^ (g1 + 1) * ex (w * 3 ^ (N + 1) / 2 ^ (M + g1 + 1)) *
          ((1 / 2 : ℂ) ^ (i + 1) * ex (w * 3 ^ N / 2 ^ (M + g1 + 1 + i + 1)) *
            thFw ν w N (M + g1 + 1 + i + 1)) := by
      funext g2
      simp only [pairTw]
    rw [hf]
    exact h
  have h1 := hs.hasSum.prod_fiberwise hfib
  have h2 := hasSum_thFw hν w (N + 1) M
  rw [show N + 1 + 1 = N + 2 by omega] at h2
  rw [← h1.unique h2]
  exact hs.hasSum

theorem hasSum_thFw_two {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) (w : ℝ) (N M : ℕ) :
    HasSum (fun n : ℕ => (1 / 2 : ℂ) ^ (n + 2) * ex (w * 3 ^ N / 2 ^ (M + n + 2)) *
      thFw ν w N (M + n + 2) * ∑ k ∈ range (n + 1), ex (w * 3 ^ (N + 1) / 2 ^ (M + k + 1)))
      (thFw ν w (N + 2) M) := by
  have h := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.mpr
    (hasSum_pairTw hν w N M)
  have h2 := h.sigma (fun n => hasSum_fintype _)
  convert h2 using 1
  funext n
  symm
  simp only [Function.comp_apply, Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd_apply]
  rw [Finset.sum_coe_sort (antidiagonal n) (pairTw ν w N M)]
  rw [show (∑ k ∈ range (n + 1), ex (w * 3 ^ (N + 1) / 2 ^ (M + k + 1))) =
      ∑ p ∈ antidiagonal n, ex (w * 3 ^ (N + 1) / 2 ^ (M + p.1 + 1)) from
    (Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a _ => ex (w * 3 ^ (N + 1) / 2 ^ (M + a + 1))) n).symm]
  rw [mul_sum]
  refine sum_congr rfl (fun p hp => ?_)
  obtain ⟨a, b⟩ := p
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  subst hp
  unfold pairTw
  dsimp only
  rw [show M + a + 1 + b + 1 = M + (a + b) + 2 by ring]
  ring

/-- The twisted pair weight. -/
noncomputable def thWw (w : ℝ) (N M n : ℕ) : ℝ :=
  if n = 0 then 1
  else 2 * |Real.cos (Real.pi * (w * 3 ^ (N + 1) / 2 ^ (M + n + 1)))| + ((n - 1 : ℕ) : ℝ)

theorem thWw_nonneg (w : ℝ) (N M n : ℕ) : 0 ≤ thWw w N M n := by
  unfold thWw; split_ifs <;> positivity

theorem thWw_le (w : ℝ) (N M n : ℕ) : thWw w N M n ≤ (n : ℝ) + 1 := by
  unfold thWw
  split_ifs with h
  · subst h; norm_num
  · have := Real.abs_cos_le_one (Real.pi * (w * 3 ^ (N + 1) / 2 ^ (M + n + 1)))
    have h1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [h1]
    linarith

theorem norm_freeThreeW_le (w : ℝ) (N M n : ℕ) :
    ‖∑ k ∈ range (n + 1), ex (w * 3 ^ (N + 1) / 2 ^ (M + k + 1))‖ ≤ thWw w N M n := by
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    simp [thWw, norm_ex]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [sum_range_succ, sum_range_succ, add_assoc]
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = w * (3 : ℝ) ^ (N + 1) / 2 ^ (M + m + 1 + 1) := ⟨_, rfl⟩
  have h2z : w * (3 : ℝ) ^ (N + 1) / 2 ^ (M + m + 1) = z + z := by
    rw [hz, pow_succ (2 : ℝ) (M + m + 1)]; field_simp; ring
  have h1z : w * (3 : ℝ) ^ (N + 1) / 2 ^ (M + (m + 1) + 1) = z := by
    rw [hz, show M + (m + 1) + 1 = M + m + 1 + 1 by ring]
  have hsplit : ex (z + z) = ex z * ex z := by
    unfold ex; rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [h2z, h1z, hsplit, show ex z * ex z + ex z = ex z * (1 + ex z) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_ex, one_mul, norm_one_add_ex']
  have hrest : ‖∑ k ∈ range m, ex (w * (3 : ℝ) ^ (N + 1) / 2 ^ (M + k + 1))‖ ≤ m := by
    refine (norm_sum_le _ _).trans ?_
    simp [norm_ex]
  unfold thWw
  rw [if_neg (by omega), h1z]
  simp only [Nat.add_sub_cancel]
  linarith

/-- **The twisted `3^N` cosine walk.** -/
noncomputable def thDw (w : ℝ) (c : ℕ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | t + 1, M => ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 2) * thWw w (2 * t + c) M n * thDw w c t (M + n + 2)

theorem thDw_zero (w : ℝ) (c M : ℕ) : thDw w c 0 M = 1 := by rw [thDw]

theorem thDw_succ (w : ℝ) (c t M : ℕ) : thDw w c (t + 1) M =
    ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 2) * thWw w (2 * t + c) M n * thDw w c t (M + n + 2) := by
  rw [thDw]

theorem thDw_bounds (w : ℝ) (c : ℕ) : ∀ t M : ℕ, 0 ≤ thDw w c t M ∧ thDw w c t M ≤ 1 ∧
    Summable (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 2) * thWw w (2 * t + c) M n *
      thDw w c t (M + n + 2)) := by
  intro t
  induction t with
  | zero =>
    intro M
    refine ⟨by rw [thDw_zero]; norm_num, by rw [thDw_zero], ?_⟩
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) summable_half_pow_succ
    · rw [thDw_zero, mul_one]
      exact mul_nonneg (by positivity) (thWw_nonneg _ _ _ _)
    rw [thDw_zero, mul_one]
    exact mul_le_mul_of_nonneg_left (thWw_le _ _ _ _) (by positivity)
  | succ t ih =>
    have hle : ∀ M n, (1 / 2 : ℝ) ^ (n + 2) * thWw w (2 * t + c) M n * thDw w c t (M + n + 2) ≤
        (1 / 2 : ℝ) ^ (n + 2) * ((n : ℝ) + 1) := by
      intro M n
      have h1 := thWw_le w (2 * t + c) M n
      have h2 := (ih (M + n + 2)).2.1
      have h3 := (ih (M + n + 2)).1
      have h4 := thWw_nonneg w (2 * t + c) M n
      calc (1 / 2 : ℝ) ^ (n + 2) * thWw w (2 * t + c) M n * thDw w c t (M + n + 2)
          ≤ (1 / 2 : ℝ) ^ (n + 2) * thWw w (2 * t + c) M n * 1 := by gcongr
        _ ≤ (1 / 2 : ℝ) ^ (n + 2) * ((n : ℝ) + 1) := by rw [mul_one]; gcongr
    have hnn : ∀ M n, 0 ≤ (1 / 2 : ℝ) ^ (n + 2) * thWw w (2 * t + c) M n *
        thDw w c t (M + n + 2) :=
      fun M n => mul_nonneg (mul_nonneg (by positivity) (thWw_nonneg _ _ _ _)) (ih _).1
    have hval : ∀ M, 0 ≤ thDw w c (t + 1) M ∧ thDw w c (t + 1) M ≤ 1 := by
      intro M
      rw [thDw_succ]
      refine ⟨tsum_nonneg (hnn M), ?_⟩
      calc ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 2) * thWw w (2 * t + c) M n * thDw w c t (M + n + 2)
          ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 2) * ((n : ℝ) + 1) :=
            (ih M).2.2.tsum_le_tsum (hle M) summable_half_pow_succ
        _ = 1 := tsum_half_pow_succ
    intro M
    refine ⟨(hval M).1, (hval M).2, ?_⟩
    refine Summable.of_nonneg_of_le
      (fun n => mul_nonneg (mul_nonneg (by positivity) (thWw_nonneg _ _ _ _)) (hval _).1)
      (fun n => ?_) summable_half_pow_succ
    have h1 := thWw_le w (2 * (t + 1) + c) M n
    have h2 := (hval (M + n + 2)).2
    have h3 := (hval (M + n + 2)).1
    have h4 := thWw_nonneg w (2 * (t + 1) + c) M n
    calc (1 / 2 : ℝ) ^ (n + 2) * thWw w (2 * (t + 1) + c) M n * thDw w c (t + 1) (M + n + 2)
        ≤ (1 / 2 : ℝ) ^ (n + 2) * thWw w (2 * (t + 1) + c) M n * 1 := by gcongr
      _ ≤ (1 / 2 : ℝ) ^ (n + 2) * ((n : ℝ) + 1) := by rw [mul_one]; gcongr

/-- **The twisted majorant**: `‖ν̂(w 3^{2t+c}/2^M)‖ ≤ thDw w c t M`. -/
theorem norm_thFw_le_thDw {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) (w : ℝ) (c : ℕ) :
    ∀ t M : ℕ, ‖thFw ν w (2 * t + c) M‖ ≤ thDw w c t M := by
  intro t
  induction t with
  | zero =>
    intro M
    rw [thDw_zero]
    exact norm_thFw_le_one hν _ _ _
  | succ t ih =>
    intro M
    have hS := hasSum_thFw_two hν w (2 * t + c) M
    rw [show 2 * t + c + 2 = 2 * (t + 1) + c by ring] at hS
    rw [← hS.tsum_eq, thDw_succ]
    refine tsum_of_norm_bounded (thDw_bounds w c t M).2.2.hasSum (fun n => ?_)
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_ex, mul_one]
    have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [h2]
    have e1 := ih (M + n + 2)
    have e2 := norm_freeThreeW_le w (2 * t + c) M n
    have hA : (1 / 2 : ℝ) ^ (n + 2) * ‖thFw ν w (2 * t + c) (M + n + 2)‖ ≤
        (1 / 2 : ℝ) ^ (n + 2) * thDw w c t (M + n + 2) :=
      mul_le_mul_of_nonneg_left e1 (by positivity)
    have hB := mul_le_mul hA e2 (norm_nonneg _)
      (mul_nonneg (by positivity) (thDw_bounds w c t (M + n + 2)).1)
    calc (1 / 2 : ℝ) ^ (n + 2) * ‖thFw ν w (2 * t + c) (M + n + 2)‖ *
          ‖∑ k ∈ range (n + 1), ex (w * 3 ^ (2 * t + c + 1) / 2 ^ (M + k + 1))‖
        ≤ (1 / 2 : ℝ) ^ (n + 2) * thDw w c t (M + n + 2) * thWw w (2 * t + c) M n := hB
      _ = (1 / 2 : ℝ) ^ (n + 2) * thWw w (2 * t + c) M n * thDw w c t (M + n + 2) := by ring

/-! ## Path reversal with a twist -/

theorem thWw_le_realWgt (w : ℝ) (N M n : ℕ) :
    thWw w N M n ≤ realWgt (2 * w * 3 ^ (N + 1) / 2 ^ (M + (n + 2))) (n + 2) := by
  rcases n with _ | _ | n
  · simp [thWw, realWgt]
  · have hph : (2 : ℝ) * w * 3 ^ (N + 1) / 2 ^ (M + (0 + 1 + 2)) =
        w * 3 ^ (N + 1) / 2 ^ (M + (0 + 1) + 1) := by
      rw [show M + (0 + 1 + 2) = (M + (0 + 1) + 1) + 1 by omega, pow_succ]
      field_simp
      ring
    unfold thWw realWgt
    rw [if_neg (by omega), if_pos (by omega), hph]
    simp
  · have h1 := thWw_le w N M (n + 1 + 1)
    have h2 : realWgt (2 * w * 3 ^ (N + 1) / 2 ^ (M + (n + 1 + 1 + 2))) (n + 1 + 1 + 2) =
        ((n + 1 + 1 : ℕ) : ℝ) + 1 := by
      unfold realWgt
      rw [if_neg (by omega), show n + 1 + 1 + 2 - 1 = (n + 1 + 1) + 1 by omega]
      push_cast; ring
    rw [h2]; exact h1

/-- **Twisted path reversal.** -/
theorem thDw_le_tsum_budH (w : ℝ) (c t M : ℕ) :
    thDw w c t M ≤ ∑' D : ℕ, budH t D (2 * w * 3 ^ (c + 1) / 2 ^ (M + D)) := by
  induction t generalizing M with
  | zero =>
    rw [thDw_zero, tsum_eq_single 0 (fun D hD => by rw [budH_zero, if_neg hD]), budH_zero,
      if_pos rfl]
  | succ t ih =>
    set F : ℕ → ℕ → ℝ := fun b k => (1 / 2 : ℝ) ^ b *
      realWgt (2 * w * 3 ^ (2 * t + c + 1) / 2 ^ (M + b)) b *
      budH t k (2 * w * 3 ^ (c + 1) / 2 ^ (M + b + k)) with hF
    have hF0 : ∀ b k, 0 ≤ F b k := fun b k =>
      mul_nonneg (mul_nonneg (by positivity) (realWgt_nonneg _ _)) (budH_nonneg _ _ _)
    have hdiag : ∀ D, budH (t + 1) D (2 * w * 3 ^ (c + 1) / 2 ^ (M + D)) =
        ∑ b ∈ range (D + 1), F b (D - b) := by
      intro D
      rw [budH_last, ← Finset.sum_range_reflect]
      refine sum_congr rfl fun b hb => ?_
      rw [mem_range] at hb
      simp only [hF]
      have e1 : D + 1 - 1 - b = D - b := by omega
      have e2 : D - (D - b) = b := by omega
      have e3 : M + b + (D - b) = M + D := by omega
      have e4 : (9 : ℝ) ^ t * 2 ^ (D - b) * (2 * w * 3 ^ (c + 1) / 2 ^ (M + D)) =
          2 * w * 3 ^ (2 * t + c + 1) / 2 ^ (M + b) := by
        have h2 : (2 : ℝ) ^ (M + D) = 2 ^ (M + b) * 2 ^ (D - b) := by
          rw [← pow_add]; congr 1; omega
        have h3 : (3 : ℝ) ^ (2 * t + c + 1) = 9 ^ t * 3 ^ (c + 1) := by
          rw [show 2 * t + c + 1 = 2 * t + (c + 1) by ring, pow_add, pow_mul]; norm_num
        rw [h2, h3]
        field_simp
      rw [e1, e2, e3, e4]
      ring
    have hsumm1 : Summable (fun D => budH (t + 1) D (2 * w * 3 ^ (c + 1) / 2 ^ (M + D))) :=
      summable_budH _ _
    rw [thDw_succ]
    refine Real.tsum_le_of_sum_range_le
      (fun n => mul_nonneg (mul_nonneg (by positivity) (thWw_nonneg _ _ _ _))
        (thDw_bounds w c t _).1) (fun L => ?_)
    have hin : ∀ n, Summable (fun k => F (n + 2) k) := fun n =>
      (summable_budH t (fun k => 2 * w * 3 ^ (c + 1) / 2 ^ (M + (n + 2) + k))).mul_left _
    calc ∑ n ∈ range L, (1 / 2 : ℝ) ^ (n + 2) * thWw w (2 * t + c) M n * thDw w c t (M + n + 2)
        ≤ ∑ n ∈ range L, ∑' k, F (n + 2) k := by
          refine sum_le_sum fun n _ => ?_
          rw [show M + n + 2 = M + (n + 2) by omega]
          simp only [hF]
          rw [tsum_mul_left]
          have hw := thWw_le_realWgt w (2 * t + c) M n
          have hd := ih (M + (n + 2))
          have h0 := (thDw_bounds w c t (M + (n + 2))).1
          exact mul_le_mul (mul_le_mul_of_nonneg_left hw (by positivity)) hd h0
            (mul_nonneg (by positivity) (realWgt_nonneg _ _))
      _ = ∑' k, ∑ n ∈ range L, F (n + 2) k := (Summable.tsum_finsetSum fun n _ => hin n).symm
      _ ≤ ∑' D, budH (t + 1) D (2 * w * 3 ^ (c + 1) / 2 ^ (M + D)) := by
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
            _ = ∑ D ∈ range P, budH (t + 1) D (2 * w * 3 ^ (c + 1) / 2 ^ (M + D)) := by
                simp_rw [hdiag]
            _ ≤ _ := hsumm1.sum_le_tsum _ (fun D _ => budH_nonneg _ _ _)

/-! ## One constant for every odd twist -/

/-- **The twisted walk is summable with one constant for every odd twist** (`budgetDecay` holds
with one constant for every odd numerator). -/
theorem exists_uniform_sum_thDw : ∃ S : ℝ, 0 ≤ S ∧ ∀ u : ℤ, Odd u → ∀ T : ℕ,
    ∑ t ∈ range T, thDw (u : ℝ) 0 t 1 ≤ S := by
  obtain ⟨C, A, hA, hC⟩ := budgetDecay
  have hp : Summable (fun D : ℕ => C / ((D : ℝ) + 1) ^ A) := by
    have h1 := (Real.summable_one_div_nat_add_rpow 1 A).2 hA
    refine (h1.mul_left C).congr fun D => ?_
    rw [abs_of_pos (by positivity)]
    ring
  have hC0 : ∀ D : ℕ, 0 ≤ C / ((D : ℝ) + 1) ^ A := fun D =>
    (budG_nonneg D _).trans (hC D 1 odd_one)
  refine ⟨∑' D : ℕ, C / ((D : ℝ) + 1) ^ A, tsum_nonneg hC0, fun u hu T => ?_⟩
  have hodd : Odd (3 * u) := Odd.mul (by decide) hu
  have hphase : ∀ D : ℕ, 2 * (u : ℝ) * 3 ^ (0 + 1) / 2 ^ (1 + D) = (((3 * u : ℤ) : ℝ)) / 2 ^ D := by
    intro D; push_cast; rw [pow_add]; field_simp
  have hs : ∀ t, Summable (fun D => budH t D (2 * (u : ℝ) * 3 ^ (0 + 1) / 2 ^ (1 + D))) :=
    fun t => summable_budH t _
  have hG : Summable (fun D : ℕ => budG D ((((3 * u : ℤ) : ℝ)) / 2 ^ D)) :=
    Summable.of_nonneg_of_le (fun D => budG_nonneg _ _) (fun D => hC D _ hodd) hp
  calc ∑ t ∈ range T, thDw (u : ℝ) 0 t 1
      ≤ ∑ t ∈ range T, ∑' D, budH t D (2 * (u : ℝ) * 3 ^ (0 + 1) / 2 ^ (1 + D)) :=
        sum_le_sum fun t _ => thDw_le_tsum_budH _ 0 t 1
    _ = ∑' D, ∑ t ∈ range T, budH t D (2 * (u : ℝ) * 3 ^ (0 + 1) / 2 ^ (1 + D)) :=
        (Summable.tsum_finsetSum fun t _ => hs t).symm
    _ ≤ ∑' D, budG D ((((3 * u : ℤ) : ℝ)) / 2 ^ D) := by
        refine Summable.tsum_le_tsum (fun D => ?_) (summable_sum fun t _ => hs t) hG
        simp only [hphase]
        exact sum_range_budH_le_budG T D _
    _ ≤ ∑' D : ℕ, C / ((D : ℝ) + 1) ^ A := hG.tsum_le_tsum (fun D => hC D _ hodd) hp

/-- `Σ_{y<2N} f(⌊y/2⌋) = 2 Σ_{t<N} f(t)`. -/
theorem sum_range_two_mul_div_two (f : ℕ → ℝ) : ∀ N : ℕ,
    ∑ y ∈ range (2 * N), f (y / 2) = 2 * ∑ t ∈ range N, f t
  | 0 => by simp
  | N + 1 => by
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, sum_range_succ, sum_range_succ,
      sum_range_two_mul_div_two f N, sum_range_succ]
    rw [show (2 * N + 1) / 2 = N by omega, show 2 * N / 2 = N by omega]
    ring

/-- **The half row, uniform in the odd twist**: `Σ_{y<N} ‖ν̂(u 3^y/2)‖ ≤ 4S`. -/
theorem exists_uniform_sum_nuHat_odd_three_pow_half : ∃ S : ℝ, 0 ≤ S ∧ ∀ ν : Measure ℝ,
    IsTwoMapMeasure ν → ∀ u : ℤ, Odd u → ∀ N : ℕ,
      ∑ y ∈ range N, ‖nuHat ν ((u : ℝ) * 3 ^ y / 2)‖ ≤ 4 * S := by
  obtain ⟨S, hS0, hS⟩ := exists_uniform_sum_thDw
  refine ⟨S, hS0, fun ν hν u hu N => ?_⟩
  set F : ℕ → ℝ := fun t => thDw (u : ℝ) 0 t 1 + thDw ((3 * u : ℤ) : ℝ) 0 t 1 with hF
  have hF0 : ∀ t, 0 ≤ F t := fun t =>
    add_nonneg (thDw_bounds _ 0 t 1).1 (thDw_bounds _ 0 t 1).1
  have hpt : ∀ y, ‖nuHat ν ((u : ℝ) * 3 ^ y / 2)‖ ≤ F (y / 2) := by
    intro y
    rcases Nat.even_or_odd y with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hy : y / 2 = k := by omega
      have h := norm_thFw_le_thDw hν (u : ℝ) 0 k 1
      have e : (u : ℝ) * 3 ^ y / 2 = (u : ℝ) * 3 ^ (2 * k + 0) / 2 ^ 1 := by
        rw [hk, pow_one]; ring_nf
      rw [e, hy]
      exact h.trans (le_add_of_nonneg_right (thDw_bounds _ 0 k 1).1)
    · have hy : y / 2 = k := by omega
      have h := norm_thFw_le_thDw hν ((3 * u : ℤ) : ℝ) 0 k 1
      have e : (u : ℝ) * 3 ^ y / 2 = ((3 * u : ℤ) : ℝ) * 3 ^ (2 * k + 0) / 2 ^ 1 := by
        rw [hk]; push_cast; ring
      rw [e, hy]
      exact h.trans (le_add_of_nonneg_left (thDw_bounds _ 0 k 1).1)
  have hodd3 : Odd (3 * u) := Odd.mul (by decide) hu
  calc ∑ y ∈ range N, ‖nuHat ν ((u : ℝ) * 3 ^ y / 2)‖
      ≤ ∑ y ∈ range N, F (y / 2) := sum_le_sum fun y _ => hpt y
    _ ≤ ∑ y ∈ range (2 * N), F (y / 2) :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun y _ _ => hF0 _
    _ = 2 * ∑ t ∈ range N, F t := sum_range_two_mul_div_two F N
    _ = 2 * (∑ t ∈ range N, thDw (u : ℝ) 0 t 1 + ∑ t ∈ range N, thDw ((3 * u : ℤ) : ℝ) 0 t 1) := by
        rw [hF, sum_add_distrib]
    _ ≤ 2 * (S + S) := by gcongr <;> [exact hS u hu N; exact hS _ hodd3 N]
    _ = 4 * S := by ring

/-- **The `3^y` axis, uniform in the odd twist**: `Σ_{y<N} ‖ν̂(u 3^y)‖ ≤ 1 + 4S`. -/
theorem exists_uniform_sum_nuHat_odd_three_pow : ∃ S : ℝ, 0 ≤ S ∧ ∀ ν : Measure ℝ,
    IsTwoMapMeasure ν → ∀ u : ℤ, Odd u → ∀ N : ℕ,
      ∑ y ∈ range N, ‖nuHat ν ((u : ℝ) * 3 ^ y)‖ ≤ 1 + 4 * S := by
  obtain ⟨S, hS0, hS⟩ := exists_uniform_sum_nuHat_odd_three_pow_half
  refine ⟨S, hS0, fun ν hν u hu N => ?_⟩
  rcases N with _ | N
  · simp; positivity
  rw [sum_range_succ']
  have hstep : ∀ y, ‖nuHat ν ((u : ℝ) * 3 ^ (y + 1))‖ ≤
      ‖nuHat ν ((u : ℝ) * 3 ^ (y + 1) / 2)‖ / 2 + ‖nuHat ν ((u : ℝ) * 3 ^ y / 2)‖ / 2 := by
    intro y
    have h := norm_nuHat_le_half hν ((u : ℝ) * 3 ^ (y + 1))
    have e : (u : ℝ) * 3 ^ (y + 1) / 6 = (u : ℝ) * 3 ^ y / 2 := by rw [pow_succ]; ring
    rw [e] at h
    exact h
  have h1 : ∑ y ∈ range N, ‖nuHat ν ((u : ℝ) * 3 ^ (y + 1) / 2)‖ ≤ 4 * S := by
    refine le_trans ?_ (hS ν hν u hu (N + 1))
    rw [sum_range_succ' (fun y => ‖nuHat ν ((u : ℝ) * 3 ^ y / 2)‖)]
    linarith [norm_nonneg (nuHat ν ((u : ℝ) * 3 ^ 0 / 2))]
  have h2 := hS ν hν u hu N
  have h0 : ‖nuHat ν ((u : ℝ) * 3 ^ 0)‖ ≤ 1 := norm_nuHat_le_one hν _
  calc ∑ y ∈ range N, ‖nuHat ν ((u : ℝ) * 3 ^ (y + 1))‖ + ‖nuHat ν ((u : ℝ) * 3 ^ 0)‖
      ≤ ∑ y ∈ range N, (‖nuHat ν ((u : ℝ) * 3 ^ (y + 1) / 2)‖ / 2 +
          ‖nuHat ν ((u : ℝ) * 3 ^ y / 2)‖ / 2) + 1 := by
        gcongr with y; exact hstep y
    _ ≤ 1 + 4 * S := by
        rw [sum_add_distrib, ← sum_div, ← sum_div]
        linarith

/-- The `2`-adic lift: one more factor `2` costs at most `1`. -/
theorem sum_nuHat_two_pow_succ_three_pow_le {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) (u : ℝ)
    (s N : ℕ) :
    ∑ y ∈ range N, ‖nuHat ν (u * 2 ^ (s + 1) * 3 ^ y)‖ ≤
      1 + ∑ y ∈ range N, ‖nuHat ν (u * 2 ^ s * 3 ^ y)‖ := by
  set a : ℕ → ℝ := fun y => ‖nuHat ν (u * 2 ^ s * 3 ^ y)‖ with ha
  have ha0 : ∀ y, 0 ≤ a y := fun y => norm_nonneg _
  have hpt : ∀ y, ‖nuHat ν (u * 2 ^ (s + 1) * 3 ^ y)‖ ≤
      a y / 2 + ‖nuHat ν (u * 2 ^ s * 3 ^ y / 3)‖ / 2 := by
    intro y
    have h := norm_nuHat_le_half hν (u * 2 ^ (s + 1) * 3 ^ y)
    have e1 : u * 2 ^ (s + 1) * 3 ^ y / 2 = u * 2 ^ s * 3 ^ y := by rw [pow_succ]; ring
    have e2 : u * 2 ^ (s + 1) * 3 ^ y / 6 = u * 2 ^ s * 3 ^ y / 3 := by rw [pow_succ]; ring
    rw [e1, e2] at h
    exact h
  have hb : ∑ y ∈ range N, ‖nuHat ν (u * 2 ^ s * 3 ^ y / 3)‖ ≤ 1 + ∑ y ∈ range N, a y := by
    rcases N with _ | N
    · simp
    rw [sum_range_succ']
    have e : ∀ y, u * 2 ^ s * 3 ^ (y + 1) / 3 = u * 2 ^ s * 3 ^ y := fun y => by
      rw [pow_succ]; ring
    simp_rw [e]
    have h0 : ‖nuHat ν (u * 2 ^ s * 3 ^ 0 / 3)‖ ≤ 1 := norm_nuHat_le_one hν _
    have hm : ∑ y ∈ range N, a y ≤ ∑ y ∈ range (N + 1), a y := by
      rw [sum_range_succ]; linarith [ha0 N]
    simp only [ha] at hm ⊢
    linarith
  calc ∑ y ∈ range N, ‖nuHat ν (u * 2 ^ (s + 1) * 3 ^ y)‖
      ≤ ∑ y ∈ range N, (a y / 2 + ‖nuHat ν (u * 2 ^ s * 3 ^ y / 3)‖ / 2) :=
        sum_le_sum fun y _ => hpt y
    _ = (∑ y ∈ range N, a y) / 2 + (∑ y ∈ range N, ‖nuHat ν (u * 2 ^ s * 3 ^ y / 3)‖) / 2 := by
        rw [sum_add_distrib, sum_div, sum_div]
    _ ≤ 1 + ∑ y ∈ range N, a y := by
        have := sum_nonneg fun y (_ : y ∈ range N) => ha0 y
        linarith

/-- **Integer frequencies on the `3^m/3` row.**  For every integer `K ≠ 0`,
`Σ_{m<N} ‖ν̂(K 3^m/3)‖ ≤ M + v_2(K)`, with `M` uniform. -/
theorem exists_uniform_sum_nuHat_int_three_pow_div_three : ∃ M : ℝ, 0 ≤ M ∧ ∀ ν : Measure ℝ,
    IsTwoMapMeasure ν → ∀ K : ℤ, K ≠ 0 → ∀ N : ℕ,
      ∑ m ∈ range N, ‖nuHat ν ((K : ℝ) * 3 ^ m / 3)‖ ≤ M + padicValNat 2 K.natAbs := by
  obtain ⟨S, hS0, hS⟩ := exists_uniform_sum_nuHat_odd_three_pow
  refine ⟨2 + 4 * S, by positivity, fun ν hν K hK N => ?_⟩
  have hn : K.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hK
  obtain ⟨s, u, hu, hKu⟩ := Nat.exists_eq_two_pow_mul_odd hn
  have hu0 : u ≠ 0 := by rintro rfl; exact (Nat.not_even_iff_odd.mpr hu) (by decide)
  have hu2 : ¬ 2 ∣ u := by have := Nat.odd_iff.mp hu; omega
  have hv : padicValNat 2 K.natAbs = s := by
    rw [hKu, padicValNat.mul (pow_ne_zero _ (by norm_num)) hu0, padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd hu2, add_zero]
  have huZ : Odd (u : ℤ) := by exact_mod_cast hu
  -- the lift, by induction on `s`
  have hlift : ∀ s' : ℕ, ∀ N' : ℕ, ∑ y ∈ range N', ‖nuHat ν (((u : ℤ) : ℝ) * 2 ^ s' * 3 ^ y)‖ ≤
      1 + 4 * S + (s' : ℝ) := by
    intro s'
    induction s' with
    | zero =>
      intro N'
      simpa using hS ν hν (u : ℤ) huZ N'
    | succ s' ih =>
      intro N'
      refine (sum_nuHat_two_pow_succ_three_pow_le hν _ s' N').trans ?_
      have := ih N'
      rw [Nat.cast_succ]
      linarith
  have habs : ∀ x : ℝ, ‖nuHat ν ((K : ℝ) * x)‖ = ‖nuHat ν (((u : ℤ) : ℝ) * 2 ^ s * x)‖ := by
    intro x
    have hKR : (K : ℝ) = ((u : ℤ) : ℝ) * 2 ^ s ∨ (K : ℝ) = -(((u : ℤ) : ℝ) * 2 ^ s) := by
      rcases Int.natAbs_eq K with h | h
      · left; rw [h, hKu]; push_cast; ring
      · right; rw [h, hKu]; push_cast; ring
    rcases hKR with h | h
    · rw [h]
    · rw [h, show -(((u : ℤ) : ℝ) * 2 ^ s) * x = -(((u : ℤ) : ℝ) * 2 ^ s * x) by ring,
        norm_nuHat_neg]
  rw [hv]
  rcases N with _ | N
  · simp; positivity
  rw [sum_range_succ']
  have e : ∀ m : ℕ, (K : ℝ) * 3 ^ (m + 1) / 3 = (K : ℝ) * 3 ^ m := fun m => by rw [pow_succ]; ring
  simp_rw [e]
  have h0 : ‖nuHat ν ((K : ℝ) * 3 ^ 0 / 3)‖ ≤ 1 := norm_nuHat_le_one hν _
  have h1 : ∑ m ∈ range N, ‖nuHat ν ((K : ℝ) * 3 ^ m)‖ ≤ 1 + 4 * S + s := by
    simp_rw [habs]
    exact hlift s N
  linarith

end NormalNumbers.ConjecturePoolCollatzFourier
