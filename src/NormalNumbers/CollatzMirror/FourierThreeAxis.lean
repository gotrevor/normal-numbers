/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjecturePoolCollatzFourier

/-!
# The `3^y` side: a cosine majorant for `ν̂(3^N / 2^M)`

Lane G, lap 5.  The drift law
(`FourierDualDrift.tendsto_sqrt_mul_nuHat_drift_LS`) still cites Li–Sahlsten for one fact,
`ν̂(3^y/2) → 0`.  This file reduces that fact (and its summable form, which gives the second
conjunct of `AxisSummable`) to a deterministic cosine walk, `thD`.

On `F(N, M) = ν̂(3^N / 2^M)` the self-similarity equation reads

    F(N+1, M) = ½ F(N+1, M+1) + ½ e(3^N / 2^{M+1}) F(N, M+1)               (`thF_succ`),

so unrolling the halvings (`hasSum_thF`)

    F(N+1, M) = Σ_{g ≥ 0} 2^{-(g+1)} e(3^N / 2^{M+g+1}) F(N, M+g+1).

Two levels, grouped by the total gap `n + 2` (Tao's pairing, the level `N + 1` free between fixed
neighbours; `hasSum_thF_two`):

    F(N+2, M) = Σ_n 2^{-(n+2)} e(3^N/2^{M+n+2}) F(N, M+n+2) Σ_{k ≤ n} e(3^{N+1}/2^{M+k+1}).

The free sum has `n + 1` unimodular terms, and its top two are `e(z) + e(2z)` with
`z = 3^{N+1}/2^{M+n+1}`, of modulus `2|cos πz|` (`norm_freeThree_le`).  Hence
`‖F(2t + c, M)‖ ≤ thD c t M` (`norm_thF_le_thD`), where

    thD c 0 M = 1,
    thD c (t+1) M = Σ_n 2^{-(n+2)} thW (2t+c) M n · thD c t (M+n+2),
    thW N M 0 = 1,   thW N M n = 2|cos(π 3^{N+1}/2^{M+n+1})| + (n - 1).

The walk divides the real phase `z` by `9 · 2^{n'+2}` per step: it is the dividing companion of
the dual walk `cosF` (which multiplies by `9 · 2^b`); its phases `3^{odd}/2^q` are dyadic, its
black points `z ≈ m ∈ ℤ` continue black only through divisibility `9 · 2^b ∣ m`.

Open nodes: `ThreeWalkNull` (`thD c t 1 → 0`) and `ThreeWalkSummable` (`Σ_t thD c t 1 < ∞`).
Edges: `tendsto_nuHat_three_pow_half_of_threeWalkNull`, `summable_nuHat_three_pow_half_of_threeWalkSummable`.

Numerics (`experiments/collatz_mirror/three_axis_majorant_probe.py`; control: `‖F(N, M)‖ ≤ thD`
at every `N < 45`, `M < 8`, maximal ratio `0.99999` at small `N`): `thD 1 t 1` at `N = 2t + 1`
is `0.854, 0.523, 0.309, 0.160, 0.118, 0.062, 0.033, 0.023` at `N = 3, 15, 27, 39, 51, 63, 75,
87`: decay about `0.95` per pair step.
-/

namespace NormalNumbers.ConjecturePoolCollatzFourier

open MeasureTheory Filter Topology Finset
open NormalNumbers.CollatzMirror

/-- `F(N, M) = ν̂(3^N / 2^M)`. -/
noncomputable def thF (ν : Measure ℝ) (N M : ℕ) : ℂ := nuHat ν ((3 : ℝ) ^ N / 2 ^ M)

theorem norm_thF_le_one {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) (N M : ℕ) :
    ‖thF ν N M‖ ≤ 1 := norm_nuHat_le_one hν _

/-- **One step** of the self-similarity equation at `ξ = 3^{N+1}/2^M`. -/
theorem thF_succ {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) (N M : ℕ) :
    thF ν (N + 1) M = (1 / 2 : ℂ) * thF ν (N + 1) (M + 1)
      + (1 / 2 : ℂ) * ex ((3 : ℝ) ^ N / 2 ^ (M + 1)) * thF ν N (M + 1) := by
  unfold thF
  rw [nuHat_selfSimilar hν]
  have h1 : (3 : ℝ) ^ (N + 1) / 2 ^ M / 2 = (3 : ℝ) ^ (N + 1) / 2 ^ (M + 1) := by
    rw [pow_succ (2 : ℝ) M]; field_simp
  have h2 : (3 : ℝ) ^ (N + 1) / 2 ^ M / 6 = (3 : ℝ) ^ N / 2 ^ (M + 1) := by
    rw [pow_succ (2 : ℝ) M, pow_succ (3 : ℝ) N]; field_simp; ring
  rw [h1, h2]
  rfl

/-- The halvings unrolled `n` times. -/
theorem thF_unroll {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) (N M : ℕ) : ∀ n : ℕ,
    thF ν (N + 1) M = ∑ g ∈ range n, (1 / 2 : ℂ) ^ (g + 1) *
        ex ((3 : ℝ) ^ N / 2 ^ (M + g + 1)) * thF ν N (M + g + 1)
      + (1 / 2 : ℂ) ^ n * thF ν (N + 1) (M + n) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih, sum_range_succ, thF_succ hν N (M + n)]
    rw [show M + n + 1 = M + (n + 1) by omega]
    ring

/-- **The halvings summed**: one level of the `3^N` walk as a series. -/
theorem hasSum_thF {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) (N M : ℕ) :
    HasSum (fun g : ℕ => (1 / 2 : ℂ) ^ (g + 1) *
      ex ((3 : ℝ) ^ N / 2 ^ (M + g + 1)) * thF ν N (M + g + 1)) (thF ν (N + 1) M) := by
  have hb : ∀ g : ℕ, ‖(1 / 2 : ℂ) ^ (g + 1) * ex ((3 : ℝ) ^ N / 2 ^ (M + g + 1)) *
      thF ν N (M + g + 1)‖ ≤ (1 / 2 : ℝ) ^ (g + 1) := by
    intro g
    rw [norm_mul, norm_mul, norm_ex, norm_pow]
    have := norm_thF_le_one hν N (M + g + 1)
    have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [h2, mul_one]
    exact mul_le_of_le_one_right (by positivity) this
  have hs : Summable (fun g : ℕ => (1 / 2 : ℂ) ^ (g + 1) *
      ex ((3 : ℝ) ^ N / 2 ^ (M + g + 1)) * thF ν N (M + g + 1)) := by
    refine Summable.of_norm_bounded ?_ hb
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
      (add_left_injective 1)
  refine (hs.hasSum_iff_tendsto_nat).mpr ?_
  have hrem : Tendsto (fun n : ℕ => (1 / 2 : ℂ) ^ n * thF ν (N + 1) (M + n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n : ℕ => (1 / 2 : ℝ) ^ n) (fun n => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    rw [norm_mul, norm_pow]
    have := norm_thF_le_one hν (N + 1) (M + n)
    have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [h2]
    exact mul_le_of_le_one_right (by positivity) this
  have := (tendsto_const_nhds (x := thF ν (N + 1) M)).sub hrem
  rw [sub_zero] at this
  refine this.congr (fun n => ?_)
  rw [thF_unroll hν N M n]
  ring

/-- The pair family: first halving gap `p.1`, second `p.2`. -/
noncomputable def pairT (ν : Measure ℝ) (N M : ℕ) (p : ℕ × ℕ) : ℂ :=
  (1 / 2 : ℂ) ^ (p.1 + 1) * ex ((3 : ℝ) ^ (N + 1) / 2 ^ (M + p.1 + 1)) *
    ((1 / 2 : ℂ) ^ (p.2 + 1) * ex ((3 : ℝ) ^ N / 2 ^ (M + p.1 + 1 + p.2 + 1)) *
      thF ν N (M + p.1 + 1 + p.2 + 1))

theorem hasSum_pairT {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) (N M : ℕ) :
    HasSum (pairT ν N M) (thF ν (N + 2) M) := by
  have hb : ∀ p : ℕ × ℕ, ‖pairT ν N M p‖ ≤ (1 / 2 : ℝ) ^ (p.1 + 1) * (1 / 2 : ℝ) ^ (p.2 + 1) := by
    intro p
    unfold pairT
    simp only [norm_mul, norm_pow, norm_ex, mul_one]
    have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [h2]
    have := norm_thF_le_one hν N (M + p.1 + 1 + p.2 + 1)
    have h0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (p.1 + 1) * (1 / 2 : ℝ) ^ (p.2 + 1) := by positivity
    nlinarith
  have hgeo : Summable (fun g : ℕ => (1 / 2 : ℝ) ^ (g + 1)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
      (add_left_injective 1)
  have hs : Summable (pairT ν N M) :=
    Summable.of_norm_bounded (hgeo.mul_of_nonneg hgeo (fun _ => by positivity)
      (fun _ => by positivity)) hb
  have hfib : ∀ g1 : ℕ, HasSum (fun g2 : ℕ => pairT ν N M (g1, g2))
      ((1 / 2 : ℂ) ^ (g1 + 1) * ex ((3 : ℝ) ^ (N + 1) / 2 ^ (M + g1 + 1)) *
        thF ν (N + 1) (M + g1 + 1)) := by
    intro g1
    have h := (hasSum_thF hν N (M + g1 + 1)).mul_left
      ((1 / 2 : ℂ) ^ (g1 + 1) * ex ((3 : ℝ) ^ (N + 1) / 2 ^ (M + g1 + 1)))
    have hf : (fun g2 : ℕ => pairT ν N M (g1, g2)) = fun i : ℕ =>
        (1 / 2 : ℂ) ^ (g1 + 1) * ex ((3 : ℝ) ^ (N + 1) / 2 ^ (M + g1 + 1)) *
          ((1 / 2 : ℂ) ^ (i + 1) * ex ((3 : ℝ) ^ N / 2 ^ (M + g1 + 1 + i + 1)) *
            thF ν N (M + g1 + 1 + i + 1)) := by
      funext g2
      simp only [pairT]
    rw [hf]
    exact h
  have h1 := hs.hasSum.prod_fiberwise hfib
  have h2 := hasSum_thF hν (N + 1) M
  rw [show N + 1 + 1 = N + 2 by omega] at h2
  rw [← h1.unique h2]
  exact hs.hasSum

/-- **Two levels, grouped by the total gap** (Tao's pairing on the `3^N` side). -/
theorem hasSum_thF_two {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) (N M : ℕ) :
    HasSum (fun n : ℕ => (1 / 2 : ℂ) ^ (n + 2) * ex ((3 : ℝ) ^ N / 2 ^ (M + n + 2)) *
      thF ν N (M + n + 2) * ∑ k ∈ range (n + 1), ex ((3 : ℝ) ^ (N + 1) / 2 ^ (M + k + 1)))
      (thF ν (N + 2) M) := by
  have h := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.mpr
    (hasSum_pairT hν N M)
  have h2 := h.sigma (fun n => hasSum_fintype _)
  convert h2 using 1
  funext n
  symm
  simp only [Function.comp_apply, Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd_apply]
  rw [Finset.sum_coe_sort (antidiagonal n) (pairT ν N M)]
  rw [show (∑ k ∈ range (n + 1), ex ((3 : ℝ) ^ (N + 1) / 2 ^ (M + k + 1))) =
      ∑ p ∈ antidiagonal n, ex ((3 : ℝ) ^ (N + 1) / 2 ^ (M + p.1 + 1)) from
    (Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a _ => ex ((3 : ℝ) ^ (N + 1) / 2 ^ (M + a + 1))) n).symm]
  rw [mul_sum]
  refine sum_congr rfl (fun p hp => ?_)
  obtain ⟨a, b⟩ := p
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  subst hp
  unfold pairT
  dsimp only
  rw [show M + a + 1 + b + 1 = M + (a + b) + 2 by ring]
  ring

/-- `‖1 + e(t)‖ = 2 |cos(π t)|`. -/
theorem norm_one_add_ex' (t : ℝ) : ‖1 + ex t‖ = 2 * |Real.cos (Real.pi * t)| := by
  set w : ℂ := ex (t / 2)
  have hw : ex t = w ^ 2 := by
    simp only [w, ex, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hwn : ‖w‖ = 1 := norm_ex _
  have hconj : w * (starRingEnd ℂ) w = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hwn]
    simp
  have hre : w.re = Real.cos (Real.pi * t) := by
    simp only [w, ex]
    rw [show 2 * (Real.pi : ℂ) * Complex.I * ((t / 2 : ℝ) : ℂ) = ((Real.pi * t : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    rw [Complex.exp_ofReal_mul_I_re]
  have h1 : 1 + ex t = w * ((starRingEnd ℂ) w + w) := by
    rw [hw, mul_add, hconj]
    ring
  rw [h1, norm_mul, hwn, one_mul, add_comm, Complex.add_conj, hre, Complex.norm_real,
    Real.norm_eq_abs, abs_mul]
  norm_num

/-- The pair weight: `n + 1` free terms, the top two combined into a cosine. -/
noncomputable def thW (N M n : ℕ) : ℝ :=
  if n = 0 then 1
  else 2 * |Real.cos (Real.pi * ((3 : ℝ) ^ (N + 1) / 2 ^ (M + n + 1)))| + ((n - 1 : ℕ) : ℝ)

theorem thW_nonneg (N M n : ℕ) : 0 ≤ thW N M n := by
  unfold thW; split_ifs <;> positivity

theorem thW_le (N M n : ℕ) : thW N M n ≤ (n : ℝ) + 1 := by
  unfold thW
  split_ifs with h
  · subst h; norm_num
  · have := Real.abs_cos_le_one (Real.pi * ((3 : ℝ) ^ (N + 1) / 2 ^ (M + n + 1)))
    have h1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [h1]
    linarith

/-- **The free sum is bounded by the pair weight** (Tao's Lemma 7.2 on the `3^N` side). -/
theorem norm_freeThree_le (N M n : ℕ) :
    ‖∑ k ∈ range (n + 1), ex ((3 : ℝ) ^ (N + 1) / 2 ^ (M + k + 1))‖ ≤ thW N M n := by
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    simp [thW, norm_ex]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [sum_range_succ, sum_range_succ, add_assoc]
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = (3 : ℝ) ^ (N + 1) / 2 ^ (M + m + 1 + 1) := ⟨_, rfl⟩
  have h2z : (3 : ℝ) ^ (N + 1) / 2 ^ (M + m + 1) = z + z := by
    rw [hz, pow_succ (2 : ℝ) (M + m + 1)]; field_simp; ring
  have h1z : (3 : ℝ) ^ (N + 1) / 2 ^ (M + (m + 1) + 1) = z := by
    rw [hz, show M + (m + 1) + 1 = M + m + 1 + 1 by ring]
  have hsplit : ex (z + z) = ex z * ex z := by
    unfold ex; rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [h2z, h1z, hsplit, show ex z * ex z + ex z = ex z * (1 + ex z) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_ex, one_mul, norm_one_add_ex']
  have hrest : ‖∑ k ∈ range m, ex ((3 : ℝ) ^ (N + 1) / 2 ^ (M + k + 1))‖ ≤ m := by
    refine (norm_sum_le _ _).trans ?_
    simp [norm_ex]
  unfold thW
  rw [if_neg (by omega), h1z]
  simp only [Nat.add_sub_cancel]
  linarith

/-- `Σ_n 2^{-(n+2)} (n + 1) = 1`. -/
theorem summable_half_pow_succ : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 2) * ((n : ℝ) + 1)) := by
  have h1 : Summable (fun n : ℕ => (n : ℝ) * (1 / 2 : ℝ) ^ n) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
  have h2 : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine ((h1.add h2).mul_left (1 / 4)).congr (fun n => ?_)
  rw [pow_add]; ring

theorem tsum_half_pow_succ : ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 2) * ((n : ℝ) + 1) = 1 := by
  have h1 : Summable (fun n : ℕ => (n : ℝ) * (1 / 2 : ℝ) ^ n) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
  have h2 : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have e1 : ∑' n : ℕ, (n : ℝ) * (1 / 2 : ℝ) ^ n = 2 := by
    rw [tsum_coe_mul_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)]; norm_num
  have e2 : ∑' n : ℕ, (1 / 2 : ℝ) ^ n = 2 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have : (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 2) * ((n : ℝ) + 1)) =
      fun n : ℕ => (1 / 4) * ((n : ℝ) * (1 / 2 : ℝ) ^ n + (1 / 2 : ℝ) ^ n) := by
    funext n; rw [pow_add]; ring
  rw [this, tsum_mul_left, (h1.hasSum.add h2.hasSum).tsum_eq, e1, e2]
  norm_num

/-- **The `3^N` cosine walk** (majorant of `‖ν̂(3^{2t+c}/2^M)‖`). -/
noncomputable def thD (c : ℕ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | t + 1, M => ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 2) * thW (2 * t + c) M n * thD c t (M + n + 2)

theorem thD_zero (c M : ℕ) : thD c 0 M = 1 := by rw [thD]

theorem thD_succ (c t M : ℕ) : thD c (t + 1) M =
    ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 2) * thW (2 * t + c) M n * thD c t (M + n + 2) := by
  rw [thD]

/-- `0 ≤ thD ≤ 1`, and the defining series is summable. -/
theorem thD_bounds (c : ℕ) : ∀ t M : ℕ, 0 ≤ thD c t M ∧ thD c t M ≤ 1 ∧
    Summable (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 2) * thW (2 * t + c) M n * thD c t (M + n + 2)) := by
  intro t
  induction t with
  | zero =>
    intro M
    refine ⟨by rw [thD_zero]; norm_num, by rw [thD_zero], ?_⟩
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) summable_half_pow_succ
    · rw [thD_zero, mul_one]
      exact mul_nonneg (by positivity) (thW_nonneg _ _ _)
    rw [thD_zero, mul_one]
    exact mul_le_mul_of_nonneg_left (thW_le _ _ _) (by positivity)
  | succ t ih =>
    have hle : ∀ M n, (1 / 2 : ℝ) ^ (n + 2) * thW (2 * t + c) M n * thD c t (M + n + 2) ≤
        (1 / 2 : ℝ) ^ (n + 2) * ((n : ℝ) + 1) := by
      intro M n
      have h1 := thW_le (2 * t + c) M n
      have h2 := (ih (M + n + 2)).2.1
      have h3 := (ih (M + n + 2)).1
      have h4 := thW_nonneg (2 * t + c) M n
      calc (1 / 2 : ℝ) ^ (n + 2) * thW (2 * t + c) M n * thD c t (M + n + 2)
          ≤ (1 / 2 : ℝ) ^ (n + 2) * thW (2 * t + c) M n * 1 := by gcongr
        _ ≤ (1 / 2 : ℝ) ^ (n + 2) * ((n : ℝ) + 1) := by rw [mul_one]; gcongr
    have hnn : ∀ M n, 0 ≤ (1 / 2 : ℝ) ^ (n + 2) * thW (2 * t + c) M n * thD c t (M + n + 2) :=
      fun M n => mul_nonneg (mul_nonneg (by positivity) (thW_nonneg _ _ _)) (ih _).1
    have hval : ∀ M, 0 ≤ thD c (t + 1) M ∧ thD c (t + 1) M ≤ 1 := by
      intro M
      rw [thD_succ]
      refine ⟨tsum_nonneg (hnn M), ?_⟩
      calc ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 2) * thW (2 * t + c) M n * thD c t (M + n + 2)
          ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 2) * ((n : ℝ) + 1) :=
            (ih M).2.2.tsum_le_tsum (hle M) summable_half_pow_succ
        _ = 1 := tsum_half_pow_succ
    intro M
    refine ⟨(hval M).1, (hval M).2, ?_⟩
    refine Summable.of_nonneg_of_le
      (fun n => mul_nonneg (mul_nonneg (by positivity) (thW_nonneg _ _ _)) (hval _).1)
      (fun n => ?_) summable_half_pow_succ
    have h1 := thW_le (2 * (t + 1) + c) M n
    have h2 := (hval (M + n + 2)).2
    have h3 := (hval (M + n + 2)).1
    have h4 := thW_nonneg (2 * (t + 1) + c) M n
    calc (1 / 2 : ℝ) ^ (n + 2) * thW (2 * (t + 1) + c) M n * thD c (t + 1) (M + n + 2)
        ≤ (1 / 2 : ℝ) ^ (n + 2) * thW (2 * (t + 1) + c) M n * 1 := by gcongr
      _ ≤ (1 / 2 : ℝ) ^ (n + 2) * ((n : ℝ) + 1) := by rw [mul_one]; gcongr

/-- **The majorant**: `‖ν̂(3^{2t+c}/2^M)‖ ≤ thD c t M`. -/
theorem norm_thF_le_thD {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) (c : ℕ) :
    ∀ t M : ℕ, ‖thF ν (2 * t + c) M‖ ≤ thD c t M := by
  intro t
  induction t with
  | zero =>
    intro M
    rw [thD_zero]
    exact norm_thF_le_one hν _ _
  | succ t ih =>
    intro M
    have hS := hasSum_thF_two hν (2 * t + c) M
    rw [show 2 * t + c + 2 = 2 * (t + 1) + c by ring] at hS
    rw [← hS.tsum_eq, thD_succ]
    refine tsum_of_norm_bounded (thD_bounds c t M).2.2.hasSum (fun n => ?_)
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_ex, mul_one]
    have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [h2]
    have e1 := ih (M + n + 2)
    have e2 := norm_freeThree_le (2 * t + c) M n
    have e3 := norm_nonneg (thF ν (2 * t + c) (M + n + 2))
    have e4 := thW_nonneg (2 * t + c) M n
    have hA : (1 / 2 : ℝ) ^ (n + 2) * ‖thF ν (2 * t + c) (M + n + 2)‖ ≤
        (1 / 2 : ℝ) ^ (n + 2) * thD c t (M + n + 2) :=
      mul_le_mul_of_nonneg_left e1 (by positivity)
    have hB := mul_le_mul hA e2 (norm_nonneg _)
      (mul_nonneg (by positivity) (thD_bounds c t (M + n + 2)).1)
    calc (1 / 2 : ℝ) ^ (n + 2) * ‖thF ν (2 * t + c) (M + n + 2)‖ *
          ‖∑ k ∈ range (n + 1), ex ((3 : ℝ) ^ (2 * t + c + 1) / 2 ^ (M + k + 1))‖
        ≤ (1 / 2 : ℝ) ^ (n + 2) * thD c t (M + n + 2) * thW (2 * t + c) M n := hB
      _ = (1 / 2 : ℝ) ^ (n + 2) * thW (2 * t + c) M n * thD c t (M + n + 2) := by ring

/-! ## The open nodes and their edges -/

/-- **Node: the `3^N` cosine walk is null.**  `thD c t 1 → 0` for both parities.  Proved (lap 7):
`threeWalkNull_of_summable threeWalkSummable` (`FourierThreeBudget`).

Numerics: `thD 1 t 1` falls from `0.854` (`t = 1`) to `0.023`
(`t = 43`), roughly `0.95` per pair step, with no plateau (`three_axis_majorant_probe.py`).
Mechanism (paper, not in Lean): along the walk the phase `z = 3^N/2^q` is an exact real divided
by `9·2^b` per step; a black point `z = m + δ` (`|δ| ≤ ε`) stays black only if `9·2^b ∣ m`
(for `9·2^b < 1/(2ε)`), so black runs are bounded by `v₃(m)/2`, and `9^L ∣ m` forces
`9^L ≤ |3^N mod± 2^q| < ε 2^q`, a run of `≥ 3.17 L` equal binary digits in `3^{N-2L}`.
What it would give: `ν̂(3^y/2) → 0` (`tendsto_nuHat_three_pow_half_of_threeWalkNull`), the one
fact the drift law takes from Li–Sahlsten. -/
def ThreeWalkNull : Prop :=
  ∀ c : ℕ, c < 2 → Tendsto (fun t : ℕ => thD c t 1) atTop (𝓝 0)

/-- **Node: the `3^N` cosine walk is summable.**  Proved (lap 7): `threeWalkSummable`
(`FourierThreeBudget`, via the budget walk `budgetDecay` and path reversal `thD_le_tsum_budH`).
Before the proof: the same numerics (the decay
looks geometric).  What it would give: `Σ_y ‖ν̂(3^y/2)‖ < ∞`, hence the second conjunct of
`AxisSummable`. -/
def ThreeWalkSummable : Prop :=
  ∀ c : ℕ, c < 2 → Summable (fun t : ℕ => thD c t 1)

theorem threeWalkNull_of_summable (h : ThreeWalkSummable) : ThreeWalkNull :=
  fun c hc => (h c hc).tendsto_atTop_zero

theorem norm_nuHat_three_pow_half_le {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) (y : ℕ) :
    ‖nuHat ν ((3 : ℝ) ^ y / 2)‖ ≤ thD 0 (y / 2) 1 + thD 1 (y / 2) 1 := by
  have hy : y = 2 * (y / 2) + y % 2 := (Nat.div_add_mod y 2).symm
  have h := norm_thF_le_thD hν (y % 2) (y / 2) 1
  rw [← hy] at h
  have h' : ‖nuHat ν ((3 : ℝ) ^ y / 2)‖ ≤ thD (y % 2) (y / 2) 1 := by
    simpa [thF] using h
  have h0 := (thD_bounds 0 (y / 2) 1).1
  have h1 := (thD_bounds 1 (y / 2) 1).1
  rcases Nat.mod_two_eq_zero_or_one y with hm | hm
  · rw [hm] at h'; linarith
  · rw [hm] at h'; linarith

/-- **Edge: a null `3^N` walk gives `ν̂(3^y/2) → 0`** (the Li–Sahlsten input of the drift law). -/
theorem tendsto_nuHat_three_pow_half_of_threeWalkNull (h : ThreeWalkNull) {ν : Measure ℝ}
    (hν : IsTwoMapMeasure ν) :
    Tendsto (fun y : ℕ => nuHat ν ((3 : ℝ) ^ y / 2)) atTop (𝓝 0) := by
  have hd : Tendsto (fun y : ℕ => y / 2) atTop atTop := Nat.tendsto_div_const_atTop (by norm_num)
  have hsum : Tendsto (fun y : ℕ => thD 0 (y / 2) 1 + thD 1 (y / 2) 1) atTop (𝓝 0) := by
    simpa using ((h 0 (by norm_num)).comp hd).add ((h 1 (by norm_num)).comp hd)
  exact squeeze_zero_norm (norm_nuHat_three_pow_half_le hν) hsum

/-- **Edge: a summable `3^N` walk gives `Σ_y ‖ν̂(3^y/2)‖ < ∞`.** -/
theorem summable_nuHat_three_pow_half_of_threeWalkSummable (h : ThreeWalkSummable)
    {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) :
    Summable (fun y : ℕ => ‖nuHat ν ((3 : ℝ) ^ y / 2)‖) := by
  have hg : Summable (fun t : ℕ => thD 0 t 1 + thD 1 t 1) := (h 0 (by norm_num)).add (h 1 (by norm_num))
  have hf : Summable (fun y : ℕ => thD 0 (y / 2) 1 + thD 1 (y / 2) 1) := by
    refine Summable.even_add_odd ?_ ?_
    · refine hg.congr (fun k => ?_)
      simp only [show 2 * k / 2 = k by omega]
    · refine hg.congr (fun k => ?_)
      simp only [show (2 * k + 1) / 2 = k by omega]
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_nuHat_three_pow_half_le hν) hf

end NormalNumbers.ConjecturePoolCollatzFourier
