/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.FourierTwist
import NormalNumbers.CantorLiouvilleAll
-- v4.36 port: the v4.33.1 padicValNat-valued lemma statements
import NormalNumbers.PadicValNatBridge

/-!
# Base-2 normality of almost every Collatz mirror without Hochman–Shmerkin (statements)

Lane G, deep reflection lap 9.
`MirrorNormal.ae_isNormal_mirrorMeasure` cites `HochmanShmerkinTwoMap` for every base.  In base 2
the lane's own Fourier decay should suffice, through the Davenport–Erdős–LeVeque criterion
`CantorLiouvilleAll.ae_isNormal_of_secondMoment`:

* the twisted chain has `c`-free constants (`cosWalkDecay_of_steps` returns `(4C, 2)` with `C`
  from `cosF_decay_of_steps`; the level majorant of `levelMassSummable_of_dualPairDecay` depends
  only on `(C, A)`), so the twisted mass is bounded uniformly in the unit twist
  (`exists_uniform_twist_mass`);
* the second moment of `Σ_{k<N} e(h 2^k hMap x)` is `Σ_{a,b<N}` of terms bounded by
  `‖ν̂(h (2^a - 2^b)/3)‖`; with `h(2^d - 1) = ±3^s c`, `3 ∤ c`, the lift of `FourierTwist` gives
  `Σ_b ≤ 3M` (`s = 0`) or `≤ 2(s-1) + M` (`s ≥ 1`), and LTE gives
  `s ≤ v_3(h) + 1 + v_3(d)`; with `v_3(d)² ≤ d` the second moment is `O(N^{3/2})`
  (`secondMoment_hMap_le_gap`), and DEL runs along `n_j = (j+1)^4`.

Status (lap 10): all four frozen statements proved; `ae_isNormal_two_mirror_uncond` uses no cited
hypothesis.
-/

namespace NormalNumbers.ConjecturePoolCollatzFourier

open MeasureTheory Finset Filter Topology
open NormalNumbers.CollatzMirror

/-- The cosine walk decays like `t^{-2}` with one constant for every unit twist. -/
theorem exists_uniform_cosW : ∃ C : ℝ, 0 ≤ C ∧ ∀ c : ℕ, ¬ 3 ∣ c → ∀ t m : ℕ,
    cosW c t m ≤ C / ((max t 1 : ℕ) : ℝ) ^ 2 := by
  obtain ⟨C, hC, hdec⟩ := cosF_decay_of_steps shallowStep (deepStep_of_deepDecay deepDecay)
  exact ⟨C, hC, fun c hc t m => by
    rw [cosW_eq_cosF]; exact hdec t _ (adm_cosW_phase hc t m)⟩

/-- `1/max(⌊k/2⌋,1)^2 ≤ 16/(k+1)^2`. -/
theorem inv_max_half_sq_le (k : ℕ) :
    1 / ((max (k / 2) 1 : ℕ) : ℝ) ^ 2 ≤ 16 * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by
  have h1 : (1 : ℝ) ≤ ((max (k / 2) 1 : ℕ) : ℝ) := by exact_mod_cast le_max_right _ _
  have h2 : ((k + 1 : ℕ) : ℝ) ≤ 4 * ((max (k / 2) 1 : ℕ) : ℝ) := by
    have : k + 1 ≤ 4 * max (k / 2) 1 := by omega
    exact_mod_cast this
  have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  nlinarith

/-- The uniform level majorant. -/
noncomputable def unifLevel (C : ℝ) (k : ℕ) : ℝ := 2 * (C / ((max (k / 2) 1 : ℕ) : ℝ) ^ 2)

theorem summable_unifLevel (C : ℝ) : Summable (unifLevel C) := by
  have hp : Summable (fun k : ℕ => 1 / ((k + 1 : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  have hq : Summable (fun k : ℕ => 1 / ((max (k / 2) 1 : ℕ) : ℝ) ^ 2) :=
    Summable.of_nonneg_of_le (fun k => by positivity) inv_max_half_sq_le (hp.mul_left 16)
  refine (hq.mul_left (2 * C)).congr fun k => ?_
  unfold unifLevel
  ring

/-- **Uniform twisted mass.**  One bound for the measure-free mass of every unit twist.
Proved: `cosF_decay_of_steps` takes no twist, so the cosine walk, the pairing majorant and the
level masses are bounded with `c`-free constants. -/
theorem exists_uniform_twist_mass : ∃ M : ℝ, ∀ c : ℕ, ¬ 3 ∣ c → ∀ N : ℕ,
    ∑ x ∈ range N, ∑ k ∈ range (x + 1), ‖pathC c x 0 k‖ ≤ M := by
  obtain ⟨C, hC, hW⟩ := exists_uniform_cosW
  have hL0 : ∀ k, 0 ≤ unifLevel C k := fun k => by unfold unifLevel; positivity
  refine ⟨∑' k, unifLevel C k, fun c hc N => ?_⟩
  have hlev : ∀ k N : ℕ, ∑ x ∈ range N, ‖pathC c x 0 k‖ ≤ unifLevel C k := fun k N =>
    sum_norm_pathC_le_of_pairW_le (s := k / 2) (by omega)
      (fun m => (pairW_le_cosW c (k / 2) m).trans (hW c hc (k / 2) m)) N
  calc ∑ x ∈ range N, ∑ k ∈ range (x + 1), ‖pathC c x 0 k‖
      ≤ ∑ x ∈ range N, ∑ k ∈ range N, ‖pathC c x 0 k‖ := by
        refine sum_le_sum fun x hx => ?_
        refine sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => norm_nonneg _
        intro k hk
        simp only [mem_range] at hx hk ⊢
        omega
    _ = ∑ k ∈ range N, ∑ x ∈ range N, ‖pathC c x 0 k‖ := sum_comm
    _ ≤ ∑ k ∈ range N, unifLevel C k := sum_le_sum fun k _ => hlev k N
    _ ≤ ∑' k, unifLevel C k := (summable_unifLevel C).sum_le_tsum _ fun k _ => hL0 k

/-- **Uniform twisted axis sums.**  `Σ_x ‖ν̂(c 2^x)‖ ≤ M` for every unit twist `c`. -/
theorem exists_uniform_sum_nuHat_twist : ∃ M : ℝ, ∀ ν : Measure ℝ, IsTwoMapMeasure ν →
    ∀ c : ℕ, ¬ 3 ∣ c → ∀ N : ℕ, ∑ x ∈ range N, ‖nuHat ν ((c : ℝ) * 2 ^ x)‖ ≤ M := by
  obtain ⟨M, hM⟩ := exists_uniform_twist_mass
  exact ⟨M, fun ν hν c hc N =>
    (sum_le_sum fun x _ => norm_nuHat_twist_le hν c x).trans (hM c hc N)⟩

/-- The partial-sum `3`-adic lift: `Σ_{x<N} ‖ν̂(c 3^{s+1} 2^x)‖ ≤ 2 + Σ_{x<N} ‖ν̂(c 3^s 2^x)‖`. -/
theorem sum_nuHat_three_pow_succ_le {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) (c s N : ℕ) :
    ∑ x ∈ range N, ‖nuHat ν ((c : ℝ) * 3 ^ (s + 1) * 2 ^ x)‖ ≤
      2 + ∑ x ∈ range N, ‖nuHat ν ((c : ℝ) * 3 ^ s * 2 ^ x)‖ := by
  set a : ℕ → ℝ := fun x => ‖nuHat ν ((c : ℝ) * 3 ^ (s + 1) * 2 ^ x)‖ with ha
  set b : ℕ → ℝ := fun x => ‖nuHat ν ((c : ℝ) * 3 ^ s * 2 ^ x)‖ with hb
  have ha0 : ∀ x, 0 ≤ a x := fun x => norm_nonneg _
  have hb0 : ∀ x, 0 ≤ b x := fun x => norm_nonneg _
  have hab : ∀ x, a (x + 1) ≤ a x / 2 + b x / 2 := fun x => by
    have h := norm_nuHat_le_half hν ((c : ℝ) * 3 ^ (s + 1) * 2 ^ (x + 1))
    have e1 : (c : ℝ) * 3 ^ (s + 1) * 2 ^ (x + 1) / 2 = (c : ℝ) * 3 ^ (s + 1) * 2 ^ x := by
      rw [pow_succ (2 : ℝ) x]; ring
    have e2 : (c : ℝ) * 3 ^ (s + 1) * 2 ^ (x + 1) / 6 = (c : ℝ) * 3 ^ s * 2 ^ x := by
      rw [pow_succ (2 : ℝ) x, pow_succ (3 : ℝ) s]; ring
    rw [e1, e2] at h
    exact h
  change ∑ x ∈ range N, a x ≤ 2 + ∑ x ∈ range N, b x
  rcases N with _ | n
  · simp
  · have ha1 : a 0 ≤ 1 := norm_nuHat_le_one hν _
    have hstep : ∑ x ∈ range (n + 1), a x ≤
        a 0 + (∑ x ∈ range n, a x) / 2 + (∑ x ∈ range n, b x) / 2 := by
      rw [Finset.sum_range_succ']
      have : ∑ x ∈ range n, a (x + 1) ≤ ∑ x ∈ range n, (a x / 2 + b x / 2) :=
        sum_le_sum fun x _ => hab x
      rw [sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div] at this
      linarith
    have hma : ∑ x ∈ range n, a x ≤ ∑ x ∈ range (n + 1), a x := by
      rw [Finset.sum_range_succ]; linarith [ha0 n]
    have hmb : ∑ x ∈ range n, b x ≤ ∑ x ∈ range (n + 1), b x := by
      rw [Finset.sum_range_succ]; linarith [hb0 n]
    linarith

/-- The uniform lift: `Σ_{x<N} ‖ν̂(c 3^s 2^x)‖ ≤ 2s + M`. -/
theorem sum_nuHat_three_pow_le {M : ℝ} {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) {c : ℕ}
    (hM : ∀ N : ℕ, ∑ x ∈ range N, ‖nuHat ν ((c : ℝ) * 2 ^ x)‖ ≤ M) (s N : ℕ) :
    ∑ x ∈ range N, ‖nuHat ν ((c : ℝ) * 3 ^ s * 2 ^ x)‖ ≤ 2 * s + M := by
  induction s with
  | zero => simpa using hM N
  | succ s ih =>
    refine (sum_nuHat_three_pow_succ_le hν c s N).trans ?_
    push_cast
    linarith

/-- The `1/3` row: `Σ_{x<N} ‖ν̂(c 2^x/3)‖ ≤ 3M`. -/
theorem sum_nuHat_div_three_le {M : ℝ} {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) {c : ℕ}
    (hM : ∀ N : ℕ, ∑ x ∈ range N, ‖nuHat ν ((c : ℝ) * 2 ^ x)‖ ≤ M) (N : ℕ) :
    ∑ x ∈ range N, ‖nuHat ν ((c : ℝ) * 2 ^ x / 3)‖ ≤ 3 * M := by
  have h1 : ∑ x ∈ range N, ‖nuHat ν ((c : ℝ) * 2 ^ (x + 1))‖ ≤ M := by
    refine le_trans ?_ (hM (N + 1))
    rw [Finset.sum_range_succ']
    linarith [norm_nonneg (nuHat ν ((c : ℝ) * 2 ^ 0))]
  calc ∑ x ∈ range N, ‖nuHat ν ((c : ℝ) * 2 ^ x / 3)‖
      ≤ ∑ x ∈ range N, (2 * ‖nuHat ν ((c : ℝ) * 2 ^ (x + 1))‖ + ‖nuHat ν ((c : ℝ) * 2 ^ x)‖) := by
        refine sum_le_sum fun x _ => ?_
        have h := norm_nuHat_sixth_le hν ((c : ℝ) * 2 ^ (x + 1))
        have e1 : (c : ℝ) * 2 ^ (x + 1) / 6 = (c : ℝ) * 2 ^ x / 3 := by rw [pow_succ]; ring
        have e2 : (c : ℝ) * 2 ^ (x + 1) / 2 = (c : ℝ) * 2 ^ x := by rw [pow_succ]; ring
        rw [e1, e2] at h
        exact h
    _ = 2 * ∑ x ∈ range N, ‖nuHat ν ((c : ℝ) * 2 ^ (x + 1))‖ +
          ∑ x ∈ range N, ‖nuHat ν ((c : ℝ) * 2 ^ x)‖ := by
        rw [sum_add_distrib, mul_sum]
    _ ≤ 2 * M + M := by linarith [hM N]
    _ = 3 * M := by ring

/-- **Integer frequencies over `3`.**  For every integer `K ≠ 0`,
`Σ_{x<N} ‖ν̂(K 2^x/3)‖ ≤ 3M + 2 v_3(K)`, with `M` the uniform twisted axis bound. -/
theorem exists_uniform_sum_nuHat_int_div_three : ∃ M : ℝ, 0 ≤ M ∧ ∀ ν : Measure ℝ,
    IsTwoMapMeasure ν → ∀ K : ℤ, K ≠ 0 → ∀ N : ℕ,
      ∑ x ∈ range N, ‖nuHat ν ((K : ℝ) * 2 ^ x / 3)‖ ≤ 3 * M + 2 * padicValNat 3 K.natAbs := by
  obtain ⟨M0, hM⟩ := exists_uniform_sum_nuHat_twist
  refine ⟨max M0 0, le_max_right _ _, fun ν hν K hK N => ?_⟩
  have hn : K.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hK
  obtain ⟨s, c, hc, hKc⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn 3 (by norm_num)
  have hc0 : c ≠ 0 := by rintro rfl; exact hc (dvd_zero 3)
  have hv : padicValNat 3 K.natAbs = s := by
    rw [hKc, padicValNat.mul (pow_ne_zero _ (by norm_num)) hc0, padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd hc, add_zero]
  have hMc : ∀ N : ℕ, ∑ x ∈ range N, ‖nuHat ν ((c : ℝ) * 2 ^ x)‖ ≤ max M0 0 :=
    fun N => (hM ν hν c hc N).trans (le_max_left _ _)
  have habs : ∀ x : ℕ, ‖nuHat ν ((K : ℝ) * 2 ^ x / 3)‖
      = ‖nuHat ν (((3 : ℝ) ^ s * c) * 2 ^ x / 3)‖ := by
    intro x
    have hKR : (K : ℝ) = (3 : ℝ) ^ s * c ∨ (K : ℝ) = -((3 : ℝ) ^ s * c) := by
      rcases Int.natAbs_eq K with h | h
      · left; rw [h, hKc]; push_cast; ring
      · right; rw [h, hKc]; push_cast; ring
    rcases hKR with h | h
    · rw [h]
    · rw [h, show -((3 : ℝ) ^ s * c) * 2 ^ x / 3 = -(((3 : ℝ) ^ s * c) * 2 ^ x / 3) by ring,
        norm_nuHat_neg]
  simp_rw [habs, hv]
  have hM00 : (0 : ℝ) ≤ max M0 0 := le_max_right _ _
  rcases s with _ | s
  · have := sum_nuHat_div_three_le hν hMc N
    simp only [pow_zero, one_mul, CharP.cast_eq_zero, mul_zero, add_zero]
    exact this
  · have := sum_nuHat_three_pow_le hν hMc s N
    have e : ∀ x : ℕ, ((3 : ℝ) ^ (s + 1) * c) * 2 ^ x / 3 = (c : ℝ) * 3 ^ s * 2 ^ x := fun x => by
      rw [pow_succ]; ring
    simp_rw [e]
    push_cast
    linarith

end NormalNumbers.ConjecturePoolCollatzFourier

namespace NormalNumbers.CollatzMirror

open MeasureTheory Filter Topology

open NormalNumbers.DecayAeNormal in
/-- The character integral of `hMap` under `ν` is a value of `ν̂`. -/
theorem norm_integral_ee_hMap {ν : Measure ℝ} (ξ : ℝ) :
    ‖∫ x, ee (ξ * hMap x) ∂ν‖ = ‖nuHat ν (ξ / 3)‖ := by
  have hfactor : (fun x : ℝ => ee (ξ * hMap x)) = fun x : ℝ =>
      Complex.exp (2 * Real.pi * Complex.I * ((ξ / 3 : ℝ) : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((ξ / 3 : ℝ) : ℂ) * x) := by
    funext x
    unfold ee hMap
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hfactor, MeasureTheory.integral_const_mul, norm_mul]
  have hphase : ‖Complex.exp (2 * Real.pi * Complex.I * ((ξ / 3 : ℝ) : ℂ))‖ = 1 := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * ((ξ / 3 : ℝ) : ℂ) =
      ((2 * Real.pi * (ξ / 3)) : ℝ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [hphase, one_mul]
  rfl

open NormalNumbers.DecayAeNormal in
/-- **The second moment, expanded.**  `∫ ‖Σ_{k<N} e(h 2^k hMap x)‖² dν ≤ Σ_{n,m<N} ‖ν̂(h(2^n-2^m)/3)‖`. -/
theorem secondMoment_hMap_le {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) (h : ℤ) (N : ℕ) :
    ∫ x, ‖∑ k ∈ Finset.range N, ee (h * (2 : ℝ) ^ k * hMap x)‖ ^ 2 ∂ν ≤
      ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
        ‖nuHat ν ((h : ℝ) * ((2 : ℝ) ^ n - 2 ^ m) / 3)‖ := by
  have : IsProbabilityMeasure ν := hν.1
  have hG : Measurable hMap := by unfold hMap; fun_prop
  have hint : ∀ ξ : ℝ, Integrable (fun x => ee (ξ * hMap x)) ν := fun ξ =>
    Integrable.of_bound ((measurable_ee.comp (hG.const_mul ξ)).aestronglyMeasurable) 1
      (Eventually.of_forall fun x => (norm_ee _).le)
  have hexp : ∀ x, ((‖∑ k ∈ Finset.range N, ee (h * (2 : ℝ) ^ k * hMap x)‖ ^ 2 : ℝ) : ℂ) =
      ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
        ee ((h * ((2 : ℝ) ^ n - 2 ^ m)) * hMap x) := by
    intro x
    rw [sq_norm_sum_ee (fun k => h * (2 : ℝ) ^ k * hMap x)]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
    congr 1; ring
  have hI : ((∫ x, ‖∑ k ∈ Finset.range N, ee (h * (2 : ℝ) ^ k * hMap x)‖ ^ 2 ∂ν : ℝ) : ℂ) =
      ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
        ∫ x, ee ((h * ((2 : ℝ) ^ n - 2 ^ m)) * hMap x) ∂ν := by
    rw [← integral_complex_ofReal]
    simp_rw [hexp]
    rw [integral_finsetSum _ fun n _ => integrable_finsetSum _ fun m _ => hint _]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [integral_finsetSum _ fun m _ => hint _]
  have := congrArg Complex.re hI
  rw [Complex.ofReal_re] at this
  rw [this]
  refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  refine Finset.sum_le_sum fun n _ => (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun m _ => le_of_eq ?_
  rw [norm_integral_ee_hMap]

/-- Reindexing a symmetric double sum by the gap: off-diagonal pairs `(m + d + 1, m)`. -/
theorem sum_sum_symm_le (f : ℕ → ℕ → ℝ) (hf0 : ∀ n m, 0 ≤ f n m)
    (hsymm : ∀ n m, f n m = f m n) (hdiag : ∀ n, f n n ≤ 1) (N : ℕ) :
    ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N, f n m ≤
      N + 2 * ∑ d ∈ Finset.range N, ∑ m ∈ Finset.range N, f (m + 1 + d) m := by
  have hsplit : ∀ n m, f n m = (if m < n then f n m else 0) + (if n < m then f n m else 0) +
      (if n = m then f n m else 0) := by
    intro n m
    rcases lt_trichotomy m n with h | h | h
    · simp [h, h.ne', not_lt.mpr h.le]
    · subst h; simp
    · simp [h, h.ne, not_lt.mpr h.le]
  have hdg : ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N, (if n = m then f n m else 0) ≤ N := by
    simp only [Finset.sum_ite_eq, Finset.mem_range]
    calc ∑ n ∈ Finset.range N, (if n < N then f n n else 0)
        ≤ ∑ n ∈ Finset.range N, (1 : ℝ) := Finset.sum_le_sum fun n hn => by
          rw [if_pos (Finset.mem_range.mp hn)]; exact hdiag n
      _ = N := by simp
  have hlow : ∀ m, ∑ n ∈ Finset.range N, (if m < n then f n m else 0) ≤
      ∑ d ∈ Finset.range N, f (m + 1 + d) m := by
    intro m
    have hsub : ∑ n ∈ Finset.range N, (if m < n then f n m else 0) ≤
        ∑ n ∈ Finset.range (m + 1 + N), (if m < n then f n m else 0) :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => by simp only [Finset.mem_range] at hx ⊢; omega)
        fun n _ _ => by split_ifs <;> simp [hf0]
    refine hsub.trans (le_of_eq ?_)
    rw [Finset.sum_range_add]
    have h0 : ∑ n ∈ Finset.range (m + 1), (if m < n then f n m else 0) = 0 :=
      Finset.sum_eq_zero fun n hn => by
        rw [if_neg (by simp only [Finset.mem_range] at hn; omega)]
    rw [h0, zero_add]
    exact Finset.sum_congr rfl fun d _ => by rw [if_pos (by omega)]
  have hA : ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N, (if m < n then f n m else 0) ≤
      ∑ d ∈ Finset.range N, ∑ m ∈ Finset.range N, f (m + 1 + d) m := by
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.range N) (t := Finset.range N)
      (f := fun d m => f (m + 1 + d) m)]
    exact Finset.sum_le_sum fun m _ => hlow m
  have hB : ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N, (if n < m then f n m else 0) =
      ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N, (if m < n then f n m else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
    rw [hsymm]
  calc ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N, f n m
      = ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N, (if m < n then f n m else 0) +
        ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N, (if n < m then f n m else 0) +
        ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N, (if n = m then f n m else 0) := by
          simp only [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => hsplit n m
    _ ≤ _ := by rw [hB]; linarith

/-- `v² ≤ 3^v`. -/
theorem sq_le_three_pow : ∀ v : ℕ, v * v ≤ 3 ^ v
  | 0 => by norm_num
  | v + 1 => by
    have ih := sq_le_three_pow v
    have hv : v < 3 ^ v := Nat.lt_pow_self (by norm_num)
    rw [pow_succ]
    nlinarith

/-- `v_3(d)² ≤ d` for `d ≥ 1`. -/
theorem padicValNat_three_sq_le {d : ℕ} (hd : d ≠ 0) :
    padicValNat 3 d * padicValNat 3 d ≤ d :=
  (sq_le_three_pow _).trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hd) pow_padicValNat_dvd)

/-- The gap frequency: `h(2^{m+1+d} - 2^m) = h(2^{d+1} - 1) 2^m`, an integer frequency. -/
theorem gap_freq (h : ℤ) (m d : ℕ) :
    (h : ℝ) * ((2 : ℝ) ^ (m + 1 + d) - 2 ^ m) / 3 =
      (((h * ((2 ^ (d + 1) - 1 : ℕ) : ℤ)) : ℤ) : ℝ) * 2 ^ m / 3 := by
  have h1 : 1 ≤ 2 ^ (d + 1) := Nat.one_le_two_pow
  push_cast [h1]
  rw [show m + 1 + d = m + (d + 1) by ring, pow_add]
  ring

open NormalNumbers.DecayAeNormal in
/-- **The second moment is `O(N(1 + max v_3))`.**  With `M` the uniform twisted bound and
`e = v_3(h)`, every gap `d + 1 ≤ N` contributes at most `3M + 2(e + T + v_3(d + 1))`
(`T = v_3(2^2 - 1)`, LTE). -/
theorem secondMoment_hMap_le_gap : ∃ M : ℝ, 0 ≤ M ∧ ∀ ν : Measure ℝ, IsTwoMapMeasure ν →
    ∀ h : ℤ, h ≠ 0 → ∀ N V : ℕ, (∀ d, d < N → padicValNat 3 (d + 1) ≤ V) →
      ∫ x, ‖∑ k ∈ Finset.range N, ee (h * (2 : ℝ) ^ k * hMap x)‖ ^ 2 ∂ν ≤
        N + 2 * (N * (3 * M + 2 * (padicValNat 3 h.natAbs +
          NormalNumbers.CantorLiouvilleAll.tb 2 + V))) := by
  obtain ⟨M, hM0, hM⟩ := NormalNumbers.ConjecturePoolCollatzFourier.exists_uniform_sum_nuHat_int_div_three
  refine ⟨M, hM0, fun ν hν h hh N V hV => ?_⟩
  refine (secondMoment_hMap_le hν h N).trans ?_
  set f : ℕ → ℕ → ℝ := fun n m => ‖nuHat ν ((h : ℝ) * ((2 : ℝ) ^ n - 2 ^ m) / 3)‖ with hfdef
  have hsymm : ∀ n m, f n m = f m n := fun n m => by
    simp only [hfdef]
    rw [← NormalNumbers.ConjecturePoolCollatzFourier.norm_nuHat_neg]
    congr 2
    ring
  have hdiag : ∀ n, f n n ≤ 1 := fun n => by
    simp only [hfdef, sub_self, mul_zero, zero_div]
    exact NormalNumbers.ConjecturePoolCollatzFourier.norm_nuHat_le_one hν _
  refine (sum_sum_symm_le f (fun _ _ => norm_nonneg _) hsymm hdiag N).trans ?_
  gcongr
  calc ∑ d ∈ Finset.range N, ∑ m ∈ Finset.range N, f (m + 1 + d) m
      ≤ ∑ d ∈ Finset.range N, (3 * M + 2 * (padicValNat 3 h.natAbs +
          NormalNumbers.CantorLiouvilleAll.tb 2 + V : ℕ)) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hK : h * ((2 ^ (d + 1) - 1 : ℕ) : ℤ) ≠ 0 := by
          refine mul_ne_zero hh ?_
          have : 2 ≤ 2 ^ (d + 1) := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          exact_mod_cast (by omega : 2 ^ (d + 1) - 1 ≠ 0)
        have hs := hM ν hν _ hK N
        simp only [hfdef, gap_freq]
        refine hs.trans ?_
        gcongr
        have hne : 2 ^ (d + 1) - 1 ≠ 0 := by
          have : 2 ≤ 2 ^ (d + 1) := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        rw [Int.natAbs_mul, Int.natAbs_natCast,
          padicValNat.mul (Int.natAbs_ne_zero.mpr hh) hne]
        have hlte := NormalNumbers.CantorLiouvilleAll.padicValNat_pow_sub_one_le (b := 2)
          le_rfl (by norm_num) (d := d + 1) (by omega)
        have := hV d (Finset.mem_range.mp hd)
        omega
    _ = N * (3 * M + 2 * (padicValNat 3 h.natAbs +
          NormalNumbers.CantorLiouvilleAll.tb 2 + V)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

/-- **Base-2 normality of almost every point `hMap x`, `x ∼ ν`, with no cited input.**
Proved: DEL (`ae_isNormal_of_secondMoment`) along `n_j = (j+1)^4` with the second-moment bound
`secondMoment_hMap_le_gap` and `v_3(d) ≤ (j+1)^2` for `d ≤ (j+1)^4` (from `v_3(d)^2 ≤ d`). -/
theorem ae_isNormal_two_hMap_uncond {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) :
    ∀ᵐ x ∂ν, IsNormal 2 (hMap x) := by
  have : IsProbabilityMeasure ν := hν.1
  have hG : Measurable hMap := by unfold hMap; fun_prop
  obtain ⟨M, hM0, hSM⟩ := secondMoment_hMap_le_gap
  set n : ℕ → ℕ := fun j => (j + 1) ^ 4 with hn
  have hmono : StrictMono n := fun a b hab => by
    simp only [hn]
    exact Nat.pow_lt_pow_left (by omega) (by norm_num)
  have hratio : Tendsto (fun j => (n (j + 1) : ℝ) / n j) atTop (𝓝 1) := by
    have h1 : Tendsto (fun j : ℕ => (1 + 1 / ((j : ℝ) + 1)) ^ 4) atTop (𝓝 ((1 + 0) ^ 4)) :=
      ((tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat).pow 4)
    rw [show ((1 : ℝ) + 0) ^ 4 = 1 by norm_num] at h1
    refine h1.congr fun j => ?_
    simp only [hn]
    push_cast
    have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    field_simp
  refine NormalNumbers.CantorLiouvilleAll.ae_isNormal_of_secondMoment ν (b := 2) le_rfl hMap hG n
    hmono hratio ?_
  intro h hh
  set e : ℕ := padicValNat 3 h.natAbs
  set T : ℕ := NormalNumbers.CantorLiouvilleAll.tb 2
  set A : ℝ := 1 + 6 * M + 4 * e + 4 * T with hA
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hp : Summable (fun j : ℕ => 1 / ((j : ℝ) + 1) ^ 2) :=
    ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).congr
      fun j => by push_cast; ring
  refine (hp.mul_left (A + 4)).of_nonneg_of_le
    (fun j => div_nonneg (integral_nonneg fun ω => by positivity) (by positivity)) (fun j => ?_)
  simp only [Nat.cast_ofNat]
  have hV : ∀ d, d < n j → padicValNat 3 (d + 1) ≤ (j + 1) ^ 2 := by
    intro d hd
    have h1 := padicValNat_three_sq_le (d := d + 1) (by omega)
    have h2 : padicValNat 3 (d + 1) * padicValNat 3 (d + 1) ≤ (j + 1) ^ 2 * (j + 1) ^ 2 := by
      have : (j + 1) ^ 2 * (j + 1) ^ 2 = (j + 1) ^ 4 := by ring
      simp only [hn] at hd
      omega
    exact Nat.mul_self_le_mul_self_iff.mp h2
  have hb := hSM ν hν h hh (n j) ((j + 1) ^ 2) hV
  set r : ℝ := (j : ℝ) + 1 with hr
  have hr1 : 1 ≤ r := by rw [hr]; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hnj : ((n j : ℕ) : ℝ) = r ^ 4 := by simp only [hn, hr]; push_cast; ring
  have hVj : (((j + 1) ^ 2 : ℕ) : ℝ) = r ^ 2 := by rw [hr]; push_cast; ring
  rw [hnj] at hb ⊢
  rw [hVj] at hb
  rw [div_le_iff₀ (by positivity)]
  have hr4 : r ^ 4 ≤ r ^ 6 := pow_le_pow_right₀ hr1 (by norm_num)
  have hkey : r ^ 4 + 2 * (r ^ 4 * (3 * M + 2 * ((e : ℝ) + T + r ^ 2))) = A * r ^ 4 + 4 * r ^ 6 := by
    rw [hA]; ring
  calc _ ≤ _ := hb
    _ = A * r ^ 4 + 4 * r ^ 6 := hkey
    _ ≤ A * r ^ 6 + 4 * r ^ 6 := by gcongr
    _ = (A + 4) * (1 / r ^ 2) * (r ^ 4) ^ 2 := by
        field_simp

/-- **Almost every Collatz mirror is normal in base 2**, with no cited input.  The base-2 case of
the FROZEN `ae_isNormal_mirrorMeasure` without `HochmanShmerkinTwoMap`.  Proved (lap 10). -/
@[blueprint (title := "Collatz mirror: almost every mirror is normal in base 2, with no cited input")]
theorem ae_isNormal_two_mirror_uncond {μ : Measure ℝ} (hμ : IsMirrorMeasure μ) :
    ∀ᵐ x ∂μ, IsNormal 2 x := by
  obtain ⟨ν, hν, rfl⟩ := hμ
  let hInv : ℝ → ℝ := fun y => 3 * y - 1
  have hhMeas : Measurable hMap := by
    unfold hMap
    fun_prop
  have hInvMeas : Measurable hInv := by
    dsimp [hInv]
    fun_prop
  have hmapInv : (ν.map hMap).map hInv = ν := by
    rw [Measure.map_map hInvMeas hhMeas]
    convert Measure.map_id
    funext x
    dsimp [hInv, Function.comp_def]
    unfold hMap
    ring
  have hn : ∀ᵐ x ∂ν, IsNormal 2 (hMap x) := ae_isNormal_two_hMap_uncond hν
  have hn' : ∀ᵐ x ∂(ν.map hMap).map hInv, IsNormal 2 (hMap x) := by
    rw [hmapInv]
    exact hn
  filter_upwards [ae_of_ae_map hInvMeas.aemeasurable hn'] with x hx
  convert hx using 1
  dsimp [hInv]
  unfold hMap
  ring

end NormalNumbers.CollatzMirror
