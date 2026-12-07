/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.FourierDriftLevel
import Batteries.Tactic.OpenPrivate

/-!
# Twisted axes and the Collatz ensemble without Li–Sahlsten

Lane G, deep reflection lap 9.

`MirrorMeasure.collatz_ensemble_equidist` (random odd `N < 2^K`: the points
`2^t · mirrorNat N mod 1` equidistribute) cites `LiSahlstenTwoMap`, and uses it only for
`ν̂(k·2^t/3) → 0` as `t → ∞`, for each integer `k ≠ 0`.  This module supplies that from the lane's
own chain.

* `nuHat_twist_eq_sum_pathC`: the **true** twisted transform `ν̂(c·2^n/3^j)` expands in the
  measure-free coefficients `pathC c` (`FourierSubset.lean`) against `ν̂(c/3^k)`.  The tail of the
  renewal identity at `c 2^n/3^j` is `2^{-n} ν̂(c/3^j)` (renewal identity at `c/3^j`).  This is not
  `pathG ν c`, which keeps the `c = 1` tail and equals `ν̂` only at `c = 1`.
* `summable_nuHat_twist_two_pow`: `Σ_x ‖ν̂(c·2^x)‖ < ∞` for every `c` with `3 ∤ c`, since the
  chain `deepDecay → CosWalkDecay c → LevelMassSummable c` is generic in `c`.
* `summable_nuHat_twist_three_pow`, `summable_nuHat_twist_div_three`: the 3-adic lift by the
  self-similarity (`‖ν̂(ξ)‖ ≤ ½‖ν̂(ξ/2)‖ + ½‖ν̂(ξ/6)‖`).
* `twoPowTwistNull`: `ν̂(k·2^t/3) → 0` for every integer `k ≠ 0`.
* `collatz_ensemble_equidist_uncond`, `fixedTime_equidist_uncond`: the lane-2 headlines with no
  hypothesis.  The private ensemble machinery of `MirrorMeasure.lean` is reused through
  Batteries' `open private`, so the frozen file is not edited.
-/

namespace NormalNumbers.ConjecturePoolCollatzFourier

open MeasureTheory Finset Filter Topology
open NormalNumbers.CollatzMirror

/-- **The true twisted transform in the measure-free coefficients.**  For `n + j < K`,
`ν̂(c·2^n/3^j) = Σ_{k<K} pathC c n j k · ν̂(c/3^k)`.  Proof: the proofs of `pathG_one` and
`pathG_eq_sum_pathC` merged, with the tail `2^{-n} ν̂(c/3^j)`. -/
theorem nuHat_twist_eq_sum_pathC {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) (c K : ℕ) :
    ∀ n j, n + j < K →
      nuHat ν ((c : ℝ) * 2 ^ n / 3 ^ j)
        = ∑ k ∈ range K, pathC c n j k * nuHat ν ((c : ℝ) / 3 ^ k) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro j hK
    set f : ℕ → ℂ := fun g => (1 / 2 : ℂ) ^ (g + 1) *
      ex ((c : ℝ) * 2 ^ n / 3 ^ j / (3 * 2 ^ (g + 1))) *
        nuHat ν ((c : ℝ) * 2 ^ n / 3 ^ j / (3 * 2 ^ (g + 1))) with hf
    have hS : HasSum f (nuHat ν ((c : ℝ) * 2 ^ n / 3 ^ j)) := hasSum_nuHat_renewal hν _
    rw [← hS.tsum_eq, ← hS.summable.sum_add_tsum_nat_add n]
    have htail : ∑' g, f (g + n) = (1 / 2 : ℂ) ^ n * nuHat ν ((c : ℝ) / 3 ^ j) := by
      have hT := (hasSum_nuHat_renewal hν ((c : ℝ) / 3 ^ j)).mul_left ((1 / 2 : ℂ) ^ n)
      rw [← hT.tsum_eq]
      -- v4.36 port: `congr 1` unfolds the complex arithmetic; name the congruence instead
      refine tsum_congr fun g => ?_
      have key : (c : ℝ) * 2 ^ n / 3 ^ j / (3 * 2 ^ (g + n + 1))
          = (c : ℝ) / 3 ^ j / (3 * 2 ^ (g + 1)) := by
        rw [show g + n + 1 = (g + 1) + n by ring, pow_add]
        field_simp
      simp only [hf]
      rw [key, show g + n + 1 = (g + 1) + n by ring, pow_add]
      ring
    have hhead : ∀ g ∈ range n, f g = ∑ k ∈ range K, ((1 / 2 : ℂ) ^ (g + 1) *
        ex (sitePhase c (n - g - 1) (j + 1)) * pathC c (n - g - 1) (j + 1) k) *
          nuHat ν ((c : ℝ) / 3 ^ k) := by
      intro g hg
      rw [mem_range] at hg
      have key : (c : ℝ) * 2 ^ n / 3 ^ j / (3 * 2 ^ (g + 1))
          = (c : ℝ) * 2 ^ (n - g - 1) / 3 ^ (j + 1) := by
        have hn : (2 : ℝ) ^ n = 2 ^ (n - g - 1) * 2 ^ (g + 1) := by
          rw [← pow_add]; congr 1; omega
        rw [hn, pow_succ (3 : ℝ) j]
        field_simp
      have hph : ex ((c : ℝ) * 2 ^ (n - g - 1) / 3 ^ (j + 1))
          = ex (sitePhase c (n - g - 1) (j + 1)) := by
        rw [← ex_eq_ex_sitePhase]
        push_cast
        rfl
      simp only [hf]
      rw [key, hph, ih (n - g - 1) (by omega) (j + 1) (by omega), Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [Finset.sum_congr rfl hhead, htail, Finset.sum_comm]
    have hC : ∀ k, pathC c n j k = (∑ g : Fin n, (1 / 2 : ℂ) ^ (g.1 + 1) *
        ex (sitePhase c (n - g.1 - 1) (j + 1)) * pathC c (n - g.1 - 1) (j + 1) k)
        + if k = j then (1 / 2 : ℂ) ^ n else 0 := fun k => by rw [pathC]
    simp_rw [hC, add_mul, sum_add_distrib, Finset.sum_mul]
    -- v4.36 port: as above
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun k _ => ?_
      exact (Fin.sum_univ_eq_sum_range (fun g => (1 / 2 : ℂ) ^ (g + 1) *
        ex (sitePhase c (n - g - 1) (j + 1)) * pathC c (n - g - 1) (j + 1) k *
          nuHat ν ((c : ℝ) / 3 ^ k)) n).symm
    · rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb
        simp [hb]
      · intro h
        exact absurd (mem_range.mpr (by omega)) h

/-- `‖ν̂(c·2^x)‖ ≤ Σ_k ‖pathC c x 0 k‖`. -/
theorem norm_nuHat_twist_le {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) (c x : ℕ) :
    ‖nuHat ν ((c : ℝ) * 2 ^ x)‖ ≤ ∑ k ∈ range (x + 1), ‖pathC c x 0 k‖ := by
  have h := nuHat_twist_eq_sum_pathC hν c (x + 1) x 0 (by omega)
  simp only [pow_zero, div_one] at h
  rw [h]
  refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
  rw [norm_mul]
  calc ‖pathC c x 0 k‖ * ‖nuHat ν ((c : ℝ) / 3 ^ k)‖ ≤ ‖pathC c x 0 k‖ * 1 := by
        gcongr
        exact norm_nuHat_le_one hν _
    _ = ‖pathC c x 0 k‖ := mul_one _

/-- The level masses are summable for every unit twist (the chain from `deepDecay` is generic
in `c`). -/
theorem levelMassSummable_twist {c : ℕ} (hc : ¬ 3 ∣ c) : LevelMassSummable c :=
  levelMassSummable_of_dualPairDecay (dualPairDecay_of_cosWalkDecay
    (cosWalkDecay_of_deepStep (deepStep_of_deepDecay deepDecay) hc))

/-- **Twisted `2^x` axis.**  `Σ_x ‖ν̂(c·2^x)‖ < ∞` for every `c` with `3 ∤ c`. -/
@[blueprint (title := "Collatz mirror: every unit-twisted 2^x axis of the two-map measure is absolutely summable")]
theorem summable_nuHat_twist_two_pow {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) {c : ℕ}
    (hc : ¬ 3 ∣ c) : Summable fun x : ℕ => ‖nuHat ν ((c : ℝ) * 2 ^ x)‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun x => norm_nuHat_twist_le hν c x)
    (subsetPhaseSummable_of_levelMassSummable (levelMassSummable_twist hc))

/-- The exponential factor of the self-similarity has norm one. -/
theorem norm_exp_sixth (ξ : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * ((ξ / 6 : ℝ) : ℂ))‖ = 1 := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((ξ / 6 : ℝ) : ℂ)
      = ((2 * Real.pi * (ξ / 6) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- `‖ν̂(ξ)‖ ≤ ½‖ν̂(ξ/2)‖ + ½‖ν̂(ξ/6)‖`. -/
theorem norm_nuHat_le_half {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) (ξ : ℝ) :
    ‖nuHat ν ξ‖ ≤ ‖nuHat ν (ξ / 2)‖ / 2 + ‖nuHat ν (ξ / 6)‖ / 2 := by
  rw [nuHat_selfSimilar hν ξ]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_mul, norm_mul, norm_mul, norm_exp_sixth]
  norm_num
  ring

/-- `‖ν̂(ξ/6)‖ ≤ 2‖ν̂(ξ)‖ + ‖ν̂(ξ/2)‖`. -/
theorem norm_nuHat_sixth_le {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) (ξ : ℝ) :
    ‖nuHat ν (ξ / 6)‖ ≤ 2 * ‖nuHat ν ξ‖ + ‖nuHat ν (ξ / 2)‖ := by
  have h := nuHat_selfSimilar hν ξ
  have h1 : (1 / 2 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((ξ / 6 : ℝ) : ℂ)) *
      nuHat ν (ξ / 6) = nuHat ν ξ - (1 / 2 : ℂ) * nuHat ν (ξ / 2) := by
    rw [h]; ring
  have h2 := congrArg norm h1
  rw [norm_mul, norm_mul, norm_exp_sixth] at h2
  have h3 := norm_sub_le (nuHat ν ξ) ((1 / 2 : ℂ) * nuHat ν (ξ / 2))
  rw [norm_mul] at h3
  norm_num at h2 h3
  linarith

/-- A nonnegative sequence with `a (x+1) ≤ a x / 2 + b x / 2`, `b ≥ 0` summable, is summable. -/
theorem summable_of_le_half {a b : ℕ → ℝ} (ha : ∀ x, 0 ≤ a x) (hb0 : ∀ x, 0 ≤ b x)
    (hb : Summable b) (hab : ∀ x, a (x + 1) ≤ a x / 2 + b x / 2) : Summable a := by
  refine summable_of_sum_range_le ha (c := 2 * a 0 + ∑' x, b x) fun N => ?_
  have hB : ∀ M, ∑ x ∈ range M, b x ≤ ∑' x, b x := fun M =>
    hb.sum_le_tsum _ (fun x _ => hb0 x)
  have hB0 : 0 ≤ ∑' x, b x := tsum_nonneg hb0
  rcases N with _ | M
  · simp only [range_zero, sum_empty]
    linarith [ha 0]
  · have hstep : ∑ x ∈ range (M + 1), a x ≤
        a 0 + (∑ x ∈ range M, a x) / 2 + (∑ x ∈ range M, b x) / 2 := by
      rw [Finset.sum_range_succ']
      have : ∑ x ∈ range M, a (x + 1) ≤ ∑ x ∈ range M, (a x / 2 + b x / 2) :=
        sum_le_sum fun x _ => hab x
      rw [sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div] at this
      linarith
    have hmono : ∑ x ∈ range M, a x ≤ ∑ x ∈ range (M + 1), a x := by
      rw [Finset.sum_range_succ]; linarith [ha M]
    linarith [hB M]

/-- The `3^s` lift: `Σ_x ‖ν̂(c·3^s·2^x)‖ < ∞`. -/
theorem summable_nuHat_twist_three_pow {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) {c : ℕ}
    (hc : ¬ 3 ∣ c) (s : ℕ) : Summable fun x : ℕ => ‖nuHat ν ((c : ℝ) * 3 ^ s * 2 ^ x)‖ := by
  induction s with
  | zero => simpa using summable_nuHat_twist_two_pow hν hc
  | succ s ih =>
    refine summable_of_le_half (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) ih fun x => ?_
    have h := norm_nuHat_le_half hν ((c : ℝ) * 3 ^ (s + 1) * 2 ^ (x + 1))
    have e1 : (c : ℝ) * 3 ^ (s + 1) * 2 ^ (x + 1) / 2 = (c : ℝ) * 3 ^ (s + 1) * 2 ^ x := by
      rw [pow_succ (2 : ℝ) x]; ring
    have e2 : (c : ℝ) * 3 ^ (s + 1) * 2 ^ (x + 1) / 6 = (c : ℝ) * 3 ^ s * 2 ^ x := by
      rw [pow_succ (2 : ℝ) x, pow_succ (3 : ℝ) s]; ring
    rw [e1, e2] at h
    exact h

/-- The `1/3` row: `Σ_x ‖ν̂(c·2^x/3)‖ < ∞`. -/
theorem summable_nuHat_twist_div_three {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) {c : ℕ}
    (hc : ¬ 3 ∣ c) : Summable fun x : ℕ => ‖nuHat ν ((c : ℝ) * 2 ^ x / 3)‖ := by
  have h2 := summable_nuHat_twist_two_pow hν hc
  have h2' := (summable_nat_add_iff 1).mpr h2
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun x => ?_) ((h2'.mul_left 2).add h2)
  have h := norm_nuHat_sixth_le hν ((c : ℝ) * 2 ^ (x + 1))
  have e1 : (c : ℝ) * 2 ^ (x + 1) / 6 = (c : ℝ) * 2 ^ x / 3 := by rw [pow_succ]; ring
  have e2 : (c : ℝ) * 2 ^ (x + 1) / 2 = (c : ℝ) * 2 ^ x := by rw [pow_succ]; ring
  rw [e1, e2] at h
  simpa using h

/-- `‖ν̂(-ξ)‖ = ‖ν̂(ξ)‖`. -/
theorem norm_nuHat_neg (ν : Measure ℝ) (ξ : ℝ) : ‖nuHat ν (-ξ)‖ = ‖nuHat ν ξ‖ := by
  unfold nuHat
  have : (fun x : ℝ => Complex.exp (2 * Real.pi * Complex.I * ((-ξ : ℝ) : ℂ) * x)) =
      fun x : ℝ => (starRingEnd ℂ) (Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * x)) := by
    funext x
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    push_cast
    ring
  rw [this, integral_conj, Complex.norm_conj]

/-- The only Fourier input of the Collatz ensemble theorem. -/
def TwoPowTwistNull : Prop :=
  ∀ ν : Measure ℝ, IsTwoMapMeasure ν → ∀ k : ℤ, k ≠ 0 →
    Tendsto (fun t : ℕ => ‖nuHat ν ((k : ℝ) * 2 ^ t / 3)‖) atTop (𝓝 0)

/-- **`ν̂(k·2^t/3) → 0` for every integer `k ≠ 0`**, for every two-map measure. -/
@[blueprint (title := "Collatz mirror: nu-hat(k 2^t / 3) tends to zero for every nonzero integer k")]
theorem twoPowTwistNull : TwoPowTwistNull := by
  intro ν hν k hk
  obtain ⟨s, c, hc, hkc⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.mpr hk) 3
    (by norm_num)
  have hkR : (k : ℝ) = (3 : ℝ) ^ s * c ∨ (k : ℝ) = -((3 : ℝ) ^ s * c) := by
    rcases Int.natAbs_eq k with h | h
    · left; rw [h, hkc]; push_cast; ring
    · right; rw [h, hkc]; push_cast; ring
  have habs : ∀ t : ℕ, ‖nuHat ν ((k : ℝ) * 2 ^ t / 3)‖
      = ‖nuHat ν (((3 : ℝ) ^ s * c) * 2 ^ t / 3)‖ := by
    intro t
    rcases hkR with h | h
    · rw [h]
    · rw [h, show -((3 : ℝ) ^ s * c) * 2 ^ t / 3 = -(((3 : ℝ) ^ s * c) * 2 ^ t / 3) by ring,
        norm_nuHat_neg]
  simp_rw [habs]
  rcases s with _ | s
  · simpa using (summable_nuHat_twist_div_three hν hc).tendsto_atTop_zero
  · have := (summable_nuHat_twist_three_pow hν hc s).tendsto_atTop_zero
    refine this.congr fun t => ?_
    congr 2
    rw [pow_succ]
    ring

end NormalNumbers.ConjecturePoolCollatzFourier

namespace NormalNumbers.CollatzMirror

open MeasureTheory Filter Topology

open private empiricalMean_tendsto empiricalMean mirrorFn ensembleRatio ensembleRatio_le_trapUp
  trapLo_le_ensembleRatio from NormalNumbers.CollatzMirror.MirrorMeasure

/-- The Weyl input for `z t x = 2^t · hMap x`, from `twoPowTwistNull` (no citation). -/
theorem weyl_mirror_twist {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) (k : ℤ) (hk : k ≠ 0) :
    Tendsto (MeasureWeyl.cMean ν (fun t x => 2 ^ t * hMap x) (fourier (T := (1 : ℝ)) k))
      atTop (𝓝 0) := by
  let ξ : ℕ → ℝ := fun t => (k : ℝ) * (2 : ℝ) ^ t / 3
  have hdecay : Tendsto (fun t => ‖∫ x : ℝ, Complex.exp (2 * Real.pi * Complex.I * ξ t * x) ∂ν‖)
      atTop (𝓝 0) :=
    NormalNumbers.ConjecturePoolCollatzFourier.twoPowTwistNull ν hν k hk
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine hdecay.congr' (Eventually.of_forall fun t => ?_)
  unfold MeasureWeyl.cMean
  change ‖∫ x : ℝ, Complex.exp (2 * Real.pi * Complex.I * ξ t * x) ∂ν‖ =
    ‖∫ x : ℝ, (fourier k) (((2 ^ t * hMap x : ℝ) : ℝ) : AddCircle (1 : ℝ)) ∂ν‖
  have hfactor :
      (fun x => (fourier k) (((2 ^ t * hMap x : ℝ) : ℝ) : AddCircle (1 : ℝ))) =
        fun x : ℝ => Complex.exp (2 * Real.pi * Complex.I * ξ t) *
          Complex.exp (2 * Real.pi * Complex.I * ξ t * x) := by
    funext x
    rw [fourier_coe_apply]
    norm_num
    rw [← Complex.exp_add]
    congr 1
    dsimp [ξ]
    unfold hMap
    push_cast
    ring
  rw [hfactor, MeasureTheory.integral_const_mul, norm_mul]
  have hphase : ‖Complex.exp (2 * Real.pi * Complex.I * ξ t)‖ = 1 := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (ξ t : ℂ) =
      ((2 * Real.pi * ξ t : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [hphase, one_mul]

/-- **Fixed-time ensemble equidistribution of the base-2 orbit of the mirror, with no cited
input.**  Same statement as the FROZEN `fixedTime_equidist` without `hLS`. -/
@[blueprint (title := "Collatz mirror: the base-2 orbit of the mirror measure equidistributes at fixed times, unconditionally")]
theorem fixedTime_equidist_uncond {μ : Measure ℝ} (hμ : IsMirrorMeasure μ)
    (u v : ℝ) (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    Tendsto (fun t : ℕ => (μ {x | Int.fract (2 ^ t * x) ∈ Set.Ico u v}).toReal)
      atTop (𝓝 (v - u)) := by
  obtain ⟨ν, hν, rfl⟩ := hμ
  letI : IsProbabilityMeasure ν := hν.1
  let z : ℕ → ℝ → ℝ := fun t x => 2 ^ t * hMap x
  have hz : ∀ t, Measurable (z t) := by
    intro t
    dsimp [z]
    unfold hMap
    fun_prop
  have ht := MeasureWeyl.tendsto_measure_Ico z hz (weyl_mirror_twist hν) u v hu huv hv
  convert ht using 1
  funext t
  have hs : MeasurableSet {x : ℝ | Int.fract (2 ^ t * x) ∈ Set.Ico u v} := by
    exact measurableSet_Ico.preimage ((measurable_const.mul measurable_id).fract)
  rw [Measure.map_apply (by unfold hMap; fun_prop) hs]
  rfl

private lemma mapped_mirror_test_tendsto_twist {ν : Measure ℝ} (hν : IsTwoMapMeasure ν)
    (g : C(AddCircle (1 : ℝ), ℝ)) :
    Tendsto (fun t : ℕ => ∫ x, mirrorFn (2 ^ t) g x ∂(ν.map hMap)) atTop
      (𝓝 (∫ x in (0 : ℝ)..1, g ((x : ℝ) : AddCircle (1 : ℝ)))) := by
  letI : IsProbabilityMeasure ν := hν.1
  let z : ℕ → ℝ → ℝ := fun t x => 2 ^ t * hMap x
  have hz : ∀ t, Measurable (z t) := by
    intro t
    dsimp [z]
    unfold hMap
    fun_prop
  have ht : Tendsto (fun t : ℕ => ∫ x, g (((2 ^ t * hMap x : ℝ) : AddCircle (1 : ℝ))) ∂ν)
      atTop (𝓝 (∫ x in (0 : ℝ)..1, g ((x : ℝ) : AddCircle (1 : ℝ)))) := by
    simpa [z] using MeasureWeyl.cgood_real z hz (weyl_mirror_twist hν) g
  convert ht using 1
  funext t
  rw [integral_map (by unfold hMap; fun_prop : AEMeasurable hMap ν)
    (by
      apply Continuous.aestronglyMeasurable
      unfold mirrorFn
      fun_prop)]
  rfl

open Classical in
/-- **The Collatz ensemble theorem with no cited input.**  For odd `N < 2^K`, the point
`2^t · mirrorNat N mod 1` is equidistributed as `K → ∞`, then `t → ∞`.  Same statement as the
FROZEN `collatz_ensemble_equidist` without `hLS`. -/
@[blueprint (title := "Collatz mirror: the Collatz ensemble equidistributes along the base-2 orbit of its mirror, unconditionally")]
theorem collatz_ensemble_equidist_uncond
    (u v : ℝ) (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ t₀ : ℕ, ∀ t, t₀ ≤ t → ∃ K₀ : ℕ, ∀ K, K₀ ≤ K →
      |(((Finset.range (2 ^ K)).filter fun N : ℕ =>
            Odd N ∧ Int.fract (2 ^ t * mirrorNat N) ∈ Set.Ico u v).card : ℝ) / 2 ^ (K - 1)
          - (v - u)| < ε := by
  obtain ⟨ν, hν⟩ := exists_twoMapMeasure
  letI : IsProbabilityMeasure ν := hν.1
  let μ : Measure ℝ := ν.map hMap
  letI : IsProbabilityMeasure μ := by
    dsimp [μ]
    -- v4.36 port: `Measure.isProbabilityMeasure_map` is gone; the instance is found directly
    infer_instance
  have hμ : IsMirrorMeasure μ := ⟨ν, hν, rfl⟩
  let ρ : ℝ := ε / 32
  have hρ : 0 < ρ := by dsimp [ρ]; linarith
  let up := NormalNumbers.trapUp u v ρ
  let lo := NormalNumbers.trapLo u v ρ
  have hupT := mapped_mirror_test_tendsto_twist hν up
  have hloT := mapped_mirror_test_tendsto_twist hν lo
  rw [Metric.tendsto_atTop] at hupT hloT
  obtain ⟨tu, htu⟩ := hupT (ε / 8) (by linarith)
  obtain ⟨tl, htl⟩ := hloT (ε / 8) (by linarith)
  refine ⟨max tu tl, fun t ht => ?_⟩
  have htu' := htu t (le_trans (le_max_left _ _) ht)
  have htl' := htl t (le_trans (le_max_right _ _) ht)
  rw [Real.dist_eq, abs_lt] at htu' htl'
  have hIup := NormalNumbers.integral_trapUp_le u v ρ hu huv.le hv hρ
  have hIlo := NormalNumbers.le_integral_trapLo u v ρ hu huv.le hv hρ
  have hμup : (∫ x, mirrorFn (2 ^ t) up x ∂μ) < (v - u) + 2 * ρ + ε / 8 := by
    linarith [htu'.2, hIup]
  have hμlo : (v - u) - 2 * ρ - ε / 8 <
      ∫ x, mirrorFn (2 ^ t) lo x ∂μ := by
    linarith [htl'.1, hIlo]
  have hempUp := empiricalMean_tendsto hμ (2 ^ t) up
    (NormalNumbers.trapUp_nonneg u v ρ hρ) (NormalNumbers.trapUp_le_one u v ρ)
  have hempLo := empiricalMean_tendsto hμ (2 ^ t) lo
    (NormalNumbers.trapLo_nonneg u v ρ) (NormalNumbers.trapLo_le_one u v ρ)
  rw [Metric.tendsto_atTop] at hempUp hempLo
  obtain ⟨Ku, hKu⟩ := hempUp (ε / 8) (by linarith)
  obtain ⟨Kl, hKl⟩ := hempLo (ε / 8) (by linarith)
  refine ⟨max Ku Kl, fun K hK => ?_⟩
  have hKu' := hKu K (le_trans (le_max_left _ _) hK)
  have hKl' := hKl K (le_trans (le_max_right _ _) hK)
  rw [Real.dist_eq, abs_lt] at hKu' hKl'
  have hsqueezeU := ensembleRatio_le_trapUp t K u v ρ hρ
  have hsqueezeL := trapLo_le_ensembleRatio t K u v ρ hu huv.le hv hρ
  have hupp : ensembleRatio t K u v < (v - u) + 2 * ρ + ε / 4 := by
    linarith [hsqueezeU, hKu'.2, hμup]
  have hlow : (v - u) - 2 * ρ - ε / 4 < ensembleRatio t K u v := by
    linarith [hsqueezeL, hKl'.1, hμlo]
  change |ensembleRatio t K u v - (v - u)| < ε
  rw [abs_lt]
  dsimp [ρ] at hupp hlow
  constructor <;> linarith

end NormalNumbers.CollatzMirror
