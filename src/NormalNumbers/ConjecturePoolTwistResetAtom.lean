/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjecturePoolTwistRational
import NormalNumbers.ConjecturePoolTwistReset

/-!
# Infinitely many resets force a half-mass atom at zero

Paper: `docs/conjecture-pool/twist-exceptions.md`, "A congruence forces half the sites near
zero".

A level family of twists `c : ℕ → ℕ` (see `ConjecturePoolTwistRational.lean`) has a **reset**
at `k` when `c (2k) · 2^k ≡ 1 (mod 3^{height (2k)})`.  If resets occur for infinitely many
`k`, some subsequential limit of the twisted site probabilities has an atom of mass at least
`1/2` at zero (`exists_tendsto_half_atom`).

Route:
1. `TwistReset.reset_count` gives at least `k·(height k - r)` near-zero sites through row
   `2k`.  `TwistReset.full_count_le` gives at most `k·height (2k+1)` sites in all.  Their
   ratio tends to `1/2` (`eventually_half_sub_le_ratio`).
2. Near-zero sites lie in the closed arc `closedArc r`, the image of `[0, 3^{-r}]`.  So the
   twisted probability of the arc is eventually at least `1/2 - ε` along the resets.
3. Compactness gives a convergent subsequence along the resets.  Closed-set portmanteau gives
   `μ (closedArc r) ≥ 1/2` for every `r`.  The arcs decrease to `{0}`.
-/

namespace NormalNumbers.ConjecturePoolDigits

namespace TwistResetAtom

open Filter MeasureTheory Topology Twist TwistRational TwistReset

/-- The closed arc from `0` to `3^{-r}` on the circle. -/
noncomputable def closedArc (r : ℕ) : Set UnitAddCircle :=
  (fun x : ℝ => (x : UnitAddCircle)) '' Set.Icc 0 (1/3^r)

theorem isClosed_closedArc (r : ℕ) : IsClosed (closedArc r) :=
  (isCompact_Icc.image (AddCircle.continuous_mk' (1:ℝ))).isClosed

theorem closedArc_antitone : Antitone closedArc := by
  intro r s hrs
  apply Set.image_mono
  apply Set.Icc_subset_Icc le_rfl
  apply one_div_le_one_div_of_le (by positivity)
  exact pow_le_pow_right₀ (by norm_num) hrs

theorem iInter_closedArc : ⋂ r, closedArc r = {(0 : UnitAddCircle)} := by
  ext y
  simp only [Set.mem_iInter, Set.mem_singleton_iff]
  constructor
  · intro hy
    choose x hx hxy using hy
    have hx0 : Tendsto x atTop (𝓝 0) := by
      apply squeeze_zero (fun r => (hx r).1) (fun r => (hx r).2)
      simp only [one_div]
      exact tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    have h1 : Tendsto (fun r => ((x r : ℝ) : UnitAddCircle)) atTop (𝓝 ((0:ℝ) : UnitAddCircle)) :=
      ((AddCircle.continuous_mk' (1:ℝ)).tendsto 0).comp hx0
    simp only [hxy] at h1
    simpa using tendsto_nhds_unique tendsto_const_nhds h1
  · rintro rfl r
    exact ⟨0, ⟨le_rfl, by positivity⟩, by simp⟩

/-- A near-zero site has its twisted point in the closed arc. -/
theorem twistPt_mem_closedArc {c N r : ℕ} {p : ℕ × ℕ} (hp : p ∈ nearZero c N r) :
    twistPt c p ∈ closedArc r := by
  obtain ⟨_, hlt⟩ := Finset.mem_filter.mp hp
  refine ⟨_, ⟨?_, ?_⟩, rfl⟩
  · simp only [twistPoint]; positivity
  · simp only [twistPoint]; push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have : ((3^r * ((c*2^p.1) % 3^p.2) : ℕ) : ℝ) ≤ ((3^p.2 : ℕ) : ℝ) := by exact_mod_cast hlt.le
    push_cast at this
    linarith

open scoped Classical in
/-- Mass of a set under the twisted site measure (local copy of the `siteMeasure` computation). -/
theorem twistMeasure_real_apply (c N : ℕ) (S : Set UnitAddCircle) :
    (twistMeasure c N).real S =
      (((sites 2 3 N Set.univ).filter (fun p => twistPt c p ∈ S)).card : ℝ) / siteTotal N := by
  rw [measureReal_def]
  simp only [twistMeasure, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
    Measure.dirac_apply, Set.indicator_apply, Pi.one_apply, smul_eq_mul]
  rw [Finset.sum_boole, ENNReal.toReal_mul, ENNReal.toReal_inv]
  simp [div_eq_inv_mul]

/-- The twisted probability of the arc is at least the near-zero share. -/
theorem card_nearZero_div_le {c N : ℕ} (hN : 0 < siteTotal N) (r : ℕ) :
    ((nearZero c N r).card : ℝ) / siteTotal N ≤
      (twistProb c N : Measure UnitAddCircle).real (closedArc r) := by
  classical
  have hcoe : (twistProb c N : Measure UnitAddCircle) = twistMeasure c N := by
    simp [twistProb, hN]
  rw [hcoe, twistMeasure_real_apply]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Finset.card_le_card fun p hp =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, twistPt_mem_closedArc hp⟩

/-- `3^{height n} ≤ 2^n < 3^{height n + 1}`, in logarithms. -/
theorem height_log_bounds (n : ℕ) :
    (height n : ℝ) * Real.log 3 ≤ n * Real.log 2 ∧
      (n : ℝ) * Real.log 2 < (height n + 1) * Real.log 3 := by
  have h1 : 3^height n ≤ 2^n := Nat.pow_log_le_self 3 (by positivity)
  have h2 : 2^n < 3^(height n + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have h1' : ((3:ℝ))^height n ≤ (2:ℝ)^n := by exact_mod_cast h1
  have h2' : ((2:ℝ))^n < (3:ℝ)^(height n + 1) := by exact_mod_cast h2
  constructor
  · have := Real.log_le_log (by positivity) h1'
    rwa [Real.log_pow, Real.log_pow] at this
  · have := Real.log_lt_log (by positivity) h2'
    rw [Real.log_pow, Real.log_pow] at this
    push_cast at this
    exact this

/-- `height n = ⌊n log₃ 2⌋`, so `(height k - r) / height (2k+1) → 1/2`. -/
theorem eventually_half_sub_le_ratio (r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop,
      1/2 - ε ≤ ((k * (height k - r) : ℕ) : ℝ) / ((k * height (2*k+1) : ℕ) : ℝ) := by
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  obtain ⟨K, hK⟩ := exists_nat_gt ((Real.log 2 / 2 + (1 + r) * Real.log 3) / (ε * Real.log 2))
  filter_upwards [eventually_ge_atTop (max K 1)] with k hk
  have hk1 : 1 ≤ k := le_of_max_le_right hk
  have hkK : (K : ℝ) ≤ k := by exact_mod_cast le_of_max_le_left hk
  rcases le_or_gt (1/2) ε with hε2 | hε2
  · exact (by linarith : 1/2 - ε ≤ 0).trans (by positivity)
  have hH : 1 ≤ height (2*k+1) := by
    apply Nat.le_log_of_pow_le (by norm_num)
    calc 3^1 ≤ 2^3 := by norm_num
      _ ≤ 2^(2*k+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hB : (0:ℝ) < ((k * height (2*k+1) : ℕ) : ℝ) := by
    have : 0 < k * height (2*k+1) := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this
  rw [le_div_iff₀ hB]
  obtain ⟨-, hlo⟩ := height_log_bounds k
  obtain ⟨hhi, -⟩ := height_log_bounds (2*k+1)
  have hsub : (height k : ℝ) - r ≤ ((height k - r : ℕ) : ℝ) := by
    rcases le_or_gt r (height k) with h | h
    · rw [Nat.cast_sub h]
    · rw [Nat.sub_eq_zero_of_le h.le]; push_cast
      have : (height k : ℝ) < r := by exact_mod_cast h
      linarith
  have hKbig : (Real.log 2 / 2 + (1 + r) * Real.log 3) < ε * Real.log 2 * k := by
    have := (div_lt_iff₀ (by positivity)).mp hK
    have := mul_le_mul_of_nonneg_right hkK (le_of_lt (mul_pos hε hL2))
    linarith
  -- (1/2-ε) H ≤ h_k - r
  have key : (1/2 - ε) * (height (2*k+1) : ℝ) ≤ (height k : ℝ) - r := by
    have hHL : (height (2*k+1) : ℝ) * Real.log 3 ≤ (2*k+1) * Real.log 2 := by
      push_cast at hhi; linarith
    have : (1/2 - ε) * (height (2*k+1) : ℝ) * Real.log 3 ≤ ((height k : ℝ) - r) * Real.log 3 := by
      calc (1/2 - ε) * (height (2*k+1) : ℝ) * Real.log 3
          = (1/2 - ε) * ((height (2*k+1) : ℝ) * Real.log 3) := by ring
        _ ≤ (1/2 - ε) * ((2*k+1) * Real.log 2) := mul_le_mul_of_nonneg_left hHL (by linarith)
        _ ≤ ((height k : ℝ) - r) * Real.log 3 := by nlinarith
    exact le_of_mul_le_mul_right this hL3
  push_cast
  have hkpos : (0:ℝ) ≤ k := by positivity
  calc (1/2 - ε) * ((k:ℝ) * (height (2*k+1) : ℝ)) = (k:ℝ) * ((1/2 - ε) * (height (2*k+1) : ℝ)) := by ring
    _ ≤ (k:ℝ) * ((height k : ℝ) - r) := mul_le_mul_of_nonneg_left key hkpos
    _ ≤ (k:ℝ) * ((height k - r : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hsub hkpos

/-- Along resets, the arc carries at least `1/2 - ε` of the twisted mass, eventually. -/
theorem arc_mass_ge_of_reset {c : ℕ → ℕ} (r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, c (2*k) * 2^k ≡ 1 [MOD 3^height (2*k)] →
      1/2 - ε ≤ (twistProb (c (2*k)) (2*k) : Measure UnitAddCircle).real (closedArc r) := by
  filter_upwards [eventually_half_sub_le_ratio r hε, eventually_ge_atTop 1] with k hk hk1 hres
  have hT : 0 < siteTotal (2*k) := siteTotal_pos (by omega)
  refine hk.trans (le_trans ?_ (card_nearZero_div_le hT r))
  have hA := reset_count r hres
  have hB := full_count_le k
  apply div_le_div₀ (by positivity) (by exact_mod_cast hA) (by exact_mod_cast hT)
  exact_mod_cast hB

/-- Closed-set portmanteau along a convergent subsequence of reset cutoffs. -/
theorem half_le_closedArc_of_tendsto {c : ℕ → ℕ} {κ : ℕ → ℕ} (hκ : Tendsto κ atTop atTop)
    (hres : ∀ i, c (2 * κ i) * 2^(κ i) ≡ 1 [MOD 3^height (2 * κ i)])
    {μ : ProbabilityMeasure UnitAddCircle}
    (h : Tendsto (fun i => twistProb (c (2 * κ i)) (2 * κ i)) atTop (𝓝 μ)) (r : ℕ) :
    (1/2 : ENNReal) ≤ (μ : Measure UnitAddCircle) (closedArc r) := by
  have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h (isClosed_closedArc r)
  have hreal : (1/2 : ℝ) ≤ (μ : Measure UnitAddCircle).real (closedArc r) := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hev : ∀ᶠ i in atTop, ENNReal.ofReal (1/2 - ε) ≤
        (twistProb (c (2 * κ i)) (2 * κ i) : Measure UnitAddCircle) (closedArc r) := by
      filter_upwards [hκ.eventually (arc_mass_ge_of_reset (c := c) r hε)] with i hi
      have := hi (hres i)
      rw [measureReal_def] at this
      exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mpr this
    have h2 : ENNReal.ofReal (1/2 - ε) ≤ (μ : Measure UnitAddCircle) (closedArc r) :=
      (le_limsup_of_frequently_le hev.frequently (by isBoundedDefault)).trans hlim
    have := (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp h2
    rw [measureReal_def]
    linarith
  rw [measureReal_def] at hreal
  have := (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mpr hreal
  simpa [ENNReal.ofReal_div_of_pos] using this

/-- **Infinitely many resets force a half-mass atom at zero.**  If a level family of twists
has resets at arbitrarily large `k`, then along some strictly increasing sequence of cutoffs
the twisted site probabilities converge to a law with mass at least `1/2` at zero. -/
@[blueprint (title := "Infinitely many resets give a limit law with an atom of mass 1/2 at zero")]
theorem exists_tendsto_half_atom {c : ℕ → ℕ}
    (hres : ∀ K, ∃ k ≥ K, c (2*k) * 2^k ≡ 1 [MOD 3^height (2*k)]) :
    ∃ (φ : ℕ → ℕ) (μ : ProbabilityMeasure UnitAddCircle), StrictMono φ ∧
      Tendsto (fun i => twistProb (c (φ i)) (φ i)) atTop (𝓝 μ) ∧
      (1/2 : ENNReal) ≤ (μ : Measure UnitAddCircle) {0} := by
  obtain ⟨κ, hκ, hκres⟩ := extraction_of_frequently_atTop (frequently_atTop.mpr hres)
  obtain ⟨μ, ψ, hψ, hlim⟩ :=
    CompactSpace.tendsto_subseq (fun i => twistProb (c (2 * κ i)) (2 * κ i))
  refine ⟨fun i => 2 * κ (ψ i), μ, fun a b hab => show 2 * κ (ψ a) < 2 * κ (ψ b) by have := hκ (hψ hab); omega, hlim, ?_⟩
  have hhalf := half_le_closedArc_of_tendsto (hκ.comp hψ).tendsto_atTop
    (fun i => hκres (ψ i)) hlim
  rw [← iInter_closedArc, closedArc_antitone.measure_iInter
    (fun r => (isClosed_closedArc r).measurableSet.nullMeasurableSet)
    ⟨0, measure_ne_top _ _⟩]
  exact le_iInf hhalf

end TwistResetAtom

end NormalNumbers.ConjecturePoolDigits
