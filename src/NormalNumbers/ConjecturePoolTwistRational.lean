/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjecturePoolRigidity
import NormalNumbers.ConjecturePoolTwist

/-!
# Integer and rational twists have the status of the untwisted triangle

Paper: `docs/conjecture-pool/twist-exceptions.md`, "Integer twists test the same arithmetic
case".

A twist is given level by level: a family `c : ℕ → ℕ`, where `c N` represents the 3-adic
twist modulo `3^N`.  The twisted site probability `twistProb (c N) N` puts equal mass on the
points `twistPoint (c N) n j` of the ternary sites through row `N`.  Since every site has
`j ≤ N`, only `c N mod 3^N` matters.

* `twistProb_map_nsmul`: if `c' N ≡ d·c N (mod 3^N)`, then the twisted site probability at
  `c'` is the pushforward of the one at `c` under `×d`, exactly, at every level.
* `twistHaar_iff_of_mul` (headline): for `d ≥ 1`, Haar convergence at `c'` and at `c` are
  equivalent.
  - Forward: `×d` preserves Haar, and pushforward is continuous.
  - Backward: a subsequential limit `μ` at `c` has `(×d)_* μ = Haar`, so `μ ≤ d • Haar`
    (`le_smul_volume_of_map_eq`).  It is `×3`-invariant by the column shift, so ergodicity
    of `×3` gives `μ = Haar`.  Compactness then gives convergence.
  - No coprimality of `d` with 3 is needed.
* `twistHaar_rational_iff` (headline): a positive rational `a/b`, read 3-adically through any
  representatives with `b·c N ≡ a (mod 3^N)`, has the status of `c = 1`, the untwisted
  triangle (`twistHaar_one_iff`).  Such representatives exist when `3 ∤ b`
  (`exists_rationalRep`).

* `twistRigidityBridge` (headline): for every level family, `RudolphCylinderRigidity` and
  twisted word decay (`TwistWordDecay`) give `TwistHaar`.  The proof is that of
  `ternaryRigidityBridge` with twisted points, using the twisted `×2` and `×3` boundary sums.
  No compatibility between levels is needed, because the twist is fixed within each level.

Only the definition `Twist.twistPoint` is used from `ConjecturePoolTwist.lean`, not its
lemmas.
-/

namespace NormalNumbers.ConjecturePoolDigits

namespace TwistRational

open Filter MeasureTheory Topology BoundedContinuousFunction Twist

/-! ## Twisted site probabilities -/

/-- The circle point of a twisted site. -/
noncomputable def twistPt (c : ℕ) (p : ℕ × ℕ) : UnitAddCircle :=
  (((twistPoint c p.1 p.2 : ℚ) : ℝ) : UnitAddCircle)

noncomputable def twistMeasure (c N : ℕ) : Measure UnitAddCircle :=
  ((siteTotal N : ENNReal))⁻¹ • ∑ p ∈ sites 2 3 N Set.univ, Measure.dirac (twistPt c p)

/-- Only the residue `x mod 3^j` matters on the circle. -/
theorem coe_mod_div (x j : ℕ) :
    ((((x % 3^j : ℕ) : ℝ) / 3^j : ℝ) : UnitAddCircle) = ((((x : ℕ) : ℝ) / 3^j : ℝ) : UnitAddCircle) := by
  have h3 : (3:ℝ)^j ≠ 0 := by positivity
  conv_rhs => rw [← Nat.div_add_mod x (3^j)]
  rw [Nat.cast_add, add_div, AddCircle.coe_add]
  have : (((3^j * (x / 3^j) : ℕ) : ℝ) / 3^j) = ((x / 3^j : ℕ) : ℝ) := by
    push_cast; field_simp
  rw [this, show (((x / 3^j : ℕ)) : ℝ) = (x / 3^j : ℕ) • (1:ℝ) by simp, AddCircle.coe_nsmul,
    AddCircle.coe_period, smul_zero, zero_add]

theorem twistPt_eq_mod (c n j : ℕ) :
    twistPt c (n, j) = (((((c * 2^n) % 3^j : ℕ) : ℝ) / 3^j : ℝ) : UnitAddCircle) := by
  simp only [twistPt, twistPoint]
  push_cast
  rfl

theorem twistPt_eq (c n j : ℕ) :
    twistPt c (n, j) = ((((c * 2^n : ℕ) : ℝ) / 3^j : ℝ) : UnitAddCircle) := by
  rw [twistPt_eq_mod, coe_mod_div]

theorem twistPoint_nonneg (c n j : ℕ) : 0 ≤ twistPoint c n j := by
  unfold twistPoint; positivity

theorem twistPoint_lt_one (c n j : ℕ) : twistPoint c n j < 1 := by
  unfold twistPoint
  rw [div_lt_one (by positivity)]
  exact_mod_cast Nat.mod_lt _ (by positivity)

/-- Every site has `j ≤ N`. -/
theorem snd_le_of_mem_sites {N : ℕ} {p : ℕ × ℕ} (hp : p ∈ sites 2 3 N Set.univ) : p.2 ≤ N := by
  obtain ⟨n, j⟩ := p
  obtain ⟨h1, h2, h3, h4, -⟩ := (mem_sites (by norm_num)).mp hp
  have : 2^n < 3^n := Nat.pow_lt_pow_left (by norm_num) (by omega)
  have : j < n := (Nat.pow_lt_pow_iff_right (by norm_num)).mp (lt_of_le_of_lt h4 this)
  simp only; omega

theorem isProbabilityMeasure_twistMeasure (c : ℕ) {N : ℕ} (hN : 0 < siteTotal N) :
    IsProbabilityMeasure (twistMeasure c N) := by
  constructor
  simp only [twistMeasure, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), Finset.sum_const, smul_eq_mul, nsmul_eq_mul,
    mul_one]
  rw [siteTotal] at *
  exact ENNReal.inv_mul_cancel (by exact_mod_cast hN.ne') (ENNReal.natCast_ne_top _)

/-- Twisted site probabilities; a junk point mass when there are no sites. -/
noncomputable def twistProb (c N : ℕ) : ProbabilityMeasure UnitAddCircle :=
  if h : 0 < siteTotal N then ⟨twistMeasure c N, isProbabilityMeasure_twistMeasure c h⟩
  else ⟨Measure.dirac 0, inferInstance⟩

theorem twistProb_coe (c : ℕ) {N : ℕ} (hN : 0 < siteTotal N) :
    (twistProb c N : Measure UnitAddCircle) = twistMeasure c N := by
  simp [twistProb, hN]

/-- The twist `1` is the untwisted triangle (proved here, not via `Twist.twistPoint_one`). -/
theorem twistPt_one (p : ℕ × ℕ) : twistPt 1 p = sitePt p := by
  obtain ⟨n, j⟩ := p
  rw [twistPt_eq, sitePt_eq]
  push_cast
  ring_nf

theorem twistProb_one (N : ℕ) : twistProb 1 N = siteProb N := by
  have hm : twistMeasure 1 N = siteMeasure N := by
    simp only [twistMeasure, siteMeasure, twistPt_one]
  by_cases h : 0 < siteTotal N
  · apply ProbabilityMeasure.toMeasure_injective
    rw [twistProb_coe 1 h, siteProb_coe h, hm]
  · simp [twistProb, siteProb, h]
    rfl

/-! ## The exact pushforward identity -/

/-- Multiplying the twist by `d` modulo `3^N` multiplies every point in a column `j ≤ N`
by `d` on the circle. -/
theorem twistPt_of_mod_eq {c c' d N n j : ℕ} (hj : j ≤ N)
    (hc : c' % 3^N = d * c % 3^N) :
    twistPt c' (n, j) = d • twistPt c (n, j) := by
  have hmod : c' * 2^n % 3^j = d * c * 2^n % 3^j := by
    have h1 : c' ≡ d * c [MOD 3^j] := Nat.ModEq.of_dvd (pow_dvd_pow 3 hj) hc
    exact h1.mul_right _
  rw [twistPt_eq_mod, hmod, coe_mod_div, twistPt_eq, ← AddCircle.coe_nsmul]
  congr 1
  rw [nsmul_eq_mul]
  push_cast
  ring

/-- The pushforward identity `μ_N(c') = (×d)_* μ_N(c)`, exactly, at level `N`. -/
theorem twistMeasure_map_nsmul {c c' d N : ℕ} (hc : c' % 3^N = d * c % 3^N) :
    (twistMeasure c N).map (fun x : UnitAddCircle => d • x) = twistMeasure c' N := by
  have hmeas : Measurable (fun x : UnitAddCircle => d • x) := (continuous_nsmul d).measurable
  ext s hs
  rw [Measure.map_apply hmeas hs]
  simp only [twistMeasure, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
    Measure.dirac_apply' _ (hmeas hs), Measure.dirac_apply' _ hs, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨n, j⟩ := p
  rw [twistPt_of_mod_eq (snd_le_of_mem_sites hp) hc]
  simp only [Set.indicator, Pi.one_apply]
  rfl

theorem twistProb_map_nsmul {c c' d N : ℕ} (hc : c' % 3^N = d * c % 3^N) :
    (twistProb c N : Measure UnitAddCircle).map (fun x : UnitAddCircle => d • x) =
      (twistProb c' N : Measure UnitAddCircle) := by
  have hmeas : Measurable (fun x : UnitAddCircle => d • x) := (continuous_nsmul d).measurable
  by_cases h : 0 < siteTotal N
  · rw [twistProb_coe c h, twistProb_coe c' h]
    exact twistMeasure_map_nsmul hc
  · simp [twistProb, h, Measure.map_dirac' hmeas]

/-! ## `×3`-invariance of twisted limits -/

theorem three_smul_twistPt (c n j : ℕ) : 3 • twistPt c (n, j+1) = twistPt c (n, j) := by
  rw [twistPt_eq, twistPt_eq, ← AddCircle.coe_nsmul]
  congr 1
  rw [nsmul_eq_mul, pow_succ]
  field_simp
  push_cast
  ring

theorem twistPt_zero (c n : ℕ) : twistPt c (n, 0) = 0 := by
  rw [twistPt_eq, pow_zero, div_one]
  rw [show (((c * 2^n : ℕ)) : ℝ) = (c * 2^n : ℕ) • (1:ℝ) by simp, AddCircle.coe_nsmul,
    AddCircle.coe_period, smul_zero]

/-- Vertical boundary for twisted points: the same row-by-row shift as
`abs_sum_three_smul_sub_le`, since the site mask does not depend on the twist. -/
theorem abs_sum_three_smul_twistPt_sub_le (c N : ℕ) (f : UnitAddCircle →ᵇ ℝ) :
    |∑ p ∈ sites 2 3 N Set.univ, f (3 • twistPt c p) -
        ∑ p ∈ sites 2 3 N Set.univ, f (twistPt c p)| ≤ 4 * ‖f‖ * ((N : ℝ) + 1) := by
  classical
  set S := sites 2 3 N Set.univ
  have hb : (2:ℕ) ≤ 3 := by norm_num
  let σ : ℕ × ℕ → ℕ × ℕ := fun p => (p.1, p.2 - 1)
  have hσ : Set.InjOn σ S := by
    rintro ⟨n, j⟩ hp ⟨n', j'⟩ hp' he
    have h1 := ((mem_sites hb).mp hp).2.2.1
    have h2 := ((mem_sites hb).mp hp').2.2.1
    simp only [σ, Prod.mk.injEq] at he
    ext <;> simp <;> omega
  have hsum : ∑ p ∈ S, f (3 • twistPt c p) = ∑ q ∈ S.image σ, f (twistPt c q) := by
    rw [Finset.sum_image hσ]
    refine Finset.sum_congr rfl ?_
    rintro ⟨n, j⟩ hp
    have h1 := ((mem_sites hb).mp hp).2.2.1
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    simp [σ, three_smul_twistPt c]
  rw [hsum]
  have hAB : (S.image σ \ S).card ≤ N := by
    calc _ ≤ (Finset.Icc 1 N).card := by
          refine Finset.card_le_card_of_injOn (fun q => q.1) ?_ ?_
          · intro q hq
            obtain ⟨⟨n, j⟩, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hq).1
            obtain ⟨h1, h2, -⟩ := (mem_sites hb).mp hp
            simp [σ]; omega
          · intro q hq q' hq' he
            have key : ∀ q ∈ (S.image σ \ S : Finset _), q.2 = 0 := by
              intro q hq
              obtain ⟨hA, hnB⟩ := Finset.mem_sdiff.mp hq
              obtain ⟨⟨n, j⟩, hp, rfl⟩ := Finset.mem_image.mp hA
              obtain ⟨h1, h2, h3, h4, -⟩ := (mem_sites hb).mp hp
              by_contra hne
              apply hnB
              refine (mem_sites hb).mpr ⟨h1, h2, by simp [σ] at hne ⊢; omega, ?_, trivial⟩
              exact (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le j 1)).trans h4
            have e1 := key q hq
            have e2 := key q' hq'
            exact Prod.ext he (e1.trans e2.symm)
      _ = N := by simp
  have hBA : (S \ S.image σ).card ≤ N := by
    calc _ ≤ (Finset.Icc 1 N).card := by
          refine Finset.card_le_card_of_injOn (fun q => q.1) ?_ ?_
          · intro q hq
            obtain ⟨n, j⟩ := q
            obtain ⟨h1, h2, -⟩ := (mem_sites hb).mp (Finset.mem_sdiff.mp hq).1
            simp; omega
          · have key : ∀ n j, (n, j) ∈ (S \ S.image σ : Finset _) → 3^j ≤ 2^n ∧ 2^n < 3^(j+1) := by
              intro n j hq
              obtain ⟨hp, hnA⟩ := Finset.mem_sdiff.mp hq
              obtain ⟨h1, h2, h3, h4, -⟩ := (mem_sites hb).mp hp
              refine ⟨h4, ?_⟩
              by_contra hle
              push Not at hle
              apply hnA
              exact Finset.mem_image.mpr ⟨(n, j+1), (mem_sites hb).mpr ⟨h1, h2, by omega, hle, trivial⟩,
                by simp [σ]⟩
            rintro ⟨n, j⟩ hq ⟨n', j'⟩ hq' he
            simp only at he
            subst he
            obtain ⟨a1, a2⟩ := key _ _ hq
            obtain ⟨b1, b2⟩ := key _ _ hq'
            have c1 : j' < j + 1 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp (lt_of_le_of_lt b1 a2)
            have c2 : j < j' + 1 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp (lt_of_le_of_lt a1 b2)
            ext <;> simp <;> omega
      _ = N := by simp
  refine (abs_sum_sub_sum_le _ _ (fun q => f (twistPt c q)) (fun x => f.norm_coe_le_norm _)).trans ?_
  have hf : 0 ≤ ‖f‖ := norm_nonneg f
  have : ((S.image σ \ S).card : ℝ) + (S \ S.image σ).card ≤ 2 * N := by
    have := Nat.add_le_add hAB hBA
    exact_mod_cast (by omega : (S.image σ \ S).card + (S \ S.image σ).card ≤ 2 * N)
  nlinarith

theorem two_smul_twistPt (c n j : ℕ) : 2 • twistPt c (n, j) = twistPt c (n+1, j) := by
  rw [twistPt_eq, twistPt_eq, ← AddCircle.coe_nsmul]
  congr 1
  rw [nsmul_eq_mul, pow_succ]
  push_cast
  ring

/-- Horizontal boundary for twisted points, as `abs_sum_two_smul_sub_le`. -/
theorem abs_sum_two_smul_twistPt_sub_le (c N : ℕ) (f : UnitAddCircle →ᵇ ℝ) :
    |∑ p ∈ sites 2 3 N Set.univ, f (2 • twistPt c p) -
        ∑ p ∈ sites 2 3 N Set.univ, f (twistPt c p)| ≤ 4 * ‖f‖ * ((N : ℝ) + 1) := by
  classical
  set S := sites 2 3 N Set.univ
  have hb : (2:ℕ) ≤ 3 := by norm_num
  let τ : ℕ × ℕ → ℕ × ℕ := fun p => (p.1 + 1, p.2)
  have hτ : Set.InjOn τ S := by
    rintro ⟨n, j⟩ _ ⟨n', j'⟩ _ he
    simp only [τ, Prod.mk.injEq] at he
    ext <;> simp <;> omega
  have hsum : ∑ p ∈ S, f (2 • twistPt c p) = ∑ q ∈ S.image τ, f (twistPt c q) := by
    rw [Finset.sum_image hτ]
    refine Finset.sum_congr rfl ?_
    rintro ⟨n, j⟩ _
    simp [τ, two_smul_twistPt c]
  rw [hsum]
  have hAB : (S.image τ \ S).card ≤ N := by
    calc _ ≤ (Finset.Icc 1 N).card := by
          have key : ∀ q ∈ (S.image τ \ S : Finset _), q.1 = N + 1 ∧ 1 ≤ q.2 ∧ q.2 ≤ N := by
            intro q hq
            obtain ⟨hA, hnB⟩ := Finset.mem_sdiff.mp hq
            obtain ⟨⟨n, j⟩, hp, rfl⟩ := Finset.mem_image.mp hA
            obtain ⟨h1, h2, h3, h4, -⟩ := (mem_sites hb).mp hp
            have hn : n = N := by
              by_contra hne
              apply hnB
              refine (mem_sites hb).mpr ⟨by omega, by omega, h3, ?_, trivial⟩
              exact h4.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
            subst hn
            refine ⟨rfl, h3, ?_⟩
            by_contra hj
            push Not at hj
            have : 2^n < 3^j := (Nat.pow_le_pow_left (by norm_num : 2 ≤ 3) n).trans_lt
              (Nat.pow_lt_pow_right (by norm_num) hj)
            omega
          refine Finset.card_le_card_of_injOn (fun q => q.2) ?_ ?_
          · intro q hq
            obtain ⟨-, a, b⟩ := key q hq
            simp; omega
          · intro q hq q' hq' he
            exact Prod.ext ((key q hq).1.trans (key q' hq').1.symm) he
      _ = N := by simp
  have hBA : (S \ S.image τ).card ≤ N := by
    calc _ ≤ (Finset.Icc 1 N).card := by
          refine Finset.card_le_card_of_injOn (fun q => q.1) ?_ ?_
          · intro q hq
            obtain ⟨n, j⟩ := q
            obtain ⟨h1, h2, -⟩ := (mem_sites hb).mp (Finset.mem_sdiff.mp hq).1
            simp; omega
          · have key : ∀ n j, (n, j) ∈ (S \ S.image τ : Finset _) →
                ∃ m, n = m + 1 ∧ 2^m < 3^j ∧ 3^j ≤ 2 * 2^m := by
              intro n j hq
              obtain ⟨hp, hnA⟩ := Finset.mem_sdiff.mp hq
              obtain ⟨h1, h2, h3, h4, -⟩ := (mem_sites hb).mp hp
              obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
              refine ⟨m, rfl, ?_, by rw [pow_succ] at h4; omega⟩
              by_contra hle
              push Not at hle
              have hm : 1 ≤ m := by
                rcases Nat.eq_zero_or_pos m with rfl | h
                · have : 3 ≤ 3^j := Nat.le_self_pow (by omega) 3
                  simp at hle; omega
                · exact h
              apply hnA
              exact Finset.mem_image.mpr ⟨(m, j), (mem_sites hb).mpr ⟨hm, by omega, h3, hle, trivial⟩,
                by simp [τ]⟩
            rintro ⟨n, j⟩ hq ⟨n', j'⟩ hq' he
            simp only at he
            subst he
            obtain ⟨m, rfl, a1, a2⟩ := key _ _ hq
            obtain ⟨m', hm', b1, b2⟩ := key _ _ hq'
            obtain rfl : m' = m := by omega
            have hjj : j = j' := by
              by_contra hne
              rcases lt_or_gt_of_ne hne with h | h
              · have : 3^(j+1) ≤ 3^j' := Nat.pow_le_pow_right (by norm_num) h
                rw [pow_succ] at this; omega
              · have : 3^(j'+1) ≤ 3^j := Nat.pow_le_pow_right (by norm_num) h
                rw [pow_succ] at this; omega
            rw [hjj]
      _ = N := by simp
  refine (abs_sum_sub_sum_le _ _ (fun q => f (twistPt c q)) (fun x => f.norm_coe_le_norm _)).trans ?_
  have hf : 0 ≤ ‖f‖ := norm_nonneg f
  have : ((S.image τ \ S).card : ℝ) + (S \ S.image τ).card ≤ 2 * N := by
    exact_mod_cast (by omega : (S.image τ \ S).card + (S \ S.image τ).card ≤ 2 * N)
  nlinarith

theorem integral_twistMeasure (c : ℕ) {N : ℕ} (_hN : 0 < siteTotal N) (f : UnitAddCircle →ᵇ ℝ) :
    ∫ x, f x ∂(twistMeasure c N) =
      (∑ p ∈ sites 2 3 N Set.univ, f (twistPt c p)) / siteTotal N := by
  rw [twistMeasure, integral_smul_measure, integral_finsetSum_measure]
  · simp [integral_dirac, ENNReal.toReal_inv, div_eq_inv_mul, siteTotal]
  · intro p _; exact (f.integrable _)

open scoped Classical in
theorem twistMeasure_apply (c N : ℕ) (S : Set UnitAddCircle) :
    twistMeasure c N S = (siteTotal N : ENNReal)⁻¹ *
      ((sites 2 3 N Set.univ).filter (fun p => twistPt c p ∈ S)).card := by
  classical
  simp only [twistMeasure, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
    Measure.dirac_apply, Set.indicator_apply, Pi.one_apply, smul_eq_mul]
  rw [Finset.sum_boole]

open scoped Classical in
theorem twistMeasure_real_apply (c N : ℕ) (S : Set UnitAddCircle) :
    (twistMeasure c N).real S =
      (((sites 2 3 N Set.univ).filter (fun p => twistPt c p ∈ S)).card : ℝ) / siteTotal N := by
  rw [measureReal_def, twistMeasure_apply, ENNReal.toReal_mul, ENNReal.toReal_inv]
  simp [div_eq_inv_mul]

/-- Twisted analogue of `measurePreserving_of_tendsto`, for any level family `c`.  At level
`N` the twist `c N` is fixed, so the boundary hypothesis is per level. -/
theorem twist_measurePreserving_of_tendsto (c : ℕ → ℕ) {e : ℕ}
    (he : ∀ (N : ℕ) (f : UnitAddCircle →ᵇ ℝ),
      |∑ p ∈ sites 2 3 N Set.univ, f (e • twistPt (c N) p) -
        ∑ p ∈ sites 2 3 N Set.univ, f (twistPt (c N) p)| ≤ 4 * ‖f‖ * ((N : ℝ) + 1))
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {μ : ProbabilityMeasure UnitAddCircle}
    (h : Tendsto (fun i => twistProb (c (φ i)) (φ i)) atTop (𝓝 μ)) :
    MeasurePreserving (fun x : UnitAddCircle => e • x) (μ : Measure UnitAddCircle) μ := by
  have hcont : Continuous (fun x : UnitAddCircle => e • x) := continuous_nsmul e
  refine ⟨hcont.measurable, ?_⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map hcont.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  set g : UnitAddCircle →ᵇ ℝ := f.compContinuous ⟨_, hcont⟩ with hg
  have hT := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h
  have hgl := hT g
  have hfl := hT f
  have hdiff : Tendsto (fun i => ∫ x, g x ∂(twistProb (c (φ i)) (φ i) : Measure UnitAddCircle) -
      ∫ x, f x ∂(twistProb (c (φ i)) (φ i) : Measure UnitAddCircle)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun i => 512 * ‖f‖ / (φ i : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat (512 * ‖f‖)).comp hφ
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [hφ.eventually_ge_atTop 4] with i hi
    set N := φ i
    have hsq := ternary_sq_le_mass hi
    have hTpos : 0 < siteTotal N := by
      unfold siteTotal; by_contra h0; push Not at h0
      have : N^2 ≤ 0 := by simpa [Nat.le_zero.mp h0] using hsq
      have : 0 < N^2 := by positivity
      omega
    rw [twistProb_coe _ hTpos, integral_twistMeasure _ hTpos, integral_twistMeasure _ hTpos, ← sub_div,
      Real.norm_eq_abs, abs_div, Nat.abs_cast]
    have hb := he N f
    simp only [hg, compContinuous_apply, ContinuousMap.coe_mk] at hb ⊢
    have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast hi
    have hsqR : (N : ℝ)^2 ≤ 64 * siteTotal N := by exact_mod_cast hsq
    have hTR : (0 : ℝ) < siteTotal N := by exact_mod_cast hTpos
    rw [div_le_div_iff₀ hTR (by linarith)]
    have hf0 : 0 ≤ ‖f‖ := norm_nonneg f
    calc _ ≤ 4 * ‖f‖ * ((N : ℝ) + 1) * N := by gcongr
      _ ≤ 8 * ‖f‖ * N^2 := by nlinarith [mul_nonneg (mul_nonneg hf0 (by linarith : (0:ℝ) ≤ N - 1)) (by linarith : (0:ℝ) ≤ N)]
      _ ≤ 8 * ‖f‖ * (64 * siteTotal N) := by gcongr
      _ = _ := by ring
  have := tendsto_nhds_unique (hgl.sub hfl) hdiff
  have h2 := sub_eq_zero.mp this
  simpa [hg] using h2

/-- A weak limit of twisted site probabilities, for any level family, is `×3`-invariant. -/
theorem twist_measurePreserving_three_of_tendsto (c : ℕ → ℕ)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {μ : ProbabilityMeasure UnitAddCircle}
    (h : Tendsto (fun i => twistProb (c (φ i)) (φ i)) atTop (𝓝 μ)) :
    MeasurePreserving (fun x : UnitAddCircle => 3 • x) (μ : Measure UnitAddCircle) μ := by
  exact twist_measurePreserving_of_tendsto c
    (fun N f => abs_sum_three_smul_twistPt_sub_le (c N) N f) hφ h

/-! ## The twisted rigidity bridge -/

/-- The twisted site probabilities of the level family `c` converge to Haar. -/
def TwistHaar (c : ℕ → ℕ) : Prop :=
  ∃ ν : ProbabilityMeasure UnitAddCircle, (ν : Measure UnitAddCircle) = volume ∧
    Tendsto (fun N => twistProb (c N) N) atTop (𝓝 ν)

/-- Sites whose twisted point lies in `E`. -/
noncomputable def twistSites (c N : ℕ) (E : Set ℚ) : Finset (ℕ × ℕ) := by
  classical
  exact (sites 2 3 N Set.univ).filter fun p => twistPoint c p.1 p.2 ∈ E

/-- Exponential decay of the most frequent word of the twisted triangle, level by level.
For `c = fun _ => 1` this is `SiteWordDecay`. -/
def TwistWordDecay (c : ℕ → ℕ) : Prop :=
  ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ k m : ℕ, m < 3^k → ∀ᶠ N : ℕ in atTop,
    ((twistSites (c N) N (Set.Ico ((m : ℚ)/3^k) (((m : ℚ)+1)/3^k))).card : ℝ) ≤
      C*ρ^k*(sites 2 3 N Set.univ).card

/-- The twisted site measure of a circle cell is the normalized twisted count. -/
theorem twistMeasure_circleCell {c N k m : ℕ} (hN : 0 < siteTotal N) (hm : m < 3^k) :
    (twistMeasure c N).real (circleCell k m) =
      ((twistSites c N (Set.Ico ((m : ℚ)/3^k) (((m : ℚ)+1)/3^k))).card : ℝ) / siteTotal N := by
  classical
  rw [twistMeasure_real_apply]
  congr 3
  ext ⟨n, j⟩
  simp only [twistSites, Finset.mem_filter]
  apply and_congr_right
  intro _
  exact mem_circleCell_iff hm (twistPoint_nonneg c n j) (twistPoint_lt_one c n j)

theorem twistMeasure_cell_le {c N k m : ℕ} (hT : 0 < siteTotal N) (hm : m < 3^k) {C ρ : ℝ}
    (hc : ((twistSites c N (Set.Ico ((m : ℚ)/3^k) (((m : ℚ)+1)/3^k))).card : ℝ) ≤
        C*ρ^k*(sites 2 3 N Set.univ).card) :
    twistMeasure c N (circleCell k m) ≤ ENNReal.ofReal (C*ρ^k) := by
  have hTR : (0 : ℝ) < siteTotal N := by exact_mod_cast hT
  have := isProbabilityMeasure_twistMeasure c hT
  have hreal : (twistMeasure c N).real (circleCell k m) ≤ C*ρ^k := by
    rw [twistMeasure_circleCell hT hm, div_le_iff₀ hTR]
    exact hc
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal hreal

/-- Twisted analogue of `cell_le_of_tendsto` (reuse `circleCell_cover`). -/
theorem twist_cell_le_of_tendsto {c : ℕ → ℕ} (hw : TwistWordDecay c)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {μ : ProbabilityMeasure UnitAddCircle}
    (h : Tendsto (fun i => twistProb (c (φ i)) (φ i)) atTop (𝓝 μ)) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ k m : ℕ, m < 3^k →
      (μ : Measure UnitAddCircle).real (circleCell k m) ≤ C*ρ^k := by
  obtain ⟨C, ρ, hC, hρ, hρ1, hcount⟩ := hw
  refine ⟨2*C, ρ, by positivity, hρ, hρ1, fun k m hm => ?_⟩
  obtain ⟨m', hm', hcov⟩ := circleCell_cover hm
  set G := (fun x : ℝ => (x : UnitAddCircle)) '' Set.Ioo (((m : ℝ)-1)/3^k) (((m : ℝ)+1)/3^k)
  have hG : IsOpen G := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  have hsub : circleCell k m ⊆ G := by
    apply Set.image_mono
    intro x hx
    refine ⟨lt_of_lt_of_le ?_ hx.1, hx.2⟩
    exact div_lt_div_of_pos_right (by linarith) (by positivity)
  have hev : ∀ᶠ i in atTop, (twistProb (c (φ i)) (φ i) : Measure UnitAddCircle) G ≤
      ENNReal.ofReal (2*C*ρ^k) := by
    filter_upwards [hφ.eventually (hcount k m hm), hφ.eventually (hcount k m' hm'),
      hφ.eventually_ge_atTop 2] with i h1 h2 h3
    have hT := siteTotal_pos h3
    rw [twistProb_coe _ hT]
    calc twistMeasure (c (φ i)) (φ i) G
        ≤ twistMeasure (c (φ i)) (φ i) (circleCell k m ∪ circleCell k m') := measure_mono hcov
      _ ≤ twistMeasure (c (φ i)) (φ i) (circleCell k m) +
            twistMeasure (c (φ i)) (φ i) (circleCell k m') := measure_union_le _ _
      _ ≤ ENNReal.ofReal (C*ρ^k) + ENNReal.ofReal (C*ρ^k) :=
          add_le_add (twistMeasure_cell_le hT hm h1) (twistMeasure_cell_le hT hm' h2)
      _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
  have hμG : (μ : Measure UnitAddCircle) G ≤ ENNReal.ofReal (2*C*ρ^k) :=
    (ProbabilityMeasure.le_liminf_measure_open_of_tendsto h hG).trans
      (liminf_le_of_frequently_le' hev.frequently)
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono hsub).trans hμG)

/-- Every twisted limit along `N → ∞` is Haar, given the named rigidity input. -/
theorem twist_eq_volume_of_tendsto (hRud : RudolphCylinderRigidity) {c : ℕ → ℕ}
    (hw : TwistWordDecay c)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {μ : ProbabilityMeasure UnitAddCircle}
    (h : Tendsto (fun i => twistProb (c (φ i)) (φ i)) atTop (𝓝 μ)) :
    (μ : Measure UnitAddCircle) = volume := by
  exact hRud μ inferInstance
    (twist_measurePreserving_of_tendsto c (fun N f => abs_sum_two_smul_twistPt_sub_le (c N) N f)
      hφ h)
    (twist_measurePreserving_three_of_tendsto c hφ h) (twist_cell_le_of_tendsto hw hφ h)

instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩

/-- Haar measure as a circle probability. -/
noncomputable def haarProb : ProbabilityMeasure UnitAddCircle := ⟨volume, inferInstance⟩

/-- Compactness: if every subsequential limit is Haar, the whole sequence converges to Haar. -/
theorem twistHaar_of_subseq {c : ℕ → ℕ}
    (H : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∀ μ : ProbabilityMeasure UnitAddCircle,
      Tendsto (fun i => twistProb (c (φ i)) (φ i)) atTop (𝓝 μ) →
        (μ : Measure UnitAddCircle) = volume) :
    TwistHaar c := by
  refine ⟨haarProb, rfl, ?_⟩
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨μ, θ, hθ, hlim⟩ := CompactSpace.tendsto_subseq (fun n => twistProb (c (ns n)) (ns n))
  refine ⟨θ, ?_⟩
  have hφ : Tendsto (ns ∘ θ) atTop atTop := hns.comp hθ.tendsto_atTop
  have hμ : μ = haarProb := ProbabilityMeasure.toMeasure_injective (H _ hφ μ hlim)
  rw [← hμ]
  exact hlim

/-- **The twisted rigidity bridge.**  For every level family of twists, Rudolph's cylinder
rigidity and exponential word decay of the twisted triangle give Haar convergence.  This is
the proof of `ternaryRigidityBridge` with sites read through the twist. -/
@[blueprint (title := "Rudolph rigidity and twisted word decay give Haar twisted limits")]
theorem twistRigidityBridge (hRud : RudolphCylinderRigidity) {c : ℕ → ℕ}
    (hw : TwistWordDecay c) : TwistHaar c := by
  exact twistHaar_of_subseq fun φ hφ μ hμ => twist_eq_volume_of_tendsto hRud hw hφ hμ

/-! ## Measure facts on the circle -/

theorem measurePreserving_nsmul_volume {d : ℕ} (hd : 0 < d) :
    MeasurePreserving (fun x : UnitAddCircle => d • x) volume volume := by
  rcases Nat.lt_or_ge 1 d with h | h
  · exact (AddCircle.ergodic_nsmul h).toMeasurePreserving
  · obtain rfl : d = 1 := by omega
    simp only [one_smul]
    exact MeasurePreserving.id (volume : Measure UnitAddCircle)

/-- The translate by `k/d`, the `d` points of a fibre of `×d`. -/
noncomputable def shiftPt (d k : ℕ) : UnitAddCircle := (((k : ℝ) / d : ℝ) : UnitAddCircle)

/-- A sum over the `d` translates by `k/d` factors through `×d`, continuously. -/
theorem exists_lift_sum {d : ℕ} (hd : 0 < d) (f : UnitAddCircle →ᵇ ℝ) :
    ∃ G : UnitAddCircle →ᵇ ℝ, ∀ x, ∑ k ∈ Finset.range d, f (x + shiftPt d k) = G (d • x) := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  set g : ℝ → ℝ := fun y => ∑ k ∈ Finset.range d, f (((y / d : ℝ) : UnitAddCircle) + shiftPt d k)
    with hg_def
  have hg : Continuous g := by
    refine continuous_finsetSum _ fun k _ => f.continuous.comp ?_
    exact ((AddCircle.continuous_mk' 1).comp (continuous_id.div_const _)).add continuous_const
  have hper : Function.Periodic g 1 := by
    intro y
    simp only [hg_def]
    have hsh : ∀ k : ℕ, ((((y + 1) / d : ℝ)) : UnitAddCircle) + shiftPt d k =
        ((y / d : ℝ) : UnitAddCircle) + shiftPt d (k + 1) := by
      intro k
      simp only [shiftPt]
      rw [← AddCircle.coe_add, ← AddCircle.coe_add]
      congr 1
      push_cast
      ring
    simp_rw [hsh]
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    have hlast : shiftPt (e + 1) (e + 1) = shiftPt (e + 1) 0 := by
      simp only [shiftPt]
      rw [div_self hd', Nat.cast_zero, zero_div, AddCircle.coe_period]
      rfl
    conv_lhs => rw [Finset.sum_range_succ]
    conv_rhs => rw [Finset.sum_range_succ']
    rw [hlast]
  have hG : Continuous hper.lift :=
    (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (1 : ℝ))).continuous_iff.mpr hg
  refine ⟨BoundedContinuousFunction.mkOfCompact ⟨hper.lift, hG⟩, fun x => ?_⟩
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk]
  have : d • (QuotientAddGroup.mk t : UnitAddCircle) = ((d * t : ℝ) : UnitAddCircle) := by
    rw [← nsmul_eq_mul, AddCircle.coe_nsmul]
  rw [this]
  change _ = g (d * t)
  simp only [hg_def]
  rw [mul_div_cancel_left₀ _ hd']

/-- If `(×d)_* μ` is Haar, then `μ ≤ d • Haar`.  For open `U`, the image `d • U` is open
(`×d` is an open map), `μ U ≤ μ ((×d)⁻¹ (d • U)) = Haar (d • U) ≤ d · Haar U`, since each of
the `d` branches stretches by `d`.  Then use outer regularity of Haar. -/
theorem le_smul_volume_of_map_eq {d : ℕ} (hd : 0 < d) {μ : Measure UnitAddCircle}
    [IsFiniteMeasure μ] (h : μ.map (fun x : UnitAddCircle => d • x) = volume) :
    μ ≤ (d : ENNReal) • (volume : Measure UnitAddCircle) := by
  have hT : Measurable (fun x : UnitAddCircle => d • x) := (continuous_nsmul d).measurable
  have hτ : ∀ k, Continuous (fun x : UnitAddCircle => x + shiftPt d k) :=
    fun k => continuous_add_const _
  set μ' : Measure UnitAddCircle :=
    ∑ k ∈ Finset.range d, μ.map (fun x => x + shiftPt d k) with hμ'
  have hfin' : IsFiniteMeasure μ' := by
    refine ⟨?_⟩
    rw [hμ', Measure.coe_finsetSum, Finset.sum_apply]
    exact ENNReal.sum_lt_top.mpr fun k _ => measure_lt_top _ _
  have hfin : IsFiniteMeasure ((d : ENNReal) • (volume : Measure UnitAddCircle)) := by
    refine ⟨?_⟩
    rw [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.natCast_lt_top d
  have hint : ∀ (ν : Measure UnitAddCircle) [IsFiniteMeasure ν] (f : UnitAddCircle →ᵇ ℝ) (k : ℕ),
      Integrable (fun x => f (x + shiftPt d k)) ν := fun ν _ f k =>
    (f.compContinuous ⟨_, hτ k⟩).integrable ν
  have heq : μ' = (d : ENNReal) • volume := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    obtain ⟨G, hG⟩ := exists_lift_sum hd f
    calc ∫ x, f x ∂μ' = ∑ k ∈ Finset.range d, ∫ x, f (x + shiftPt d k) ∂μ := by
          rw [hμ', integral_finsetSum_measure (fun k _ => f.integrable _)]
          refine Finset.sum_congr rfl fun k _ => ?_
          exact integral_map (hτ k).measurable.aemeasurable f.continuous.aestronglyMeasurable
      _ = ∫ x, ∑ k ∈ Finset.range d, f (x + shiftPt d k) ∂μ :=
          (integral_finsetSum _ fun k _ => hint μ f k).symm
      _ = ∫ x, G (d • x) ∂μ := by simp_rw [hG]
      _ = ∫ y, G y ∂(μ.map (fun x : UnitAddCircle => d • x)) :=
          (integral_map hT.aemeasurable G.continuous.aestronglyMeasurable).symm
      _ = ∫ y, G y ∂((volume : Measure UnitAddCircle).map (fun x : UnitAddCircle => d • x)) := by
          rw [h, (measurePreserving_nsmul_volume hd).map_eq]
      _ = ∫ x, G (d • x) ∂volume :=
          integral_map hT.aemeasurable G.continuous.aestronglyMeasurable
      _ = ∫ x, ∑ k ∈ Finset.range d, f (x + shiftPt d k) ∂volume := by simp_rw [hG]
      _ = ∑ k ∈ Finset.range d, ∫ x, f x ∂volume := by
          rw [integral_finsetSum _ fun k _ => hint volume f k]
          refine Finset.sum_congr rfl fun k _ => ?_
          exact integral_add_right_eq_self (fun x => f x) (shiftPt d k)
      _ = ∫ x, f x ∂((d : ENNReal) • (volume : Measure UnitAddCircle)) := by
          rw [integral_smul_measure, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ENNReal.toReal_natCast, smul_eq_mul]
  rw [← heq]
  refine Measure.le_iff.mpr fun s hs => ?_
  rw [hμ', Measure.coe_finsetSum, Finset.sum_apply]
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun k =>
    (μ.map (fun x => x + shiftPt d k)) s) (fun _ _ => zero_le') (Finset.mem_range.mpr hd))
  have h0 : shiftPt d 0 = 0 := by simp [shiftPt]
  simp only [h0, add_zero, Measure.map_id']

/-- An absolutely continuous `×3`-invariant probability is Haar (`AddCircle.ergodic_nsmul`,
`Ergodic.eq_of_absolutelyContinuous_measure_univ_eq`). -/
theorem eq_volume_of_absolutelyContinuous {μ : Measure UnitAddCircle} [IsProbabilityMeasure μ]
    (h3 : MeasurePreserving (fun x : UnitAddCircle => 3 • x) μ μ) (hac : μ ≪ volume) :
    μ = volume := by
  exact Ergodic.eq_of_absolutelyContinuous_measure_univ_eq
    (AddCircle.ergodic_nsmul (by norm_num : 1 < 3)) h3 hac (by rw [measure_univ, measure_univ])

/-! ## Haar status under integer multipliers -/

/-- Forward direction: Haar at `c` gives Haar at `c'`. -/
theorem twistHaar_of_mul {c c' : ℕ → ℕ} {d : ℕ} (hd : 0 < d)
    (hc : ∀ N, c' N % 3^N = d * c N % 3^N) (h : TwistHaar c) : TwistHaar c' := by
  obtain ⟨ν, hν, hlim⟩ := h
  have hT : Continuous (fun x : UnitAddCircle => d • x) := continuous_nsmul d
  refine ⟨ν.map (fun x : UnitAddCircle => d • x), ?_, ?_⟩
  · rw [ProbabilityMeasure.toMeasure_map, hν, (measurePreserving_nsmul_volume hd).map_eq]
  · refine (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim hT).congr
      (fun N => ?_)
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    exact twistProb_map_nsmul (hc N)

/-- Subsequential form of the backward direction: with Haar at `c'`, every subsequential
limit at `c` is Haar. -/
theorem eq_volume_of_tendsto_of_mul {c c' : ℕ → ℕ} {d : ℕ} (hd : 0 < d)
    (hc : ∀ N, c' N % 3^N = d * c N % 3^N) (h : TwistHaar c')
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {μ : ProbabilityMeasure UnitAddCircle}
    (hμ : Tendsto (fun i => twistProb (c (φ i)) (φ i)) atTop (𝓝 μ)) :
    (μ : Measure UnitAddCircle) = volume := by
  obtain ⟨ν, hν, hlim⟩ := h
  have hT : Continuous (fun x : UnitAddCircle => d • x) := continuous_nsmul d
  have h1 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ hT
  have h2 : Tendsto (fun i => twistProb (c' (φ i)) (φ i)) atTop (𝓝 ν) := hlim.comp hφ
  have h1' : Tendsto (fun i => twistProb (c' (φ i)) (φ i)) atTop
      (𝓝 (μ.map (fun x : UnitAddCircle => d • x))) := by
    refine h1.congr (fun i => ?_)
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    exact twistProb_map_nsmul (hc _)
  have hmap := tendsto_nhds_unique h1' h2
  have hmapv : (μ : Measure UnitAddCircle).map (fun x => d • x) = volume := by
    rw [← hν, ← hmap, ProbabilityMeasure.toMeasure_map]
  have hle := le_smul_volume_of_map_eq hd hmapv
  exact eq_volume_of_absolutelyContinuous (twist_measurePreserving_three_of_tendsto c hφ hμ)
    (Measure.absolutelyContinuous_of_le_smul hle)

/-- **Integer multipliers preserve Haar status**, for level families with
`c' N ≡ d · c N (mod 3^N)` and any `d ≥ 1`. -/
@[blueprint (title := "An integer multiplier does not change a twist's Haar status")]
theorem twistHaar_iff_of_mul {c c' : ℕ → ℕ} {d : ℕ} (hd : 0 < d)
    (hc : ∀ N, c' N % 3^N = d * c N % 3^N) : TwistHaar c' ↔ TwistHaar c := by
  exact ⟨fun h => twistHaar_of_subseq fun φ hφ μ hμ =>
    eq_volume_of_tendsto_of_mul hd hc h hφ hμ, twistHaar_of_mul hd hc⟩

/-- Fixed natural twists. -/
theorem twistHaar_const_mul_iff (c : ℕ) {d : ℕ} (hd : 0 < d) :
    TwistHaar (fun _ => d * c) ↔ TwistHaar (fun _ => c) := by
  exact twistHaar_iff_of_mul hd (fun N => rfl)

/-- The twist `1` is the untwisted triangle. -/
theorem twistHaar_one_iff : TwistHaar (fun _ => 1) ↔
    ∃ ν : ProbabilityMeasure UnitAddCircle, (ν : Measure UnitAddCircle) = volume ∧
      Tendsto siteProb atTop (𝓝 ν) := by
  simp only [TwistHaar, twistProb_one]

/-! ## Rational twists -/

/-- Representatives of the 3-adic unit `a/b` exist when `3 ∤ b`. -/
theorem exists_rationalRep (a : ℕ) {b : ℕ} (hb : ¬ 3 ∣ b) :
    ∃ c : ℕ → ℕ, ∀ N, b * c N % 3^N = a % 3^N := by
  have hcop : ∀ N, Nat.Coprime b (3^N) := fun N =>
    Nat.Coprime.pow_right N ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hb).symm
  refine ⟨fun N => ((a : ZMod (3^N)) * (b : ZMod (3^N))⁻¹).val, fun N => ?_⟩
  have := (ZMod.natCast_eq_natCast_iff' (b * ((a : ZMod (3^N)) * (b : ZMod (3^N))⁻¹).val) a
    (3^N)).mp
  apply this
  push_cast
  rw [ZMod.natCast_zmod_val, mul_left_comm, ZMod.coe_mul_inv_eq_one b (hcop N), mul_one]

/-- **Every positive rational twist has the status of the untwisted triangle.**  Here `c`
is any family of representatives of `a/b` (`b · c N ≡ a (mod 3^N)`).  Apply
`twistHaar_iff_of_mul` twice: `b·c ∼ a` and `a·1 ∼ a`. -/
@[blueprint (title := "Positive rational twists have the status of the powers of two")]
theorem twistHaar_rational_iff {a b : ℕ} (ha : 0 < a) {c : ℕ → ℕ}
    (hc : ∀ N, b * c N % 3^N = a % 3^N) : TwistHaar c ↔ TwistHaar (fun _ => 1) := by
  have hb : 0 < b := by
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · exfalso
      have h := hc (a + 1)
      have hlt : a < 3^(a+1) := (Nat.lt_succ_self a).trans (Nat.lt_pow_self (by norm_num))
      rw [zero_mul, Nat.zero_mod, Nat.mod_eq_of_lt hlt] at h
      omega
    · exact hb
  rw [← twistHaar_iff_of_mul (c' := fun _ => a) hb (fun N => (hc N).symm)]
  exact twistHaar_iff_of_mul (c' := fun _ => a) (c := fun _ => 1) ha (fun N => by simp)

end TwistRational

end NormalNumbers.ConjecturePoolDigits
