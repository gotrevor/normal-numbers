/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjecturePoolTopRuns

/-!
# Middle runs of `d·2^n`: the crux of word decay for `C₃`, decomposed for every `d`

`siteWordDecay_iff_twistZeroRuns` (`ConjecturePoolFurstenberg.lean`) reduces word decay for `C₃`,
under A2, to `TwistZeroRuns d` for every `d` prime to `6`: long runs of equal ternary digits `0` or
`2` in the integers `d·2^n` are rare.  This file removes, for every such `d`, the runs near either
end of the row, as `ConjecturePoolLowRuns` / `ConjecturePoolTopRuns` do for `d = 1`:

* bottom (3-adic, unconditional, from the proved `PadicTwoLogs.padicTwoLogs` with `a = d`):
  `exists_column_le_of_low_residue_d`;
* top (archimedean, from the cited `MatveevThreeLogs` with `u = d`): `exists_run_le_of_top_d`.

Headline: `siteWordDecay_iff_middleZeroRuns`, under A2 and Matveev,
`SiteWordDecay ↔ ∀ d prime to 6, MiddleZeroRunsD d (logCut 2) (logCut 1)`.
-/

namespace NormalNumbers.ConjecturePoolDigits

open Filter Topology

/-! ## Residues of `d·2^n` -/

theorem one_le_mod_of_not_three_dvd {d n j : ℕ} (hd : ¬ 3 ∣ d) (hj : j ≠ 0) :
    1 ≤ (d * 2^n) % 3^j := by
  rcases Nat.eq_zero_or_pos ((d * 2^n) % 3^j) with h0 | h0
  · exfalso
    have h3 : 3 ∣ d * 2^n := (dvd_pow_self 3 hj).trans (Nat.dvd_of_mod_eq_zero h0)
    rcases (Nat.Prime.dvd_mul Nat.prime_three).1 h3 with h | h
    · exact hd h
    · have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h
      norm_num at this
  · exact h0

theorem log_max_le_log_mul {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Real.log ((max a b : ℕ) : ℝ) ≤ Real.log a + Real.log b := by
  rw [← Real.log_mul (by positivity) (by positivity)]
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  apply Real.log_le_log (by positivity)
  rcases le_total a b with h | h
  · rw [max_eq_right h]; push_cast; nlinarith
  · rw [max_eq_left h]; push_cast; nlinarith

/-! ## The bottom: `p`-adic, unconditional -/

/-- **Low-offset runs of `d·2^n` are short.**  If the digits `σ, …, j-1` of `d·2^n` are all `0`
or all `2`, `3 ∤ d` and `3^j ≤ 2^n`, then `j ≤ C (1 + log(n+1))² (1 + log d + σ log 3)`. -/
theorem exists_column_le_of_low_residue_d : ∃ C : ℝ, 0 < C ∧ ∀ d n j σ : ℕ, 1 ≤ d → ¬ 3 ∣ d →
    3^j ≤ 2^n → ((d * 2^n) % 3^j < 3^σ ∨ 3^j - (d * 2^n) % 3^j < 3^σ) →
    (j : ℝ) ≤ C * (1 + Real.log ((n : ℝ) + 1))^2 * (1 + Real.log d + σ * Real.log 3) := by
  obtain ⟨C, hC, hbound⟩ := PadicTwoLogs.padicTwoLogs 2 le_rfl (by norm_num)
  refine ⟨C, hC, fun d n j σ hd1 hd3 hsite hlow => ?_⟩
  have hn0 : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
  have hP : 0 ≤ C * (1 + Real.log ((n : ℝ) + 1))^2 := mul_nonneg hC.le (sq_nonneg _)
  have hd0 : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd1)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hσ0 : 0 ≤ (σ : ℝ) * Real.log 3 := mul_nonneg (Nat.cast_nonneg σ) hlog3.le
  by_cases hj0 : j = 0
  · subst hj0
    simp only [Nat.cast_zero]
    exact mul_nonneg hP (by linarith)
  set R := (d * 2^n) % 3^j with hR
  have hRlt : R < 3^j := Nat.mod_lt _ (by positivity)
  have hR1 : 1 ≤ R := one_le_mod_of_not_three_dvd hd3 hj0
  have hRle : R ≤ d * 2^n := Nat.mod_le _ _
  have hdvd : 3^j ∣ d * 2^n - R := Nat.dvd_sub_mod _
  have hdvdZ : (3 : ℤ)^j ∣ (2 : ℤ)^n * d - R := by
    have : (((d * 2^n - R : ℕ)) : ℤ) = (2 : ℤ)^n * d - R := by
      push_cast [Nat.cast_sub hRle]; ring
    rw [← this]; exact_mod_cast hdvd
  have hlt : R < d * 2^n := by
    have : 2^n ≤ d * 2^n := Nat.le_mul_of_pos_left _ hd1
    omega
  have finish : ∀ x : ℕ, 1 ≤ x → x ≤ 3^σ →
      (j : ℝ) ≤ C * (1 + Real.log ((n : ℝ) + 1))^2 * (1 + Real.log ((max d x : ℕ) : ℝ)) →
      (j : ℝ) ≤ C * (1 + Real.log ((n : ℝ) + 1))^2 * (1 + Real.log d + σ * Real.log 3) := by
    intro x h1 h2 hj
    refine hj.trans (mul_le_mul_of_nonneg_left ?_ hP)
    have hm := log_max_le_log_mul hd1 h1
    have hx : Real.log x ≤ σ * Real.log 3 := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by exact_mod_cast h1) (by exact_mod_cast h2)
    linarith
  rcases hlow with h | h
  · have hne : (2 : ℤ)^n * d ≠ (R : ℤ) := by
      have : (R : ℤ) < (2 : ℤ)^n * d := by
        have := hlt; rw [mul_comm] at this; exact_mod_cast this
      exact ne_of_gt this
    have hmax : ((max |(d : ℤ)| |(R : ℤ)| : ℤ) : ℝ) = ((max d R : ℕ) : ℝ) := by
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      norm_cast
    have hj := hbound n j d R (by simpa using hne) (by simpa using hdvdZ)
    rw [hmax] at hj
    exact finish R hR1 h.le hj
  · set R' := 3^j - R with hR'
    have hR'1 : 1 ≤ R' := Nat.sub_pos_of_lt hRlt
    have hdvd' : (3 : ℤ)^j ∣ (2 : ℤ)^n * d - (-(R' : ℤ)) := by
      have : (2 : ℤ)^n * d - (-(R' : ℤ)) = ((2 : ℤ)^n * d - R) + 3^j := by
        rw [hR']; push_cast [Nat.cast_sub hRlt.le]; ring
      rw [this]; exact dvd_add hdvdZ (dvd_refl _)
    have hne : (2 : ℤ)^n * d ≠ -(R' : ℤ) := by
      have : (0 : ℤ) < (2 : ℤ)^n * d := by
        have : (0 : ℤ) < d := by exact_mod_cast hd1
        positivity
      have : (0 : ℤ) ≤ (R' : ℤ) := by positivity
      intro he; linarith
    have hmax : ((max |(d : ℤ)| |(-(R' : ℤ))| : ℤ) : ℝ) = ((max d R' : ℕ) : ℝ) := by
      rw [abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      norm_cast
    have hj := hbound n j d (-(R' : ℤ)) (by simpa using hne) (by simpa using hdvd')
    rw [hmax] at hj
    exact finish R' hR'1 h.le hj

/-- Sites whose run of `d·2^n` below position `j` reaches down into the bottom `σ` digits. -/
noncomputable def lowRunSitesD (d N σ : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (sites 2 3 N Set.univ).filter fun p =>
    (d * 2^p.1) % 3^p.2 < 3^σ ∨ 3^p.2 - (d * 2^p.1) % 3^p.2 < 3^σ

theorem exists_lowRunSitesD_card_le : ∃ C : ℝ, 0 < C ∧ ∀ d N σ : ℕ, 1 ≤ d → ¬ 3 ∣ d →
    ((lowRunSitesD d N σ).card : ℝ) ≤
      N * (C * (1 + Real.log ((N : ℝ) + 1))^2 * (1 + Real.log d + σ * Real.log 3)) := by
  classical
  obtain ⟨C, hC, hcol⟩ := exists_column_le_of_low_residue_d
  refine ⟨C, hC, fun d N σ hd1 hd3 => ?_⟩
  set B : ℝ := C * (1 + Real.log ((N : ℝ) + 1))^2 * (1 + Real.log d + σ * Real.log 3)
  have hd0 : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd1)
  have hσ : 0 ≤ 1 + Real.log d + (σ : ℝ) * Real.log 3 := by
    have : 0 ≤ (σ : ℝ) * Real.log 3 :=
      mul_nonneg (Nat.cast_nonneg σ) (Real.log_nonneg (by norm_num))
    linarith
  have hB0 : 0 ≤ B := mul_nonneg (mul_nonneg hC.le (sq_nonneg _)) hσ
  have hsub : lowRunSitesD d N σ ⊆ (Finset.Icc 1 N) ×ˢ (Finset.Icc 1 ⌊B⌋₊) := by
    rintro ⟨n, j⟩ hp
    obtain ⟨hs, hlow⟩ := Finset.mem_filter.1 hp
    obtain ⟨h1, h2, h3, h4, -⟩ := (mem_sites (by norm_num)).mp hs
    have hj := hcol d n j σ hd1 hd3 h4 hlow
    have hmono : C * (1 + Real.log ((n : ℝ) + 1))^2 * (1 + Real.log d + σ * Real.log 3) ≤ B := by
      have hn : ((n : ℝ) + 1) ≤ (N : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right h2 1
      have hl : Real.log ((n : ℝ) + 1) ≤ Real.log ((N : ℝ) + 1) :=
        Real.log_le_log (by positivity) hn
      have hl0 : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
      have : (1 + Real.log ((n : ℝ) + 1))^2 ≤ (1 + Real.log ((N : ℝ) + 1))^2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hC.le) hσ
    simp only [Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨h1, h2⟩, h3, Nat.le_floor (hj.trans hmono)⟩
  have hcard := Finset.card_le_card hsub
  simp only [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel] at hcard
  calc ((lowRunSitesD d N σ).card : ℝ) ≤ ((N * ⌊B⌋₊ : ℕ) : ℝ) := by exact_mod_cast hcard
    _ = N * (⌊B⌋₊ : ℝ) := by push_cast; ring
    _ ≤ N * B := by gcongr; exact Nat.floor_le hB0

/-- **Open node, every `d`: high-offset runs of `d·2^n`.** -/
def HighOffsetZeroRunsD (d : ℕ) (σ₀ : ℕ → ℕ) : Prop :=
  ∀ ε : ℚ, 0 < ε → ∃ r : ℕ, ∀ᶠ N in atTop,
    ((((twistRunSites d N r).filter fun p =>
        3^(σ₀ N) ≤ (d * 2^p.1) % 3^p.2 ∧ 3^(σ₀ N) ≤ 3^p.2 - (d * 2^p.1) % 3^p.2).card : ℕ) : ℚ) ≤
      ε * (sites 2 3 N Set.univ).card

/-- For `3 ∤ d` and admissible `σ₀`, `TwistZeroRuns d ↔ HighOffsetZeroRunsD d σ₀`
(unconditional). -/
theorem twistZeroRuns_iff_highOffsetD {d : ℕ} (hd1 : 1 ≤ d) (hd3 : ¬ 3 ∣ d) {σ₀ : ℕ → ℕ}
    (hσ : Tendsto (fun N : ℕ => (1 + (σ₀ N : ℝ)) * (1 + Real.log ((N : ℝ) + 1))^2 / N)
      atTop (𝓝 0)) :
    TwistZeroRuns d ↔ HighOffsetZeroRunsD d σ₀ := by
  classical
  constructor
  · intro h ε hε
    obtain ⟨r, hr⟩ := h ε hε
    refine ⟨r, ?_⟩
    filter_upwards [hr] with N hN
    refine le_trans ?_ hN
    exact_mod_cast Finset.card_filter_le _ _
  · intro h ε hε
    obtain ⟨r, hr⟩ := h (ε/2) (by positivity)
    obtain ⟨C, hC, hlow⟩ := exists_lowRunSitesD_card_le
    refine ⟨r, ?_⟩
    have hd0 : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd1)
    set D : ℝ := 1 + Real.log d with hD
    have hD1 : 1 ≤ D := by linarith
    have hεR : (0 : ℝ) < ε := by exact_mod_cast hε
    have hεC : (0 : ℝ) < (ε : ℝ) / (256 * C * D) := by
      have : 0 < 256 * C * D := by
        have : (0 : ℝ) < D := by linarith
        positivity
      exact div_pos hεR this
    have hsmall : ∀ᶠ N : ℕ in atTop,
        (1 + (σ₀ N : ℝ)) * (1 + Real.log ((N : ℝ) + 1))^2 / N < (ε : ℝ) / (256 * C * D) :=
      (tendsto_order.1 hσ).2 _ hεC
    filter_upwards [hr, hsmall, eventually_ge_atTop 4] with N hN hs h4
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hmass : (N : ℝ)^2 ≤ 64 * ((sites 2 3 N Set.univ).card : ℝ) := by
      exact_mod_cast ternary_sq_le_mass h4
    have hsub : twistRunSites d N r ⊆ ((twistRunSites d N r).filter fun p : ℕ × ℕ =>
        3^(σ₀ N) ≤ (d * 2^p.1) % 3^p.2 ∧ 3^(σ₀ N) ≤ 3^p.2 - (d * 2^p.1) % 3^p.2) ∪
          lowRunSitesD d N (σ₀ N) := by
      intro p hp
      by_cases hh : 3^(σ₀ N) ≤ (d * 2^p.1) % 3^p.2 ∧ 3^(σ₀ N) ≤ 3^p.2 - (d * 2^p.1) % 3^p.2
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hp, hh⟩)
      · refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hp).1, ?_⟩)
        by_cases h1 : 3^(σ₀ N) ≤ (d * 2^p.1) % 3^p.2
        · exact Or.inr (Nat.lt_of_not_le fun h2 => hh ⟨h1, h2⟩)
        · exact Or.inl (Nat.lt_of_not_le h1)
    have hcardU := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hlowN := hlow d N (σ₀ N) hd1 hd3
    have hlog3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
    have hL : 0 ≤ (1 + Real.log ((N : ℝ) + 1))^2 := sq_nonneg _
    have hσN : (1 + Real.log d + (σ₀ N : ℝ) * Real.log 3) ≤ 2 * D * (1 + (σ₀ N : ℝ)) := by
      have h1 : (σ₀ N : ℝ) * Real.log 3 ≤ (σ₀ N : ℝ) * 2 :=
        mul_le_mul_of_nonneg_left hlog3 (Nat.cast_nonneg _)
      have h2 : (σ₀ N : ℝ) * 2 ≤ 2 * D * (σ₀ N : ℝ) := by
        have : (0 : ℝ) ≤ σ₀ N := Nat.cast_nonneg _
        nlinarith
      have h3 : 1 + Real.log d ≤ 2 * D := by linarith
      nlinarith
    have hlowR : ((lowRunSitesD d N (σ₀ N)).card : ℝ) ≤ (ε / 2) * (N^2 / 64) := by
      refine hlowN.trans ?_
      rw [div_lt_iff₀ hNpos] at hs
      have h1 : C * (1 + Real.log ((N : ℝ) + 1))^2 * (1 + Real.log d + (σ₀ N : ℝ) * Real.log 3) ≤
          2 * C * D * ((1 + (σ₀ N : ℝ)) * (1 + Real.log ((N : ℝ) + 1))^2) := by
        have := mul_le_mul_of_nonneg_left hσN (mul_nonneg hC.le hL)
        nlinarith
      have h2 : 2 * C * D * ((1 + (σ₀ N : ℝ)) * (1 + Real.log ((N : ℝ) + 1))^2) ≤
          2 * C * D * ((ε : ℝ) / (256 * C * D) * N) := by
        apply mul_le_mul_of_nonneg_left hs.le
        have : (0 : ℝ) ≤ D := by linarith
        positivity
      have hC0 : C ≠ 0 := hC.ne'
      have hD0 : D ≠ 0 := by linarith
      have h3 : 2 * C * D * ((ε : ℝ) / (256 * C * D) * N) = (ε / 2) * (N / 64) := by
        field_simp; ring
      calc (N : ℝ) * (C * (1 + Real.log ((N : ℝ) + 1))^2 * (1 + Real.log d + (σ₀ N : ℝ) * Real.log 3))
          ≤ N * ((ε / 2) * (N / 64)) := by
            apply mul_le_mul_of_nonneg_left _ hNpos.le
            linarith [h1, h2, h3]
        _ = (ε / 2) * (N^2 / 64) := by ring
    have hNR : (((((twistRunSites d N r).filter fun p : ℕ × ℕ =>
        3^(σ₀ N) ≤ (d * 2^p.1) % 3^p.2 ∧ 3^(σ₀ N) ≤ 3^p.2 - (d * 2^p.1) % 3^p.2).card : ℕ) : ℚ) : ℝ) ≤
        ((ε / 2 * (sites 2 3 N Set.univ).card : ℚ) : ℝ) := by exact_mod_cast hN
    push_cast at hNR
    have hcardUR : ((twistRunSites d N r).card : ℝ) ≤
        ((((twistRunSites d N r).filter fun p : ℕ × ℕ =>
          3^(σ₀ N) ≤ (d * 2^p.1) % 3^p.2 ∧ 3^(σ₀ N) ≤ 3^p.2 - (d * 2^p.1) % 3^p.2).card : ℕ) : ℝ) +
        ((lowRunSitesD d N (σ₀ N)).card : ℝ) := by exact_mod_cast hcardU
    have hfin : ((twistRunSites d N r).card : ℝ) ≤ (ε : ℝ) * (sites 2 3 N Set.univ).card := by
      have : (ε / 2 : ℝ) * (N^2 / 64) ≤ (ε / 2) * (sites 2 3 N Set.univ).card := by
        apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
      linarith
    exact_mod_cast hfin

/-! ## The top: archimedean, from Matveev -/

theorem linform_eq_log_d (n j u v : ℕ) (hu : 1 ≤ u) (hv : 1 ≤ v) :
    ((n : ℤ) : ℝ) * Real.log ((2 : ℕ) : ℝ) + ((-(j : ℤ) : ℤ) : ℝ) * Real.log 3 +
        Real.log ((u : ℝ) / (v : ℝ)) =
      Real.log ((u : ℝ) * (2 : ℝ)^n / ((3 : ℝ)^j * v)) := by
  have hv0 : (0 : ℝ) < v := by exact_mod_cast hv
  have hu0 : (0 : ℝ) < u := by exact_mod_cast hu
  have e1 : Real.log ((u : ℝ) * (2 : ℝ)^n / ((3 : ℝ)^j * v)) =
      Real.log u + n * Real.log 2 - j * Real.log 3 - Real.log v := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) hv0.ne',
      Real.log_mul hu0.ne' (by positivity), Real.log_pow, Real.log_pow]; ring
  have e2 : Real.log ((u : ℝ) / (v : ℝ)) = Real.log u - Real.log v :=
    Real.log_div hu0.ne' hv0.ne'
  rw [e1, e2]; push_cast; ring

/-- **Runs of `d·2^n` near the top of the row are short** (conditional on Matveev). -/
theorem exists_run_le_of_top_d (hM : SparseIdentity.Literature.MatveevThreeLogs) :
    ∃ C : ℝ, 0 < C ∧ ∀ d n j σ : ℕ, 1 ≤ d → ¬ 3 ∣ d → 3^j ≤ 2^n →
      ((d * 2^n) % 3^j < 3^σ ∨ 3^j - (d * 2^n) % 3^j < 3^σ) →
      ((j : ℝ) - σ) * Real.log 3 ≤
        C * (1 + Real.log ((n : ℝ) + 1)) *
          (1 + Real.log d + Real.log (((d * 2^n / 3^j + 1 : ℕ) : ℝ))) + Real.log 2 := by
  obtain ⟨C, hC, hbound⟩ := hM 2 le_rfl
  refine ⟨C, hC, fun d n j σ hd1 hd3 hsite hlow => ?_⟩
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hd0 : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd1)
  have hX : 2^n ≤ d * 2^n := Nat.le_mul_of_pos_left _ hd1
  set q := d * 2^n / 3^j with hq
  have hq1 : 1 ≤ q := Nat.div_pos (hsite.trans hX) (by positivity)
  have hlogq : 0 ≤ Real.log (((q + 1 : ℕ) : ℝ)) := Real.log_nonneg (by norm_num)
  have hn1 : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
  have hCn : 0 ≤ C * (1 + Real.log ((n : ℝ) + 1)) := mul_nonneg hC.le (by linarith)
  have hX0 : 0 ≤ C * (1 + Real.log ((n : ℝ) + 1)) *
      (1 + Real.log d + Real.log (((q + 1 : ℕ) : ℝ))) := mul_nonneg hCn (by linarith)
  by_cases hj0 : j = 0
  · subst hj0
    have : (0 : ℝ) ≤ σ * Real.log 3 := mul_nonneg (Nat.cast_nonneg σ) hlog3.le
    simp only [Nat.cast_zero, zero_sub, neg_mul]
    linarith
  have hjn : j ≤ n := le_of_three_pow_le_two_pow hsite
  have hmax : (((max |(n : ℤ)| |(-(j : ℤ))| : ℤ)) : ℝ) = n := by
    rw [abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
      max_eq_left (by exact_mod_cast hjn)]
    simp
  set R := (d * 2^n) % 3^j with hR
  have hdiv : 3^j * q + R = d * 2^n := Nat.div_add_mod _ _
  have hRlt : R < 3^j := Nat.mod_lt _ (by positivity)
  have hR1 : 1 ≤ R := one_le_mod_of_not_three_dvd hd3 hj0
  have h3jR : (0 : ℝ) < (3 : ℝ)^j := by positivity
  have h3σ : (0 : ℝ) < (3 : ℝ)^σ := by positivity
  have hlogB : Real.log ((3 : ℝ)^σ / (3 : ℝ)^j) = ((σ : ℝ) - j) * Real.log 3 := by
    rw [Real.log_div h3σ.ne' h3jR.ne', Real.log_pow, Real.log_pow]; ring
  have hdivR : (d : ℝ) * (2 : ℝ)^n = (3 : ℝ)^j * q + R := by exact_mod_cast hdiv.symm
  -- the Matveev exponent with `max d v`, bounded by `log d + log (q+1)`
  have hmaxle : ∀ v : ℕ, 1 ≤ v → v ≤ q + 1 →
      C * (1 + Real.log ((n : ℝ) + 1)) * (1 + Real.log ((max d v : ℕ) : ℝ)) ≤
        C * (1 + Real.log ((n : ℝ) + 1)) * (1 + Real.log d + Real.log (((q + 1 : ℕ) : ℝ))) := by
    intro v hv1 hvq
    apply mul_le_mul_of_nonneg_left _ hCn
    have h1 := log_max_le_log_mul hd1 hv1
    have h2 : Real.log v ≤ Real.log (((q + 1 : ℕ) : ℝ)) :=
      Real.log_le_log (by exact_mod_cast hv1) (by exact_mod_cast hvq)
    linarith
  rcases hlow with h | h
  · -- zero run: `d 2^n = q 3^j + R`, `u/v = d/q`
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
    have hy : (d : ℝ) * (2 : ℝ)^n / ((3 : ℝ)^j * q) = 1 + (R : ℝ) / ((3 : ℝ)^j * q) := by
      rw [hdivR]; field_simp
    have hxpos : (0 : ℝ) < (R : ℝ) / ((3 : ℝ)^j * q) := by
      have : (0 : ℝ) < R := by exact_mod_cast hR1
      positivity
    have hne : Real.log ((d : ℝ) * (2 : ℝ)^n / ((3 : ℝ)^j * q)) ≠ 0 := by
      rw [hy]; exact (Real.log_pos (by linarith)).ne'
    have hM1 := hbound n (-(j : ℤ)) d q hd1 hq1 (by rw [linform_eq_log_d n j d q hd1 hq1]; exact hne)
    rw [linform_eq_log_d n j d q hd1 hq1, hmax] at hM1
    have hlogle : |Real.log ((d : ℝ) * (2 : ℝ)^n / ((3 : ℝ)^j * q))| ≤ (3 : ℝ)^σ / (3 : ℝ)^j := by
      rw [hy, abs_of_pos (Real.log_pos (by linarith))]
      refine (Real.log_le_sub_one_of_pos (by linarith)).trans ?_
      have hRσ : (R : ℝ) ≤ (3 : ℝ)^σ := by exact_mod_cast h.le
      have hq1R : (1 : ℝ) ≤ q := by exact_mod_cast hq1
      calc 1 + (R : ℝ) / ((3 : ℝ)^j * q) - 1 = (R : ℝ) / ((3 : ℝ)^j * q) := by ring
        _ ≤ (R : ℝ) / (3 : ℝ)^j := by
          apply div_le_div_of_nonneg_left (by positivity) h3jR
          nlinarith
        _ ≤ (3 : ℝ)^σ / (3 : ℝ)^j := by gcongr
    have hexp := hM1.trans hlogle
    have := (Real.le_log_iff_exp_le (by positivity)).2 hexp
    rw [hlogB] at this
    have hm := hmaxle q hq1 (by omega)
    linarith
  · -- run of `2`s: `d 2^n = (q+1) 3^j - R'`, `u/v = d/(q+1)`
    set R' := 3^j - R with hR'
    have hR'1 : 1 ≤ R' := Nat.sub_pos_of_lt hRlt
    have hdiv' : (d : ℝ) * (2 : ℝ)^n = (3 : ℝ)^j * ((q + 1 : ℕ) : ℝ) - R' := by
      have : ((R' : ℕ) : ℝ) = (3 : ℝ)^j - R := by
        rw [hR']; push_cast [Nat.cast_sub hRlt.le]; ring
      rw [this, hdivR]; push_cast; ring
    have hv0 : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := by positivity
    have hv2 : (2 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ q := by exact_mod_cast hq1
      push_cast; linarith
    set x : ℝ := (R' : ℝ) / ((3 : ℝ)^j * ((q + 1 : ℕ) : ℝ)) with hx
    have hR'j : (R' : ℝ) ≤ (3 : ℝ)^j := by
      have : R' ≤ 3^j := Nat.sub_le _ _
      exact_mod_cast this
    have hxpos : 0 < x := by
      have : (0 : ℝ) < R' := by exact_mod_cast hR'1
      positivity
    have hxhalf : x ≤ 1 / 2 := by
      rw [hx, div_le_iff₀ (by positivity)]
      nlinarith
    have hy : (d : ℝ) * (2 : ℝ)^n / ((3 : ℝ)^j * ((q + 1 : ℕ) : ℝ)) = 1 - x := by
      rw [hdiv', hx]; field_simp
    have hne : Real.log ((d : ℝ) * (2 : ℝ)^n / ((3 : ℝ)^j * ((q + 1 : ℕ) : ℝ))) ≠ 0 := by
      rw [hy]; exact (Real.log_neg (by linarith) (by linarith)).ne
    have hq1' : 1 ≤ q + 1 := by omega
    have hM1 := hbound n (-(j : ℤ)) d (q + 1) hd1 hq1'
      (by rw [linform_eq_log_d n j d (q + 1) hd1 hq1']; exact hne)
    rw [linform_eq_log_d n j d (q + 1) hd1 hq1', hmax] at hM1
    have hlogle : |Real.log ((d : ℝ) * (2 : ℝ)^n / ((3 : ℝ)^j * ((q + 1 : ℕ) : ℝ)))| ≤
        2 * ((3 : ℝ)^σ / (3 : ℝ)^j) := by
      rw [hy, abs_of_neg (Real.log_neg (by linarith) (by linarith))]
      have h1x : (0 : ℝ) < 1 - x := by linarith
      have hinv : -Real.log (1 - x) = Real.log ((1 - x)⁻¹) := by rw [Real.log_inv]
      rw [hinv]
      refine (Real.log_le_sub_one_of_pos (inv_pos.2 h1x)).trans ?_
      have hstep : (1 - x)⁻¹ - 1 ≤ 2 * x := by
        rw [inv_eq_one_div, div_sub_one h1x.ne', div_le_iff₀ h1x]
        nlinarith
      refine hstep.trans ?_
      have hR'σ : (R' : ℝ) ≤ (3 : ℝ)^σ := by exact_mod_cast h.le
      have : x ≤ (3 : ℝ)^σ / (3 : ℝ)^j := by
        rw [hx]
        calc (R' : ℝ) / ((3 : ℝ)^j * ((q + 1 : ℕ) : ℝ)) ≤ (R' : ℝ) / (3 : ℝ)^j := by
              apply div_le_div_of_nonneg_left (by positivity) h3jR
              nlinarith
          _ ≤ (3 : ℝ)^σ / (3 : ℝ)^j := by gcongr
      linarith
    have hexp := hM1.trans hlogle
    have := (Real.le_log_iff_exp_le (by positivity)).2 hexp
    rw [Real.log_mul (by norm_num) (by positivity), hlogB] at this
    have hm := hmaxle (q + 1) hq1' le_rfl
    linarith

/-- Sites of `d·2^n` in the top strip of depth `H` number at most `N·H`. -/
theorem card_le_of_top_strip_d (d N H : ℕ) (hd1 : 1 ≤ d) (S : Finset (ℕ × ℕ))
    (hS : ∀ p ∈ S, p ∈ sites 2 3 N Set.univ ∧ d * 2^p.1 / 3^p.2 < 3^H) : S.card ≤ N * H := by
  classical
  have hmaps : ∀ p ∈ S, (p.1, Nat.log 3 (d * 2^p.1) - p.2) ∈
      (Finset.Icc 1 N) ×ˢ (Finset.range H) := by
    rintro ⟨n, j⟩ hp
    obtain ⟨hs, hq⟩ := hS _ hp
    obtain ⟨h1, h2, h3, h4, -⟩ := (mem_sites (by norm_num)).mp hs
    try simp only at hq
    have hlt : d * 2^n < 3^(j + H) := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)] at hq
      rw [pow_add, mul_comm (3^j)]; exact hq
    have hpos : d * 2^n ≠ 0 := by positivity
    have hL := Nat.log_lt_of_lt_pow (b := 3) hpos hlt
    have hX : 2^n ≤ d * 2^n := Nat.le_mul_of_pos_left _ hd1
    have hj := Nat.le_log_of_pow_le (by norm_num) (h4.trans hX)
    simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
    omega
  have hinj : Set.InjOn (fun p : ℕ × ℕ => (p.1, Nat.log 3 (d * 2^p.1) - p.2))
      (S : Set (ℕ × ℕ)) := by
    rintro ⟨n, j⟩ hp ⟨n', j'⟩ hp' he
    obtain ⟨hs, -⟩ := hS _ hp
    obtain ⟨hs', -⟩ := hS _ hp'
    obtain ⟨-, -, -, h4, -⟩ := (mem_sites (by norm_num)).mp hs
    obtain ⟨-, -, -, h4', -⟩ := (mem_sites (by norm_num)).mp hs'
    simp only [Prod.mk.injEq] at he
    obtain ⟨he1, he2⟩ := he
    subst he1
    have hX : 2^n ≤ d * 2^n := Nat.le_mul_of_pos_left _ hd1
    have hj := Nat.le_log_of_pow_le (by norm_num) (h4.trans hX)
    have hj' := Nat.le_log_of_pow_le (by norm_num) (h4'.trans hX)
    simp only [Prod.mk.injEq, true_and]
    omega
  calc S.card ≤ ((Finset.Icc 1 N) ×ˢ (Finset.range H)).card :=
        Finset.card_le_card_of_injOn _ (fun p hp => hmaps p hp) hinj
    _ = N * H := by simp

/-- Top-anchored sites of `d·2^n` (as `TopAnchored`, for the integer `d·2^n`). -/
def TopAnchoredD (d τ r : ℕ) (p : ℕ × ℕ) : Prop :=
  ∃ j' ∈ Finset.range (p.1 + 1), ∃ σ ∈ Finset.range (p.2 + 1), σ + r = p.2 ∧ p.2 ≤ j' ∧
    3^j' ≤ 2^p.1 ∧ d * 2^p.1 / 3^j' < 3^τ ∧
      ((d * 2^p.1) % 3^j' < 3^σ ∨ 3^j' - (d * 2^p.1) % 3^j' ≤ 3^σ)

instance (d τ r : ℕ) : DecidablePred (TopAnchoredD d τ r) := fun p => by
  unfold TopAnchoredD; infer_instance

theorem exists_topAnchoredD_strip (hM : SparseIdentity.Literature.MatveevThreeLogs) :
    ∃ C : ℝ, 0 < C ∧ ∀ d N τ r n j : ℕ, 1 ≤ d → ¬ 3 ∣ d → n ≤ N →
      TopAnchoredD d τ r (n, j) →
      d * 2^n / 3^j <
        3^(τ + 2 + ⌊C * (1 + Real.log ((N : ℝ) + 1)) * (1 + Real.log d + τ)⌋₊) := by
  obtain ⟨C, hC, hrun⟩ := exists_run_le_of_top_d hM
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog3' : 1 ≤ Real.log 3 := by
    rw [← Real.exp_le_exp, Real.exp_log (by norm_num)]
    have h := Real.exp_one_lt_d9; linarith
  have hlog2 : Real.log 2 ≤ Real.log 3 := Real.log_le_log (by norm_num) (by norm_num)
  refine ⟨C, hC, fun d N τ r n j hd1 hd3 hnN hta => ?_⟩
  obtain ⟨j', -, σ, -, hσ, hjj', hsite, hq, hrunj'⟩ := hta
  simp only at hσ hjj' hsite hq hrunj'
  have hd0 : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd1)
  have hlow' : (d * 2^n) % 3^j' < 3^(σ + 1) ∨ 3^j' - (d * 2^n) % 3^j' < 3^(σ + 1) := by
    rcases hrunj' with h | h
    · exact Or.inl (h.trans (Nat.pow_lt_pow_right (by norm_num) (by omega)))
    · exact Or.inr (lt_of_le_of_lt h (Nat.pow_lt_pow_right (by norm_num) (by omega)))
  have hb := hrun d n j' (σ + 1) hd1 hd3 hsite hlow'
  have hq1 : d * 2^n / 3^j' + 1 ≤ 3^τ := hq
  have hlogq : Real.log (((d * 2^n / 3^j' + 1 : ℕ) : ℝ)) ≤ τ * Real.log 3 := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hq1)
  have hlogn : Real.log ((n : ℝ) + 1) ≤ Real.log ((N : ℝ) + 1) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hnN 1)
  have hlogn0 : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
  have hlogN0 : 0 ≤ Real.log ((N : ℝ) + 1) := Real.log_nonneg (by
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N; linarith)
  have hlogq0 : 0 ≤ Real.log (((d * 2^n / 3^j' + 1 : ℕ) : ℝ)) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ ((d * 2^n / 3^j' + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 _
    exact this)
  have hτ0 : (0 : ℝ) ≤ τ := Nat.cast_nonneg τ
  set B : ℝ := C * (1 + Real.log ((N : ℝ) + 1)) * (1 + Real.log d + τ) with hB
  have hB0 : 0 ≤ B := mul_nonneg (mul_nonneg hC.le (by linarith)) (by linarith)
  have hlen : (j' : ℝ) - σ ≤ B + 2 := by
    -- `1 + log d + log(q+1) ≤ (1 + log d + τ) log 3`
    have hin : 1 + Real.log d + Real.log (((d * 2^n / 3^j' + 1 : ℕ) : ℝ)) ≤
        (1 + Real.log d + τ) * Real.log 3 := by nlinarith
    have h1 : C * (1 + Real.log ((n : ℝ) + 1)) *
          (1 + Real.log d + Real.log (((d * 2^n / 3^j' + 1 : ℕ) : ℝ))) ≤
        B * Real.log 3 := by
      rw [hB]
      have hA : C * (1 + Real.log ((n : ℝ) + 1)) ≤ C * (1 + Real.log ((N : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) hC.le
      calc C * (1 + Real.log ((n : ℝ) + 1)) *
            (1 + Real.log d + Real.log (((d * 2^n / 3^j' + 1 : ℕ) : ℝ)))
          ≤ C * (1 + Real.log ((N : ℝ) + 1)) * ((1 + Real.log d + τ) * Real.log 3) :=
            mul_le_mul hA hin (by linarith) (mul_nonneg hC.le (by linarith))
        _ = C * (1 + Real.log ((N : ℝ) + 1)) * (1 + Real.log d + τ) * Real.log 3 := by ring
    have h2 : ((j' : ℝ) - (σ + 1 : ℕ)) * Real.log 3 ≤ (B + 1) * Real.log 3 := by
      have := hb.trans (add_le_add h1 le_rfl)
      nlinarith
    have h3 := le_of_mul_le_mul_right h2 hlog3
    push_cast at h3
    linarith
  have hjj : j' ≤ j + 2 + ⌊B⌋₊ := by
    have hfl : B < (⌊B⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one B
    have : (j' : ℝ) < (j : ℝ) + 2 + ⌊B⌋₊ + 1 := by
      have : (σ : ℝ) ≤ j := by exact_mod_cast (show σ ≤ j by omega)
      linarith
    have : j' < j + 2 + ⌊B⌋₊ + 1 := by exact_mod_cast this
    omega
  have hlt : d * 2^n < 3^(j' + τ) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)] at hq
    rw [pow_add, mul_comm (3^j')]; exact hq
  rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
  calc d * 2^n < 3^(j' + τ) := hlt
    _ ≤ 3^(τ + 2 + ⌊B⌋₊ + j) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- **Open node, every `d`: middle runs of `d·2^n`.**  Runs starting at or above offset `σ₀(N)`
that do not reach the top `τ₀(N)` digits.  Believed true for every `d` prime to `6` (it
follows from normality of `C₃`).  Mechanism: none known (see `MiddleZeroRuns`). -/
def MiddleZeroRunsD (d : ℕ) (σ₀ τ₀ : ℕ → ℕ) : Prop :=
  ∀ ε : ℚ, 0 < ε → ∃ r : ℕ, ∀ᶠ N in atTop,
    ((((twistRunSites d N r).filter fun p =>
        (3^(σ₀ N) ≤ (d * 2^p.1) % 3^p.2 ∧ 3^(σ₀ N) ≤ 3^p.2 - (d * 2^p.1) % 3^p.2) ∧
          ¬ TopAnchoredD d (τ₀ N) r p).card : ℕ) : ℚ) ≤
      ε * (sites 2 3 N Set.univ).card

theorem highOffsetD_iff_middleD (hM : SparseIdentity.Literature.MatveevThreeLogs) {d : ℕ}
    (hd1 : 1 ≤ d) (hd3 : ¬ 3 ∣ d) {σ₀ τ₀ : ℕ → ℕ}
    (hτ : Tendsto (fun N : ℕ => (1 + (τ₀ N : ℝ)) * (1 + Real.log ((N : ℝ) + 1)) / N)
      atTop (𝓝 0)) :
    HighOffsetZeroRunsD d σ₀ ↔ MiddleZeroRunsD d σ₀ τ₀ := by
  classical
  constructor
  · intro h ε hε
    obtain ⟨r, hr⟩ := h ε hε
    refine ⟨r, ?_⟩
    filter_upwards [hr] with N hN
    refine le_trans ?_ hN
    have : ((twistRunSites d N r).filter fun p =>
        (3^(σ₀ N) ≤ (d * 2^p.1) % 3^p.2 ∧ 3^(σ₀ N) ≤ 3^p.2 - (d * 2^p.1) % 3^p.2) ∧
          ¬ TopAnchoredD d (τ₀ N) r p) ⊆ ((twistRunSites d N r).filter fun p =>
        3^(σ₀ N) ≤ (d * 2^p.1) % 3^p.2 ∧ 3^(σ₀ N) ≤ 3^p.2 - (d * 2^p.1) % 3^p.2) := by
      intro p hp
      simp only [Finset.mem_filter] at hp ⊢
      exact ⟨hp.1, hp.2.1⟩
    exact_mod_cast Finset.card_le_card this
  · intro h ε hε
    obtain ⟨r, hr⟩ := h (ε/2) (by positivity)
    obtain ⟨C, hC, hstrip⟩ := exists_topAnchoredD_strip hM
    refine ⟨r, ?_⟩
    have hd0 : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd1)
    set D : ℝ := 1 + Real.log d with hD
    have hD1 : 1 ≤ D := by linarith
    have hεR : (0 : ℝ) < ε := by exact_mod_cast hε
    have hK : (0 : ℝ) < 128 * (C + 2) * D := by
      have : (0 : ℝ) < D := by linarith
      have : (0 : ℝ) < C + 2 := by linarith
      positivity
    have hεC : (0 : ℝ) < (ε : ℝ) / (128 * (C + 2) * D) := div_pos hεR hK
    have hsmall : ∀ᶠ N : ℕ in atTop,
        (1 + (τ₀ N : ℝ)) * (1 + Real.log ((N : ℝ) + 1)) / N < (ε : ℝ) / (128 * (C + 2) * D) :=
      (tendsto_order.1 hτ).2 _ hεC
    filter_upwards [hr, hsmall, eventually_ge_atTop 4] with N hN hs h4
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hmass : (N : ℝ)^2 ≤ 64 * ((sites 2 3 N Set.univ).card : ℝ) := by
      exact_mod_cast ternary_sq_le_mass h4
    have hL0 : 0 ≤ Real.log ((N : ℝ) + 1) := Real.log_nonneg (by linarith)
    set L : ℝ := Real.log ((N : ℝ) + 1) with hL
    set H : ℕ := τ₀ N + 2 + ⌊C * (1 + L) * (1 + Real.log d + (τ₀ N : ℝ))⌋₊ with hH
    set A := (twistRunSites d N r).filter fun p : ℕ × ℕ =>
        3^(σ₀ N) ≤ (d * 2^p.1) % 3^p.2 ∧ 3^(σ₀ N) ≤ 3^p.2 - (d * 2^p.1) % 3^p.2 with hA
    set M := (twistRunSites d N r).filter fun p : ℕ × ℕ =>
        (3^(σ₀ N) ≤ (d * 2^p.1) % 3^p.2 ∧ 3^(σ₀ N) ≤ 3^p.2 - (d * 2^p.1) % 3^p.2) ∧
          ¬ TopAnchoredD d (τ₀ N) r p with hMdef
    set T := (twistRunSites d N r).filter fun p : ℕ × ℕ => TopAnchoredD d (τ₀ N) r p with hT
    have hsub : A ⊆ M ∪ T := by
      intro p hp
      simp only [hA, hMdef, hT, Finset.mem_filter, Finset.mem_union] at hp ⊢
      by_cases ht : TopAnchoredD d (τ₀ N) r p
      · exact Or.inr ⟨hp.1, ht⟩
      · exact Or.inl ⟨hp.1, hp.2, ht⟩
    have hTcard : T.card ≤ N * H := by
      apply card_le_of_top_strip_d d N H hd1
      rintro ⟨n, j⟩ hp
      simp only [hT, Finset.mem_filter] at hp
      have hs : (n, j) ∈ sites 2 3 N Set.univ := (Finset.mem_filter.1 hp.1).1
      obtain ⟨-, h2, -, -, -⟩ := (mem_sites (by norm_num)).mp hs
      exact ⟨hs, hstrip d N (τ₀ N) r n j hd1 hd3 h2 hp.2⟩
    have hτ0 : (0 : ℝ) ≤ τ₀ N := Nat.cast_nonneg _
    have hHR : (H : ℝ) ≤ (C + 2) * D * ((1 + (τ₀ N : ℝ)) * (1 + L)) := by
      have hfl : (⌊C * (1 + L) * (1 + Real.log d + (τ₀ N : ℝ))⌋₊ : ℝ) ≤
          C * (1 + L) * (1 + Real.log d + (τ₀ N : ℝ)) :=
        Nat.floor_le (mul_nonneg (mul_nonneg hC.le (by linarith)) (by linarith))
      have hexp : (H : ℝ) = (τ₀ N : ℝ) + 2 +
          (⌊C * (1 + L) * (1 + Real.log d + (τ₀ N : ℝ))⌋₊ : ℝ) := by
        rw [hH]; push_cast; ring
      rw [hexp]
      have e1 : 1 + Real.log d + (τ₀ N : ℝ) ≤ D * (1 + (τ₀ N : ℝ)) := by
        rw [hD]; nlinarith
      have e2 : C * (1 + L) * (1 + Real.log d + (τ₀ N : ℝ)) ≤
          C * D * ((1 + (τ₀ N : ℝ)) * (1 + L)) := by
        have := mul_le_mul_of_nonneg_left e1 (mul_nonneg hC.le (by linarith : (0:ℝ) ≤ 1 + L))
        nlinarith
      have e3 : (τ₀ N : ℝ) + 2 ≤ 2 * D * ((1 + (τ₀ N : ℝ)) * (1 + L)) := by
        have h1 : 1 + (τ₀ N : ℝ) ≤ (1 + (τ₀ N : ℝ)) * (1 + L) := by nlinarith
        have e4 : (0 : ℝ) ≤ (1 + (τ₀ N : ℝ)) * (1 + L) := mul_nonneg (by linarith) (by linarith)
        have e5 := mul_le_mul_of_nonneg_right hD1 e4
        nlinarith
      nlinarith
    have hTR : (T.card : ℝ) ≤ (ε / 2) * (N^2 / 64) := by
      have h1 : (T.card : ℝ) ≤ N * H := by exact_mod_cast hTcard
      rw [div_lt_iff₀ hNpos] at hs
      have hCD : (0 : ℝ) ≤ (C + 2) * D := by
        have : (0 : ℝ) ≤ D := by linarith
        have : (0 : ℝ) ≤ C + 2 := by linarith
        positivity
      have h2 : (C + 2) * D * ((1 + (τ₀ N : ℝ)) * (1 + L)) ≤
          (C + 2) * D * ((ε : ℝ) / (128 * (C + 2) * D) * N) :=
        mul_le_mul_of_nonneg_left hs.le hCD
      have h3 : (C + 2) * D * ((ε : ℝ) / (128 * (C + 2) * D) * N) = (ε / 2) * (N / 64) := by
        have : C + 2 ≠ 0 := by linarith
        have : D ≠ 0 := by linarith
        field_simp; ring
      calc (T.card : ℝ) ≤ N * H := h1
        _ ≤ N * ((ε / 2) * (N / 64)) := by
            apply mul_le_mul_of_nonneg_left _ hNpos.le; linarith
        _ = (ε / 2) * (N^2 / 64) := by ring
    have hNR : (((M.card : ℕ) : ℚ) : ℝ) ≤ ((ε / 2 * (sites 2 3 N Set.univ).card : ℚ) : ℝ) := by
      exact_mod_cast hN
    push_cast at hNR
    have hcardU : (A.card : ℝ) ≤ (M.card : ℝ) + (T.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hfin : (A.card : ℝ) ≤ (ε : ℝ) * (sites 2 3 N Set.univ).card := by
      have : (ε / 2 : ℝ) * (N^2 / 64) ≤ (ε / 2) * (sites 2 3 N Set.univ).card := by
        apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
      linarith
    exact_mod_cast hfin

/-- For `3 ∤ d`: `TwistZeroRuns d ↔ MiddleZeroRunsD d (logCut 2) (logCut 1)` (Matveev). -/
theorem twistZeroRuns_iff_middleD (hM : SparseIdentity.Literature.MatveevThreeLogs) {d : ℕ}
    (hd1 : 1 ≤ d) (hd3 : ¬ 3 ∣ d) :
    TwistZeroRuns d ↔ MiddleZeroRunsD d (logCut 2) (logCut 1) := by
  rw [twistZeroRuns_iff_highOffsetD hd1 hd3 (σ₀ := logCut 2) (tendsto_logCut 2)]
  apply highOffsetD_iff_middleD hM hd1 hd3
  simpa only [pow_one] using tendsto_logCut 1

/-- **Under A2 and Matveev, word decay for `C₃` is exactly decay of the middle runs of every
`d·2^n`, `d` prime to `6`**: runs of equal ternary digits `0` or `2` that start above offset
`N/(1+log(N+1))³` and stay below depth `N/(1+log(N+1))²` from the top of the row.  The runs near
either end are controlled: 3-adically by the proved two-logarithm bound, archimedeanly by Matveev. -/
@[blueprint (title := "Under A2 and Matveev, ternary word decay for powers of two is decay of the middle runs of d·2^n")]
theorem siteWordDecay_iff_middleZeroRuns (hF : FurstenbergAtomlessRigidity)
    (hM : SparseIdentity.Literature.MatveevThreeLogs) :
    SiteWordDecay ↔ ∀ d : ℕ, 1 ≤ d → Nat.Coprime d 6 → MiddleZeroRunsD d (logCut 2) (logCut 1) := by
  rw [siteWordDecay_iff_twistZeroRuns hF]
  have h3 : ∀ d : ℕ, Nat.Coprime d 6 → ¬ 3 ∣ d := by
    intro d hc h3
    have : Nat.Coprime 3 6 := Nat.Coprime.coprime_dvd_left h3 hc
    exact absurd this (by decide)
  constructor
  · intro h d hd hc
    exact (twistZeroRuns_iff_middleD hM hd (h3 d hc)).1 (h d hd hc)
  · intro h d hd hc
    exact (twistZeroRuns_iff_middleD hM hd (h3 d hc)).2 (h d hd hc)

end NormalNumbers.ConjecturePoolDigits
