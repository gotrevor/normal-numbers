/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjecturePoolPureReset
import NormalNumbers.PadicTwoLogsAssembly

/-!
# Low-offset runs of the powers of two are short (Theorem R2 at `c = 1`, unconditional)

A run of zeros occupying the ternary digits `σ, …, j-1` of `2^n` means `2^n mod 3^j < 3^σ`,
so `3^j` divides `2^n - R` with `R < 3^σ`.  The 3-adic bound for linear forms in two logarithms,
proved in this repository as `PadicTwoLogs.padicTwoLogs` (Bugeaud–Laurent shape), gives
`j ≤ C (1 + log(n+1))² (1 + σ log 3)`.  Runs of `2`s are the same with `-R`.

So the runs that start in the bottom `σ₀(N)` digits, for any `σ₀` with
`σ₀ (log N)² = o(N)`, lie in a strip of vanishing share.  This removes, for `c = 1`, the
mechanism of the known exceptional twists (resets at small residues).  What is left of
`TwistZeroRuns 1` is exactly `HighOffsetZeroRuns σ₀`: runs that start above `σ₀(N)`.

* `exists_column_le_of_low_residue`: the run bound, from `padicTwoLogs`.
* `exists_lowRunSites_card_le`: at most `N · C (1 + log(N+1))² (1 + σ log 3)` low-offset sites.
* `twistZeroRuns_one_iff_highOffset`: for admissible `σ₀`, `TwistZeroRuns 1 ↔ HighOffsetZeroRuns σ₀`.
-/

namespace NormalNumbers.ConjecturePoolDigits

open Filter Topology

/-- **Low-offset runs are short.**  If the digits `σ, …, j-1` of `2^n` are all `0`
(`2^n mod 3^j < 3^σ`) or all `2` (`3^j - 2^n mod 3^j < 3^σ`), and `3^j ≤ 2^n`, then
`j ≤ C (1 + log(n+1))² (1 + σ log 3)`, with an absolute constant `C`. -/
theorem exists_column_le_of_low_residue : ∃ C : ℝ, 0 < C ∧ ∀ n j σ : ℕ, 3^j ≤ 2^n →
    (2^n % 3^j < 3^σ ∨ 3^j - 2^n % 3^j < 3^σ) →
    (j : ℝ) ≤ C * (1 + Real.log ((n : ℝ) + 1))^2 * (1 + σ * Real.log 3) := by
  obtain ⟨C, hC, hbound⟩ := PadicTwoLogs.padicTwoLogs 2 le_rfl (by norm_num)
  refine ⟨C, hC, fun n j σ hsite hlow => ?_⟩
  have hP : 0 ≤ C * (1 + Real.log ((n : ℝ) + 1))^2 := by positivity
  by_cases hj0 : j = 0
  · subst hj0
    simp only [Nat.cast_zero]
    have : 0 ≤ 1 + (σ : ℝ) * Real.log 3 := by positivity
    positivity
  set R := 2^n % 3^j with hR
  have hRlt : R < 3^j := Nat.mod_lt _ (by positivity)
  have hRle : R ≤ 2^n := Nat.mod_le _ _
  have hdvd : 3^j ∣ 2^n - R := Nat.dvd_sub_mod _
  have hdvdZ : (3 : ℤ)^j ∣ (2 : ℤ)^n - R := by
    have : (((2^n - R : ℕ)) : ℤ) = (2 : ℤ)^n - R := by push_cast [Nat.cast_sub hRle]; ring
    rw [← this]; exact_mod_cast hdvd
  have hlog3σ : Real.log ((3 : ℝ)^σ) = σ * Real.log 3 := by rw [Real.log_pow]
  have finish : ∀ x : ℝ, 1 ≤ x → x ≤ 3^σ →
      (j : ℝ) ≤ C * (1 + Real.log ((n : ℝ) + 1))^2 * (1 + Real.log x) →
      (j : ℝ) ≤ C * (1 + Real.log ((n : ℝ) + 1))^2 * (1 + σ * Real.log 3) := by
    intro x h1 h2 hj
    refine hj.trans (mul_le_mul_of_nonneg_left ?_ hP)
    have := Real.log_le_log (by linarith) h2
    rw [hlog3σ] at this
    linarith
  rcases hlow with h | h
  · -- zero run: `b = R`
    have hR1 : 1 ≤ R := by
      rcases Nat.eq_zero_or_pos R with h0 | h0
      · exfalso
        have h3 : 3 ∣ 2^n := (dvd_pow_self 3 hj0).trans (Nat.dvd_of_mod_eq_zero h0)
        have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3
        norm_num at this
      · exact h0
    have hR1Z : (1 : ℤ) ≤ R := by exact_mod_cast hR1
    have hne : (2 : ℤ)^n * 1 ≠ (R : ℤ) := by
      have : (R : ℤ) < (2 : ℤ)^n := by exact_mod_cast hRlt.trans_le hsite
      intro he; rw [mul_one] at he; linarith
    have hmax : ((max |(1 : ℤ)| |(R : ℤ)| : ℤ) : ℝ) = R := by simp [max_eq_right hR1Z]
    have hj := hbound n j 1 R (by simpa using hne) (by simpa using hdvdZ)
    exact finish _ (by rw [hmax]; exact_mod_cast hR1) (by rw [hmax]; exact_mod_cast h.le) hj
  · -- run of `2`s: `b = -(3^j - R)`
    set R' := 3^j - R with hR'
    have hR'1 : 1 ≤ R' := Nat.sub_pos_of_lt hRlt
    have hR'1Z : (1 : ℤ) ≤ R' := by exact_mod_cast hR'1
    have hdvd' : (3 : ℤ)^j ∣ (2 : ℤ)^n * 1 - (-(R' : ℤ)) := by
      have : (2 : ℤ)^n * 1 - (-(R' : ℤ)) = ((2 : ℤ)^n - R) + 3^j := by
        rw [hR']; push_cast [Nat.cast_sub hRlt.le]; ring
      rw [this]; exact dvd_add hdvdZ (dvd_refl _)
    have hne : (2 : ℤ)^n * 1 ≠ -(R' : ℤ) := by
      have : (0 : ℤ) < (2 : ℤ)^n := by positivity
      have : (0 : ℤ) ≤ (R' : ℤ) := by positivity
      intro he; rw [mul_one] at he; linarith
    have hmax : ((max |(1 : ℤ)| |(-(R' : ℤ))| : ℤ) : ℝ) = R' := by simp [max_eq_right hR'1Z]
    have hj := hbound n j 1 (-(R' : ℤ)) (by simpa using hne) (by simpa using hdvd')
    exact finish _ (by rw [hmax]; exact_mod_cast hR'1) (by rw [hmax]; exact_mod_cast h.le) hj

/-- Sites whose run below position `j` starts within the bottom `σ` digits. -/
noncomputable def lowRunSites (N σ : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (sites 2 3 N Set.univ).filter fun p =>
    2^p.1 % 3^p.2 < 3^σ ∨ 3^p.2 - 2^p.1 % 3^p.2 < 3^σ

theorem exists_lowRunSites_card_le : ∃ C : ℝ, 0 < C ∧ ∀ N σ : ℕ,
    ((lowRunSites N σ).card : ℝ) ≤
      N * (C * (1 + Real.log ((N : ℝ) + 1))^2 * (1 + σ * Real.log 3)) := by
  classical
  obtain ⟨C, hC, hcol⟩ := exists_column_le_of_low_residue
  refine ⟨C, hC, fun N σ => ?_⟩
  set B : ℝ := C * (1 + Real.log ((N : ℝ) + 1))^2 * (1 + σ * Real.log 3)
  have hB0 : 0 ≤ B := by positivity
  have hsub : lowRunSites N σ ⊆ (Finset.Icc 1 N) ×ˢ (Finset.Icc 1 ⌊B⌋₊) := by
    rintro ⟨n, j⟩ hp
    obtain ⟨hs, hlow⟩ := Finset.mem_filter.1 hp
    obtain ⟨h1, h2, h3, h4, -⟩ := (mem_sites (by norm_num)).mp hs
    have hj := hcol n j σ h4 hlow
    have hmono : C * (1 + Real.log ((n : ℝ) + 1))^2 * (1 + σ * Real.log 3) ≤ B := by
      have hn : ((n : ℝ) + 1) ≤ (N : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right h2 1
      have hl : Real.log ((n : ℝ) + 1) ≤ Real.log ((N : ℝ) + 1) :=
        Real.log_le_log (by positivity) hn
      have hn0 : (0 : ℝ) ≤ n := by positivity
      have hl0 : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
      have hσ : 0 ≤ 1 + (σ : ℝ) * Real.log 3 := by positivity
      have : (1 + Real.log ((n : ℝ) + 1))^2 ≤ (1 + Real.log ((N : ℝ) + 1))^2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hC.le) hσ
    simp only [Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨h1, h2⟩, h3, Nat.le_floor (hj.trans hmono)⟩
  have hcard := Finset.card_le_card hsub
  simp only [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel] at hcard
  calc ((lowRunSites N σ).card : ℝ) ≤ ((N * ⌊B⌋₊ : ℕ) : ℝ) := by exact_mod_cast hcard
    _ = N * (⌊B⌋₊ : ℝ) := by push_cast; ring
    _ ≤ N * B := by gcongr; exact Nat.floor_le hB0

/-- **Open node: high-offset runs of the powers of two.**  Sites at scale `r` (runs of `≥ r`
equal digits `0` or `2` below position `j` of `2^n`) whose run starts at or above offset
`σ₀(N)`, i.e. `3^σ₀ ≤ 2^n mod 3^j` and `3^σ₀ ≤ 3^j - 2^n mod 3^j`, carry a vanishing share.
For admissible `σ₀` this is equivalent to `TwistZeroRuns 1` (`twistZeroRuns_one_iff_highOffset`).
Conjectural (it follows from normality of `C₃`).  Mechanism: none known.  The 3-adic
two-logarithm bound gives nothing here, since it bounds a run by its offset; the archimedean
bound (Baker on `2^n ≈ Q·3^j`) bounds a run by its distance to the top of the row; the open
runs are those far from both ends. -/
def HighOffsetZeroRuns (σ₀ : ℕ → ℕ) : Prop :=
  ∀ ε : ℚ, 0 < ε → ∃ r : ℕ, ∀ᶠ N in atTop,
    ((((twistRunSites 1 N r).filter fun p =>
        3^(σ₀ N) ≤ 2^p.1 % 3^p.2 ∧ 3^(σ₀ N) ≤ 3^p.2 - 2^p.1 % 3^p.2).card : ℕ) : ℚ) ≤
      ε * (sites 2 3 N Set.univ).card

/-- **The `c = 1` input removes every low-offset run.**  For any cut `σ₀` with
`(1 + σ₀(N)) (1 + log(N+1))² = o(N)`, word-run decay for the powers of two is exactly
decay of the runs starting above `σ₀(N)`. -/
@[blueprint (title := "For powers of two, only high-offset ternary runs remain open")]
theorem twistZeroRuns_one_iff_highOffset {σ₀ : ℕ → ℕ}
    (hσ : Tendsto (fun N : ℕ => (1 + (σ₀ N : ℝ)) * (1 + Real.log ((N : ℝ) + 1))^2 / N)
      atTop (𝓝 0)) :
    TwistZeroRuns 1 ↔ HighOffsetZeroRuns σ₀ := by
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
    obtain ⟨C, hC, hlow⟩ := exists_lowRunSites_card_le
    refine ⟨r, ?_⟩
    -- the low part is eventually at most `ε/2` of the triangle
    have hεC : (0 : ℝ) < (ε : ℝ) / (256 * C) := by
      have : (0 : ℝ) < ε := by exact_mod_cast hε
      positivity
    have hsmall : ∀ᶠ N : ℕ in atTop,
        (1 + (σ₀ N : ℝ)) * (1 + Real.log ((N : ℝ) + 1))^2 / N < (ε : ℝ) / (256 * C) :=
      (tendsto_order.1 hσ).2 _ hεC
    filter_upwards [hr, hsmall, eventually_ge_atTop 4] with N hN hs h4
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hmass : (N : ℝ)^2 ≤ 64 * ((sites 2 3 N Set.univ).card : ℝ) := by
      exact_mod_cast ternary_sq_le_mass h4
    have hsub : twistRunSites 1 N r ⊆ ((twistRunSites 1 N r).filter fun p : ℕ × ℕ =>
        3^(σ₀ N) ≤ 2^p.1 % 3^p.2 ∧ 3^(σ₀ N) ≤ 3^p.2 - 2^p.1 % 3^p.2) ∪ lowRunSites N (σ₀ N) := by
      intro p hp
      by_cases hh : 3^(σ₀ N) ≤ 2^p.1 % 3^p.2 ∧ 3^(σ₀ N) ≤ 3^p.2 - 2^p.1 % 3^p.2
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hp, hh⟩)
      · refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hp).1, ?_⟩)
        by_cases h1 : 3^(σ₀ N) ≤ 2^p.1 % 3^p.2
        · exact Or.inr (Nat.lt_of_not_le fun h2 => hh ⟨h1, h2⟩)
        · exact Or.inl (Nat.lt_of_not_le h1)
    have hcardU := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hlowN := hlow N (σ₀ N)
    have hlog3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
    have hL : 0 ≤ (1 + Real.log ((N : ℝ) + 1))^2 := sq_nonneg _
    have hσN : (1 + (σ₀ N : ℝ) * Real.log 3) ≤ 2 * (1 + (σ₀ N : ℝ)) := by
      have : (σ₀ N : ℝ) * Real.log 3 ≤ (σ₀ N : ℝ) * 2 :=
        mul_le_mul_of_nonneg_left hlog3 (by positivity)
      linarith
    have hεR : (0 : ℝ) < ε := by exact_mod_cast hε
    have hlowR : ((lowRunSites N (σ₀ N)).card : ℝ) ≤ (ε / 2) * (N^2 / 64) := by
      refine hlowN.trans ?_
      rw [div_lt_iff₀ hNpos] at hs
      have h1 : C * (1 + Real.log ((N : ℝ) + 1))^2 * (1 + (σ₀ N : ℝ) * Real.log 3) ≤
          2 * C * ((1 + (σ₀ N : ℝ)) * (1 + Real.log ((N : ℝ) + 1))^2) := by
        have := mul_le_mul_of_nonneg_left hσN (mul_nonneg hC.le hL)
        nlinarith
      have h2 : 2 * C * ((1 + (σ₀ N : ℝ)) * (1 + Real.log ((N : ℝ) + 1))^2) ≤
          2 * C * ((ε : ℝ) / (256 * C) * N) :=
        mul_le_mul_of_nonneg_left hs.le (by positivity)
      have hC0 : C ≠ 0 := hC.ne'
      have h3 : 2 * C * ((ε : ℝ) / (256 * C) * N) = (ε / 2) * (N / 64) := by
        field_simp; ring
      calc (N : ℝ) * (C * (1 + Real.log ((N : ℝ) + 1))^2 * (1 + (σ₀ N : ℝ) * Real.log 3))
          ≤ N * ((ε / 2) * (N / 64)) := by
            apply mul_le_mul_of_nonneg_left _ hNpos.le
            linarith [h1, h2, h3]
        _ = (ε / 2) * (N^2 / 64) := by ring
    have hNR : (((((twistRunSites 1 N r).filter fun p : ℕ × ℕ =>
        3^(σ₀ N) ≤ 2^p.1 % 3^p.2 ∧ 3^(σ₀ N) ≤ 3^p.2 - 2^p.1 % 3^p.2).card : ℕ) : ℚ) : ℝ) ≤
        ((ε / 2 * (sites 2 3 N Set.univ).card : ℚ) : ℝ) := by exact_mod_cast hN
    push_cast at hNR
    have hcardUR : ((twistRunSites 1 N r).card : ℝ) ≤
        ((((twistRunSites 1 N r).filter fun p : ℕ × ℕ =>
          3^(σ₀ N) ≤ 2^p.1 % 3^p.2 ∧ 3^(σ₀ N) ≤ 3^p.2 - 2^p.1 % 3^p.2).card : ℕ) : ℝ) +
        ((lowRunSites N (σ₀ N)).card : ℝ) := by exact_mod_cast hcardU
    have htot : ((twistRunSites 1 N r).card : ℝ) ≤
        (ε / 2) * (sites 2 3 N Set.univ).card + (ε / 2) * (N^2 / 64) := by linarith
    have hfin : ((twistRunSites 1 N r).card : ℝ) ≤ (ε : ℝ) * (sites 2 3 N Set.univ).card := by
      have : (ε / 2 : ℝ) * (N^2 / 64) ≤ (ε / 2) * (sites 2 3 N Set.univ).card := by
        apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
      linarith
    exact_mod_cast hfin

end NormalNumbers.ConjecturePoolDigits
