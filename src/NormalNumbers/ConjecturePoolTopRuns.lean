/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjecturePoolLowRuns
import NormalNumbers.SparseIdentity

/-!
# Runs of the powers of two near the top of the row (the archimedean twin of R2)

A run of zeros occupying the ternary digits `σ, …, j-1` of `2^n` means
`2^n = q·3^j + R` with `1 ≤ R < 3^σ`, so `2^n / (q·3^j)` is within `3^(σ-j)` of `1`: a small
linear form `n log 2 - j log 3 - log q`.  A run of `2`s is the same with `2^n = (q+1)·3^j - R'`.
Matveev's lower bound for three logarithms (cited as the named hypothesis
`SparseIdentity.Literature.MatveevThreeLogs`) then bounds the run length `j - σ` by
`C (1 + log(n+1)) (1 + log(q+1))`.  Here `q = ⌊2^n / 3^j⌋` measures the depth of the run's top
below the top of the row: **a run whose top is near the top of the row is short.**

This is the archimedean twin of `exists_column_le_of_low_residue` (R2, 3-adic, unconditional):
there, a run whose bottom is near the bottom of the row is short.  Together they confine the open
content of `TwistZeroRuns 1` to runs far from both ends of the row.

* `exists_run_le_of_top`: the run bound, from Matveev.
-/

namespace NormalNumbers.ConjecturePoolDigits

open Filter Topology

/-- `j ≤ n` at every site of the powers of two. -/
theorem le_of_three_pow_le_two_pow {n j : ℕ} (h : 3^j ≤ 2^n) : j ≤ n := by
  by_contra hlt
  push Not at hlt
  have h1 : 2^n ≤ 3^n := Nat.pow_le_pow_left (by norm_num) n
  have h2 : 3^n < 3^j := Nat.pow_lt_pow_right (by norm_num) hlt
  omega

/-- The linear form of a site, written as one logarithm. -/
theorem linform_eq_log (n j v : ℕ) (hv : 1 ≤ v) :
    ((n : ℤ) : ℝ) * Real.log ((2 : ℕ) : ℝ) + ((-(j : ℤ) : ℤ) : ℝ) * Real.log 3 +
        Real.log (((1 : ℕ) : ℝ) / (v : ℝ)) =
      Real.log ((2 : ℝ)^n / ((3 : ℝ)^j * v)) := by
  have hv0 : (0 : ℝ) < v := by exact_mod_cast hv
  have e1 : Real.log ((2 : ℝ)^n / ((3 : ℝ)^j * v)) =
      n * Real.log 2 - j * Real.log 3 - Real.log v := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) hv0.ne',
      Real.log_pow, Real.log_pow]; ring
  have e2 : Real.log (((1 : ℕ) : ℝ) / (v : ℝ)) = - Real.log v := by
    rw [Nat.cast_one, one_div, Real.log_inv]
  rw [e1, e2]; push_cast; ring

/-- **Runs near the top of the row are short** (conditional on Matveev).  If the digits
`σ, …, j-1` of `2^n` are all `0` or all `2` and `3^j ≤ 2^n`, then
`(j - σ) log 3 ≤ C (1 + log(n+1)) (1 + log(⌊2^n/3^j⌋ + 1)) + log 2`. -/
theorem exists_run_le_of_top (hM : SparseIdentity.Literature.MatveevThreeLogs) :
    ∃ C : ℝ, 0 < C ∧ ∀ n j σ : ℕ, 3^j ≤ 2^n →
      (2^n % 3^j < 3^σ ∨ 3^j - 2^n % 3^j < 3^σ) →
      ((j : ℝ) - σ) * Real.log 3 ≤
        C * (1 + Real.log ((n : ℝ) + 1)) * (1 + Real.log (((2^n / 3^j + 1 : ℕ) : ℝ))) +
          Real.log 2 := by
  obtain ⟨C, hC, hbound⟩ := hM 2 le_rfl
  refine ⟨C, hC, fun n j σ hsite hlow => ?_⟩
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set q := 2^n / 3^j with hq
  have hq1 : 1 ≤ q := Nat.div_pos hsite (by positivity)
  have hlogq : 0 ≤ Real.log (((q + 1 : ℕ) : ℝ)) := Real.log_nonneg (by norm_num)
  have hn1 : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
  have hX0 : 0 ≤ C * (1 + Real.log ((n : ℝ) + 1)) * (1 + Real.log (((q + 1 : ℕ) : ℝ))) := by
    positivity
  by_cases hj0 : j = 0
  · subst hj0
    have : (0 : ℝ) ≤ σ * Real.log 3 := by positivity
    simp only [Nat.cast_zero, zero_sub, neg_mul]
    linarith
  have hjn : j ≤ n := le_of_three_pow_le_two_pow hsite
  have hmax : (((max |(n : ℤ)| |(-(j : ℤ))| : ℤ)) : ℝ) = n := by
    rw [abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
      max_eq_left (by exact_mod_cast hjn)]
    simp
  set R := 2^n % 3^j with hR
  have hdiv : 3^j * q + R = 2^n := Nat.div_add_mod _ _
  have hRlt : R < 3^j := Nat.mod_lt _ (by positivity)
  have hR1 : 1 ≤ R := by
    rcases Nat.eq_zero_or_pos R with h0 | h0
    · exfalso
      have h3 : 3 ∣ 2^n := (dvd_pow_self 3 hj0).trans (Nat.dvd_of_mod_eq_zero h0)
      have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3
      norm_num at this
    · exact h0
  have h3jR : (0 : ℝ) < (3 : ℝ)^j := by positivity
  have h3σ : (0 : ℝ) < (3 : ℝ)^σ := by positivity
  -- `log (3^σ / 3^j) = (σ - j) log 3`
  have hlogB : Real.log ((3 : ℝ)^σ / (3 : ℝ)^j) = ((σ : ℝ) - j) * Real.log 3 := by
    rw [Real.log_div h3σ.ne' h3jR.ne', Real.log_pow, Real.log_pow]; ring
  rcases hlow with h | h
  · -- zero run: `2^n = q 3^j + R`, `u/v = 1/q`
    have hy : (2 : ℝ)^n / ((3 : ℝ)^j * q) = 1 + (R : ℝ) / ((3 : ℝ)^j * q) := by
      have : ((2 : ℝ))^n = (3 : ℝ)^j * q + R := by exact_mod_cast hdiv.symm
      have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
      rw [this]; field_simp
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
    have hxpos : (0 : ℝ) < (R : ℝ) / ((3 : ℝ)^j * q) := by
      have : (0 : ℝ) < R := by exact_mod_cast hR1
      positivity
    have hne : Real.log ((2 : ℝ)^n / ((3 : ℝ)^j * q)) ≠ 0 := by
      rw [hy]; exact (Real.log_pos (by linarith)).ne'
    have hM1 := hbound n (-(j : ℤ)) 1 q le_rfl hq1 (by rw [linform_eq_log n j q hq1]; exact hne)
    rw [linform_eq_log n j q hq1, hmax, max_eq_right hq1] at hM1
    have hlogle : |Real.log ((2 : ℝ)^n / ((3 : ℝ)^j * q))| ≤ (3 : ℝ)^σ / (3 : ℝ)^j := by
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
    have hqq : Real.log ((q : ℕ) : ℝ) ≤ Real.log (((q + 1 : ℕ) : ℝ)) :=
      Real.log_le_log (by exact_mod_cast hq1) (by push_cast; linarith)
    have hmono : C * (1 + Real.log ((n : ℝ) + 1)) * (1 + Real.log ((q : ℕ) : ℝ)) ≤
        C * (1 + Real.log ((n : ℝ) + 1)) * (1 + Real.log (((q + 1 : ℕ) : ℝ))) := by
      have : 0 ≤ C * (1 + Real.log ((n : ℝ) + 1)) := by positivity
      exact mul_le_mul_of_nonneg_left (by linarith) this
    linarith
  · -- run of `2`s: `2^n = (q+1) 3^j - R'`, `u/v = 1/(q+1)`
    set R' := 3^j - R with hR'
    have hR'1 : 1 ≤ R' := Nat.sub_pos_of_lt hRlt
    have hdiv' : ((2 : ℝ))^n = (3 : ℝ)^j * ((q + 1 : ℕ) : ℝ) - R' := by
      have : ((R' : ℕ) : ℝ) = (3 : ℝ)^j - R := by
        rw [hR']; push_cast [Nat.cast_sub hRlt.le]; ring
      rw [this]
      have : ((2 : ℝ))^n = (3 : ℝ)^j * q + R := by exact_mod_cast hdiv.symm
      rw [this]; push_cast; ring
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
    have hy : (2 : ℝ)^n / ((3 : ℝ)^j * ((q + 1 : ℕ) : ℝ)) = 1 - x := by
      rw [hdiv', hx]; field_simp
    have hne : Real.log ((2 : ℝ)^n / ((3 : ℝ)^j * ((q + 1 : ℕ) : ℝ))) ≠ 0 := by
      rw [hy]; exact (Real.log_neg (by linarith) (by linarith)).ne
    have hq1' : 1 ≤ q + 1 := by omega
    have hM1 := hbound n (-(j : ℤ)) 1 (q + 1) le_rfl hq1'
      (by rw [linform_eq_log n j (q + 1) hq1']; exact hne)
    rw [linform_eq_log n j (q + 1) hq1', hmax, max_eq_right hq1'] at hM1
    have hlogle : |Real.log ((2 : ℝ)^n / ((3 : ℝ)^j * ((q + 1 : ℕ) : ℝ)))| ≤
        2 * ((3 : ℝ)^σ / (3 : ℝ)^j) := by
      rw [hy, abs_of_neg (Real.log_neg (by linarith) (by linarith))]
      -- `-log(1-x) = log(1/(1-x)) ≤ 1/(1-x) - 1 = x/(1-x) ≤ 2x`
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
    linarith

/-! ## Top-anchored runs lie in a thin top strip -/

/-- Sites in the top strip of depth `H` (`⌊2^n/3^j⌋ < 3^H`) number at most `N·H`. -/
theorem card_le_of_top_strip (N H : ℕ) (S : Finset (ℕ × ℕ))
    (hS : ∀ p ∈ S, p ∈ sites 2 3 N Set.univ ∧ 2^p.1 / 3^p.2 < 3^H) : S.card ≤ N * H := by
  classical
  have hmaps : ∀ p ∈ S, (p.1, Nat.log 3 (2^p.1) - p.2) ∈ (Finset.Icc 1 N) ×ˢ (Finset.range H) := by
    rintro ⟨n, j⟩ hp
    obtain ⟨hs, hq⟩ := hS _ hp
    obtain ⟨h1, h2, h3, h4, -⟩ := (mem_sites (by norm_num)).mp hs
    have hlt : 2^n < 3^(j + H) := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)] at hq
      rw [pow_add, mul_comm]; exact hq
    have hL := Nat.log_lt_of_lt_pow (b := 3) (by positivity) hlt
    have hj := Nat.le_log_of_pow_le (by norm_num) h4
    simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
    omega
  have hinj : Set.InjOn (fun p : ℕ × ℕ => (p.1, Nat.log 3 (2^p.1) - p.2)) (S : Set (ℕ × ℕ)) := by
    rintro ⟨n, j⟩ hp ⟨n', j'⟩ hp' he
    obtain ⟨hs, -⟩ := hS _ hp
    obtain ⟨hs', -⟩ := hS _ hp'
    obtain ⟨-, -, -, h4, -⟩ := (mem_sites (by norm_num)).mp hs
    obtain ⟨-, -, -, h4', -⟩ := (mem_sites (by norm_num)).mp hs'
    simp only [Prod.mk.injEq] at he
    obtain ⟨he1, he2⟩ := he
    subst he1
    have hj := Nat.le_log_of_pow_le (by norm_num) h4
    have hj' := Nat.le_log_of_pow_le (by norm_num) h4'
    simp only [Prod.mk.injEq, true_and]
    omega
  calc S.card ≤ ((Finset.Icc 1 N) ×ˢ (Finset.range H)).card :=
        Finset.card_le_card_of_injOn _ (fun p hp => hmaps p hp) hinj
    _ = N * H := by simp

/-- A site `(n, j)` is **top-anchored at depth `τ`** (scale `r`) when the digits `j-r, …, j'-1`
of `2^n` are all `0` or all `2` for some column `j' ≥ j` whose quotient `⌊2^n/3^j'⌋` is
`< 3^τ`: the run through the window below `j` reaches the top `τ` digits of the row. -/
def TopAnchored (τ r : ℕ) (p : ℕ × ℕ) : Prop :=
  ∃ j' ∈ Finset.range (p.1 + 1), ∃ σ ∈ Finset.range (p.2 + 1), σ + r = p.2 ∧ p.2 ≤ j' ∧
    3^j' ≤ 2^p.1 ∧ 2^p.1 / 3^j' < 3^τ ∧ (2^p.1 % 3^j' < 3^σ ∨ 3^j' - 2^p.1 % 3^j' ≤ 3^σ)

instance (τ r : ℕ) : DecidablePred (TopAnchored τ r) := fun p => by
  unfold TopAnchored; infer_instance

/-- **Top-anchored runs are confined to a top strip** (conditional on Matveev).  There is `C`
with: every top-anchored site of row `n ≤ N` has `⌊2^n/3^j⌋ < 3^H`, where
`H = τ + 2 + ⌊C (1 + log(N+1)) (1 + τ)⌋`. -/
theorem exists_topAnchored_strip (hM : SparseIdentity.Literature.MatveevThreeLogs) :
    ∃ C : ℝ, 0 < C ∧ ∀ N τ r n j : ℕ, 1 ≤ n → n ≤ N → TopAnchored τ r (n, j) →
      2^n / 3^j < 3^(τ + 2 + ⌊C * (1 + Real.log ((N : ℝ) + 1)) * (1 + τ)⌋₊) := by
  obtain ⟨C, hC, hrun⟩ := exists_run_le_of_top hM
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog3' : 1 ≤ Real.log 3 := by
    have := Real.add_one_le_exp 1
    rw [← Real.exp_le_exp, Real.exp_log (by norm_num)]
    have h := Real.exp_one_lt_d9; linarith
  have hlog2 : Real.log 2 ≤ Real.log 3 := Real.log_le_log (by norm_num) (by norm_num)
  refine ⟨2 * C + 2, by positivity, fun N τ r n j hn1 hnN hta => ?_⟩
  obtain ⟨j', -, σ, -, hσ, hjj', hsite, hq, hrunj'⟩ := hta
  simp only at hσ hjj' hsite hq hrunj'
  have hlow : 2^n % 3^j' < 3^σ ∨ 3^j' - 2^n % 3^j' < 3^(σ + 1) := by
    rcases hrunj' with h | h
    · exact Or.inl h
    · right; calc 3^j' - 2^n % 3^j' ≤ 3^σ := h
        _ < 3^(σ + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hlow' : 2^n % 3^j' < 3^(σ + 1) ∨ 3^j' - 2^n % 3^j' < 3^(σ + 1) := by
    rcases hlow with h | h
    · exact Or.inl (h.trans (Nat.pow_lt_pow_right (by norm_num) (by omega)))
    · exact Or.inr h
  have hb := hrun n j' (σ + 1) hsite hlow'
  -- `log(q + 1) ≤ τ log 3`
  have hq1 : 2^n / 3^j' + 1 ≤ 3^τ := hq
  have hlogq : Real.log (((2^n / 3^j' + 1 : ℕ) : ℝ)) ≤ τ * Real.log 3 := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hq1)
  have hlogn : Real.log ((n : ℝ) + 1) ≤ Real.log ((N : ℝ) + 1) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hnN 1)
  have hlogn0 : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
  have hlogq0 : 0 ≤ Real.log (((2^n / 3^j' + 1 : ℕ) : ℝ)) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ ((2^n / 3^j' + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 _
    exact this)
  -- the run length `j' - σ` is at most `2C (1 + log(N+1)) (1 + τ) + 2`
  have hlogN0 : 0 ≤ Real.log ((N : ℝ) + 1) := Real.log_nonneg (by
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N; linarith)
  set B : ℝ := (2 * C + 2) * (1 + Real.log ((N : ℝ) + 1)) * (1 + τ) with hB
  have hτ0 : (0 : ℝ) ≤ τ := Nat.cast_nonneg τ
  have hlen : (j' : ℝ) - σ ≤ B + 2 := by
    have h1 : C * (1 + Real.log ((n : ℝ) + 1)) * (1 + Real.log (((2^n / 3^j' + 1 : ℕ) : ℝ))) ≤
        C * (1 + Real.log ((N : ℝ) + 1)) * ((1 + τ) * Real.log 3) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hC.le) _ (by linarith)
        (mul_nonneg hC.le (by linarith))
      nlinarith
    have h2 : ((j' : ℝ) - (σ + 1 : ℕ)) * Real.log 3 ≤
        (C * (1 + Real.log ((N : ℝ) + 1)) * (1 + τ) + 1) * Real.log 3 := by
      have := hb.trans (add_le_add h1 le_rfl)
      nlinarith
    have h3 := le_of_mul_le_mul_right h2 hlog3
    push_cast at h3
    have h4 : C * (1 + Real.log ((N : ℝ) + 1)) * (1 + τ) ≤ B := by
      rw [hB]
      have : 0 ≤ (1 + Real.log ((N : ℝ) + 1)) * (1 + τ) := mul_nonneg (by linarith) (by linarith)
      nlinarith
    linarith
  -- so `j' - j < ⌊B⌋ + 2`, and `2^n < 3^(j' + τ) ≤ 3^(j + τ + 2 + ⌊B⌋)`
  have hB0 : 0 ≤ B := mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have hjj : j' ≤ j + 2 + ⌊B⌋₊ := by
    have hfl : B < (⌊B⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one B
    have : (j' : ℝ) < (j : ℝ) + 2 + ⌊B⌋₊ + 1 := by
      have : (σ : ℝ) ≤ j := by exact_mod_cast (show σ ≤ j by omega)
      linarith
    have : j' < j + 2 + ⌊B⌋₊ + 1 := by exact_mod_cast this
    omega
  have hlt : 2^n < 3^(j' + τ) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)] at hq
    rw [pow_add, mul_comm]; exact hq
  rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
  calc 2^n < 3^(j' + τ) := hlt
    _ ≤ 3^(τ + 2 + ⌊B⌋₊ + j) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-! ## The open content: runs far from both ends of the row -/

/-- **Open node: middle runs of the powers of two.**  Sites at scale `r` whose run starts at or
above offset `σ₀(N)` (as in `HighOffsetZeroRuns`) and does not reach the top `τ₀(N)` digits of
the row (`¬ TopAnchored`) carry a vanishing share.  For admissible cuts this is equivalent to
`TwistZeroRuns 1` (`twistZeroRuns_one_iff_middle`, conditional on Matveev).
Conjectural (it follows from normality of `C₃`).  Mechanism: none known.  A middle run
is a solution of `2^n = Q·3^j + R` with `Q ≥ 3^(τ₀)` and `3^(σ₀) ≤ R < 3^σ`: three terms, two
of them large, where linear forms in logarithms give nothing and the Subspace theorem
(Corvaja–Zannier) bounds each run's length by `o(n)` but not how often runs occur. -/
def MiddleZeroRuns (σ₀ τ₀ : ℕ → ℕ) : Prop :=
  ∀ ε : ℚ, 0 < ε → ∃ r : ℕ, ∀ᶠ N in atTop,
    ((((twistRunSites 1 N r).filter fun p =>
        (3^(σ₀ N) ≤ 2^p.1 % 3^p.2 ∧ 3^(σ₀ N) ≤ 3^p.2 - 2^p.1 % 3^p.2) ∧
          ¬ TopAnchored (τ₀ N) r p).card : ℕ) : ℚ) ≤
      ε * (sites 2 3 N Set.univ).card

/-- For admissible `τ₀` (`(1 + τ₀(N)) (1 + log(N+1)) = o(N)`), removing the top-anchored runs
costs nothing (conditional on Matveev). -/
theorem highOffset_iff_middle (hM : SparseIdentity.Literature.MatveevThreeLogs) {σ₀ τ₀ : ℕ → ℕ}
    (hτ : Tendsto (fun N : ℕ => (1 + (τ₀ N : ℝ)) * (1 + Real.log ((N : ℝ) + 1)) / N)
      atTop (𝓝 0)) :
    HighOffsetZeroRuns σ₀ ↔ MiddleZeroRuns σ₀ τ₀ := by
  classical
  constructor
  · intro h ε hε
    obtain ⟨r, hr⟩ := h ε hε
    refine ⟨r, ?_⟩
    filter_upwards [hr] with N hN
    refine le_trans ?_ hN
    have : ((twistRunSites 1 N r).filter fun p =>
        (3^(σ₀ N) ≤ 2^p.1 % 3^p.2 ∧ 3^(σ₀ N) ≤ 3^p.2 - 2^p.1 % 3^p.2) ∧
          ¬ TopAnchored (τ₀ N) r p) ⊆ ((twistRunSites 1 N r).filter fun p =>
        3^(σ₀ N) ≤ 2^p.1 % 3^p.2 ∧ 3^(σ₀ N) ≤ 3^p.2 - 2^p.1 % 3^p.2) := by
      intro p hp
      simp only [Finset.mem_filter] at hp ⊢
      exact ⟨hp.1, hp.2.1⟩
    exact_mod_cast Finset.card_le_card this
  · intro h ε hε
    obtain ⟨r, hr⟩ := h (ε/2) (by positivity)
    obtain ⟨C, hC, hstrip⟩ := exists_topAnchored_strip hM
    refine ⟨r, ?_⟩
    have hεR : (0 : ℝ) < ε := by exact_mod_cast hε
    have hεC : (0 : ℝ) < (ε : ℝ) / (128 * (C + 2)) := by positivity
    have hsmall : ∀ᶠ N : ℕ in atTop,
        (1 + (τ₀ N : ℝ)) * (1 + Real.log ((N : ℝ) + 1)) / N < (ε : ℝ) / (128 * (C + 2)) :=
      (tendsto_order.1 hτ).2 _ hεC
    filter_upwards [hr, hsmall, eventually_ge_atTop 4] with N hN hs h4
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hmass : (N : ℝ)^2 ≤ 64 * ((sites 2 3 N Set.univ).card : ℝ) := by
      exact_mod_cast ternary_sq_le_mass h4
    set L : ℝ := Real.log ((N : ℝ) + 1) with hL
    have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
    set H : ℕ := τ₀ N + 2 + ⌊C * (1 + L) * (1 + (τ₀ N : ℝ))⌋₊ with hH
    set A := (twistRunSites 1 N r).filter fun p : ℕ × ℕ =>
        3^(σ₀ N) ≤ 2^p.1 % 3^p.2 ∧ 3^(σ₀ N) ≤ 3^p.2 - 2^p.1 % 3^p.2 with hA
    set M := (twistRunSites 1 N r).filter fun p : ℕ × ℕ =>
        (3^(σ₀ N) ≤ 2^p.1 % 3^p.2 ∧ 3^(σ₀ N) ≤ 3^p.2 - 2^p.1 % 3^p.2) ∧
          ¬ TopAnchored (τ₀ N) r p with hMdef
    set T := (twistRunSites 1 N r).filter fun p : ℕ × ℕ => TopAnchored (τ₀ N) r p with hT
    have hsub : A ⊆ M ∪ T := by
      intro p hp
      simp only [hA, hMdef, hT, Finset.mem_filter, Finset.mem_union] at hp ⊢
      by_cases ht : TopAnchored (τ₀ N) r p
      · exact Or.inr ⟨hp.1, ht⟩
      · exact Or.inl ⟨hp.1, hp.2, ht⟩
    have hTcard : T.card ≤ N * H := by
      apply card_le_of_top_strip
      rintro ⟨n, j⟩ hp
      simp only [hT, Finset.mem_filter] at hp
      have hs : (n, j) ∈ sites 2 3 N Set.univ := (Finset.mem_filter.1 hp.1).1
      obtain ⟨h1, h2, -, -, -⟩ := (mem_sites (by norm_num)).mp hs
      exact ⟨hs, hstrip N (τ₀ N) r n j h1 h2 hp.2⟩
    -- `H ≤ (C + 2) (1 + L) (1 + τ₀)`
    have hHR : (H : ℝ) ≤ (C + 2) * ((1 + (τ₀ N : ℝ)) * (1 + L)) := by
      have hfl : (⌊C * (1 + L) * (1 + (τ₀ N : ℝ))⌋₊ : ℝ) ≤ C * (1 + L) * (1 + (τ₀ N : ℝ)) :=
        Nat.floor_le (by positivity)
      have hτ0 : (0 : ℝ) ≤ τ₀ N := Nat.cast_nonneg _
      rw [hH]; push_cast
      nlinarith
    have hTR : (T.card : ℝ) ≤ (ε / 2) * (N^2 / 64) := by
      have h1 : (T.card : ℝ) ≤ N * H := by exact_mod_cast hTcard
      rw [div_lt_iff₀ hNpos] at hs
      have h2 : (C + 2) * ((1 + (τ₀ N : ℝ)) * (1 + L)) ≤ (C + 2) * ((ε : ℝ) / (128 * (C + 2)) * N) :=
        mul_le_mul_of_nonneg_left hs.le (by positivity)
      have h3 : (C + 2) * ((ε : ℝ) / (128 * (C + 2)) * N) = (ε / 2) * (N / 64) := by
        have : C + 2 ≠ 0 := by positivity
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

/-! ## Explicit admissible cuts -/

theorem tendsto_one_add_log_pow_div (k : ℕ) :
    Tendsto (fun N : ℕ => (1 + Real.log ((N : ℝ) + 1))^k / N) atTop (𝓝 0) := by
  have h := Real.tendsto_pow_log_div_mul_add_atTop (Real.exp 1)⁻¹ (-1) k
    (inv_ne_zero (Real.exp_pos 1).ne')
  have hx : Tendsto (fun N : ℕ => Real.exp 1 * ((N : ℝ) + 1)) atTop atTop :=
    Tendsto.const_mul_atTop (Real.exp_pos 1)
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine (h.comp hx).congr fun N => ?_
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  simp only [Function.comp]
  rw [Real.log_mul (Real.exp_pos 1).ne' hN.ne', Real.log_exp]
  congr 1
  field_simp
  ring

/-- The cut `⌊N / (1 + log(N+1))^(k+1)⌋`. -/
noncomputable def logCut (k N : ℕ) : ℕ := ⌊(N : ℝ) / (1 + Real.log ((N : ℝ) + 1))^(k+1)⌋₊

theorem tendsto_logCut (k : ℕ) :
    Tendsto (fun N : ℕ => (1 + (logCut k N : ℝ)) * (1 + Real.log ((N : ℝ) + 1))^k / N)
      atTop (𝓝 0) := by
  have hL : Tendsto (fun N : ℕ => (1 + Real.log ((N : ℝ) + 1))⁻¹) atTop (𝓝 0) := by
    refine tendsto_inv_atTop_zero.comp ?_
    refine tendsto_atTop_add_const_left _ 1 ?_
    exact Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hsum := (tendsto_one_add_log_pow_div k).add hL
  rw [add_zero] at hsum
  refine squeeze_zero' (Eventually.of_forall fun N => ?_) ?_ hsum
  · have h0 : 0 ≤ Real.log ((N : ℝ) + 1) := Real.log_nonneg (by
      have : (0 : ℝ) ≤ N := Nat.cast_nonneg N; linarith)
    exact div_nonneg (mul_nonneg (by positivity) (pow_nonneg (by linarith) _)) (Nat.cast_nonneg _)
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  set L := Real.log ((N : ℝ) + 1)
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  have h1L : (0 : ℝ) < 1 + L := by linarith
  have hfl : (logCut k N : ℝ) ≤ (N : ℝ) / (1 + L)^(k+1) := Nat.floor_le (by positivity)
  rw [add_mul, add_div, one_mul]
  have : (logCut k N : ℝ) * (1 + L)^k / N ≤ (1 + L)⁻¹ := by
    rw [div_le_iff₀ hNpos]
    calc (logCut k N : ℝ) * (1 + L)^k ≤ (N : ℝ) / (1 + L)^(k+1) * (1 + L)^k :=
          mul_le_mul_of_nonneg_right hfl (by positivity)
      _ = (1 + L)⁻¹ * N := by
          rw [pow_succ]; field_simp
  linarith

/-- **For powers of two, only the middle runs remain open** (conditional on Matveev's bound for
three logarithms).  `TwistZeroRuns 1`, the `d = 1` instance of the arithmetic content of the
crux, is equivalent to decay of the runs that start above offset `N / (1 + log(N+1))³`
(R2, `p`-adic, unconditional) and stay below depth `N / (1 + log(N+1))²` from the top of the
row (the archimedean twin). -/
@[blueprint (title := "For powers of two, only ternary runs far from both ends of the row remain open")]
theorem twistZeroRuns_one_iff_middle (hM : SparseIdentity.Literature.MatveevThreeLogs) :
    TwistZeroRuns 1 ↔ MiddleZeroRuns (logCut 2) (logCut 1) := by
  rw [twistZeroRuns_one_iff_highOffset (σ₀ := logCut 2) (tendsto_logCut 2)]
  apply highOffset_iff_middle hM
  simpa only [pow_one] using tendsto_logCut 1

end NormalNumbers.ConjecturePoolDigits
