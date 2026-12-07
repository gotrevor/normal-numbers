/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjecturePoolMiddleRuns
import NormalNumbers.ConjecturePoolMiddleTwist

/-!
# Which known inputs reach the middle of the row (word decay, lane B, lap 4)

`MiddleZeroRunsD d` (`ConjecturePoolMiddleRuns.lean`) is the open node of the word-decay lane:
under A2 and Matveev, `SiteWordDecay` holds iff, for every `d` prime to `6`, runs of `0`s or `2`s
in `d·2^n` that sit far from both ends of the row carry a vanishing share
(`siteWordDecay_iff_middleZeroRuns`).  `not_twistMiddleUniform` showed that a proof must use
integrality of `2^n` in the middle of the row.  This file tests the two remaining candidate
inputs named at the end of lap 3.

**Convergent self-similarity (lap 3 candidate (a)) only copies top digits.**  If `2^q = 3^p + e`
then `2^(n+q) = 3^p·2^n + e·2^n`, so the digits of `2^(n+q)` above position `p + j` are those of
`2^n` above `j` (`two_pow_add_div_of_copy`) as long as `e·2^n` does not carry past `3^(p+j)`.
That fails as soon as the window is `D` digits below the top, where `3^p ≤ 3^D·e`
(`not_copy_of_deep`).  Matveev bounds this copy depth by `C log q` (`exists_copyDepth_le`), and
for `q ≤ N` it is below the cut `logCut 1 N` that defines the middle
(`eventually_copyDepth_lt_logCut`).  So the copy relates only top-anchored windows, which the
archimedean cut has already removed.  Refuted as a middle mechanism.

**Corvaja–Zannier is a middle input, at linear length only.**  The `p`-adic Subspace theorem,
in the form of Corvaja–Zannier's Main Theorem (cited as `Literature.CorvajaZannierTwoThree`),
gives `‖2^m/3^j‖ ≥ 2^(-m/k)` for large `m`.  So runs in `2^n` are shorter than `n log₃ 2 / k`
(`run_pow_le_of_CZ`), and for every `k` the triangle through row `N` eventually has no run of
length `≥ N/k` at all (`eventually_twistRunSites_linear_eq_empty`).  For twists this fails in the
middle class: the designed twist of `ConjecturePoolMiddleTwist` has a middle run of length
`N/6` for every large `N` (`not_twistMiddleLinear_uniform`).  So integrality does enter the middle
of the row through this theorem, but only at run lengths proportional to `N`, while
`MiddleZeroRunsD` needs fixed run lengths `r`.  A row family with runs `0^R 1`, `R → ∞` slowly,
satisfies the linear bound and has the limit `δ₀` (`docs/conjecture-pool/ternary-senary-check.md`,
C6), so the gap between the two scales is the whole crux.

* `two_pow_add_div_of_copy`, `not_copy_of_deep`, `exists_copyDepth_le`,
  `eventually_copyDepth_lt_logCut`: the copy mechanism and its depth limit.
* `Literature.CorvajaZannierTwoThree` (cited), `run_pow_le_of_CZ`,
  `eventually_twistRunSites_linear_eq_empty`: no linear-length runs for `c = 1`.
* `designed_mem_twistMiddleSites`, `not_twistMiddleLinear_uniform`: linear-length middle runs
  exist for designed twists.
-/

namespace NormalNumbers.ConjecturePoolDigits

open Filter Topology

/-! ## Convergent copying reaches only the top of the row -/

/-- **Exact copy above the copy depth.**  If `2^q = 3^p + e`, then the digits of `2^(n+q)` at
positions `≥ p + j` are those of `2^n` at positions `≥ j`, provided the perturbation
`(2^n mod 3^j)·3^p + e·2^n` stays below `3^(p+j)`. -/
theorem two_pow_add_div_of_copy {n q p e j : ℕ} (he : 2^q = 3^p + e)
    (h : (2^n % 3^j) * 3^p + e * 2^n < 3^(p+j)) :
    2^(n+q) / 3^(p+j) = 2^n / 3^j := by
  have h0 := Nat.div_add_mod (2^n) (3^j)
  have hsplit : 2^(n+q) = 3^(p+j) * (2^n / 3^j) + ((2^n % 3^j) * 3^p + e * 2^n) := by
    calc 2^(n+q) = 2^n * 3^p + e * 2^n := by rw [pow_add, he]; ring
      _ = (3^j * (2^n / 3^j) + 2^n % 3^j) * 3^p + e * 2^n := by rw [h0]
      _ = 3^(p+j) * (2^n / 3^j) + ((2^n % 3^j) * 3^p + e * 2^n) := by rw [pow_add]; ring
  rw [hsplit, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt h, add_zero]

/-- **The copy stops at the copy depth.**  If `3^p ≤ 3^D·e` and the window `j` lies at least
`D` digits below the top of row `n` (`3^(j+D) ≤ 2^n`), the hypothesis of
`two_pow_add_div_of_copy` fails. -/
theorem not_copy_of_deep {n p e j D : ℕ} (hD : 3^p ≤ 3^D * e) (hj : 3^(j+D) ≤ 2^n) :
    ¬ ((2^n % 3^j) * 3^p + e * 2^n < 3^(p+j)) := by
  intro h
  have h1 : 3^(p+j) ≤ e * 2^n := by
    calc 3^(p+j) = 3^p * 3^j := pow_add _ _ _
      _ ≤ 3^D * e * 3^j := Nat.mul_le_mul_right _ hD
      _ = e * 3^(j+D) := by rw [pow_add]; ring
      _ ≤ e * 2^n := Nat.mul_le_mul_left _ hj
  exact absurd h (not_lt.2 (h1.trans (Nat.le_add_left _ _)))

/-- **Copy depth is logarithmic** (conditional on Matveev).  If `2^q` lies within `3^(p-D)` of
`3^p`, above or below, then `(D - 1) log 3 ≤ C (1 + log(q+1)) (1 + log 3) + log 2`.  This is the
top-run bound `exists_run_le_of_top` read at the row of `2^q`. -/
theorem exists_copyDepth_le (hM : SparseIdentity.Literature.MatveevThreeLogs) :
    ∃ C : ℝ, 0 < C ∧ ∀ q p D : ℕ, 1 ≤ D → D ≤ p →
      ((3^p ≤ 2^q ∧ 2^q - 3^p < 3^(p - D)) ∨ (2^q < 3^p ∧ 3^p - 2^q < 3^(p - D))) →
      ((D : ℝ) - 1) * Real.log 3 ≤
        C * (1 + Real.log ((q : ℝ) + 1)) * (1 + Real.log 3) + Real.log 2 := by
  obtain ⟨C, hC, hrun⟩ := exists_run_le_of_top hM
  refine ⟨C, hC, fun q p D hD1 hDp hclose => ?_⟩
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hl23 : Real.log 2 ≤ Real.log 3 := Real.log_le_log (by norm_num) (by norm_num)
  have hq1 : 0 ≤ Real.log ((q : ℝ) + 1) :=
    Real.log_nonneg (by have : (0 : ℝ) ≤ q := Nat.cast_nonneg q; linarith)
  have hpD : 3^(p - D) ≤ 3^(p - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hp1 : 3^p = 3^(p - 1) * 3 := by rw [← pow_succ]; congr 1; omega
  rcases hclose with ⟨hle, hlt⟩ | ⟨hlt, hlt'⟩
  · -- `2^q = 3^p + e`: a run of zeros on the digits `p - D, …, p - 1`
    have hdiv : 2^q / 3^p = 1 := by
      apply Nat.div_eq_of_lt_le (by omega)
      have : 3^(p - 1) ≤ 3^p := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hmod : 2^q % 3^p = 2^q - 3^p := by
      have := Nat.div_add_mod (2^q) (3^p)
      rw [hdiv] at this
      omega
    have h := hrun q p (p - D) hle (Or.inl (by rw [hmod]; exact hlt))
    rw [hdiv] at h
    have hcast : ((p : ℝ) - ((p - D : ℕ) : ℝ)) = D := by
      rw [Nat.cast_sub hDp]; ring
    rw [hcast] at h
    have h2 : Real.log (((1 + 1 : ℕ) : ℝ)) ≤ Real.log 3 := by
      have e : ((1 + 1 : ℕ) : ℝ) = 2 := by norm_num
      rw [e]; exact hl23
    have h3 : C * (1 + Real.log ((q : ℝ) + 1)) * (1 + Real.log (((1 + 1 : ℕ) : ℝ))) ≤
        C * (1 + Real.log ((q : ℝ) + 1)) * (1 + Real.log 3) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hC.le (by linarith))
    nlinarith
  · -- `2^q = 3^p - e`: a run of twos on the digits `p - D, …, p - 2`, read at column `p - 1`
    have hlow : 2 * 3^(p - 1) < 2^q := by omega
    have hdiv : 2^q / 3^(p - 1) = 2 := by
      apply Nat.div_eq_of_lt_le (by omega)
      omega
    have hmod : 2^q % 3^(p - 1) = 2^q - 2 * 3^(p - 1) := by
      have := Nat.div_add_mod (2^q) (3^(p - 1))
      rw [hdiv] at this
      omega
    have hsite : 3^(p - 1) ≤ 2^q := by omega
    have h := hrun q (p - 1) (p - D) hsite (Or.inr (by rw [hmod]; omega))
    rw [hdiv] at h
    have hcast : (((p - 1 : ℕ) : ℝ) - ((p - D : ℕ) : ℝ)) = D - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_sub hDp]; push_cast; ring
    rw [hcast] at h
    have h2 : Real.log (((2 + 1 : ℕ) : ℝ)) = Real.log 3 := by norm_num
    rw [h2] at h
    exact h

/-- **Convergent copying never reaches the middle** (conditional on Matveev).  For all large
`N`, every `q ≤ N` whose power `2^q` lies within `3^(p-D)` of a power `3^p` has copy depth
`D < logCut 1 N`.  So the self-similarity `2^(n+q) ≈ 3^p·2^n` relates only windows within the
top `logCut 1 N` digits of a row (`not_copy_of_deep`), the windows that
`MiddleZeroRuns (logCut 2) (logCut 1)` excludes.  Lap 3 candidate (a) is refuted as a mechanism
for the middle. -/
@[blueprint (title := "Convergent self-similarity of powers of two copies only the top O(log N) ternary digits")]
theorem eventually_copyDepth_lt_logCut (hM : SparseIdentity.Literature.MatveevThreeLogs) :
    ∀ᶠ N : ℕ in atTop, ∀ q p D : ℕ, q ≤ N → 1 ≤ D → D ≤ p →
      ((3^p ≤ 2^q ∧ 2^q - 3^p < 3^(p - D)) ∨ (2^q < 3^p ∧ 3^p - 2^q < 3^(p - D))) →
      D < logCut 1 N := by
  obtain ⟨C, hC, hcopy⟩ := exists_copyDepth_le hM
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  set a : ℝ := (C * (1 + Real.log 3) + Real.log 2 + Real.log 3) / Real.log 3 with ha
  have ha3 : a * Real.log 3 = C * (1 + Real.log 3) + Real.log 2 + Real.log 3 := by
    rw [ha, div_mul_cancel₀ _ hlog3.ne']
  have ha0 : 0 < a := by
    rw [ha]
    apply div_pos _ hlog3
    have := mul_pos hC (by linarith : (0 : ℝ) < 1 + Real.log 3)
    linarith
  filter_upwards [(tendsto_order.1 (tendsto_one_add_log_pow_div 3)).2 (1 / (a + 1))
    (div_pos one_pos (by linarith)), eventually_ge_atTop 1] with N hN hN1 q p D hqN hD1 hDp hclose
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hfl : (N : ℝ) / (1 + Real.log ((N : ℝ) + 1))^(1+1) < (logCut 1 N : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hL0 : 0 ≤ Real.log ((N : ℝ) + 1) :=
    Real.log_nonneg (by have : (0 : ℝ) ≤ N := Nat.cast_nonneg N; linarith)
  have hLq : Real.log ((q : ℝ) + 1) ≤ Real.log ((N : ℝ) + 1) := by
    apply Real.log_le_log (by positivity)
    have : (q : ℝ) ≤ N := by exact_mod_cast hqN
    linarith
  set L := Real.log ((N : ℝ) + 1) with hL
  have h1 := hcopy q p D hD1 hDp hclose
  -- `D ≤ a (1 + L)`
  have hDa : (D : ℝ) ≤ a * (1 + L) := by
    have h2 : C * (1 + Real.log ((q : ℝ) + 1)) * (1 + Real.log 3) ≤
        C * (1 + L) * (1 + Real.log 3) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ hC.le
      linarith
    have h3 : (D : ℝ) * Real.log 3 ≤ a * (1 + L) * Real.log 3 := by
      have : a * (1 + L) * Real.log 3 =
          (C * (1 + Real.log 3) + Real.log 2 + Real.log 3) * (1 + L) := by
        rw [← ha3]; ring
      rw [this]
      nlinarith [mul_nonneg (add_nonneg hlog2 hlog3.le) hL0, mul_nonneg hC.le hL0]
    exact le_of_mul_le_mul_right h3 hlog3
  -- `a (1 + L) + 1 < N / (1 + L)^2`
  have hlt : (1 + L)^3 * (a + 1) < N := by
    rw [div_lt_div_iff₀ hNpos (by linarith)] at hN
    linarith
  have h1L : (1 : ℝ) ≤ 1 + L := by linarith
  have hsq : (1 + L)^(1+1) ≤ (1 + L)^3 := pow_le_pow_right₀ h1L (by norm_num)
  have hcut : a * (1 + L) + 1 < (N : ℝ) / (1 + L)^(1+1) := by
    rw [lt_div_iff₀ (pow_pos (by linarith) _)]
    have e1 : (a * (1 + L) + 1) * (1 + L)^(1+1) = a * (1 + L)^3 + (1 + L)^(1+1) := by ring
    rw [e1]
    nlinarith
  have : (D : ℝ) < logCut 1 N := by linarith
  exact_mod_cast this

/-! ## Corvaja–Zannier: no runs of linear length for `c = 1` -/

/-- **Corvaja–Zannier, specialized to `u = 2^m/3^j` (literature hypothesis).**
Corvaja–Zannier, "On the rational approximations to the powers of an algebraic number",
arXiv:math/0403522 (Main Theorem; read 2026-11, see
`docs/conjecture-pool/ternary-senary-check.md`, Part E): for a finitely generated multiplicative
group `Γ` of algebraic numbers, nonzero algebraic `δ` and `ε > 0`, there are only finitely many
`(q, u) ∈ ℤ × Γ` with `|δqu| > 1`, `δqu` not pseudo-Pisot and
`0 < ‖δqu‖ < H(u)^(-ε) q^(-d-ε)`, `d = [ℚ(u) : ℚ]`.
Specialization: `Γ = ⟨2, 3⟩`, `δ = q = 1`, `u = 2^m/3^j` with `j ≥ 1` and `3^j < 2^m`, so
`u > 1`, `u` is not an integer (hence not pseudo-Pisot), `d = 1`, `H(u) = 2^m`, and
`ε = 1/k`.  Finitely many exceptional `(m, j)` means: for `m ≥ m₀` and every such `j`,
`‖2^m/3^j‖ ≥ 2^(-m/k)`, i.e. `3^(jk) ≤ 2^m · min(R, 3^j - R)^k` with `R = 2^m mod 3^j`.
Faithful-or-weaker (a specialization).  Ineffective.  The step that most needs an expert
check is the pseudo-Pisot exclusion for non-integral rationals. -/
def Literature.CorvajaZannierTwoThree : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ m₀ : ℕ, ∀ m j : ℕ, m₀ ≤ m → 1 ≤ j → 3^j < 2^m →
    3^(j*k) ≤ 2^m * (2^m % 3^j)^k ∧ 3^(j*k) ≤ 2^m * (3^j - 2^m % 3^j)^k

/-- **Runs are shorter than `n log₃ 2 / k`** (conditional on Corvaja–Zannier).  A run of `r`
zeros (or twos) just below column `j` of `2^n` has `3^(rk) ≤ 2^n`, once `n ≥ m₀(k)`. -/
theorem run_pow_le_of_CZ (hCZ : Literature.CorvajaZannierTwoThree) (k : ℕ) (hk : 1 ≤ k) :
    ∃ m₀ : ℕ, ∀ n j r : ℕ, m₀ ≤ n → 1 ≤ j → 3^j ≤ 2^n →
      (3^r * (2^n % 3^j) < 3^j ∨ 3^r * (3^j - 2^n % 3^j) ≤ 3^j) → 3^(r*k) ≤ 2^n := by
  obtain ⟨m₀, hm₀⟩ := hCZ k hk
  refine ⟨m₀, fun n j r hn hj hsite hrun => ?_⟩
  have hlt : 3^j < 2^n := by
    rcases Nat.lt_or_ge (3^j) (2^n) with h | h
    · exact h
    · exfalso
      have heq : 3^j = 2^n := le_antisymm hsite h
      have h3 : 3 ∣ 2^n := by rw [← heq]; exact dvd_pow_self 3 (by omega)
      have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3
      norm_num at this
  obtain ⟨hcz0, hcz2⟩ := hm₀ n j hn hj hlt
  have key : ∀ S : ℕ, 3^r * S ≤ 3^j → 3^(j*k) ≤ 2^n * S^k → 3^(r*k) ≤ 2^n := by
    intro S hS hcz
    have h1 : 3^(r*k) * 3^(j*k) ≤ 2^n * 3^(j*k) := by
      calc 3^(r*k) * 3^(j*k) ≤ 3^(r*k) * (2^n * S^k) := Nat.mul_le_mul_left _ hcz
        _ = 2^n * (3^r * S)^k := by rw [mul_pow, ← pow_mul]; ring
        _ ≤ 2^n * (3^j)^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hS k)
        _ = 2^n * 3^(j*k) := by rw [← pow_mul]
    exact Nat.le_of_mul_le_mul_right h1 (by positivity)
  rcases hrun with h0 | h2
  · exact key _ h0.le hcz0
  · exact key _ h2 hcz2

/-- **No runs of linear length** (conditional on Corvaja–Zannier).  For every `k ≥ 1`, eventually
the triangle of `2^n`, `n ≤ N`, has no run of `≥ N/k` equal ternary digits `0` or `2`, anywhere
in a row.  For `c = 1` this is the only known input that sees integrality in the middle of the
row; it works at run lengths proportional to `N` only (`not_twistMiddleLinear_uniform` shows it
fails for twists, and `MiddleZeroRunsD` needs fixed run lengths). -/
@[blueprint (title := "Corvaja-Zannier: the ternary triangle of the powers of two eventually has no runs of linear length")]
theorem eventually_twistRunSites_linear_eq_empty (hCZ : Literature.CorvajaZannierTwoThree)
    (k : ℕ) (hk : 1 ≤ k) :
    ∀ᶠ N : ℕ in atTop, ∀ r : ℕ, N ≤ r * k → twistRunSites 1 N r = ∅ := by
  classical
  obtain ⟨m₀, hm₀⟩ := run_pow_le_of_CZ hCZ k hk
  filter_upwards [eventually_ge_atTop (m₀ * k + 1)] with N hN r hr
  rw [Finset.eq_empty_iff_forall_notMem]
  rintro ⟨n, j⟩ hp
  simp only [twistRunSites, Finset.mem_filter, one_mul] at hp
  obtain ⟨hs, hrun⟩ := hp
  obtain ⟨hn1, hnN, hj1, hsite, -⟩ := (mem_sites (by norm_num)).mp hs
  -- `r > m₀`
  have hrm : m₀ < r := by
    by_contra hcon
    push_neg at hcon
    have : r * k ≤ m₀ * k := Nat.mul_le_mul_right _ hcon
    omega
  -- `3^r ≤ 3^j ≤ 2^n`
  have hR1 : 1 ≤ 2^n % 3^j := by
    have := one_le_mod_of_not_three_dvd (d := 1) (n := n) (j := j) (by norm_num) (by omega)
    simpa using this
  have hRlt : 2^n % 3^j < 3^j := Nat.mod_lt _ (by positivity)
  have h3r : 3^r ≤ 2^n := by
    have : 3^r ≤ 3^j := by
      rcases hrun with h0 | h2
      · have : 3^r ≤ 3^r * (2^n % 3^j) := Nat.le_mul_of_pos_right _ hR1
        omega
      · have : 3^r ≤ 3^r * (3^j - 2^n % 3^j) := Nat.le_mul_of_pos_right _ (by omega)
        omega
    exact this.trans hsite
  rcases Nat.lt_or_ge n m₀ with hnm | hnm
  · -- rows below `m₀`: `2^n < 2^m₀ ≤ 3^m₀ < 3^r`
    have : 2^n < 3^r :=
      calc 2^n < 2^m₀ := Nat.pow_lt_pow_right (by norm_num) hnm
        _ ≤ 3^m₀ := Nat.pow_le_pow_left (by norm_num) _
        _ < 3^r := Nat.pow_lt_pow_right (by norm_num) hrm
    omega
  · -- rows from `m₀` on: `3^N ≤ 3^(rk) ≤ 2^n ≤ 2^N < 3^N`
    have hcz := hm₀ n j r hnm hj1 hsite hrun
    have : 3^N ≤ 2^N :=
      calc 3^N ≤ 3^(r*k) := Nat.pow_le_pow_right (by norm_num) hr
        _ ≤ 2^n := hcz
        _ ≤ 2^N := Nat.pow_le_pow_right (by norm_num) hnN
    have : 2^N < 3^N := Nat.pow_lt_pow_left (by norm_num) (by omega)
    omega

/-- The middle sites of `c = 1` are among its run sites. -/
theorem twistMiddleSites_one_subset (N r σ τ : ℕ) :
    twistMiddleSites 1 N r σ τ ⊆ twistRunSites 1 N r := by
  classical
  intro p hp
  simp only [twistMiddleSites, twistRunSites, Finset.mem_filter] at hp ⊢
  exact ⟨hp.1, Or.inl hp.2.1⟩

/-! ## For twists, middle runs of linear length exist -/

/-- **A middle site of the designed twist.**  With `c·2^K ≡ 3^σ + 3^h (mod 3^M)`, row `K + t`
has the residue `3^σ·2^t` below column `j` (a run of zeros above `σ + log₃ 2^t`), a nonzero digit
at `h`, and `h` lies `τ` or more digits below the top of the row. -/
theorem designed_mem_twistMiddleSites {N r σ τ K t j : ℕ}
    (hKt : K + t ≤ N) (hKt1 : 1 ≤ K + t) (hj1 : 1 ≤ j)
    (hKN : Nat.log 3 (2^K) ≤ Nat.log 3 (2^N)) (hK1 : 1 ≤ Nat.log 3 (2^K))
    (hsm : r + σ + t < j) (hjh : j ≤ Nat.log 3 (2^K) - 1)
    (htop : Nat.log 3 (2^K) - 1 + τ < Nat.log 3 (2^(K + t))) :
    (K + t, j) ∈ twistMiddleSites
      ((3^σ + 3^(Nat.log 3 (2^K) - 1)) * 2^((Nat.totient (3^(Nat.log 3 (2^N))) - 1) * K))
      N r σ τ := by
  classical
  set M := Nat.log 3 (2^N) with hM
  set h := Nat.log 3 (2^K) - 1 with hh
  set c := (3^σ + 3^h) * 2^((Nat.totient (3^M) - 1) * K) with hc
  have h2t : 2^t ≤ 3^t := Nat.pow_le_pow_left (by norm_num) t
  have hsmall : 3^r * (3^σ * 2^t) < 3^j := by
    calc 3^r * (3^σ * 2^t) ≤ 3^r * (3^σ * 3^t) := by gcongr
      _ = 3^(r + σ + t) := by rw [pow_add, pow_add]; ring
      _ < 3^j := Nat.pow_lt_pow_right (by norm_num) hsm
  have hsmall' : 3^σ * 2^t < 3^j := by
    have : 3^σ * 2^t ≤ 3^r * (3^σ * 2^t) := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have hmod : c * 2^(K + t) ≡ (3^σ + 3^h) * 2^t [MOD 3^M] := by
    rw [pow_add, ← mul_assoc]
    exact Nat.ModEq.mul_right _ (designed_twist_modEq σ h K M)
  have hhM : h + 1 ≤ M := by omega
  have hres : (c * 2^(K + t)) % 3^j = 3^σ * 2^t := by
    have hm : c * 2^(K + t) ≡ (3^σ + 3^h) * 2^t [MOD 3^j] :=
      Nat.ModEq.of_dvd (Nat.pow_dvd_pow 3 (by omega)) hmod
    rw [show (c * 2^(K + t)) % 3^j = ((3^σ + 3^h) * 2^t) % 3^j from hm]
    have hd : 3^j ∣ 3^h * 2^t := Dvd.dvd.mul_right (Nat.pow_dvd_pow 3 hjh) _
    obtain ⟨q, hq⟩ := hd
    rw [add_mul, hq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsmall']
  have hdig : 3^h ≤ (c * 2^(K + t)) % 3^(h + 1) := by
    have hm : c * 2^(K + t) ≡ (3^σ + 3^h) * 2^t [MOD 3^(h+1)] :=
      Nat.ModEq.of_dvd (Nat.pow_dvd_pow 3 hhM) hmod
    rw [show (c * 2^(K + t)) % 3^(h+1) = ((3^σ + 3^h) * 2^t) % 3^(h+1) from hm]
    have hs := Nat.div_add_mod (2^t) 3
    set s := 2^t % 3 with hs'
    set q := 2^t / 3
    have hs1 : 1 ≤ s := by
      rcases Nat.eq_zero_or_pos s with h0 | h0
      · exfalso
        have h3 : 3 ∣ 2^t := Nat.dvd_of_mod_eq_zero h0
        have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3
        norm_num at this
      · exact h0
    have hs2 : s < 3 := Nat.mod_lt _ (by norm_num)
    have hjh' : 3^σ * 2^t < 3^h := lt_of_lt_of_le hsmall' (Nat.pow_le_pow_right (by norm_num) hjh)
    have hexp : (3^σ + 3^h) * 2^t = (3^σ * 2^t + 3^h * s) + 3^(h+1) * q := by
      have : (3^σ + 3^h) * 2^t = 3^σ * 2^t + 3^h * (3 * q + s) := by rw [hs]; ring
      rw [this, pow_succ]; ring
    rw [hexp, Nat.add_mul_mod_self_left]
    have hlt : 3^σ * 2^t + 3^h * s < 3^(h+1) := by
      rw [pow_succ]
      have : 3^h * s ≤ 3^h * 2 := Nat.mul_le_mul_left _ (by omega)
      omega
    rw [Nat.mod_eq_of_lt hlt]
    have : 3^h ≤ 3^h * s := Nat.le_mul_of_pos_right _ hs1
    omega
  have hjM : 3^j ≤ 2^(K + t) := by
    have : j ≤ Nat.log 3 (2^(K + t)) := by omega
    exact (Nat.pow_le_pow_right (by norm_num) this).trans (Nat.pow_log_le_self 3 (by positivity))
  simp only [twistMiddleSites, Finset.mem_filter]
  refine ⟨(mem_sites (by norm_num)).2 ⟨hKt1, hKt, hj1, hjM, Set.mem_univ _⟩, ?_, ?_, h, ?_, hdig⟩
  · rw [hres]; exact hsmall
  · rw [hres]; exact Nat.le_mul_of_pos_right _ (by positivity)
  · simp only [Finset.mem_Ico]; omega

/-- **Linear-length middle runs are not excluded uniformly over twists.**  For every large `N`
some twist has a run of `N/6` zeros in the middle class (starting at or above `logCut 2 N`,
capped by a nonzero digit at least `logCut 1 N` below the top of its row).  Contrast:
for `c = 1`, under Corvaja–Zannier, no run of length `≥ N/6` exists at all, eventually
(`eventually_twistRunSites_linear_eq_empty` with `twistMiddleSites_one_subset`). -/
@[blueprint (title := "Some 3-adic twist has a middle run of length N/6 in every large triangle")]
theorem not_twistMiddleLinear_uniform :
    ¬ ∀ᶠ N : ℕ in atTop, ∀ c : ℕ,
      twistMiddleSites c N (N / 6) (logCut 2 N) (logCut 1 N) = ∅ := by
  classical
  intro hU
  obtain ⟨N, hN, hσN, hτN, hbig⟩ :=
    (hU.and ((eventually_logCut_le 2).and ((eventually_logCut_le 1).and
      (eventually_ge_atTop 100000)))).exists
  set σ := logCut 2 N with hσdef
  set τ := logCut 1 N with hτdef
  set K := N / 2 with hK
  set t := 2 * τ + 4 with ht
  have hKlog := half_le_log_two_pow K
  have hKN : Nat.log 3 (2^K) ≤ Nat.log 3 (2^N) :=
    Nat.log_mono_right (Nat.pow_le_pow_right (by norm_num) (by omega))
  have htop : Nat.log 3 (2^K) - 1 + τ < Nat.log 3 (2^(K + t)) := by
    have h1 := log_two_pow_add K t
    have h2 := half_le_log_two_pow t
    omega
  have hmem := designed_mem_twistMiddleSites (N := N) (r := N / 6) (σ := σ) (τ := τ) (K := K)
    (t := t) (j := Nat.log 3 (2^K) - 1) (by omega) (by omega) (by omega) hKN (by omega)
    (by omega) le_rfl htop
  rw [hN _] at hmem
  simp at hmem

end NormalNumbers.ConjecturePoolDigits
