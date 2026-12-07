/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjecturePoolTwistGap
import NormalNumbers.ConjecturePoolTwistAmplifySharp

/-!
# Rational twists have no long runs

`ConjecturePoolTwistLongNat` shows that an integer twist has no long runs from some row on.  The
same holds for every twist that is a rational number `p / q` in `ℤ_3` with `q` odd (`p` of either
sign, `q = 1` allowed), with the same cited theorem and no new hypothesis.

* `IsRatTwist d p q`: the digit sequence `d` is the 3-adic expansion of `p / q`
  (`q * digitsVal d B ≡ p (mod 3^B)` for every `B`).
* `long_site_bound_rat`: the arithmetic core.  A long site of a twist `c` with
  `q c ≡ p (mod 3^height N)` gives `2^L ≤ 2^q · 2 C |p| (|p| 2^N)^ε`, or `2^L < 2^q`, or
  `2^L < |p|`.
* `ratTwist_longSites_eq_empty`: for `δ > 0`, from some row `N₀` on, `longSites c N r L = ∅` for
  every such `c`, every scale `r ≥ 1` and every `L ≥ δN`.
* `zoneWeight_rat_iff_shortRunsVanishAt`, `zoneWeight_rat_iff_middle`: for a rational twist,
  `ZoneWeight` is exactly the vanishing of its short runs, and of its middle runs.
* `exists_isRatTwist`: every `p / q` with `p`, `q` prime to 3 has such a digit sequence, so the
  class is not empty.

## Proof of the emptiness

At a long site `(n, j)` with anchor row `κ` and signed residue `s` (`c 2^κ ≡ s`, `|s| = D`), the
integers `p 2^κ` and `q s` are congruent modulo `3^j`.  They are distinct: equality forces
`q ∣ 2^κ`, so `q = 1` and `D = |p| 2^κ`, and then the distance at the site is `|p| 2^n ≥ 3^j`.
So `3^j ≤ |p| 2^κ + q D`, and `2 q D ≤ 3^j` once `q ≤ 2^L`; hence `3^j ≤ |p| 2^(κ+1)`.  The two
runs `x_0 = p 2^κ` (length `min κ (log₂(3^j / |p|))`) and `x_1 = q s` (length `L - q`, since
`q ≤ 2^q`) form a stack in column `j`, and `TwistStack.stack_le` bounds its total length.  For
`q = 1` this is the argument of `TwistLongNat.long_site_bound`.
-/

namespace NormalNumbers.ConjecturePoolDigits.TwistLongRat

open TwistReset TwistZones TwistAmplify TwistAmplifySharp TwistRuns TwistStack TwistLongRuns
  TwistLongNat TwistGap Filter

/-- The digit sequence `d` is the 3-adic expansion of the rational `p / q`. -/
def IsRatTwist (d : ℕ → Fin 3) (p : ℤ) (q : ℕ) : Prop :=
  ∀ B : ℕ, (q:ℤ) * (digitsVal d B : ℤ) ≡ p [ZMOD 3^B]

/-- The arithmetic core: a long site of a twist `c` representing `p / q` (`q` odd, prime to `p`)
through row `N`. -/
theorem long_site_bound_rat (hS : SchlickeweiTwoThree) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (p : ℤ) (q c N r L : ℕ), p ≠ 0 → ¬ 2 ∣ q → IsCoprime (q:ℤ) p → ¬ 3 ∣ c → 1 ≤ r →
      (q:ℤ) * (c:ℤ) ≡ p [ZMOD 3^height N] → (longSites c N r L).Nonempty →
      (2:ℝ)^L ≤ 2^q * (2 * C * p.natAbs * ((p.natAbs:ℝ) * 2^N)^ε) ∨ (2:ℝ)^L < 2^q ∨
        (2:ℝ)^L < p.natAbs := by
  classical
  obtain ⟨C, hC⟩ := stack_le hS 2 hε
  refine ⟨C, ?_⟩
  intro p q c N r L hp0 hqodd hcop hc hr hmod hne
  obtain ⟨site, hsite⟩ := hne
  obtain ⟨n, j⟩ := site
  have hnear := longSites_subset c N r L hsite
  obtain ⟨-, -, -, -, hjn⟩ := near_dist hr hnear
  obtain ⟨hκn, hnN, hj, h3N, hDn, hDodd, h3dist, hlong⟩ := long_facts hc hr hsite
  simp only at hκn hnN hj h3N hDn hDodd h3dist hlong hjn
  set κ := anc c j n with hκ
  set D := dist3 c j κ with hD
  set P := p.natAbs with hP
  have hP0 : 0 < P := Int.natAbs_pos.mpr hp0
  have hPabs : |p| = (P:ℤ) := (Int.natCast_natAbs p).symm
  have hq0 : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · exact absurd (h ▸ dvd_zero 2) hqodd
    · exact h
  have hD0 : 0 < D := dist3_pos hc hj
  have hLD : 2^L * D ≤ 3^j := by
    calc 2^L * D ≤ 3 * 2^L * D := by
          rw [mul_assoc]
          exact Nat.le_mul_of_pos_left _ (by norm_num)
      _ ≤ 3^j := hlong
  -- the case `3^j < |p|`
  by_cases hPj : 3^j < P
  · right; right
    have h1 : 2^L ≤ 2^L * D := Nat.le_mul_of_pos_right _ hD0
    exact_mod_cast lt_of_le_of_lt (h1.trans hLD) hPj
  push Not at hPj
  -- the case `2^L < q`
  by_cases hqL : 2^L < q
  · right; left
    have h1 : 2^L < 2^q := hqL.trans Nat.lt_two_pow_self
    exact_mod_cast h1
  push Not at hqL
  left
  have hjH : j ≤ height N := Nat.le_log_of_pow_le (by decide) h3N
  have hmodj : (q:ℤ) * (c:ℤ) ≡ p [ZMOD 3^j] := Int.ModEq.of_dvd (pow_dvd_pow 3 hjH) hmod
  -- `p 2^κ ≡ q s (mod 3^j)`
  have hx : p * 2^κ ≡ (q:ℤ) * sres c j κ [ZMOD 3^j] := by
    have h1 : p * 2^κ ≡ (q:ℤ) * (c:ℤ) * 2^κ [ZMOD 3^j] := (hmodj.symm).mul_right _
    have h2 : (q:ℤ) * ((c:ℤ) * 2^κ) ≡ (q:ℤ) * sres c j κ [ZMOD 3^j] :=
      (sres_modEq c j κ).mul_left _
    rw [← mul_assoc] at h2
    exact h1.trans h2
  -- the two integers are distinct
  have hne : p * 2^κ ≠ (q:ℤ) * sres c j κ := by
    intro heq
    have hdvd : (q:ℤ) ∣ p * 2^κ := ⟨sres c j κ, heq⟩
    have hdvd2 : (q:ℤ) ∣ (2:ℤ)^κ := hcop.dvd_of_dvd_mul_left hdvd
    have hdvd3 : q ∣ 2^κ := by exact_mod_cast hdvd2
    obtain ⟨m, -, hqm⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd3
    have hm0 : m = 0 := by
      by_contra hm
      apply hqodd
      rw [hqm]
      exact dvd_pow_self 2 hm
    have hq1 : q = 1 := by rw [hqm, hm0, pow_zero]
    rw [hq1] at heq
    simp only [Nat.cast_one, one_mul] at heq
    have h1 : (D:ℤ) = (P:ℤ) * 2^κ := by
      have h2 := abs_sres c j κ
      rw [← heq, abs_mul, hPabs, abs_of_nonneg (show (0:ℤ) ≤ 2^κ by positivity)] at h2
      rw [hD]
      exact h2.symm
    have h2 : D = P * 2^κ := by exact_mod_cast h1
    have h3 : dist3 c j n = P * 2^n := by
      rw [hDn, h2, show 2^(n-κ) * (P * 2^κ) = P * (2^(n-κ) * 2^κ) by ring, ← pow_add,
        Nat.sub_add_cancel hκn]
    have h4 : 2^n ≤ P * 2^n := Nat.le_mul_of_pos_left _ hP0
    have h5 : 0 < 3^j := by positivity
    omega
  -- two distinct congruent integers differ by at least `3^j`
  have hcong : (3:ℤ)^j ∣ p * 2^κ - (q:ℤ) * sres c j κ := hx.symm.dvd
  have hsep : (3:ℤ)^j ≤ |p * 2^κ - (q:ℤ) * sres c j κ| :=
    Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr hne)) ((dvd_abs _ _).mpr hcong)
  have hsum : (3:ℤ)^j ≤ (P:ℤ) * 2^κ + (q:ℤ) * D := by
    have h1 := abs_sub (p * 2^κ) ((q:ℤ) * sres c j κ)
    rw [abs_mul, abs_mul, hPabs, abs_sres, abs_of_nonneg (show (0:ℤ) ≤ 2^κ by positivity),
      abs_of_nonneg (show (0:ℤ) ≤ (q:ℤ) by positivity)] at h1
    rw [hD]
    linarith
  have hsumN : 3^j ≤ P * 2^κ + q * D := by exact_mod_cast hsum
  have hqD : 2 * (q * D) ≤ 3^j := by
    calc 2 * (q * D) ≤ 2 * (2^L * D) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hqL)
      _ ≤ 3 * (2^L * D) := Nat.mul_le_mul_right _ (by norm_num)
      _ = 3 * 2^L * D := by ring
      _ ≤ 3^j := hlong
  have hqDpos : 0 < q * D := Nat.mul_pos hq0 hD0
  have hwrap : 3^j ≤ 2^(κ+1) * P := by
    rw [show 2^(κ+1) * P = 2 * (P * 2^κ) by ring]
    omega
  -- the length of the run of `p 2^κ`
  set m := Nat.log 2 (3^j / P) with hm
  have hdiv0 : 3^j / P ≠ 0 := (Nat.div_pos hPj hP0).ne'
  have hm1 : 2^m * P ≤ 3^j := by
    have h1 : 2^m ≤ 3^j / P := Nat.pow_log_le_self 2 hdiv0
    calc 2^m * P ≤ 3^j / P * P := Nat.mul_le_mul_right _ h1
      _ ≤ 3^j := Nat.div_mul_le_self _ _
  have hm2 : 3^j < 2^(m+1) * P := by
    have h1 : 3^j / P < 2^(m+1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have h2 : 3^j < (3^j / P + 1) * P := by
      rw [add_mul, one_mul]
      exact Nat.lt_div_mul_add hP0
    calc 3^j < (3^j / P + 1) * P := h2
      _ ≤ 2^(m+1) * P := Nat.mul_le_mul_right _ h1
  set ℓ₀ := min κ m with hℓ₀
  have hℓ₀len : 2^ℓ₀ * P ≤ 3^j :=
    le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (min_le_right _ _))) hm1
  have hℓ₀wrap : 3^j ≤ 2^(ℓ₀+1) * P := by
    rcases le_total κ m with h | h
    · rw [hℓ₀, min_eq_left h]
      exact hwrap
    · rw [hℓ₀, min_eq_right h]
      exact hm2.le
  -- the length of the run of `q s`
  have hℓ₁len : 2^(L - q) * (q * D) ≤ 3^j := by
    rcases le_total q L with h | h
    · have h1 : q ≤ 2^q := Nat.lt_two_pow_self.le
      calc 2^(L - q) * (q * D) ≤ 2^(L - q) * (2^q * D) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h1)
        _ = 2^L * D := by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel h]
        _ ≤ 3^j := hLD
    · rw [Nat.sub_eq_zero_of_le h, pow_zero, one_mul]
      omega
  -- the stack of two runs
  let x : ℕ → ℤ := fun i => if i = 0 then p * 2^κ else (q:ℤ) * sres c j κ
  let A : ℕ → ℕ := fun i => if i = 0 then P else q * D
  let t : ℕ → ℕ := fun i => if i = 0 then κ else 0
  let ℓ : ℕ → ℕ := fun i => if i = 0 then ℓ₀ else L - q
  have hst : IsStack 2 j x A t ℓ := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      interval_cases i
      · exact hP0
      · exact hqDpos
    · intro i hi
      interval_cases i
      · simp only [x, A, t, ite_true]
        rw [abs_mul, hPabs, abs_of_nonneg (show (0:ℤ) ≤ 2^κ by positivity)]
        ring
      · simp only [x, A, t, one_ne_zero, ite_false, pow_zero, one_mul]
        rw [abs_mul, abs_sres, abs_of_nonneg (show (0:ℤ) ≤ (q:ℤ) by positivity)]
        push_cast
        rfl
    · intro i hi i' hi'
      interval_cases i <;> interval_cases i'
      · simp
      · simp only [x, one_ne_zero, ite_false, ite_true]
        exact hcong
      · simp only [x, one_ne_zero, ite_false, ite_true]
        exact hx.dvd
      · simp
    · intro i hi
      interval_cases i
      · simp only [ℓ, A, ite_true]
        exact hℓ₀len
      · simp only [ℓ, A, one_ne_zero, ite_false]
        exact hℓ₁len
    · intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      simp only [t, ℓ, zero_add, one_ne_zero, ite_false, ite_true]
      exact min_le_left _ _
  have hB1 : (1:ℝ) ≤ (P:ℝ) * 2^N := by
    have h1 : (1:ℝ) ≤ P := by exact_mod_cast hP0
    have h2 : (1:ℝ) ≤ 2^N := one_le_pow₀ (by norm_num)
    nlinarith
  have hxB : ∀ i < 2, |(x i : ℝ)| ≤ (P:ℝ) * 2^N := by
    intro i hi
    have habs := hst.abs_real hi
    rw [habs]
    interval_cases i
    · simp only [A, t, ite_true]
      rw [mul_comm]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg P)
      exact pow_le_pow_right₀ (by norm_num) (hκn.trans hnN)
    · simp only [A, t, one_ne_zero, ite_false, pow_zero, one_mul]
      have h2 : q * D ≤ P * 2^N := by
        have h3 : 3^j ≤ P * 2^N := h3N.trans (Nat.le_mul_of_pos_left _ hP0)
        omega
      exact_mod_cast h2
  have hmain := hC j x A t ℓ hst ((P:ℝ) * 2^N) hB1 hxB
  have hsum2 : ∑ i ∈ Finset.range 2, ℓ i = ℓ₀ + (L - q) := by
    simp [Finset.sum_range_succ, ℓ]
  rw [hsum2, pow_add] at hmain
  have hwrapR : (3:ℝ)^j ≤ 2^(ℓ₀+1) * P := by exact_mod_cast hℓ₀wrap
  have hBε : 0 ≤ ((P:ℝ) * 2^N)^ε := Real.rpow_nonneg (by positivity) ε
  have hpos : (0:ℝ) < 2^ℓ₀ := by positivity
  by_cases hC0 : C ≤ 0
  · exfalso
    have h1 : C * 3^j * ((P:ℝ) * 2^N)^ε ≤ 0 := by
      apply mul_nonpos_of_nonpos_of_nonneg _ hBε
      exact mul_nonpos_of_nonpos_of_nonneg hC0 (by positivity)
    have h2 : (0:ℝ) < 2^ℓ₀ * 2^(L - q) := by positivity
    linarith
  push Not at hC0
  have h1 : (2:ℝ)^ℓ₀ * 2^(L - q) ≤ C * (2^(ℓ₀+1) * P) * ((P:ℝ) * 2^N)^ε := by
    calc (2:ℝ)^ℓ₀ * 2^(L - q) ≤ C * 3^j * ((P:ℝ) * 2^N)^ε := hmain
      _ ≤ C * (2^(ℓ₀+1) * P) * ((P:ℝ) * 2^N)^ε := by
          apply mul_le_mul_of_nonneg_right _ hBε
          exact mul_le_mul_of_nonneg_left hwrapR hC0.le
  have h2 : C * (2^(ℓ₀+1) * P) * ((P:ℝ) * 2^N)^ε =
      2^ℓ₀ * (2 * C * P * ((P:ℝ) * 2^N)^ε) := by
    rw [pow_succ]
    ring
  rw [h2] at h1
  have h3 : (2:ℝ)^(L - q) ≤ 2 * C * P * ((P:ℝ) * 2^N)^ε := le_of_mul_le_mul_left h1 hpos
  have h4 : (2:ℝ)^L ≤ 2^q * 2^(L - q) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  calc (2:ℝ)^L ≤ 2^q * 2^(L - q) := h4
    _ ≤ 2^q * (2 * C * P * ((P:ℝ) * 2^N)^ε) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)

/-- **Rational twists have no long runs** (given the cited Subspace Theorem).  Let `p ≠ 0`, `q`
odd and prime to `p`, `δ > 0`.  From some row `N₀` on, every twist `c` prime to 3 that represents
`p / q` through row `N` (`q c ≡ p (mod 3^height N)`) has `longSites c N r L = ∅` for every scale
`r ≥ 1` and every `L ≥ δN`. -/
@[blueprint (title := "Rational twists p/q with odd q have no long runs (from the p-adic Subspace Theorem)")]
theorem ratTwist_longSites_eq_empty (hS : SchlickeweiTwoThree) {p : ℤ} {q : ℕ} (hp0 : p ≠ 0)
    (hqodd : ¬ 2 ∣ q) (hcop : IsCoprime (q:ℤ) p) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ c N r L : ℕ, N₀ ≤ N → ¬ 3 ∣ c → 1 ≤ r → δ * N ≤ L →
      (q:ℤ) * (c:ℤ) ≡ p [ZMOD 3^height N] → longSites c N r L = ∅ := by
  obtain ⟨C, hC⟩ := long_site_bound_rat hS (ε := δ/2) (by positivity)
  set P := p.natAbs with hP
  set K : ℝ := max (max (2^q * (2 * C * P * (P:ℝ)^(δ/2))) (2^q)) P with hK
  set a : ℝ := (2:ℝ)^(δ/2) with ha
  have ha1 : 1 < a := Real.one_lt_rpow (by norm_num) (by positivity)
  have hev := (tendsto_pow_atTop_atTop_of_one_lt ha1).eventually_gt_atTop K
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  refine ⟨N₀, ?_⟩
  intro c N r L hN hc hr hL hmod
  by_contra hne
  have hne' : (longSites c N r L).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
  have haN := hN₀ N hN
  set E : ℝ := (2:ℝ)^((δ/2) * N) with hE
  have hEa : E = a^N := by
    rw [hE, ha]
    exact Real.rpow_mul_natCast (by norm_num) _ _
  have hE0 : 0 < E := by positivity
  have hEK : K < E := by rw [hEa]; exact haN
  have hL2 : E * E ≤ (2:ℝ)^L := by
    have h1 : E * E = (2:ℝ)^(δ * N) := by
      rw [hE, ← Real.rpow_add (by norm_num)]
      congr 1
      ring
    rw [h1, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hL
  have hBε : ((P:ℝ) * 2^N)^(δ/2) = (P:ℝ)^(δ/2) * E := by
    rw [Real.mul_rpow (Nat.cast_nonneg P) (by positivity), hE]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  have hE1 : (1:ℝ) ≤ E := by
    rw [hEa]
    exact one_le_pow₀ ha1.le
  have hEE : E ≤ E * E := by nlinarith
  have hK1 : 2^q * (2 * C * P * (P:ℝ)^(δ/2)) ≤ K :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hK2 : (2:ℝ)^q ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hK3 : (P:ℝ) ≤ K := le_max_right _ _
  rcases hC p q c N r L hp0 hqodd hcop hc hr hmod hne' with h | h | h
  · rw [hBε] at h
    have h1 : E * E ≤ (2^q * (2 * C * P * (P:ℝ)^(δ/2))) * E := by
      calc E * E ≤ (2:ℝ)^L := hL2
        _ ≤ 2^q * (2 * C * P * ((P:ℝ)^(δ/2) * E)) := h
        _ = (2^q * (2 * C * P * (P:ℝ)^(δ/2))) * E := by ring
    have h2 : E ≤ 2^q * (2 * C * P * (P:ℝ)^(δ/2)) := le_of_mul_le_mul_right h1 hE0
    linarith
  · linarith
  · linarith

/-! ### For rational twists, `ZoneWeight` is a short-run statement -/

theorem digitsVal_mod_three (d : ℕ → Fin 3) {B : ℕ} (hB : 1 ≤ B) :
    digitsVal d B % 3 = d 0 := by
  obtain ⟨B, rfl⟩ : ∃ B', B = B' + 1 := ⟨B - 1, by omega⟩
  unfold digitsVal
  rw [Finset.sum_range_succ']
  have h : ∑ i ∈ Finset.range B, (d (i+1) : ℕ) * 3^(i+1) =
      3 * ∑ i ∈ Finset.range B, (d (i+1) : ℕ) * 3^i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h, pow_zero, mul_one, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt (d 0).isLt

theorem not_three_dvd_digitsVal {d : ℕ → Fin 3} (hd : d 0 ≠ 0) {N : ℕ} (hN : 2 ≤ N) :
    ¬ 3 ∣ digitsVal d (height N) := by
  have hH : 1 ≤ height N := by
    apply Nat.le_log_of_pow_le (by decide)
    calc 3^1 ≤ 2^2 := by norm_num
      _ ≤ 2^N := Nat.pow_le_pow_right (by norm_num) hN
  have hd' : (d 0 : ℕ) ≠ 0 := fun h0 => hd (Fin.ext (by simp [h0]))
  rw [Nat.dvd_iff_mod_eq_zero, digitsVal_mod_three d hH]
  exact hd'

/-- **For a rational twist, `ZoneWeight` is exactly the vanishing of its short runs** (given the
cited Subspace Theorem). -/
@[blueprint (title := "For a rational twist p/q with odd q, no atom at 0 is exactly the vanishing of its short runs")]
theorem zoneWeight_rat_iff_shortRunsVanishAt (hS : SchlickeweiTwoThree) {d : ℕ → Fin 3}
    (hd : d 0 ≠ 0) {p : ℤ} {q : ℕ} (hp0 : p ≠ 0) (hqodd : ¬ 2 ∣ q) (hcop : IsCoprime (q:ℤ) p)
    (hrat : IsRatTwist d p q) : ZoneWeight d ↔ ShortRunsVanishAt d := by
  refine ⟨shortRunsVanishAt_of_zoneWeight, ?_⟩
  intro h ε hε
  obtain ⟨r, hr, δ, hδ, hev⟩ := h ε hε
  obtain ⟨N₀, hN₀⟩ := ratTwist_longSites_eq_empty hS hp0 hqodd hcop hδ
  refine ⟨r, hr, ?_⟩
  filter_upwards [hev, eventually_ge_atTop N₀, eventually_ge_atTop 2] with N hN hNge hN2
  have hlong : longSites (digitsVal d (height N)) N r ⌈δ * (N:ℝ)⌉₊ = ∅ :=
    hN₀ _ N r _ hNge (not_three_dvd_digitsVal hd hN2) hr (Nat.le_ceil _) (hrat (height N))
  rw [hlong, Finset.sdiff_empty] at hN
  exact hN

/-- For a rational twist, `ZoneWeight` is exactly the vanishing of its middle runs. -/
theorem zoneWeight_rat_iff_middle (hS : SchlickeweiTwoThree) {d : ℕ → Fin 3}
    (hd : d 0 ≠ 0) {p : ℤ} {q : ℕ} (hp0 : p ≠ 0) (hqodd : ¬ 2 ∣ q) (hcop : IsCoprime (q:ℤ) p)
    (hrat : IsRatTwist d p q) : ZoneWeight d ↔ MiddleRunsVanishAt d :=
  (zoneWeight_rat_iff_shortRunsVanishAt hS hd hp0 hqodd hcop hrat).trans
    (shortRunsVanishAt_iff_middle hd)

/-! ### The class is not empty -/

/-- A natural number representing `p / q` modulo `3^B`. -/
private theorem exists_rep (p : ℤ) {q : ℕ} (hq : ¬ 3 ∣ q) (B : ℕ) :
    ∃ c : ℕ, (q:ℤ) * (c:ℤ) ≡ p [ZMOD 3^B] := by
  have hcop : Nat.Coprime q (3^B) :=
    Nat.Coprime.pow_right B ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hq).symm
  obtain ⟨y, hy⟩ := Int.mod_coprime hcop
  push_cast at hy
  have hpos : (0:ℤ) < 3^B := by positivity
  refine ⟨((y * p) % 3^B).toNat, ?_⟩
  have h1 : (((y * p) % 3^B).toNat : ℤ) = (y * p) % 3^B :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')
  rw [h1]
  have h2 : (y * p) % 3^B ≡ y * p [ZMOD 3^B] := Int.mod_modEq _ _
  have h3 : (q:ℤ) * (y * p) ≡ p [ZMOD 3^B] := by
    have h := hy.mul_right p
    rw [one_mul, mul_assoc] at h
    exact h
  exact (h2.mul_left _).trans h3

/-- Every rational `p / q` with `p` and `q` prime to 3 is a unit twist: it has a digit sequence. -/
theorem exists_isRatTwist {p : ℤ} {q : ℕ} (hp : ¬ (3:ℤ) ∣ p) (hq : ¬ 3 ∣ q) :
    ∃ d : ℕ → Fin 3, d 0 ≠ 0 ∧ IsRatTwist d p q := by
  choose c hc using fun B => exists_rep p hq B
  have hcopZ : ∀ k : ℕ, IsCoprime ((3:ℤ)^k) (q:ℤ) := by
    intro k
    have h1 : Nat.Coprime (3^k) q :=
      Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hq)
    have h2 := Nat.isCoprime_iff_coprime.mpr h1
    push_cast at h2
    exact h2
  have hcons : ∀ i B, i < B → c (i+1) ≡ c B [MOD 3^(i+1)] := by
    intro i B hiB
    have h1 : (q:ℤ) * (c B : ℤ) ≡ p [ZMOD 3^(i+1)] :=
      Int.ModEq.of_dvd (pow_dvd_pow 3 hiB) (hc B)
    have h2 : (q:ℤ) * (c (i+1) : ℤ) ≡ (q:ℤ) * (c B : ℤ) [ZMOD 3^(i+1)] :=
      (hc (i+1)).trans h1.symm
    have h3 : (3:ℤ)^(i+1) ∣ (q:ℤ) * ((c B : ℤ) - (c (i+1) : ℤ)) := by
      have h := h2.dvd
      rwa [← mul_sub] at h
    have h4 : (3:ℤ)^(i+1) ∣ (c B : ℤ) - (c (i+1) : ℤ) := (hcopZ (i+1)).dvd_of_dvd_mul_left h3
    have h5 : (c (i+1) : ℤ) ≡ (c B : ℤ) [ZMOD ((3^(i+1) : ℕ) : ℤ)] := by
      push_cast
      exact Int.modEq_iff_dvd.mpr h4
    exact Int.natCast_modEq_iff.mp h5
  let d : ℕ → Fin 3 := fun i => ⟨c (i+1) / 3^i % 3, Nat.mod_lt _ (by decide)⟩
  have hval : ∀ B, digitsVal d B = c B % 3^B := by
    intro B
    apply digitsVal_eq_mod
    intro i hi
    exact digit_congr' (hcons i B hi) (Nat.lt_succ_self i)
  refine ⟨d, ?_, ?_⟩
  · intro h0
    have h1 : c 1 % 3 = 0 := by
      have h := congrArg Fin.val h0
      simpa [d] using h
    apply hp
    have h2 := (hc 1).dvd
    rw [pow_one] at h2
    have h3 : (3:ℤ) ∣ (c 1 : ℤ) := by exact_mod_cast Nat.dvd_of_mod_eq_zero h1
    have h4 : (3:ℤ) ∣ (q:ℤ) * (c 1 : ℤ) := Dvd.dvd.mul_left h3 _
    have h5 : p = (p - (q:ℤ) * (c 1 : ℤ)) + (q:ℤ) * (c 1 : ℤ) := by ring
    rw [h5]
    exact dvd_add h2 h4
  · intro B
    rw [hval B]
    have h1 : ((c B % 3^B : ℕ) : ℤ) ≡ (c B : ℤ) [ZMOD 3^B] := by
      push_cast
      exact Int.mod_modEq _ _
    exact (h1.mul_left _).trans (hc B)

end NormalNumbers.ConjecturePoolDigits.TwistLongRat
