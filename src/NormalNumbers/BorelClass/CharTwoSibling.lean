/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib
import NormalNumbers.PadicValNatBridge

/-!
# The characteristic-2 sibling: a quadratic irrational with no two adjacent ones

Over `𝔽₂`, the period-doubling series `f = ∑ pd n · Xⁿ`, `pd n = v₂(n) mod 2`, satisfies
`(1 + X)² (f² + f) = X²` (`pd_equation`), is not a rational function (`pd_irrational`), has
infinitely many ones (`pd_ones_infinite`) and never has two adjacent ones (`pd_no_adjacent`).

**Role: a known-false sibling.**  The exact analogue of "a quadratic irrational is eventually
`11`-free" is TRUE once `2 = 0`.  Any argument for `11` in a real quadratic irrational that uses
only field structure, the shift, linear recurrences or carry-free digit arithmetic also runs
here, so it cannot be a proof.  A proof must consume a carry (or an approximation property that
fails in characteristic 2).  `pd_shift_pair` records that the carry-free pair mechanism
(`x` or `3x` has `11`) does transfer: `(1 + X) f` has adjacent ones infinitely often.

Numerical check with a control: `experiments/borel_class/pd_check.py`.
-/

namespace NormalNumbers.BorelClass.CharTwoSibling

open PowerSeries

/-- Period-doubling coefficients: the parity of the 2-adic valuation (`pd 0 = 0`). -/
def pd (n : ℕ) : ZMod 2 := (padicValNat 2 n : ZMod 2)

/-- The period-doubling series over `𝔽₂`. -/
noncomputable def pdSeries : PowerSeries (ZMod 2) := PowerSeries.mk pd

@[simp] theorem pd_zero : pd 0 = 0 := by
  simp [pd]

@[simp] theorem pd_two_pow (k : ℕ) : pd (2 ^ k) = (k : ZMod 2) := by
  simp [pd]

theorem pd_of_odd {n : ℕ} (hn : Odd n) : pd n = 0 := by
  have hnd : ¬2 ∣ n := by
    rwa [← even_iff_two_dvd, Nat.not_even_iff_odd]
  rw [pd, padicValNat.eq_zero_of_not_dvd hnd]
  rfl

theorem pd_two_mul (n : ℕ) (hn : n ≠ 0) : pd (2 * n) = pd n + 1 := by
  rw [pd, pd, padicValNat_base_mul (p := 2) (n := n) (by omega) hn, Nat.cast_add]
  rfl

/-- Adding a smaller positive integer to a power of two preserves its 2-adic valuation. -/
theorem padicValNat_two_pow_add (p k : ℕ) (hp : 0 < p) (hpk : p < 2 ^ k) :
    padicValNat 2 (2 ^ k + p) = padicValNat 2 p := by
  have hp0 : p ≠ 0 := Nat.ne_of_gt hp
  have hv : padicValNat 2 p < k :=
    lt_of_le_of_lt (padicValNat_le_nat_log (p := 2) p) (Nat.log_lt_of_lt_pow hp0 hpk)
  have hs : ((p : ℚ) + (2 ^ k : ℕ) : ℚ) ≠ 0 := by positivity
  have hpr : (p : ℚ) ≠ 0 := by positivity
  have hpwr : ((2 ^ k : ℕ) : ℚ) ≠ 0 := by positivity
  have hv' : padicValRat 2 (p : ℚ) < padicValRat 2 ((2 ^ k : ℕ) : ℚ) := by
    rw [padicValRat.of_nat, padicValRat.of_nat, padicValNat.prime_pow]
    exact_mod_cast hv
  have h := padicValRat.add_eq_of_lt hs hpr hpwr hv'
  rw [← Nat.cast_add, padicValRat.of_nat, padicValRat.of_nat] at h
  simpa [Nat.add_comm] using (show padicValNat 2 (p + 2 ^ k) = padicValNat 2 p by
    exact_mod_cast h)

/-- Subtracting a smaller positive integer from a power of two preserves its 2-adic valuation. -/
theorem padicValNat_two_pow_sub (d k : ℕ) (hd : 0 < d) (hdk : d < 2 ^ k) :
    padicValNat 2 (2 ^ k - d) = padicValNat 2 d := by
  have hd0 : d ≠ 0 := Nat.ne_of_gt hd
  have hv : padicValNat 2 d < k :=
    lt_of_le_of_lt (padicValNat_le_nat_log (p := 2) d) (Nat.log_lt_of_lt_pow hd0 hdk)
  have hs : (-(d : ℚ) + (2 ^ k : ℕ) : ℚ) ≠ 0 := by
    intro heq
    have heq' : ((2 ^ k : ℕ) : ℚ) = d := by linarith
    have : 2 ^ k = d := by exact_mod_cast heq'
    omega
  have hdr : (-(d : ℚ)) ≠ 0 := by
    exact neg_ne_zero.mpr (by exact_mod_cast hd0)
  have hpwr : ((2 ^ k : ℕ) : ℚ) ≠ 0 := by positivity
  have hv' : padicValRat 2 (-(d : ℚ)) < padicValRat 2 ((2 ^ k : ℕ) : ℚ) := by
    rw [padicValRat.neg, padicValRat.of_nat, padicValRat.of_nat, padicValNat.prime_pow]
    exact_mod_cast hv
  have h := padicValRat.add_eq_of_lt hs hdr hpwr hv'
  have hrat : (-(d : ℚ) + (2 ^ k : ℕ) : ℚ) = ((2 ^ k - d : ℕ) : ℚ) := by
    rw [Nat.cast_sub hdk.le]
    ring
  rw [hrat, padicValRat.of_nat, padicValRat.neg, padicValRat.of_nat] at h
  exact_mod_cast h

theorem pd_two_pow_sub (d k : ℕ) (hd : 0 < d) (hdk : d < 2 ^ k) :
    pd (2 ^ k - d) = pd d := by
  simp only [pd, padicValNat_two_pow_sub d k hd hdk]

theorem coeff_poly_mul_pdSeries (Q : Polynomial (ZMod 2)) (n : ℕ) :
    coeff n ((Q : PowerSeries (ZMod 2)) * pdSeries) =
      ∑ i ∈ Finset.range (n + 1), Q.coeff i * pd (n - i) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [pdSeries]

theorem coeff_poly_mul_pdSeries_of_natDegree_le (Q : Polynomial (ZMod 2)) (n : ℕ)
    (hn : Q.natDegree ≤ n) :
    coeff n ((Q : PowerSeries (ZMod 2)) * pdSeries) =
      ∑ i ∈ Finset.range (Q.natDegree + 1), Q.coeff i * pd (n - i) := by
  rw [coeff_poly_mul_pdSeries]
  symm
  apply Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hn 1))
  intro i hi hnot
  simp only [Finset.mem_range] at hi hnot
  rw [Q.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]

theorem pdSeries_sq : pdSeries ^ 2 = PowerSeries.expand 2 (by decide) pdSeries := by
  change pdSeries ^ 2 = MvPowerSeries.expand 2 _ pdSeries
  symm
  calc
    MvPowerSeries.expand 2 _ pdSeries =
        MvPowerSeries.map (frobenius (ZMod 2) 2)
          (MvPowerSeries.expand 2 (by decide) pdSeries) := by
      ext n
      simp
    _ = pdSeries ^ 2 := MvPowerSeries.map_frobenius_expand 2 (by decide)

theorem coeff_pdSeries_sq_add (n : ℕ) :
    coeff n (pdSeries ^ 2 + pdSeries) = if 0 < n ∧ Even n then 1 else 0 := by
  rw [map_add, pdSeries_sq, PowerSeries.coeff_expand]
  simp only [pdSeries, coeff_mk]
  rcases Nat.even_or_odd n with hn | hn
  · rcases hn with ⟨m, rfl⟩
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · have hdiv : 2 ∣ m + m := ⟨m, by omega⟩
      rw [if_pos hdiv, show (m + m) / 2 = m by omega,
        show m + m = 2 * m by omega, pd_two_mul m hm]
      rw [if_pos ⟨by omega, ⟨m, by omega⟩⟩, ← add_assoc,
        CharTwo.add_self_eq_zero, zero_add]
  · rw [if_neg (by rwa [← even_iff_two_dvd, Nat.not_even_iff_odd]), pd_of_odd hn]
    simp [Nat.not_even_iff_odd.mpr hn]

/-- **FROZEN.**  The series is a root of a quadratic over `𝔽₂(X)` (Artin–Schreier form
`f² + f = X² / (1 + X)²`, denominators cleared). -/
theorem pd_equation :
    (1 + X) ^ 2 * (pdSeries ^ 2 + pdSeries) = (X : PowerSeries (ZMod 2)) ^ 2 := by
  letI : CharP (PowerSeries (ZMod 2)) 2 :=
    charP_of_injective_algebraMap PowerSeries.C_injective 2
  rw [CharTwo.add_sq, one_pow]
  ext n
  rw [add_mul, one_mul, map_add, PowerSeries.coeff_X_pow_mul', coeff_pdSeries_sq_add,
    coeff_pdSeries_sq_add, PowerSeries.coeff_X_pow]
  by_cases hn2 : n = 2
  · subst n
    norm_num [Even]
  by_cases hnlt : n < 2
  · interval_cases n <;> norm_num [Even]
  have h2n : 2 ≤ n := by omega
  have hnpos : 0 < n := by omega
  have hsubpos : 0 < n - 2 := by omega
  rw [if_pos h2n, if_neg hn2]
  have heven : Even (n - 2) ↔ Even n := by
    rw [Nat.even_sub h2n]
    simp
  by_cases hn : Even n
  · rw [if_pos ⟨hnpos, hn⟩, if_pos ⟨hsubpos, heven.mpr hn⟩,
      CharTwo.add_self_eq_zero]
  · rw [if_neg (fun h ↦ hn h.2), if_neg (fun h ↦ hn (heven.mp h.2)), zero_add]

/-- **FROZEN.**  No two adjacent ones. -/
theorem pd_no_adjacent (n : ℕ) : pd n = 0 ∨ pd (n + 1) = 0 := by
  rcases Nat.even_or_odd n with hn | hn
  · right
    exact pd_of_odd hn.add_one
  · exact Or.inl (pd_of_odd hn)

/-- **FROZEN.**  Infinitely many ones. -/
theorem pd_ones_infinite (N : ℕ) : ∃ n, N ≤ n ∧ pd n = 1 := by
  refine ⟨2 ^ (2 * N + 1), ?_, ?_⟩
  · exact (Nat.lt_two_pow_self.trans_le
      (Nat.pow_le_pow_right (by omega) (show N ≤ 2 * N + 1 by omega))).le
  · rw [pd_two_pow]
    exact ZMod.natCast_eq_one_iff_odd.mpr ⟨N, by omega⟩

/-- **FROZEN.**  The coefficient sequence is not eventually periodic. -/
theorem pd_not_eventually_periodic :
    ¬ ∃ N p : ℕ, 0 < p ∧ ∀ n, N ≤ n → pd (n + p) = pd n := by
  rintro ⟨N, p, hp, hper⟩
  let k := N + p + 1
  have hpk : p < 2 ^ k := by
    exact Nat.lt_two_pow_self.trans_le
      (Nat.pow_le_pow_right (by omega) (show p ≤ k by simp [k]; omega))
  have hNk : N ≤ 2 ^ k := by
    exact Nat.lt_two_pow_self.le.trans
      (Nat.pow_le_pow_right (by omega) (show N ≤ k by simp [k]; omega))
  have hNk1 : N ≤ 2 ^ (k + 1) := hNk.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hk := hper (2 ^ k) hNk
  have hk1 := hper (2 ^ (k + 1)) hNk1
  simp only [pd, padicValNat_two_pow_add p k hp hpk, padicValNat.prime_pow] at hk
  have hpk1 : p < 2 ^ (k + 1) := hpk.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
  simp only [pd, padicValNat_two_pow_add p (k + 1) hp hpk1,
    padicValNat.prime_pow] at hk1
  have : (k : ZMod 2) = (k + 1 : ℕ) := hk.symm.trans hk1
  simpa using this

/-- **FROZEN.**  The series is not a rational function. -/
theorem pd_irrational :
    ¬ ∃ P Q : Polynomial (ZMod 2), Q ≠ 0 ∧
      (Q : PowerSeries (ZMod 2)) * pdSeries = (P : PowerSeries (ZMod 2)) := by
  rintro ⟨P, Q, hQ, hPQ⟩
  let r := Q.natTrailingDegree
  let D := Q.natDegree
  let K := P.natDegree + D + r + 1
  let n₀ := 2 ^ K + r
  let n₁ := 2 ^ (K + 1) + r
  have hrD : r ≤ D := by
    simpa [r, D] using Q.natTrailingDegree_le_natDegree
  have hDK : D < K := by simp [K]; omega
  have hPK : P.natDegree < K := by simp [K]; omega
  have hKpow : K < 2 ^ K := Nat.lt_two_pow_self
  have hDpow : D < 2 ^ K := hDK.trans hKpow
  have hPpow : P.natDegree < 2 ^ K := hPK.trans hKpow
  have hDn₀ : D ≤ n₀ := by simp [n₀]; omega
  have hDn₁ : D ≤ n₁ := by
    exact hDn₀.trans (by simp [n₀, n₁]; exact Nat.pow_le_pow_right (by omega) (by omega))
  have hPn₀ : P.natDegree < n₀ := by simp [n₀]; omega
  have hPn₁ : P.natDegree < n₁ := by
    exact hPn₀.trans_le (by simp [n₀, n₁]; exact Nat.pow_le_pow_right (by omega) (by omega))
  have hz₀ : (∑ i ∈ Finset.range (D + 1), Q.coeff i * pd (n₀ - i)) = 0 := by
    rw [← coeff_poly_mul_pdSeries_of_natDegree_le Q n₀ (by simpa [D] using hDn₀), hPQ,
      Polynomial.coeff_coe, P.coeff_eq_zero_of_natDegree_lt hPn₀]
  have hz₁ : (∑ i ∈ Finset.range (D + 1), Q.coeff i * pd (n₁ - i)) = 0 := by
    rw [← coeff_poly_mul_pdSeries_of_natDegree_le Q n₁ (by simpa [D] using hDn₁), hPQ,
      Polynomial.coeff_coe, P.coeff_eq_zero_of_natDegree_lt hPn₁]
  have hrmem : r ∈ Finset.range (D + 1) := by simp [hrD]
  have hsum :
      (∑ i ∈ Finset.range (D + 1), Q.coeff i * pd (n₁ - i)) +
        (∑ i ∈ Finset.range (D + 1), Q.coeff i * pd (n₀ - i)) = Q.coeff r := by
    rw [← Finset.sum_add_distrib]
    refine (Finset.sum_eq_single r ?_ ?_).trans ?_
    · intro i hi hir
      simp only [Finset.mem_range] at hi
      by_cases hilow : i < r
      · rw [Q.coeff_eq_zero_of_lt_natTrailingDegree (by simpa [r] using hilow),
          zero_mul, zero_mul, zero_add]
      · have hri : r < i := lt_of_le_of_ne (Nat.le_of_not_gt hilow) (Ne.symm hir)
        have hdpos : 0 < i - r := Nat.sub_pos_of_lt hri
        have hdD : i - r ≤ D := by omega
        have hdK : i - r < 2 ^ K := hdD.trans_lt hDpow
        have hdK₁ : i - r < 2 ^ (K + 1) :=
          hdK.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
        rw [show n₁ - i = 2 ^ (K + 1) - (i - r) by simp [n₁]; omega,
          show n₀ - i = 2 ^ K - (i - r) by simp [n₀]; omega,
          pd_two_pow_sub (i - r) (K + 1) hdpos hdK₁,
          pd_two_pow_sub (i - r) K hdpos hdK, ← mul_add,
          CharTwo.add_self_eq_zero, mul_zero]
    · intro hrnot
      exact (hrnot hrmem).elim
    · rw [show n₁ - r = 2 ^ (K + 1) by simp [n₁],
        show n₀ - r = 2 ^ K by simp [n₀], pd_two_pow, pd_two_pow, ← mul_add]
      have hcast : ((K + 1 : ℕ) : ZMod 2) + (K : ZMod 2) = 1 := by
        rw [Nat.cast_add, Nat.cast_one]
        calc
          ((K : ZMod 2) + 1) + K = (K + K) + 1 := by ac_rfl
          _ = 1 := by rw [CharTwo.add_self_eq_zero, zero_add]
      rw [hcast, mul_one]
  have hqr : Q.coeff r = 0 := by
    rw [hz₁, hz₀, zero_add] at hsum
    exact hsum.symm
  exact (Polynomial.coeff_natTrailingDegree_ne_zero.mpr hQ) hqr

theorem coeff_one_add_X_mul_pdSeries (n : ℕ) :
    coeff n ((1 + X) * pdSeries) = pd n + if 1 ≤ n then pd (n - 1) else 0 := by
  rw [add_mul, one_mul, map_add]
  rcases n with _ | n
  · simp [pdSeries]
  · simp [PowerSeries.coeff_succ_X_mul, pdSeries]

/-- **FROZEN.**  The carry-free pair mechanism transfers: `(1 + X) f` has two adjacent ones
at arbitrarily late positions. -/
theorem pd_shift_pair (N : ℕ) : ∃ n, N ≤ n ∧
    coeff n ((1 + X) * pdSeries) = (1 : ZMod 2) ∧
    coeff (n + 1) ((1 + X) * pdSeries) = (1 : ZMod 2) := by
  let k := 2 * N + 1
  let n := 2 ^ k
  have hk0 : k ≠ 0 := by simp [k]
  have hn0 : n ≠ 0 := by simp [n]
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
  have hNn : N ≤ n := by
    exact (Nat.lt_two_pow_self.trans_le
      (Nat.pow_le_pow_right (by omega) (show N ≤ k by simp [k]; omega))).le
  have hneven : Even n := (show Even 2 by norm_num).pow_of_ne_zero hk0
  rcases hneven with ⟨m, hm⟩
  have hmpos : 0 < m := by
    rw [hm] at hnpos
    omega
  have hnpred : Odd (n - 1) := ⟨m - 1, by rw [hm]; omega⟩
  have hneven : Even n := ⟨m, hm⟩
  have hnsucc : Odd (n + 1) := hneven.add_one
  have hpdn : pd n = 1 := by
    change pd (2 ^ k) = 1
    rw [pd_two_pow]
    exact ZMod.natCast_eq_one_iff_odd.mpr ⟨N, by simp [k]⟩
  refine ⟨n, hNn, ?_, ?_⟩
  · rw [coeff_one_add_X_mul_pdSeries, if_pos (by omega), hpdn, pd_of_odd hnpred, add_zero]
  · rw [coeff_one_add_X_mul_pdSeries, if_pos (by omega), pd_of_odd hnsucc,
      show n + 1 - 1 = n by omega, hpdn, zero_add]

end NormalNumbers.BorelClass.CharTwoSibling
