/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.EConvergents.Leaping

/-!
# A log-free lower bound for dyadic-times-odd approximations of `e` 🌿

Mechanism: use the
**odd** leaping denominators `Q k` as *separators* of rationals instead of as digit surrogates.

Let `q = s · 2^u` with `s` odd, and let `Q k` be the last leaper with `Q k ≤ 4q`, so that
`4q < Q (k+1)`.  The positive Wronskian gives `q · |Q k e − P k| = q J k < 2q / Q (k+1) < 1/2`.
If `Q k > s`, then `q P k − A Q k` is a NONZERO integer for every integer `A`: otherwise
`Q k ∣ q P k`, and `gcd (P k) (Q k) ∣ 2` with `Q k` odd gives `Q k ∣ s`.  The reverse
triangle inequality then gives `Q k |q e − A| > 1/2`, hence

  `|e − A/q| > 1/(8 q²)`   (`dyadic_lower`)

with an absolute constant: no logarithm, no `ε`, no input about digits.

Instances: `|e − A/2^u| > 1/(8·4^u)` for `u ≥ 1` (`e_dyadic_lower`, via `Q 2 = 7`), and
`|21 e − A/2^u| > 1/(168·4^u)` for every `u` (`twentyOne_e_dyadic_lower`, via `Q 3 = 71`).

Scope control (`no_uniform_constant`): no positive constant works for unrestricted
denominators, since `Q k² |e − P k/Q k| < 1/(2k+1)`.  The restriction to a small odd part
is what pays.  Exact numerical check: `experiments/e_dyadic_lower_check.py`.

Literature status: the general irrationality-measure bound for `e` carries a
`log log q / log q` factor (Davis-type).  Whether this restricted-denominator constant is
already recorded is NOT yet checked; no novelty claim is made.
-/

namespace NormalNumbers.EConvergents

open Nat

theorem Q_le_succ (k : ℕ) : Q k ≤ Q (k + 1) := by
  rcases k with _ | k
  · decide
  · have := Q_add_two_ge k
    have := Q_pos (k + 1)
    nlinarith

theorem Q_mono : Monotone Q := monotone_nat_of_le_succ Q_le_succ

theorem le_Q (k : ℕ) : k ≤ Q k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => exact Nat.zero_le _
    | 1, _ => decide
    | k + 2, _ =>
      have := Q_add_two_ge k
      have := Q_pos (k + 1)
      nlinarith

/-- `gcd (P k) (Q k) = 1`: a common divisor divides the determinant `± 2`, and `Q k` is odd. -/
theorem coprime_P_Q (k : ℕ) : Nat.Coprime (P k) (Q k) := by
  set g := Nat.gcd (P k) (Q k) with hg
  have hgP : (g : ℤ) ∣ P k := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
  have hgQ : (g : ℤ) ∣ Q k := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
  have hdet := det_succ k
  have h2 : (g : ℤ) ∣ (-1) ^ k * 2 := by
    rw [← hdet]
    exact dvd_sub (dvd_mul_of_dvd_right hgQ _) (dvd_mul_of_dvd_left hgP _)
  have h2' : g ∣ 2 := by
    have : (g : ℤ) ∣ 2 := by
      rcases neg_one_pow_eq_or ℤ k with h | h <;> rw [h] at h2
      · simpa using h2
      · simpa using h2
    exact_mod_cast this
  have hodd : Odd g := (Q_odd k).of_dvd_nat (Nat.gcd_dvd_right _ _)
  have : g ≤ 2 := Nat.le_of_dvd (by norm_num) h2'
  unfold Nat.Coprime
  rw [← hg]
  interval_cases g
  · simp at hodd
  · rfl
  · exact absurd hodd (by decide)

/-- The leaper bracket: for `q ≥ 1` and any `j` with `Q j ≤ 4q`, some `k ≥ j` has
`Q k ≤ 4q < Q (k+1)`. -/
theorem exists_bracket (q j : ℕ) (hq : 1 ≤ q) (hj : Q j ≤ 4 * q) :
    ∃ k, j ≤ k ∧ Q k ≤ 4 * q ∧ 4 * q < Q (k + 1) := by
  have hex : ∃ k, 4 * q < Q (k + 1) := ⟨4 * q, lt_of_lt_of_le (by omega) (le_Q _)⟩
  classical
  set k := Nat.find hex with hk
  have hspec : 4 * q < Q (k + 1) := Nat.find_spec hex
  have hjk : j ≤ k := by
    by_contra hlt
    push Not at hlt
    have : Q (k + 1) ≤ Q j := Q_mono (by omega)
    omega
  refine ⟨k, hjk, ?_, hspec⟩
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · rw [h0]; simp; omega
  · have hmin := Nat.find_min hex (show k - 1 < k by omega)
    rw [show k - 1 + 1 = k by omega] at hmin
    omega

/-- **Log-free dyadic lower bound.**  If `q = s · 2^u` with `s` odd and some leaper
satisfies `s < Q j ≤ 4q`, then `|e − A/q| > 1/(8q²)` for every integer `A`. -/
theorem dyadic_lower (s u : ℕ) (hs : Odd s) (j : ℕ) (hjs : s < Q j)
    (hj4 : Q j ≤ 4 * (s * 2 ^ u)) (A : ℤ) :
    1 / (8 * ((s * 2 ^ u : ℕ) : ℝ) ^ 2) < |Real.exp 1 - A / ((s * 2 ^ u : ℕ) : ℝ)| := by
  set q : ℕ := s * 2 ^ u with hqdef
  have hs1 : 1 ≤ s := hs.pos
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (by positivity)
  obtain ⟨k, hjk, hk4, hk4'⟩ := exists_bracket q j hq1 hj4
  have hsk : s < Q k := lt_of_lt_of_le hjs (Q_mono hjk)
  -- the integer `q P k − A Q k` is nonzero
  have hne : (q : ℤ) * P k - A * Q k ≠ 0 := by
    intro h0
    have hdvdZ : (Q k : ℤ) ∣ (q * P k : ℕ) := by
      push_cast; exact ⟨A, by linarith⟩
    have hdvd : Q k ∣ q * P k := Int.natCast_dvd_natCast.mp hdvdZ
    have hdq : Q k ∣ q := (Nat.Coprime.dvd_of_dvd_mul_right (coprime_P_Q k).symm hdvd)
    have hcop : Nat.Coprime (Q k) (2 ^ u) :=
      Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr (Q_odd k))
    have hds : Q k ∣ s := hcop.dvd_of_dvd_mul_right hdq
    have := Nat.le_of_dvd hs.pos hds
    omega
  have hone : (1 : ℝ) ≤ |(q : ℝ) * P k - A * Q k| := by
    have : (1 : ℤ) ≤ |(q : ℤ) * P k - A * Q k| := Int.one_le_abs hne
    exact_mod_cast this
  -- `q J k < 1/2`
  have hw := wronskian k
  have hJk1 := J_pos (k + 1)
  have hJk := J_pos k
  have hQk : (0 : ℝ) < Q k := by exact_mod_cast Q_pos k
  have hQk1 : (4 * q : ℝ) < Q (k + 1) := by exact_mod_cast hk4'
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hqJ : (q : ℝ) * J k < 1 / 2 := by
    have h1 : (Q (k + 1) : ℝ) * J k < 2 := by nlinarith [mul_pos hQk hJk1]
    nlinarith
  -- reverse triangle inequality
  have hid : (q : ℝ) * P k - A * Q k =
      -(q : ℝ) * ((Q k : ℝ) * Real.exp 1 - P k) + Q k * ((q : ℝ) * Real.exp 1 - A) := by ring
  have habs := abs_error_eq k
  have htri : |(q : ℝ) * P k - A * Q k| ≤ q * J k + Q k * |(q : ℝ) * Real.exp 1 - A| := by
    rw [hid]
    calc |-(q : ℝ) * ((Q k : ℝ) * Real.exp 1 - P k) + Q k * ((q : ℝ) * Real.exp 1 - A)|
        ≤ |-(q : ℝ) * ((Q k : ℝ) * Real.exp 1 - P k)| + |(Q k : ℝ) * ((q : ℝ) * Real.exp 1 - A)| :=
          abs_add_le _ _
      _ = q * J k + Q k * |(q : ℝ) * Real.exp 1 - A| := by
          rw [abs_mul, abs_mul, abs_neg, habs, abs_of_pos (by positivity : (0 : ℝ) < q),
            abs_of_pos hQk]
  have hmain : (1 : ℝ) / 2 < Q k * |(q : ℝ) * Real.exp 1 - A| := by linarith
  have hQk4 : (Q k : ℝ) ≤ 4 * q := by exact_mod_cast hk4
  have hqpos : (0 : ℝ) < q := by linarith
  have hdist : 1 / (8 * (q : ℝ)) < |(q : ℝ) * Real.exp 1 - A| := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [abs_nonneg ((q : ℝ) * Real.exp 1 - A)]
  have hrw : Real.exp 1 - A / (q : ℝ) = ((q : ℝ) * Real.exp 1 - A) / q := by
    field_simp
  rw [hrw, abs_div, abs_of_pos hqpos, lt_div_iff₀ hqpos]
  calc 1 / (8 * (q : ℝ) ^ 2) * q = 1 / (8 * q) := by field_simp
    _ < _ := hdist

/-- `|e − A/2^u| > 1/(8·4^u)` for every `u ≥ 1` and integer `A`. -/
theorem e_dyadic_lower (u : ℕ) (hu : 1 ≤ u) (A : ℤ) :
    1 / (8 * (4 : ℝ) ^ u) < |Real.exp 1 - A / (2 : ℝ) ^ u| := by
  have h7 : Q 2 ≤ 4 * (1 * 2 ^ u) := by
    have : 2 ≤ 2 ^ u := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ u := Nat.pow_le_pow_right (by norm_num) hu
    have hq : Q 2 = 7 := by decide
    omega
  have h := dyadic_lower 1 u odd_one 2 (by decide) h7 A
  have e1 : (((1 * 2 ^ u : ℕ) : ℝ)) = (2 : ℝ) ^ u := by push_cast; ring
  rw [e1] at h
  have e2 : (8 * ((2 : ℝ) ^ u) ^ 2) = 8 * (4 : ℝ) ^ u := by
    rw [← pow_mul, mul_comm u 2, pow_mul]; norm_num
  rwa [e2] at h

/-- `|21 e − A/2^u| > 1/(168·4^u)` for every `u` and integer `A`. -/
theorem twentyOne_e_dyadic_lower (u : ℕ) (A : ℤ) :
    1 / (168 * (4 : ℝ) ^ u) < |21 * Real.exp 1 - A / (2 : ℝ) ^ u| := by
  have h71 : Q 3 ≤ 4 * (21 * 2 ^ u) := by
    have : 1 ≤ 2 ^ u := Nat.one_le_two_pow
    have hq : Q 3 = 71 := by decide
    omega
  have h := dyadic_lower 21 u (by decide) 3 (by decide) h71 A
  have e1 : (((21 * 2 ^ u : ℕ) : ℝ)) = 21 * (2 : ℝ) ^ u := by push_cast; ring
  rw [e1] at h
  have hp : (0 : ℝ) < (2 : ℝ) ^ u := by positivity
  have h4 : ((2 : ℝ) ^ u) ^ 2 = (4 : ℝ) ^ u := by
    rw [← pow_mul, mul_comm u 2, pow_mul]; norm_num
  have hrw : 21 * Real.exp 1 - A / (2 : ℝ) ^ u = 21 * (Real.exp 1 - A / (21 * (2 : ℝ) ^ u)) := by
    field_simp
  rw [hrw, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 21)]
  have : 1 / (168 * (4 : ℝ) ^ u) = 21 * (1 / (8 * (21 * (2 : ℝ) ^ u) ^ 2)) := by
    rw [mul_pow, h4]; field_simp; ring
  rw [this]
  exact mul_lt_mul_of_pos_left h (by norm_num)

/-- **Scope control**: no positive constant bounds `q² |e − A/q|` below for ALL
denominators; the leapers themselves give `Q k² |e − P k/Q k| < 1/(2k+1) → 0`. -/
theorem no_uniform_constant :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ q : ℕ, 1 ≤ q → ∀ A : ℤ, c / (q : ℝ) ^ 2 < |Real.exp 1 - A / q| := by
  rintro ⟨c, hc, h⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / c)
  have hk1 : 1 ≤ k + 1 := by omega
  have hb := error_lt (k + 1) hk1
  have hQ : (0 : ℝ) < Q (k + 1) := by exact_mod_cast Q_pos (k + 1)
  have hh := h (Q (k + 1)) (Q_pos (k + 1)) (P (k + 1))
  have hrw : Real.exp 1 - ((P (k + 1) : ℤ) : ℝ) / (Q (k + 1) : ℝ) =
      ((Q (k + 1) : ℝ) * Real.exp 1 - P (k + 1)) / Q (k + 1) := by
    push_cast; field_simp
  rw [hrw, abs_div, abs_of_pos hQ, div_lt_div_iff₀ (by positivity) hQ] at hh
  -- hh : c * Q < |Q e − P| * Q², hb : |Q e − P| < 1/((2k+3) Q)
  rw [lt_div_iff₀ (by positivity)] at hb
  have hkc : 1 < c * (k : ℝ) := by rw [div_lt_iff₀ hc] at hk; linarith
  push_cast at hb
  nlinarith [abs_nonneg ((Q (k + 1) : ℝ) * Real.exp 1 - P (k + 1)), mul_pos hc hQ,
    (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

end NormalNumbers.EConvergents
