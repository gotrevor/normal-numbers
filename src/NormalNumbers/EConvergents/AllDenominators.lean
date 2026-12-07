/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.EConvergents.DyadicLower

/-!
# An all-denominator calibration for `e`: `|q e - p| > 1/(256 q²)`

For every natural `q ≥ 1` and every
integer `p`:

  `1/(256 q²) < |q · exp 1 - p|`   (`all_lower`; `all_lower_le` is the `≤` form).

Mechanism (a variant of `dyadic_lower`).  Take the leaper bracket
`Q k ≤ 4q < Q (k+1)` (`exists_bracket`); `k ≥ 1` automatically since `Q 1 = 1 ≤ 4q`.  Use the NEXT
leaper `R = Q (k+1)` as separator: `R > q` and `gcd (P (k+1), R) = 1`, so `q P (k+1) - p R ≠ 0`.
The Wronskian gives `Q (k+2) · J (k+1) < 2` with `Q (k+2) ≥ R > 4q`, so `q J (k+1) < 1/2`, and the
reverse triangle inequality gives `R |q e - p| > 1/2`.  The recurrence with `k ≤ Q k ≤ 4q` gives
`R ≤ (4k + 3) Q k ≤ (16q + 3) 4q ≤ 128 q²` (`R_le`).

`div_exp_neg_one`: `X / exp (-1) = X · exp 1`, so the same bound reads
`|X / exp (-1) - i| > 1/(256 X²)` (`inv_form`).

**Weight.**  An elementary calibration, far from sharp (the true order of `|q e - p|` is about
`log log q / (q log q)`); no novelty claimed.  Check: `experiments/e_all_denominators_check.py`.
-/

namespace NormalNumbers.EConvergents

/-- The separator bound: `Q (k+1) ≤ 128 q²` when `1 ≤ k` and `Q k ≤ 4q`. -/
theorem R_le {k q : ℕ} (hk : 1 ≤ k) (hk4 : Q k ≤ 4 * q) : Q (k + 1) ≤ 128 * q ^ 2 := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hrec := Q_add_two k'
  have hprev : Q k' ≤ Q (k' + 1) := Q_le_succ k'
  have hkQ : k' + 1 ≤ Q (k' + 1) := le_Q _
  have hq : 1 ≤ q := by have := Q_pos (k' + 1); omega
  rw [hrec]
  have h1 : (4 * k' + 6) * Q (k' + 1) ≤ (16 * q + 2) * (4 * q) := by
    apply Nat.mul_le_mul <;> omega
  nlinarith

/-- **All denominators.**  `|q e - p| > 1/(256 q²)` for every `q ≥ 1` and integer `p`. -/
theorem all_lower (q : ℕ) (hq : 1 ≤ q) (p : ℤ) :
    1 / (256 * (q : ℝ) ^ 2) < |(q : ℝ) * Real.exp 1 - p| := by
  obtain ⟨k, -, hk4, hk4'⟩ := exists_bracket q 0 hq (by simp; omega)
  have hk1 : 1 ≤ k := by
    rcases k with _ | k
    · simp at hk4'; omega
    · omega
  set R := Q (k + 1) with hR
  -- the separator integer is nonzero
  have hne : (q : ℤ) * P (k + 1) - p * R ≠ 0 := by
    intro h0
    have hdvdZ : (R : ℤ) ∣ (q * P (k + 1) : ℕ) := by
      push_cast; exact ⟨p, by linarith⟩
    have hdvd : R ∣ q * P (k + 1) := Int.natCast_dvd_natCast.mp hdvdZ
    have hdq : R ∣ q := Nat.Coprime.dvd_of_dvd_mul_right (coprime_P_Q (k + 1)).symm hdvd
    have := Nat.le_of_dvd (by omega) hdq
    omega
  have hone : (1 : ℝ) ≤ |(q : ℝ) * P (k + 1) - p * R| := by
    have : (1 : ℤ) ≤ |(q : ℤ) * P (k + 1) - p * R| := Int.one_le_abs hne
    exact_mod_cast this
  -- `q J (k+1) < 1/2`
  have hw := wronskian (k + 1)
  have hJ1 := J_pos (k + 1)
  have hJ2 := J_pos (k + 2)
  have hR0 : (0 : ℝ) < R := by exact_mod_cast Q_pos (k + 1)
  have hRq : (4 * q : ℝ) < R := by exact_mod_cast hk4'
  have hQ2 : (R : ℝ) ≤ Q (k + 2) := by exact_mod_cast Q_le_succ (k + 1)
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqJ : (q : ℝ) * J (k + 1) < 1 / 2 := by
    have h1 : (Q (k + 2) : ℝ) * J (k + 1) < 2 := by nlinarith [mul_pos hR0 hJ2]
    have h2 : (4 * q : ℝ) * J (k + 1) < Q (k + 2) * J (k + 1) := by
      apply mul_lt_mul_of_pos_right _ hJ1; linarith
    linarith
  -- reverse triangle inequality
  have hid : (q : ℝ) * P (k + 1) - p * R =
      -(q : ℝ) * ((R : ℝ) * Real.exp 1 - P (k + 1)) + R * ((q : ℝ) * Real.exp 1 - p) := by ring
  have habs := abs_error_eq (k + 1)
  rw [← hR] at habs
  have htri : |(q : ℝ) * P (k + 1) - p * R| ≤ q * J (k + 1) + R * |(q : ℝ) * Real.exp 1 - p| := by
    rw [hid]
    calc |-(q : ℝ) * ((R : ℝ) * Real.exp 1 - P (k + 1)) + R * ((q : ℝ) * Real.exp 1 - p)|
        ≤ |-(q : ℝ) * ((R : ℝ) * Real.exp 1 - P (k + 1))| + |(R : ℝ) * ((q : ℝ) * Real.exp 1 - p)| :=
          abs_add_le _ _
      _ = q * J (k + 1) + R * |(q : ℝ) * Real.exp 1 - p| := by
          rw [abs_mul, abs_mul, abs_neg, habs, abs_of_pos (by positivity : (0 : ℝ) < q),
            abs_of_pos hR0]
  have hmain : (1 : ℝ) / 2 < R * |(q : ℝ) * Real.exp 1 - p| := by linarith
  -- `R ≤ 128 q²`
  have hRle : (R : ℝ) ≤ 128 * (q : ℝ) ^ 2 := by exact_mod_cast R_le hk1 hk4
  have hq2 : (0 : ℝ) < (q : ℝ) ^ 2 := by positivity
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [abs_nonneg ((q : ℝ) * Real.exp 1 - p)]

/-- The `≤` form requested. -/
theorem all_lower_le (q : ℕ) (hq : 1 ≤ q) (p : ℤ) :
    1 / (256 * (q : ℝ) ^ 2) ≤ |(q : ℝ) * Real.exp 1 - p| := (all_lower q hq p).le

/-- `X / exp (-1) = X · exp 1`. -/
theorem div_exp_neg_one (X : ℝ) : X / Real.exp (-1) = X * Real.exp 1 := by
  rw [Real.exp_neg, div_inv_eq_mul]

/-- The convenience form: `|X / exp (-1) - J| > 1/(256 X²)` for natural `X ≥ 1`, integer `i`. -/
theorem inv_form (X : ℕ) (hX : 1 ≤ X) (i : ℤ) :
    1 / (256 * (X : ℝ) ^ 2) < |(X : ℝ) / Real.exp (-1) - i| := by
  rw [div_exp_neg_one]; exact all_lower X hX i

end NormalNumbers.EConvergents
