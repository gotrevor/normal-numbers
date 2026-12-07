/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib

/-!
# The Padé tie sign: every resonance of the Padé family is sign-definite

Read `../../../MAZE.md` and `docs/sqrt-two-routes/square-runs.md` ("Pair window").

The `[n/m]` Padé approximant of `√(1 − x)` is `P = ₂F₁(−n, −m − ½; −n − m; x)`,
`Q = ₂F₁(−m, −n + ½; −n − m; x)` (classical; the order condition is checked exactly for
`n, m ≤ 24` in `experiments/pade_tie_signs.py`, and each concrete form used in a window theorem
is re-verified by `ring`).  Their leading coefficients are `padeLeadP`, `padeLeadQ`.

In the homogenized `Z = jP − QB` (`B ≈ √Y`), the real terms `X^n` and `BX^m` can tie only on the
ray `s = 1/(n − m)`, which needs `n > m`.  There `pade_lead_sign` makes them the same sign, so
the resonant leading form has no positive root.  This is the Y-free half of the uniform pair-window
question (`PairPadeWindow.PairWindowUniform`).  Bivariate forms can have mixed-sign resonant
leading forms (`experiments/pair_uniform_boundary.py`), so it does not cover them.
-/

namespace NormalNumbers.SqrtTwoRoutes.PadeTieSign

open Finset

/-- Half-integer shifted product: exactly `min k c` negative factors. -/
theorem half_prod_sign (c k : ℕ) :
    0 < (-1:ℚ)^(min k c) * ∏ i ∈ range k, ((i:ℚ) - c + 1/2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ]
    rcases Nat.lt_or_ge k c with hk | hk
    · rw [show min (k+1) c = min k c + 1 by omega, pow_succ]
      have hneg : (k:ℚ) - c + 1/2 < 0 := by
        have : (k:ℚ) + 1 ≤ c := by exact_mod_cast hk
        linarith
      have : (-1:ℚ)^(min k c) * (-1) * ((∏ i ∈ range k, ((i:ℚ) - c + 1/2)) * ((k:ℚ) - c + 1/2)) =
          ((-1:ℚ)^(min k c) * ∏ i ∈ range k, ((i:ℚ) - c + 1/2)) * (-((k:ℚ) - c + 1/2)) := by ring
      rw [this]; exact mul_pos ih (by linarith)
    · rw [show min (k+1) c = min k c by omega]
      have hpos : 0 < (k:ℚ) - c + 1/2 := by
        have : (c:ℚ) ≤ k := by exact_mod_cast hk
        linarith
      rw [← mul_assoc]; exact mul_pos ih hpos

/-- All `k` factors `i − c` with `i < k ≤ c` are negative. -/
theorem int_prod_sign (c k : ℕ) (h : k ≤ c) :
    0 < (-1:ℚ)^k * ∏ i ∈ range k, (-(c:ℚ) + i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, pow_succ]
    have hneg : -(c:ℚ) + k < 0 := by
      have : (k:ℚ) + 1 ≤ c := by exact_mod_cast h
      linarith
    have : (-1:ℚ)^k * (-1) * ((∏ i ∈ range k, (-(c:ℚ) + i)) * (-(c:ℚ) + k)) =
        ((-1:ℚ)^k * ∏ i ∈ range k, (-(c:ℚ) + i)) * (-(-(c:ℚ) + k)) := by ring
    rw [this]; exact mul_pos (ih (by omega)) (by linarith)

/-- Leading coefficient of the `[n/m]` Padé numerator `₂F₁(−n, −m − ½; −n − m; x)` of `√(1 − x)`. -/
def padeLeadP (n m : ℕ) : ℚ :=
  (-1)^n * (∏ i ∈ range n, ((i:ℚ) - (m+1:ℕ) + 1/2)) / ∏ i ∈ range n, (-((n+m:ℕ):ℚ) + i)

/-- Leading coefficient of the `[n/m]` Padé denominator `₂F₁(−m, −n + ½; −n − m; x)`. -/
def padeLeadQ (n m : ℕ) : ℚ :=
  (-1)^m * (∏ i ∈ range m, ((i:ℚ) - n + 1/2)) / ∏ i ∈ range m, (-((n+m:ℕ):ℚ) + i)

theorem sign_div (s t a b : ℚ) (ha : 0 < s * a) (hb : 0 < t * b) : 0 < s * (t * a / b) := by
  have hb0 : b ≠ 0 := by rintro rfl; simp at hb
  have : s * (t * a / b) = (s * a) * (t * b) / b^2 := by field_simp
  rw [this]; positivity

/-- **Padé tie sign**: for `m < n` the leading coefficients of numerator and denominator have
opposite signs.  So in `Z = jP − QB` the two leading real terms `X^n` and `BX^m` have the same
sign, and the resonant leading form on `s = 1/(n − m)` is sign-definite. -/
theorem pade_lead_sign (n m : ℕ) (h : m < n) : padeLeadP n m * padeLeadQ n m < 0 := by
  have hP : 0 < (-1:ℚ)^(m+1) * padeLeadP n m := by
    have a := half_prod_sign (m+1) n
    rw [show min n (m+1) = m+1 by omega] at a
    exact sign_div _ _ _ _ a (int_prod_sign (n+m) n (by omega))
  have hQ : 0 < (-1:ℚ)^m * padeLeadQ n m := by
    have a := half_prod_sign n m
    rw [show min m n = m by omega] at a
    exact sign_div _ _ _ _ a (int_prod_sign (n+m) m (by omega))
  have := mul_pos hP hQ
  have e : (-1:ℚ)^(m+1) * padeLeadP n m * ((-1)^m * padeLeadQ n m) =
      -(((-1:ℚ)^m)^2 * (padeLeadP n m * padeLeadQ n m)) := by ring
  have sq : ((-1:ℚ)^m)^2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  rw [e, sq, one_mul] at this
  linarith

/-- Known-answer controls: the `[2/1]` numerator lead `1/8` (`PairPadeNorm.value21` is `8P`), and
an `n ≤ m` pair, where the leads have the SAME sign. -/
example : padeLeadP 2 1 = 1/8 := by unfold padeLeadP; simp [prod_range_succ]; norm_num
example : padeLeadP 2 2 * padeLeadQ 2 2 > 0 := by
  unfold padeLeadP padeLeadQ; simp [prod_range_succ]; norm_num

end NormalNumbers.SqrtTwoRoutes.PadeTieSign
