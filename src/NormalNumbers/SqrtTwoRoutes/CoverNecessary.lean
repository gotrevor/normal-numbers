/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FibWitness

/-!
# What a covering theorem needs: separation on the matching dyadic denominator range

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", fibbinary cover).

`Cover α B m`: every target interval of width `2^-(m+5) = 1/(32·2^m)` holds some `F α + k` with
`F < B` (integer lifts; any labels, no fibbinary condition).

* `separation`: `Cover α B m` forces `|q α - p| ≥ 1/(4B)` for every `2^m ≤ q < 2^(m+1)` and
  integer `p`.  If not, every `F α` lies within `1/(4q)` of `(1/q) ℤ`, and the target interval
  starting at `1/(2q)` fits in the central hole.
* `fibCoverAt_cover`: `FibCoverAt n m → Cover (1/√2) (2^n) m`.
* `polynomial_separation`: a budget `B = 2^(C(m+1))` at every scale gives
  `|q α - p| ≥ 1 / (4 (2q)^C)` for all `q ≥ 1`: a uniformly LINEAR bit budget forces a finite
  irrationality exponent.
* `liouville_no_linear`: hence no Liouville-type number (`LiouvilleApprox`: Mathlib's
  `Liouville` without its `x ≠ a/b` clause, so a weaker hypothesis) has a linear bit budget
  (the control).

**NEGATIVE (kernel) for Liouville points; a necessary condition in general.**  Scope: a
superlinear budget may still cover some Liouville points; nothing here says otherwise.  The
fibbinary condition is not used, so this is a property of any label set.
-/

namespace NormalNumbers.SqrtTwoRoutes.CoverNecessary

/-- Covering at resolution `2^-(m+5)` by labels below `B`. -/
def Cover (α : ℝ) (B m : ℕ) : Prop :=
  ∀ y : ℝ, ∃ F : ℕ, F < B ∧ ∃ k : ℤ, y ≤ F * α + k ∧ F * α + k ≤ y + 1 / 2 ^ (m + 5)

/-- **Separation.** -/
theorem separation {α : ℝ} {B m : ℕ} (hC : Cover α B m) (q : ℕ) (hq1 : 2 ^ m ≤ q)
    (hq2 : q < 2 ^ (m + 1)) (p : ℤ) : 1 / (4 * (B : ℝ)) ≤ |q * α - p| := by
  have hqpos : (0 : ℝ) < q := by
    have : 0 < q := lt_of_lt_of_le (by positivity) hq1
    exact_mod_cast this
  obtain ⟨F, hFB, k, h1, h2⟩ := hC (1 / (2 * q))
  have hBpos : (0 : ℝ) < B := by
    have : 0 < B := lt_of_le_of_lt (Nat.zero_le _) hFB
    exact_mod_cast this
  by_contra hlt
  push Not at hlt
  set ε := (q : ℝ) * α - p with hε
  have hFle : (F : ℝ) + 1 ≤ B := by exact_mod_cast hFB
  have hF0 : (0 : ℝ) ≤ F := by positivity
  -- `|F ε| < 1/4`
  have hFε : |(F : ℝ) * ε| < 1 / 4 := by
    rw [abs_mul, abs_of_nonneg hF0]
    have : (F : ℝ) * |ε| ≤ B * |ε| := by
      apply mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    have : (B : ℝ) * |ε| < B * (1 / (4 * B)) := by
      apply mul_lt_mul_of_pos_left hlt hBpos
    have : (B : ℝ) * (1 / (4 * B)) = 1 / 4 := by field_simp
    linarith
  -- the integer `n = F p + k q`
  set n : ℤ := F * p + k * q with hn
  have hnq : (n : ℝ) = q * (F * α + k) - F * ε := by
    rw [hn, hε]; push_cast; ring
  -- `q (F α + k) ∈ [1/2, 1/2 + 1/16]`
  have hlo : 1 / 2 ≤ (q : ℝ) * (F * α + k) := by
    have := mul_le_mul_of_nonneg_left h1 hqpos.le
    rwa [show (q : ℝ) * (1 / (2 * q)) = 1 / 2 by field_simp] at this
  have hhi : (q : ℝ) * (F * α + k) ≤ 1 / 2 + 1 / 16 := by
    have := mul_le_mul_of_nonneg_left h2 hqpos.le
    have hq2' : (q : ℝ) < 2 ^ (m + 1) := by exact_mod_cast hq2
    have : (q : ℝ) * (1 / 2 ^ (m + 5)) ≤ 1 / 16 := by
      rw [show (2 : ℝ) ^ (m + 5) = 2 ^ (m + 1) * 16 by ring]
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have e : (q : ℝ) * (1 / (2 * q) + 1 / 2 ^ (m + 5)) =
        1 / 2 + q * (1 / 2 ^ (m + 5)) := by field_simp
    linarith
  rw [abs_lt] at hFε
  have hn1 : (1 / 4 : ℝ) < n := by linarith
  have hn2 : (n : ℝ) < 13 / 16 := by linarith
  have h0 : (0 : ℤ) < n := by exact_mod_cast (by linarith : (0 : ℝ) < n)
  have h1' : (1 : ℝ) ≤ n := by exact_mod_cast h0
  linarith

/-- The fibbinary cover is a cover by labels below `2^n`. -/
theorem fibCoverAt_cover {n m : ℕ} (h : FibWitness.FibCoverAt n m) : Cover (1 / √2) (2 ^ n) m := by
  intro y
  obtain ⟨F, hF, -, k, h1, h2⟩ := h y
  refine ⟨F, hF, k, ?_, ?_⟩
  · rw [mul_one_div]; exact h1
  · rw [mul_one_div]; exact h2

/-- **A linear budget forces a finite irrationality exponent.** -/
theorem polynomial_separation {α : ℝ} {C : ℕ} (hC : ∀ m, Cover α (2 ^ (C * (m + 1))) m)
    (q : ℕ) (hq : 1 ≤ q) (p : ℤ) : 1 / (4 * (2 * (q : ℝ)) ^ C) ≤ |q * α - p| := by
  set m := Nat.log 2 q
  have hq1 : 2 ^ m ≤ q := Nat.pow_log_le_self 2 (by omega)
  have hq2 : q < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) q
  have hs := separation (hC m) q hq1 hq2 p
  have hB : ((2 ^ (C * (m + 1)) : ℕ) : ℝ) ≤ (2 * (q : ℝ)) ^ C := by
    push_cast
    rw [mul_comm C, pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    have : ((2 ^ m : ℕ) : ℝ) ≤ q := by exact_mod_cast hq1
    push_cast at this
    rw [pow_succ]; linarith
  calc 1 / (4 * (2 * (q : ℝ)) ^ C) ≤ 1 / (4 * ((2 ^ (C * (m + 1)) : ℕ) : ℝ)) := by
        apply one_div_le_one_div_of_le (by positivity)
        linarith
    _ ≤ |q * α - p| := hs

/-- Liouville-type approximability (Mathlib's `Liouville` minus the `x ≠ a/b` clause). -/
def LiouvilleApprox (x : ℝ) : Prop :=
  ∀ n : ℕ, ∃ a b : ℤ, 1 < b ∧ |x - a / b| < 1 / (b : ℝ) ^ n

/-- **Control: no Liouville-type number has a linear bit budget.** -/
theorem liouville_no_linear {α : ℝ} (hα : LiouvilleApprox α) :
    ¬ ∃ C : ℕ, ∀ m, Cover α (2 ^ (C * (m + 1))) m := by
  rintro ⟨C, hC⟩
  obtain ⟨a, b, hb1, hlt⟩ := hα (2 * C + 3)
  have hb2 : (2 : ℤ) ≤ b := hb1
  obtain ⟨q, rfl⟩ : ∃ q : ℕ, b = q := ⟨b.toNat, by omega⟩
  have hq2 : 2 ≤ q := by exact_mod_cast hb2
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq2
  have hqpos : (0 : ℝ) < q := by linarith
  have hs := polynomial_separation hC q (by omega) a
  -- `|q α - a| = q |α - a/q| < q^(1 - (2C+3))`
  have h1 : |(q : ℝ) * α - a| = q * |α - a / q| := by
    rw [← abs_of_pos hqpos, ← abs_mul, abs_of_pos hqpos]
    congr 1; field_simp
  push_cast at hlt
  have h2 : |(q : ℝ) * α - a| < q * (1 / (q : ℝ) ^ (2 * C + 3)) := by
    rw [h1]; exact mul_lt_mul_of_pos_left hlt hqpos
  -- `q / q^(2C+3) ≤ 1 / (4 (2q)^C)`
  have h3 : (q : ℝ) * (1 / (q : ℝ) ^ (2 * C + 3)) ≤ 1 / (4 * (2 * (q : ℝ)) ^ C) := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have e1 : (q : ℝ) ^ (2 * C + 3) = q ^ C * q ^ C * q * q * q := by ring
    have e2 : (2 * (q : ℝ)) ^ C = 2 ^ C * q ^ C := mul_pow _ _ _
    rw [e1, e2]
    have h2C : (2 : ℝ) ^ C ≤ (q : ℝ) ^ C := pow_le_pow_left₀ (by norm_num) hqr C
    have hqC : (0 : ℝ) < (q : ℝ) ^ C := by positivity
    have : (4 : ℝ) ≤ q * q := by nlinarith
    calc (q : ℝ) * (4 * (2 ^ C * q ^ C)) ≤ q * (q * q * (q ^ C * q ^ C)) := by
          apply mul_le_mul_of_nonneg_left _ hqpos.le
          have := mul_le_mul this (mul_le_mul_of_nonneg_right h2C hqC.le) (by positivity)
            (by positivity)
          linarith
      _ = (q : ℝ) ^ C * q ^ C * q * q * q := by ring
  linarith

end NormalNumbers.SqrtTwoRoutes.CoverNecessary
