/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RigidTwoAdic

/-!
# Two consecutive exact brackets on the five-stage path force a large power of two into `a`

Read `RigidTwoAdic.lean`.  Model: `experiments/menu_upper/exact_cascade.py`,
`chain_lp.py --exact`.

Along nested approximants with fixed connecting integers `g` and `R = 2^r`, the second-order
bracket is `T_{k+1} = R_k S_k + a(R_{k+1} g_k² + 2 g_k g_{k+1})` with `S_k` an integer.  When both
dwells exceed `log₂ H`, `T_{k+1}` is either large or exactly `2 a g_k g_{k+1}` (the exact case).

* `Np`: the numerator `N'(r₃, r₄)` of the double-exact identity, with the path's `g₂, g₃, g₄`.
* **`identity`**: two consecutive exact cases (division-free) give `R₂ R₃² g₄ T₁ = a N'`.
* **`split`**: `N' = 2^k · (odd)` with `k ≤ r₃ + 6`, in every dwell order.
* **`double_exact`**, **`exact_pair`**: hence `2^(r₂ + r₃ − 6) ∣ a`, so two consecutive exact
  brackets need `r₂ + r₃ ≤ log₂ |a| + 6`.
* `sharp`: the `6` is attained at `(r₃, r₄) = (3, 4)`.

**Weight.**  An integer lemma toward a rigid five-stage bound; fixed entry/bridge choices only.
In the log-unit chain model it lowers the five-block optimum from `15` to `14`.  No height
coefficient is claimed.
-/

namespace NormalNumbers.SqrtTwoRoutes.RigidDoubleExact

/-- The connecting integers of stages `2, 3, 4` of the fixed-entry `{43, 55, 67}` path. -/
def g2 : ℤ := -8025
def g3 : ℤ := -17475
def g4 : ℤ := -1527075

/-- The numerator of the double-exact identity `R₂ R₃² g₄ T₁ = a N'`. -/
def Np (r3 r4 : ℕ) : ℤ :=
  -(2 ^ r3) ^ 2 * g2 ^ 2 * g4 + 2 * 2 ^ r3 * 2 ^ r4 * g2 * g3 ^ 2 + 2 * 2 ^ r3 * g2 * g3 * g4 +
    2 ^ r4 * g3 ^ 3

theorem odd_of {X c : ℤ} (hc : Odd c) : Odd (2 * X + c) := Even.add_odd (even_two_mul X) hc

/-- **`N' = 2^k · (odd)` with `k ≤ r₃ + 6`**, in every dwell order. -/
theorem split (r3 r4 : ℕ) : ∃ k B, Np r3 r4 = 2 ^ k * B ∧ Odd B ∧ k ≤ r3 + 6 := by
  rcases lt_trichotomy r4 r3 with h | h | h
  · -- r4 < r3
    obtain ⟨j, rfl⟩ : ∃ j, r3 = r4 + 1 + j := ⟨r3 - r4 - 1, by omega⟩
    refine ⟨r4, 2 * (-2 ^ (r4 + 1 + 2 * j) * g2 ^ 2 * g4 + 2 ^ (r4 + 1 + j) * g2 * g3 ^ 2 +
      2 ^ (1 + j) * g2 * g3 * g4) + g3 ^ 3, ?_, odd_of (by decide), by omega⟩
    unfold Np; ring
  · subst h
    rcases Nat.eq_zero_or_pos r4 with h0 | h0
    · subst h0; exact ⟨2, -85049396296875, by norm_num [Np, g2, g3, g4], by decide, by omega⟩
    obtain ⟨i, rfl⟩ : ∃ i, r4 = i + 1 := ⟨r4 - 1, by omega⟩
    refine ⟨i + 1, 2 * (-2 ^ i * g2 ^ 2 * g4 + 2 ^ (i + 1) * g2 * g3 ^ 2 + g2 * g3 * g4) +
      g3 ^ 3, ?_, odd_of (by decide), by omega⟩
    unfold Np; ring
  · obtain ⟨j, rfl⟩ : ∃ j, r4 = r3 + 1 + j := ⟨r4 - r3 - 1, by omega⟩
    rcases j with _ | j
    · -- r4 = r3 + 1
      rcases (show r3 ≤ 3 ∨ 4 ≤ r3 by omega) with hs | hs
      · interval_cases r3
        · exact ⟨0, -350435303015625, by norm_num [Np, g2, g3, g4], by decide, by omega⟩
        · exact ⟨2, -130946638078125, by norm_num [Np, g2, g3, g4], by decide, by omega⟩
        · exact ⟨4, -21202305609375, by norm_num [Np, g2, g3, g4], by decide, by omega⟩
        · exact ⟨9, 4208732578125, by norm_num [Np, g2, g3, g4], by decide, by omega⟩
      · obtain ⟨i, rfl⟩ : ∃ i, r3 = i + 4 := ⟨r3 - 4, by omega⟩
        refine ⟨i + 7, 2 * (-2 ^ i * g2 ^ 2 * g4 + 2 ^ (i + 2) * g2 * g3 ^ 2) +
          g3 * 3140038125, ?_, odd_of (by decide), by omega⟩
        unfold Np; simp only [g2, g3, g4]; ring
    · -- r4 = r3 + 2 + j
      rcases (show r3 = 0 ∨ r3 = 1 ∨ 2 ≤ r3 by omega) with hs | hs | hs
      · subst hs
        refine ⟨0, 2 * (2 ^ (1 + j + 1) * g2 * g3 ^ 2 + g2 * g3 * g4 + 2 ^ (j + 1) * g3 ^ 3) +
          -g2 ^ 2 * g4, ?_, odd_of (by decide), by omega⟩
        unfold Np; ring
      · subst hs
        rcases j with _ | j
        · exact ⟨4, -36521408671875, by norm_num [Np, g2, g3, g4], by decide, by omega⟩
        · refine ⟨3, 2 * (2 ^ (j + 2) * g2 * g3 ^ 2 + 2 ^ j * g3 ^ 3) + g2 * g4 * (-4725),
            ?_, odd_of (by decide), by omega⟩
          unfold Np; simp only [g2, g3, g4]; ring
      · obtain ⟨i, rfl⟩ : ∃ i, r3 = i + 2 := ⟨r3 - 2, by omega⟩
        refine ⟨i + 3, 2 * (-2 ^ i * g2 ^ 2 * g4 + 2 ^ (i + 3 + j) * g2 * g3 ^ 2 +
          2 ^ j * g3 ^ 3) + g2 * g3 * g4, ?_, odd_of (by decide), by omega⟩
        unfold Np; ring

/-- **Double exact ⇒ `2^(r₂ + r₃ − 6) ∣ a`**: integrality of `T₁` in `R₂ R₃² g₄ T₁ = a N'`. -/
theorem double_exact {a T1 : ℤ} {r2 r3 r4 : ℕ}
    (h : 2 ^ r2 * (2 ^ r3) ^ 2 * g4 * T1 = a * Np r3 r4) : (2 : ℤ) ^ (r2 + r3 - 6) ∣ a := by
  by_cases small : r2 + r3 ≤ 6
  · rw [show r2 + r3 - 6 = 0 by omega, pow_zero]; exact one_dvd a
  obtain ⟨k, B, hN, hB, hk⟩ := split r3 r4
  rw [hN] at h
  have cop : IsCoprime ((2 : ℤ) ^ (r2 + r3 - 6)) B := by
    apply IsCoprime.pow_left
    obtain ⟨m, hm⟩ := hB
    exact ⟨-m, 1, by rw [hm]; ring⟩
  apply cop.dvd_of_dvd_mul_right
  -- 2^(r2 + 2 r3) ∣ 2^k (a B), and k ≤ r3 + 6
  have big : (2 : ℤ) ^ k * 2 ^ (r2 + r3 - 6) ∣ 2 ^ k * (a * B) := by
    have e : (2 : ℤ) ^ r2 * (2 ^ r3) ^ 2 = 2 ^ k * 2 ^ (r2 + r3 - 6) * 2 ^ (r2 + 2 * r3 - k -
        (r2 + r3 - 6)) := by
      rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]; congr 1; omega
    refine ⟨2 ^ (r2 + 2 * r3 - k - (r2 + r3 - 6)) * g4 * T1, ?_⟩
    calc (2 : ℤ) ^ k * (a * B) = a * (2 ^ k * B) := by ring
      _ = 2 ^ r2 * (2 ^ r3) ^ 2 * g4 * T1 := h.symm
      _ = _ := by rw [e]; ring
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ two_ne_zero)).mp big

/-- **The double-exact identity.**  With `T₂ = 2 a g₂ g₃` and `Dv₂ = R₂ Dv₁ + 2 a g₂` (the exact
case at the first bracket and the derivative recurrence), the two exact-case equations, cleared of
denominators, give `R₂ R₃² g₄ T₁ = a N'`. -/
theorem identity {a T1 Dv1 : ℤ} (r2 r3 r4 : ℕ)
    (ex1 : 2 ^ r2 * (2 ^ r3 * T1 + g3 * Dv1) + a * g2 ^ 2 * 2 ^ r3 = 0)
    (ex2 : 2 ^ r3 * (2 ^ r4 * (2 * a * g2 * g3) + g4 * (2 ^ r2 * Dv1 + 2 * a * g2)) +
      a * g3 ^ 2 * 2 ^ r4 = 0) :
    2 ^ r2 * (2 ^ r3) ^ 2 * g4 * T1 = a * Np r3 r4 := by
  unfold Np
  linear_combination 2 ^ r3 * g4 * ex1 - g3 * ex2

/-- **Two exact brackets cost `r₂ + r₃ ≤ log₂ |a| + 6`.** -/
theorem exact_pair {a T1 Dv1 : ℤ} {r2 r3 r4 : ℕ}
    (ex1 : 2 ^ r2 * (2 ^ r3 * T1 + g3 * Dv1) + a * g2 ^ 2 * 2 ^ r3 = 0)
    (ex2 : 2 ^ r3 * (2 ^ r4 * (2 * a * g2 * g3) + g4 * (2 ^ r2 * Dv1 + 2 * a * g2)) +
      a * g3 ^ 2 * 2 ^ r4 = 0) : (2 : ℤ) ^ (r2 + r3 - 6) ∣ a :=
  double_exact (identity r2 r3 r4 ex1 ex2)

/-- The constant `6` is attained: `N'(3, 4) = 2^9 · (odd)`. -/
theorem sharp : Np 3 4 = 2 ^ 9 * 4208732578125 ∧ Odd (4208732578125 : ℤ) :=
  ⟨by norm_num [Np, g2, g3, g4], by decide⟩

end NormalNumbers.SqrtTwoRoutes.RigidDoubleExact
