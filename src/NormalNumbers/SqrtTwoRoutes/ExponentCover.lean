/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.CoverNecessary
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-!
# With unrestricted labels, a finite irrationality exponent suffices for a linear budget

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", fibbinary cover).

* `cover_of_exponent`: if `|q α - p| ≥ 1/(2^a q^s)` for all `q ≥ 1`, then
  `Cover α (2^((s+1)(m+5) + a + 2)) m`.  Dirichlet gives `1 ≤ q ≤ Q = 2^(m+5)` with
  `0 < ε = |q α - j| ≤ 1/(Q+1)`; the nonnegative multiples `t q`, `t ≤ 1/ε + 1`, step around the
  circle with mesh `ε < 2^-(m+5)` (either orientation), and `1/ε ≤ 2^a Q^s`.
* `linear_iff`: with unrestricted natural labels, a uniformly linear bit budget at every scale
  holds iff `α` has a finite irrationality exponent in this effective form (the converse is
  `CoverNecessary.polynomial_separation`).

**POSITIVE (kernel), elementary; a calibration.**  Scope: ANY natural labels, no fibbinary
condition.  So the `log^2` loss in `FourRun.fibCoverAt_nearlin` comes from the digit
restriction on `F`, not from the arithmetic of `1/√2` (which has exponent `2`, `NormLower`).
-/

namespace NormalNumbers.SqrtTwoRoutes.ExponentCover

open CoverNecessary

theorem cover_mono {α : ℝ} {B B' m : ℕ} (h : Cover α B m) (hB : B ≤ B') : Cover α B' m :=
  fun y => by
    obtain ⟨F, hF, k, h1, h2⟩ := h y
    exact ⟨F, lt_of_lt_of_le hF hB, k, h1, h2⟩

/-- **Finite irrationality exponent gives a linear budget** (unrestricted labels). -/
theorem cover_of_exponent {α : ℝ} {a s : ℕ}
    (hsep : ∀ q : ℕ, 0 < q → ∀ p : ℤ, 1 / (2 ^ a * (q : ℝ) ^ s) ≤ |q * α - p|) (m : ℕ) :
    Cover α (2 ^ ((s + 1) * (m + 5) + a + 2)) m := by
  intro y
  set Q : ℕ := 2 ^ (m + 5) with hQdef
  have hQ0 : 0 < Q := by positivity
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ0
  obtain ⟨j, k, hk0, hkQ, hr⟩ := Real.exists_int_int_abs_mul_sub_le α hQ0
  obtain ⟨q, rfl⟩ : ∃ q : ℕ, k = q := ⟨k.toNat, by omega⟩
  have hq0 : 0 < q := by exact_mod_cast hk0
  have hqQ : q ≤ Q := by exact_mod_cast hkQ
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq0
  have hqQr : (q : ℝ) ≤ Q := by exact_mod_cast hqQ
  set δ : ℝ := (q : ℝ) * α - j with hδ
  have hlo : 1 / (2 ^ a * (q : ℝ) ^ s) ≤ |δ| := by
    exact hsep q hq0 j
  have hpos : 0 < 1 / (2 ^ a * (q : ℝ) ^ s) := by positivity
  have hε0 : 0 < |δ| := lt_of_lt_of_le hpos hlo
  have hw : 1 / ((Q : ℝ) + 1) ≤ 1 / 2 ^ (m + 5) := by
    rw [hQdef]; push_cast
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hεw : |δ| ≤ 1 / 2 ^ (m + 5) := le_trans (by push_cast at hr; exact hr) hw
  -- `1/ε ≤ 2^a Q^s`
  have hinv : 1 / |δ| ≤ 2 ^ a * (Q : ℝ) ^ s := by
    rw [div_le_iff₀ hε0]
    have h1 : 1 ≤ 2 ^ a * (q : ℝ) ^ s * |δ| := by
      rw [div_le_iff₀ (by positivity)] at hlo; linarith
    have h2 : (2 : ℝ) ^ a * (q : ℝ) ^ s ≤ 2 ^ a * (Q : ℝ) ^ s := by gcongr
    nlinarith [abs_nonneg δ]
  set y' := Int.fract y with hy'
  have hy0 : 0 ≤ y' := Int.fract_nonneg y
  have hy1 : y' < 1 := Int.fract_lt_one y
  have hyy : y = ⌊y⌋ + y' := by rw [hy']; exact (Int.floor_add_fract y).symm
  -- a multiplier `t ≤ 1/ε + 1` and the lift
  obtain ⟨t, k', ht, hk1, hk2⟩ : ∃ t : ℕ, ∃ k' : ℤ, (t : ℝ) ≤ 1 / |δ| + 1 ∧
      y ≤ ((t * q : ℕ) : ℝ) * α + k' ∧ ((t * q : ℕ) : ℝ) * α + k' ≤ y + 1 / 2 ^ (m + 5) := by
    have hFα : ∀ t : ℕ, ((t * q : ℕ) : ℝ) * α = t * j + t * δ := by
      intro t; rw [hδ]; push_cast; ring
    rcases lt_or_gt_of_ne (abs_pos.mp hε0) with hneg | hpos'
    · -- `δ < 0`: step backwards from `⌊y⌋ + 1`
      have habs : |δ| = -δ := abs_of_neg hneg
      set t := ⌊(1 - y') / |δ|⌋₊
      have ht1 : (t : ℝ) ≤ (1 - y') / |δ| := Nat.floor_le (by positivity)
      have ht2 : (1 - y') / |δ| < t + 1 := Nat.lt_floor_add_one _
      have e1 : (t : ℝ) * |δ| ≤ 1 - y' := by rwa [le_div_iff₀ hε0] at ht1
      have e2 : 1 - y' < (t + 1) * |δ| := by rwa [div_lt_iff₀ hε0] at ht2
      refine ⟨t, ⌊y⌋ + 1 - t * j, ?_, ?_, ?_⟩
      · calc (t : ℝ) ≤ (1 - y') / |δ| := ht1
          _ ≤ 1 / |δ| := by gcongr; linarith
          _ ≤ 1 / |δ| + 1 := by linarith
      · rw [hFα]; push_cast; rw [habs] at e1; nlinarith
      · rw [hFα]; push_cast; rw [habs] at e2 hεw; nlinarith
    · -- `δ > 0`: step forwards from `⌊y⌋`
      have habs : |δ| = δ := abs_of_pos hpos'
      set t := ⌈y' / |δ|⌉₊
      have ht1 : y' / |δ| ≤ t := Nat.le_ceil _
      have ht2 : (t : ℝ) < y' / |δ| + 1 := Nat.ceil_lt_add_one (by positivity)
      have e1 : y' ≤ t * |δ| := by rwa [div_le_iff₀ hε0] at ht1
      have e2 : (t : ℝ) * |δ| < y' + |δ| := by
        have := (lt_div_iff₀ hε0).mp (by linarith : (t : ℝ) - 1 < y' / |δ|); nlinarith
      refine ⟨t, ⌊y⌋ - t * j, ?_, ?_, ?_⟩
      · have : y' / |δ| ≤ 1 / |δ| := by gcongr
        linarith
      · rw [hFα]; push_cast; rw [habs] at e1; nlinarith
      · rw [hFα]; push_cast; rw [habs] at e2 hεw; nlinarith
  refine ⟨t * q, ?_, k', hk1, hk2⟩
  -- the label bound
  have hF : ((t * q : ℕ) : ℝ) ≤ 2 ^ (a + 1) * (Q : ℝ) ^ (s + 1) := by
    push_cast
    have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ0
    have hts : (t : ℝ) ≤ 2 ^ a * (Q : ℝ) ^ s + 1 := by linarith
    have h1 : (1 : ℝ) ≤ 2 ^ a * (Q : ℝ) ^ s := one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (by norm_num)) (one_le_pow₀ hQ1)
    calc (t : ℝ) * q ≤ (2 ^ a * (Q : ℝ) ^ s + 1) * Q := by gcongr
      _ ≤ (2 ^ a * (Q : ℝ) ^ s + 2 ^ a * (Q : ℝ) ^ s) * Q := by gcongr
      _ = 2 ^ (a + 1) * (Q : ℝ) ^ (s + 1) := by ring
  have hB : 2 ^ (a + 1) * (Q : ℝ) ^ (s + 1) < ((2 ^ ((s + 1) * (m + 5) + a + 2) : ℕ) : ℝ) := by
    rw [hQdef]; push_cast
    rw [← pow_mul, ← pow_add]
    exact pow_lt_pow_right₀ (by norm_num) (by nlinarith)
  exact_mod_cast lt_of_le_of_lt hF hB

/-- **Linear budget iff finite irrationality exponent**, for unrestricted natural labels. -/
theorem linear_iff (α : ℝ) :
    (∃ C : ℕ, ∀ m, Cover α (2 ^ (C * (m + 1))) m) ↔
      ∃ a s : ℕ, ∀ q : ℕ, 0 < q → ∀ p : ℤ, 1 / (2 ^ a * (q : ℝ) ^ s) ≤ |q * α - p| := by
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C + 2, C, fun q hq p => ?_⟩
    have h := polynomial_separation hC q hq p
    have e : (4 : ℝ) * (2 * (q : ℝ)) ^ C = 2 ^ (C + 2) * (q : ℝ) ^ C := by
      rw [mul_pow, pow_add]; ring
    rwa [e] at h
  · rintro ⟨a, s, hsep⟩
    refine ⟨5 * (s + 1) + a + 2, fun m => cover_mono (cover_of_exponent hsep m) ?_⟩
    exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)

end NormalNumbers.SqrtTwoRoutes.ExponentCover
