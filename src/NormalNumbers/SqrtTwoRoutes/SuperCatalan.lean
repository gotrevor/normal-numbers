/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Architect
import Mathlib.Tactic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Choose.Central
import NormalNumbers.PadicValNatBridge

/-!
# The super-Catalan bracket for `8ᵏ√2` and its column obstruction

Read `../../../MAZE.md` and `docs/sqrt-two-routes/super-catalan.md`.

The bracket: with super-Catalan numbers
`S(k,j) = (2k)!(2j)!/(k! j! (k+j)!)`, the integer-shifted tail of `8ᵏ√2 = ∑ B(l) 8^(k−l)` is

  `2 ∑_{j<J} (−1/4)ʲ S(k,j)`  up to a signed remainder of size `< 2 S(k,J)/4ᴶ`.

Recorded here:
* `superCatalanR_succ`, `superCatalanR_diag` — the column ratio and the diagonal.
* `column_lower_bound` (kernel) — for `J ≤ k`, `2 S(k,J)/4ᴶ ≥ 2^(k−J)/k`.  So the bracket cannot
  resolve even two bits until `J > k − log₂ k + 3`: essentially **all** `k` columns are needed.
* `two_adic_valuation` (kernel) — `v₂((2k)!(2j)!) = v₂(k! j! (k+j)!) + s₂(k+j)` (Kummer–Legendre).
* `integral_column_bound` (kernel) — if column `j` is an integer then `2j ≤ s₂(k+j) + 1`; so at
  most `O(log k)` columns are integral, and every later column is a genuine dyadic fraction.
* `superCatalan_bracket` (admitted) and `vonSzily_completion` (admitted) — the
  completed array is the one-sided binomial expansion `√2 (B(k) + 2 ∑_{m≥1} C(2k,k+m) T^(2m))`,
  `T = √2 − 1`, of `8ᵏ√2 = √2 (T + T⁻¹)^(2k)`: `√2` reappears.
-/

namespace NormalNumbers.SqrtTwoRoutes.SuperCatalan

open Nat

/-- The super-Catalan number as a real quotient (its integrality is classical, Gessel). -/
noncomputable def superCatalanR (k j : ℕ) : ℝ :=
  ((2 * k)! * (2 * j)! : ℝ) / ((k)! * (j)! * (k + j)!)

lemma superCatalanR_pos (k j : ℕ) : 0 < superCatalanR k j := by
  unfold superCatalanR; positivity

/-- Column ratio: `S(k,j+1)·(k+j+1) = S(k,j)·2(2j+1)`. -/
theorem superCatalanR_succ (k j : ℕ) :
    superCatalanR k (j + 1) * (k + j + 1) = superCatalanR k j * (2 * (2 * j + 1)) := by
  unfold superCatalanR
  rw [show 2 * (j + 1) = (2 * j + 1) + 1 by ring, show k + (j + 1) = (k + j) + 1 by ring]
  rw [Nat.factorial_succ (2 * j + 1), Nat.factorial_succ (2 * j), Nat.factorial_succ j,
    Nat.factorial_succ (k + j)]
  push_cast
  field_simp
  ring

/-- Diagonal: `S(k,k) = C(2k,k)`. -/
theorem superCatalanR_diag (k : ℕ) : superCatalanR k k = centralBinom k := by
  have hd : k ! * k ! ∣ (2 * k)! := by
    simpa [show 2 * k - k = k by omega] using
      Nat.factorial_mul_factorial_dvd_factorial (show k ≤ 2 * k by omega)
  unfold superCatalanR
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.choose_eq_factorial_div_factorial (by omega),
    show 2 * k - k = k by omega, show k + k = 2 * k by ring,
    Nat.cast_div hd (by positivity)]
  push_cast
  field_simp

/-- One column step down at least doubles `2 S(k,j)/4ʲ` while `j < k`. -/
lemma column_step (k j : ℕ) (hj : j < k) :
    2 * (2 * superCatalanR k (j + 1) / 4 ^ (j + 1)) ≤ 2 * superCatalanR k j / 4 ^ j := by
  have hs := superCatalanR_succ k j
  have hpos := superCatalanR_pos k j
  have hk : (2 * j + 1 : ℝ) ≤ k + j + 1 := by
    have : (j : ℝ) + 1 ≤ k := by exact_mod_cast hj
    linarith
  have hle : superCatalanR k (j + 1) ≤ 2 * superCatalanR k j := by
    have hkj : (0 : ℝ) < k + j + 1 := by positivity
    have : superCatalanR k (j + 1) * (k + j + 1) ≤ 2 * superCatalanR k j * (k + j + 1) := by
      rw [hs]; nlinarith
    exact le_of_mul_le_mul_right this hkj
  calc 2 * (2 * superCatalanR k (j + 1) / 4 ^ (j + 1)) = superCatalanR k (j + 1) / 4 ^ j := by
        rw [pow_succ]; field_simp; ring
    _ ≤ 2 * superCatalanR k j / 4 ^ j := by gcongr

/-- **Column lower bound (kernel).**  For `1 ≤ k` and `J ≤ k`, the signed remainder bound of
the bracket truncated at `J` is at least `2^(k−J)/k`.  Hence resolving a two-bit cell (bound
`< 1/8`) needs `J > k − log₂ k + 3`. -/
@[blueprint (title := "The super-Catalan bracket needs almost all k columns to resolve a cell")]
theorem column_lower_bound (k J : ℕ) (hk : 1 ≤ k) (hJ : J ≤ k) :
    (2 : ℝ) ^ (k - J) / k ≤ 2 * superCatalanR k J / 4 ^ J := by
  -- diagonal value: 2 B(k)/4^k ≥ 1/k from 4^k ≤ 2k·B(k)
  have hdiag : (1 : ℝ) / k ≤ 2 * superCatalanR k k / 4 ^ k := by
    rw [superCatalanR_diag]
    have h := Nat.four_pow_le_two_mul_self_mul_centralBinom k (by omega)
    have h' : ((4 ^ k : ℕ) : ℝ) ≤ ((2 * k * centralBinom k : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h'
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    rw [div_le_div_iff₀ hk' (by positivity)]
    nlinarith
  have hdbl : ∀ d, d ≤ k → (2 : ℝ) ^ d * (2 * superCatalanR k k / 4 ^ k) ≤
      2 * superCatalanR k (k - d) / 4 ^ (k - d) := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have h1 := ih (by omega)
      have h2 := column_step k (k - (d + 1)) (by omega)
      rw [show k - (d + 1) + 1 = k - d by omega] at h2
      rw [pow_succ]
      nlinarith
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h := hdbl (k - J) (by omega)
  rw [show k - (k - J) = J by omega] at h
  calc (2 : ℝ) ^ (k - J) / k = 2 ^ (k - J) * (1 / k) := by ring
    _ ≤ 2 ^ (k - J) * (2 * superCatalanR k k / 4 ^ k) :=
        mul_le_mul_of_nonneg_left hdiag (by positivity)
    _ ≤ _ := h

/-- **2-adic valuation (Kummer–Legendre).**  `v₂((2k)!(2j)!) = v₂(k! j! (k+j)!) + s₂(k+j)`. -/
theorem two_adic_valuation (k j : ℕ) :
    padicValNat 2 ((2 * k)! * (2 * j)!) =
      padicValNat 2 ((k)! * (j)! * (k + j)!) + (Nat.digits 2 (k + j)).sum := by
  have hfact : ∀ n, padicValNat 2 (n !) = n - (Nat.digits 2 n).sum := by
    intro n
    have := sub_one_mul_padicValNat_factorial (p := 2) n
    simpa using this
  have hdbl : ∀ n, (Nat.digits 2 (2 * n)).sum = (Nat.digits 2 n).sum := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [Nat.digits_def' (by norm_num) (by omega)]
      simp [Nat.mul_mod_right, Nat.mul_div_cancel_left n (by norm_num : 0 < 2)]
  rw [padicValNat.mul (by positivity) (by positivity), padicValNat.mul (by positivity) (by positivity),
    padicValNat.mul (by positivity) (by positivity), hfact, hfact, hfact, hfact, hfact, hdbl, hdbl]
  have h1 := Nat.digit_sum_le 2 k
  have h2 := Nat.digit_sum_le 2 j
  have h3 := Nat.digit_sum_le 2 (k + j)
  omega

/-- **Integral columns are few (kernel modulo `two_adic_valuation`).**  If `4ʲ` divides
`2·(2k)!(2j)!/(k! j! (k+j)!)`, i.e. column `j` is an integer, then `2j ≤ s₂(k+j) + 1`. -/
theorem integral_column_bound (k j : ℕ)
    (h : 4 ^ j * ((k)! * (j)! * (k + j)!) ∣ 2 * ((2 * k)! * (2 * j)!)) :
    2 * j ≤ (Nat.digits 2 (k + j)).sum + 1 := by
  have hD : (k)! * (j)! * (k + j)! ≠ 0 := by positivity
  have hN : 2 * ((2 * k)! * (2 * j)!) ≠ 0 := by positivity
  have hval : padicValNat 2 (4 ^ j * ((k)! * (j)! * (k + j)!)) ≤
      padicValNat 2 (2 * ((2 * k)! * (2 * j)!)) := by
    have hpow := pow_padicValNat_dvd (p := 2) (n := 4 ^ j * ((k)! * (j)! * (k + j)!))
    exact (padicValNat_dvd_iff_le (p := 2) hN).mp (hpow.trans h)
  have h4 : padicValNat 2 (4 ^ j) = 2 * j := by
    rw [show (4 : ℕ) ^ j = 2 ^ (2 * j) by rw [pow_mul]; norm_num, padicValNat.prime_pow]
  rw [padicValNat.mul (a := 4 ^ j) (by positivity) hD, h4,
    padicValNat.mul (a := 2) (b := (2 * k)! * (2 * j)!) (by norm_num) (by positivity),
    two_adic_valuation, padicValNat.self (by norm_num)] at hval
  omega

/-- **The bracket (admitted).**  Derivation by the arcsine-moment expansion
(2026-11-23).  Evidence: `experiments/super_catalan_sqrt2.py` checks it exactly at `J = k` for all
`1 ≤ k ≤ 120` and reproduces the certificates at `k = 32, 64` (`11`) and `k = 128` (`00`). -/
theorem superCatalan_bracket (k J : ℕ) (hk : 1 ≤ k) :
    ∃ z : ℤ, |(8 : ℝ) ^ k * √2 - z - 2 * ∑ j ∈ Finset.range J, (-1 / 4 : ℝ) ^ j * superCatalanR k j|
      ≤ 2 * superCatalanR k J / 4 ^ J := by
  sorry

/-- **von Szily completion (admitted).**  With `T = √2 − 1`, the integer-shifted tail
`8ᵏ√2 − ∑_{l<k} C(2l,l) 8^(k−l)` equals `√2 (C(2k,k) + 2 ∑_{m=1}^{k} C(2k,k+m) T^(2m))`, the
one-sided expansion of `8ᵏ√2 = √2 (T + T⁻¹)^(2k)`.  Evidence: residual `< 10⁻³¹¹` for
`k = 5, 17, 40, 100`; von Szily's identity checked for `a, b < 8`. -/
theorem vonSzily_completion (k : ℕ) :
    (8 : ℝ) ^ k * √2 - ∑ l ∈ Finset.range k, (centralBinom l : ℝ) * 8 ^ (k - l) =
      √2 * (centralBinom k + 2 * ∑ m ∈ Finset.Icc 1 k,
        (Nat.choose (2 * k) (k + m) : ℝ) * (√2 - 1) ^ (2 * m)) := by
  sorry

/-- **Reopen node for the Maze wall** (stated 2026-11-23, open).  A supply of cells where the
bracket certifies the bit pair `11` after the `3k`-th binary place of `√2`.  The bracket sum lands
in `[3/4, 1)` mod 1 with the error margin `2·S(k,J)/4^J` on both sides.  The recorded barrier is
that the 2-adic column structure controls only `O(log k)` of the roughly `k` columns.  A proof of
this node needs a mechanism that controls the non-integral columns collectively. -/
def SuperCatalanCellSupply : Prop :=
  ∀ K : ℕ, ∃ k, K ≤ k ∧ ∃ J, J ≤ k ∧ ∃ z : ℤ,
    3 / 4 + 2 * superCatalanR k J / 4 ^ J ≤
        2 * ∑ j ∈ Finset.range J, (-1 / 4 : ℝ) ^ j * superCatalanR k j - z ∧
      2 * ∑ j ∈ Finset.range J, (-1 / 4 : ℝ) ^ j * superCatalanR k j - z +
        2 * superCatalanR k J / 4 ^ J < 1

end NormalNumbers.SqrtTwoRoutes.SuperCatalan
