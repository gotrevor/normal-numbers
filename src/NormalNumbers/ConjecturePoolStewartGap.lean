/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Architect
import NormalNumbers.ConjecturePoolOneDigitRows
import NormalNumbers.ConjecturePoolWeakestRung

/-!
# The floor of the word-decay ladder against the published state of the art (reflection lap 10)

The word-decay lane descended from `SiteWordDecay` through
`MiddleZeroRunsD`, `NoRunLimit ⇔ OneDigitDensity ⇔ OneDigitRowShare` to `OneDigitIO` (infinitely
many `n` with `≥ c·n` ternary digits `1` in `2^n`).  This file calibrates that floor against the
literature, so that the lane's "wall" verdict rests on a published bound rather than on "no
mechanism found by us".

* `ternaryNonzero n`: the number of nonzero ternary digits of `2^n` (positions
  `0, …, Nat.log 3 (2^n)`); `ternaryNonzero_eq_digits_small` checks it against Mathlib's
  `Nat.digits` for `n < 64`, and `ternaryNonzero_eight` is Erdős's `2^8 = 3^5 + 3^2 + 3 + 1`.
* `TernaryNonzeroLinearIO` (open node): for some `c > 0`, infinitely many `n` have
  `≥ c·n` nonzero ternary digits in `2^n`.
* **`ternaryNonzeroLinearIO_of_oneDigitIO`**: the weakest rung implies it; hence also
  `ternaryNonzeroLinearIO_of_noRunLimit` and **`ternaryNonzeroLinearIO_of_normal`**: normality of
  `C₃ = concatenation 2 3` in base 3 implies `TernaryNonzeroLinearIO`.
* `Literature.StewartTernaryNonzero` (cited hypothesis): Stewart's 1980 lower bound
  `log n / (log log n + C) − 3`, the best published bound for every `n`.
  `stewartShape_sublinear`: that bound is `o(n)`, so it does not reach `TernaryNonzeroLinearIO`.

**Reading.**  Every rung of the lane, and normality of `C₃` itself, implies a linear count of
nonzero ternary digits of `2^n` for infinitely many `n`.  The published per-row bound
(Stewart, through Baker's method, for all `n`) is of order `log n / log log n`.  Prior-work check
(web, 2026-12-05, laps 9 and 10): no linear bound, even for infinitely many `n`, was found; papers
from 2012 and 2016 (Altman–Zelinsky arXiv:1207.4841, Radcliffe arXiv:1605.02839) still quote Stewart
as the state of the art.  This is an unsuccessful search, not a proof that the problem is open.

**Known-false sibling (difficulty check).**  In base `4` the powers of `2` have one nonzero digit,
so any mechanism for `TernaryNonzeroLinearIO` must use that `2` and `3` are multiplicatively
independent; Stewart's bound is exactly such a mechanism, at logarithmic strength.
-/

namespace NormalNumbers.ConjecturePoolDigits

open Filter

/-- The number of nonzero ternary digits of `2^n`: positions `i ≤ Nat.log 3 (2^n)` with
`⌊2^n / 3^i⌋ mod 3 ≠ 0`. -/
def ternaryNonzero (n : ℕ) : ℕ :=
  ((Finset.range (Nat.log 3 (2^n) + 1)).filter fun i => (2^n / 3^i) % 3 ≠ 0).card

/-- Faithfulness anchor: `ternaryNonzero` agrees with Mathlib's `Nat.digits` for `n < 64`. -/
theorem ternaryNonzero_eq_digits_small :
    ∀ n < 64, ternaryNonzero n = ((Nat.digits 3 (2^n)).filter (· ≠ 0)).length := by
  native_decide

/-- `2^8 = 256 = 3^5 + 3^2 + 3 + 1` (Erdős's example): four nonzero ternary digits. -/
theorem ternaryNonzero_eight : ternaryNonzero 8 = 4 := by native_decide

/-- Every digit `1` of `2^n` counted by `rowOnes` is a nonzero digit. -/
theorem card_rowOnes_le_ternaryNonzero (n : ℕ) : (rowOnes n).card ≤ ternaryNonzero n := by
  classical
  unfold ternaryNonzero
  refine Finset.card_le_card_of_injOn (fun j => j - 1) ?_ ?_
  · intro j hj
    obtain ⟨h1, -, h3, hlo, hhi⟩ := mem_rowOnes.1 (Finset.mem_coe.1 hj)
    rw [one_mul] at hlo hhi
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    simp only [Nat.add_sub_cancel, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · have := Nat.le_log_of_pow_le (by norm_num) h3
      omega
    · have hpow : 3^(i+1) = 3^i * 3 := pow_succ 3 i
      set m := 2^n % 3^(i+1) with hm
      have hdig : 2^n / 3^i % 3 = m / 3^i := by
        rw [hm, hpow, Nat.mod_mul_right_div_self]
      have hlo' : 1 * 3^i ≤ m := by rw [hpow] at hlo; nlinarith
      have hhi' : m < (1 + 1) * 3^i := by rw [hpow] at hhi; nlinarith
      rw [hdig, Nat.div_eq_of_lt_le hlo' hhi']
      norm_num
  · intro a ha b hb hab
    have ha1 := (mem_rowOnes.1 (Finset.mem_coe.1 ha)).1
    have hb1 := (mem_rowOnes.1 (Finset.mem_coe.1 hb)).1
    simp only at hab
    omega

/-- **Open node.**  For some `c > 0`, infinitely many `n` have at least `c·n` nonzero ternary
digits in `2^n` (the count is not `o(n)`).

Believed true (random model: `2/3` of the `≈ n log₃ 2` digits).  Best published:
Stewart's `log n / (log log n + C) − 3` for every `n` (`Literature.StewartTernaryNonzero`), which
is `o(n)` (`stewartShape_sublinear`).  Mechanism: none known; quantitative Subspace / `S`-unit
counts give only `(log n)^θ`-type counts.  Implied by every rung of the word-decay lane
(`ternaryNonzeroLinearIO_of_oneDigitIO`) and by normality of `C₃`
(`ternaryNonzeroLinearIO_of_normal`). -/
def TernaryNonzeroLinearIO : Prop :=
  ∃ c : ℚ, 0 < c ∧ ∃ᶠ n in atTop, c * n ≤ ternaryNonzero n

/-- The weakest rung of the ladder implies the linear nonzero-digit node. -/
@[blueprint (title := "Infinitely many rows with linearly many digits 1 give linearly many nonzero ternary digits of 2^n infinitely often")]
theorem ternaryNonzeroLinearIO_of_oneDigitIO (h : OneDigitIO) : TernaryNonzeroLinearIO := by
  obtain ⟨c, hc, hfreq⟩ := h
  exact ⟨c, hc, hfreq.mono fun n hn =>
    hn.trans (by exact_mod_cast card_rowOnes_le_ternaryNonzero n)⟩

theorem ternaryNonzeroLinearIO_of_noRunLimit (h : NoRunLimit) : TernaryNonzeroLinearIO :=
  ternaryNonzeroLinearIO_of_oneDigitIO
    (oneDigitIO_of_oneDigitDensity (noRunLimit_iff_oneDigitDensity.1 h))

/-- **Normality of `C₃` implies linearly many nonzero ternary digits of `2^n`, infinitely often.**
So a proof of normality of `C₃` (or of any rung of the word-decay ladder) would improve the
published per-row bound (Stewart, `≍ log n / log log n`) to a linear one along a subsequence. -/
@[blueprint (title := "Normality of the concatenated powers of 2 in base 3 implies linearly many nonzero ternary digits of 2^n infinitely often")]
theorem ternaryNonzeroLinearIO_of_normal (h : IsNormal 3 (concatenation 2 3)) :
    TernaryNonzeroLinearIO :=
  ternaryNonzeroLinearIO_of_noRunLimit (noRunLimit_of_normal h)

/-- **Stewart's lower bound (literature hypothesis).**  C. L. Stewart, "On the representation of
an integer in two different bases", J. reine angew. Math. 319 (1980), 63–72: for multiplicatively
independent bases, the numbers of nonzero digits of `m` in the two bases sum to
`> log log m / (log log log m + C) − 1` for `m > 25`, with `C` effectively computable.  At `m = 2^n`
(one nonzero binary digit) this is the shape below; transcribed from Radcliffe,
arXiv:1605.02839, who states `n₃(2^n) > log n / (log log n + c) − 3` for `n ≥ 25`.  SECONDARY: the
primary source was not read.  Faithful-or-weaker if the quoted form is right: the constant is
existential and the threshold eventual.  Recorded as the state of the art, not used as an input. -/
def Literature.StewartTernaryNonzero : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    Real.log n / (Real.log (Real.log n) + C) - 3 < (ternaryNonzero n : ℝ)

/-- **The published bound is sublinear.**  For every `C > 0` and `c > 0`, eventually
`log n / (log log n + C) − 3 < c·n`; so `Literature.StewartTernaryNonzero` does not reach
`TernaryNonzeroLinearIO`. -/
theorem stewartShape_sublinear {C c : ℝ} (hC : 0 < C) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, Real.log n / (Real.log (Real.log n) + C) - 3 < c * n := by
  have hlo := (Real.isLittleO_log_id_atTop.comp_tendsto
    tendsto_natCast_atTop_atTop).def (show 0 < c * C / 2 by positivity)
  filter_upwards [hlo, eventually_ge_atTop 3] with n hn h3
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast h3
  have hlog1 : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hll : 0 ≤ Real.log (Real.log n) := Real.log_nonneg hlog1
  have hnorm : Real.log n ≤ c * C / 2 * n := by
    simpa [Function.comp, Real.norm_eq_abs, abs_of_nonneg (by linarith : (0:ℝ) ≤ Real.log n),
      abs_of_nonneg (by linarith : (0:ℝ) ≤ n)] using hn
  have hden : C ≤ Real.log (Real.log n) + C := by linarith
  have hdiv : Real.log n / (Real.log (Real.log n) + C) ≤ Real.log n / C :=
    div_le_div_of_nonneg_left (by linarith) hC hden
  have hdivC : Real.log n / C ≤ c / 2 * n := by
    rw [div_le_iff₀ hC]; nlinarith
  nlinarith

end NormalNumbers.ConjecturePoolDigits
