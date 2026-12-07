/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib

/-!
# The drift lemma without the field, and the `3x + 1` instance

`ConjugateDrift/Basic.lean` proves, for digit systems on `ℤ[√2]`, that a non-repeating orbit has
running average of `log |γ'|` with `liminf ≥ 0`.  The argument never uses the field: it needs a
"size" `a n` that tends to infinity (discreteness plus non-repetition) and grows at most by the
factor `g n` up to a bounded additive error.  `drift_of_tendsto` is that statement about real
sequences.

**Two instances of one lemma.**
* `ℤ[√2]` systems: driver = first real embedding, size = `|second embedding|`
  (`Basic.drift_nonneg`).  Base 2 is the case `g = 2`.
* The `3x + 1` map: driver = the 2-adic digit (parity), size = the real absolute value, factors
  `1/2` and `3/2` (`collatz_drift` below; the classical remark that a divergent orbit needs
  odd-step frequency at least `log 2 / log 3`).

So Borel's conjecture for `√2` in base 2 and the Collatz conjecture sit in one family
"expanding digit map at one place of a ring of integers, size measured at another", separated by
the sign of the typical drift: positive (orbits escape; conjecture: generic digits) or negative
(conjecture: every orbit is eventually periodic).

**Weight.**  A framing with a one-page lemma.  It proves nothing about either conjecture.
-/

namespace NormalNumbers.ConjugateDrift

open Filter Topology Function

/-- **Abstract drift lemma.**  If `a n → ∞` and `a (n + 1) ≤ g n * a n + C` with `g n ≥ m > 0`,
then for every `ε > 0` the running sum of `log (g k)` is eventually at least `-ε n`.

English proof: from some `n₀` on, `a n ≥ X₀ ≥ 1` with
`log (1 + C / (m X₀)) ≤ ε / 2` (take `C ≥ 0` without loss).  Then
`a (n + 1) ≤ g n * a n * (1 + C / (m X₀))`, so
`0 ≤ log (a n) ≤ log (a n₀) + ∑_{n₀ ≤ k < n} log (g k) + (n - n₀) ε / 2`; the first `n₀` terms
are at least `n₀ * min (log m) 0`; absorb the constants into `ε n / 2` for large `n`. -/
theorem drift_of_tendsto (a g : ℕ → ℝ) (C m : ℝ) (hm : 0 < m) (hg : ∀ n, m ≤ g n)
    (hstep : ∀ n, a (n + 1) ≤ g n * a n + C) (htend : Tendsto a atTop atTop) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, -(ε * n) ≤ ∑ k ∈ Finset.range n, Real.log (g k) := by
  intro ε hε
  have hgpos : ∀ n, 0 < g n := fun n => lt_of_lt_of_le hm (hg n)
  have he : 0 < Real.exp (ε / 2) - 1 := by
    have := Real.add_one_lt_exp (show ε / 2 ≠ 0 by positivity); linarith
  set C' := max C 0 with hC'
  have hC0 : 0 ≤ C' := le_max_right _ _
  set X₀ := max 1 (C' / (m * (Real.exp (ε / 2) - 1))) with hX₀
  have hX1 : 1 ≤ X₀ := le_max_left _ _
  have hX : C' / (m * (Real.exp (ε / 2) - 1)) ≤ X₀ := le_max_right _ _
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.1 (htend.eventually_ge_atTop X₀)
  have hstep' : ∀ n ≥ n₀, Real.log (a (n + 1)) ≤
      Real.log (g n) + Real.log (a n) + ε / 2 := by
    intro n hn
    have hyn : X₀ ≤ a n := hn₀ n hn
    have hyn1 : X₀ ≤ a (n + 1) := hn₀ (n + 1) (by omega)
    have hgn := hgpos n
    have hy0 : 0 < a n := by linarith
    have key : a (n + 1) ≤ g n * a n * Real.exp (ε / 2) := by
      have h1 : a (n + 1) ≤ g n * a n + C' := by
        have := hstep n; have : C ≤ C' := le_max_left _ _; linarith
      have h2 : C' ≤ a n * (m * (Real.exp (ε / 2) - 1)) :=
        (div_le_iff₀ (by positivity)).1 (hX.trans hyn)
      have h3 : a n * (m * (Real.exp (ε / 2) - 1)) ≤ a n * (g n * (Real.exp (ε / 2) - 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hg n) he.le) hy0.le
      nlinarith
    calc Real.log (a (n + 1))
        ≤ Real.log (g n * a n * Real.exp (ε / 2)) := Real.log_le_log (by linarith) key
      _ = _ := by
          rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul hgn.ne' hy0.ne',
            Real.log_exp]
  have hind : ∀ d : ℕ, Real.log (a (n₀ + d)) ≤ Real.log (a n₀) +
      ∑ k ∈ Finset.range d, Real.log (g (n₀ + k)) + d * (ε / 2) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Finset.sum_range_succ, ← add_assoc n₀ d 1]
      have := hstep' (n₀ + d) (by omega)
      push_cast; linarith
  refine ⟨max n₀ ⌈2 * abs (∑ k ∈ Finset.range n₀, Real.log (g k) -
    Real.log (a n₀)) / ε⌉₊, fun n hn => ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, n = n₀ + d := ⟨n - n₀, by have := le_of_max_le_left hn; omega⟩
  have h1 := hind d
  have h0 : 0 ≤ Real.log (a (n₀ + d)) := Real.log_nonneg (le_trans hX1 (hn₀ _ (by omega)))
  rw [Finset.sum_range_add]
  have hN := le_trans (Nat.le_ceil _) (show (⌈2 * abs (∑ k ∈ Finset.range n₀,
    Real.log (g k) - Real.log (a n₀)) / ε⌉₊ : ℝ) ≤ ((n₀ + d : ℕ) : ℝ) by
      exact_mod_cast le_of_max_le_right hn)
  rw [div_le_iff₀ hε] at hN
  have := neg_abs_le (∑ k ∈ Finset.range n₀, Real.log (g k) - Real.log (a n₀))
  have hn0 : 0 ≤ (n₀ : ℝ) * ε := mul_nonneg (Nat.cast_nonneg _) hε.le
  push_cast at hN ⊢
  nlinarith

/-- The accelerated `3x + 1` map on `ℕ`. -/
def collatz (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- The real growth factor of one `3x + 1` step: `1/2` on even, `3/2` on odd. -/
noncomputable def collatzFactor (n : ℕ) : ℝ := if n % 2 = 0 then 1 / 2 else 3 / 2

/-- **The `3x + 1` instance.**  A non-repeating (hence divergent) orbit has running sum of
`log (factor)` eventually at least `-ε n`: its odd-step frequency has `liminf ≥ log 2 / log 3`.

English proof: an injective sequence in `ℕ` tends to infinity
(`Function.Injective.tendsto_cofinite`, `Nat.cofinite_eq_atTop`);
`collatz n ≤ collatzFactor n * n + 1/2`; apply `drift_of_tendsto` with `m = 1/2`, `C = 1/2`.
Classical. -/
theorem collatz_drift (n₀ : ℕ) (hinj : Injective (fun k => collatz^[k] n₀)) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      -(ε * n) ≤ ∑ k ∈ Finset.range n, Real.log (collatzFactor (collatz^[k] n₀)) := by
  have htend : Tendsto (fun k => ((collatz^[k] n₀ : ℕ) : ℝ)) atTop atTop := by
    have := hinj.tendsto_cofinite
    rw [Nat.cofinite_eq_atTop] at this
    exact tendsto_natCast_atTop_atTop.comp this
  refine drift_of_tendsto (fun k => ((collatz^[k] n₀ : ℕ) : ℝ))
    (fun k => collatzFactor (collatz^[k] n₀)) (1 / 2) (1 / 2) (by norm_num) ?_ ?_ htend
  · intro k; unfold collatzFactor; split_ifs <;> norm_num
  · intro k
    simp only [Function.iterate_succ_apply']
    generalize collatz^[k] n₀ = n
    unfold collatz collatzFactor
    split_ifs with h
    · have := Nat.cast_div_le (α := ℝ) (m := n) (n := 2)
      push_cast at this; linarith
    · have := Nat.cast_div_le (α := ℝ) (m := 3 * n + 1) (n := 2)
      push_cast at this; linarith

end NormalNumbers.ConjugateDrift
