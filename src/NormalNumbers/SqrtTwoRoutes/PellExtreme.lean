/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.PellBeatty11

/-!
# `11` in `√2` iff an *extreme* Beatty event recurs, with zero-delay transfer

The "either extreme last digit, 0 OR 5" criterion, in Beatty form.
Write `Y n = fract (2^(n+1) √2)` (`= y (n + 1)`), `β = 3 + 2√2`, `α = 1/β`,
`S = ⌊ℕ⁺ β⌋`.

* `pow_sub_one_mem_S_iff`: for `n ≥ 1`, `2^n - 1 ∈ S` iff `1 - α ≤ Y n`.
* `extreme_iff`: for `n ≥ 1`, `2^n + 4 ∈ S ∨ 2^n - 1 ∈ S` iff `4α ≤ Y n`.  The two windows
  `[4α, 5α)` and `[1 - α, 1)` overlap, because `1 - α < 5α` (`α > 1/6`).
* `extreme_of_eleven` (zero delay): `11` at position `n + 1` gives the extreme event at `n`.
* `eleven_of_extreme` (delay at most `4`): the extreme event at `n` gives `11` at one of
  `n + 1`, `n + 3`, `n + 5`.
* **`eleven_iff_extreme`**: `11` recurs in `√2` iff `2^n + 4 ∈ S ∨ 2^n - 1 ∈ S` for infinitely
  many `n`.

In greedy Pell digits (not formalized here), `2^n + 4 ∈ S` is "the last digit of `2^n + 5` is
`0`" (`PellLastZero`).  The reading of the `[5α, 1)` part as "last digit `5`" needs the
low-digit phase bound for greedy expansions, which this file does not prove.  The Beatty form
`2^n - 1 ∈ S` covers the slightly larger window `[1 - α, 1)`, which is all that the equivalence
needs.

**Weight.**  A restatement of the headline with a weaker, two-sided target event.  The
transfer to `11` loses no position in one direction and at most four in the other, so gap
bounds transfer too.  It claims no recurrence.
-/

namespace NormalNumbers.SqrtTwoRoutes.PellExtreme

open NormalNumbers NormalNumbers.SqrtTwoRoutes.TripleCountFive
open NormalNumbers.SqrtTwoRoutes.PellBeatty11

theorem one_sub_α_lt_five_α : 1 - α < 5 * α := by unfold α; linarith [sqrt_two_lt]

theorem four_α_lt_three_fourths : 4 * α < 3 / 4 := by linarith [four_α_lt]

/-- **`2^n - 1 ∈ S` as a phase window**: `1 - α ≤ fract (2^(n+1) √2)`. -/
theorem pow_sub_one_mem_S_iff (n : ℕ) (hn : 1 ≤ n) :
    (2 ^ n - 1 : ℕ) ∈ S ↔ 1 - α ≤ y (n + 1) := by
  have h2 : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hθ : Int.fract (-((2 : ℝ) ^ n * α)) = y (n + 1) := by
    rw [← neg_mul]; unfold α y; exact phase_eq n
  set A : ℝ := (2 : ℝ) ^ n * α with hA
  have hfl := Int.floor_add_fract (-A)
  rw [hθ] at hfl
  set c : ℤ := ⌊-A⌋ with hc
  have hy0 := y_nonneg (n + 1)
  have hy1 := y_lt_one (n + 1)
  have ha0 := α_pos
  have ha1 := α_lt_one
  rw [mem_S_iff _ (by omega)]
  have hcast : (((2 ^ n - 1 : ℕ) : ℝ)) = (2 : ℝ) ^ n - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hcast]
  have e0 : ((2 : ℝ) ^ n - 1) * α = A - α := by rw [hA]; ring
  have e1 : ((2 : ℝ) ^ n - 1 + 1) * α = A := by rw [hA]; ring
  rw [e0, e1]
  constructor
  · rintro ⟨h, h1, h2⟩
    -- `h` lies in `[A - α, A)` and `A = -c - θ`
    have t1 : ((h + c : ℤ) : ℝ) < 0 := by push_cast; linarith
    have t2 : (-2 : ℝ) < ((h + c : ℤ) : ℝ) := by push_cast; linarith
    have t1' : h + c < 0 := by exact_mod_cast t1
    have t2' : -2 < h + c := by exact_mod_cast t2
    have ht : ((h + c : ℤ) : ℝ) = -1 := by
      rw [show h + c = -1 by omega]; simp
    push_cast at ht
    linarith
  · intro h1
    exact ⟨-c - 1, by push_cast; linarith, by push_cast; linarith⟩

/-- **The extreme event is the single phase window `[4α, 1)`.** -/
theorem extreme_iff (n : ℕ) (hn : 1 ≤ n) :
    ((2 ^ n + 4 : ℕ) ∈ S ∨ (2 ^ n - 1 : ℕ) ∈ S) ↔ 4 * α ≤ y (n + 1) := by
  rw [pow_mem_S_iff, pow_sub_one_mem_S_iff n hn]
  have := one_sub_α_lt_five_α
  have := y_lt_one (n + 1)
  have := lt_four_α
  have := five_α_lt_one
  constructor
  · rintro (⟨h, -⟩ | h) <;> linarith
  · intro h
    by_cases h5 : y (n + 1) < 5 * α
    · exact Or.inl ⟨h, h5⟩
    · exact Or.inr (by linarith)

/-- **Zero delay**: `11` at `n + 1` gives the extreme event at `n`. -/
theorem extreme_of_eleven (n : ℕ) (hn : 1 ≤ n) (h : OccursAt 2 (Real.sqrt 2) [1, 1] (n + 1)) :
    (2 ^ n + 4 : ℕ) ∈ S ∨ (2 ^ n - 1 : ℕ) ∈ S := by
  rw [extreme_iff n hn]
  linarith [((occurs11_iff _).mp h).1, four_α_lt_three_fourths]

/-- **Delay at most four**: the extreme event at `n` gives `11` at `n + 1`, `n + 3` or `n + 5`. -/
theorem eleven_of_extreme (n : ℕ) (hn : 1 ≤ n)
    (h : (2 ^ n + 4 : ℕ) ∈ S ∨ (2 ^ n - 1 : ℕ) ∈ S) :
    ∃ i ∈ ([0, 2, 4] : List ℕ), OccursAt 2 (Real.sqrt 2) [1, 1] (n + 1 + i) :=
  eleven_of_gt (n + 1) (by linarith [(extreme_iff n hn).mp h, lt_four_α])

/-- **`11` recurs in `√2` iff `2^n + 4 ∈ S` or `2^n - 1 ∈ S` for infinitely many `n`.** -/
theorem eleven_iff_extreme :
    Recurs (Real.sqrt 2) [1, 1] ↔
      ∀ N, ∃ n ≥ N, (2 ^ n + 4 : ℕ) ∈ S ∨ (2 ^ n - 1 : ℕ) ∈ S := by
  constructor
  · intro hr N
    obtain ⟨p, hp, hocc⟩ := hr (N + 2)
    refine ⟨p - 1, by omega, extreme_of_eleven (p - 1) (by omega) ?_⟩
    rwa [show p - 1 + 1 = p by omega]
  · intro hs N
    obtain ⟨n, hn, hmem⟩ := hs (N + 1)
    obtain ⟨i, -, hi⟩ := eleven_of_extreme n (by omega) hmem
    exact ⟨n + 1 + i, by omega, hi⟩

end NormalNumbers.SqrtTwoRoutes.PellExtreme
