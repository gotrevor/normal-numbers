/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.PellBeatty11
import NormalNumbers.SqrtTwoRoutes.PellGreedy

/-!
# `11` in `√2` as a terminal zero of greedy Pell expansions

Joins `PellBeatty11` (`11` recurs in `√2` iff `2^n + 4 ∈ ⌊ℕ β⌋` infinitely often, `β = 3 + 2√2`)
with `PellGreedy` (canonical greedy numeration in `U = 1, 6, 35, 204, …`, and
`⌊β k⌋ + 1` appends a zero).

**`recurrence_iff_last_zero`**: binary `11` recurs in `√2` iff, for every `N`, some `n ≥ N`
has `(greedyDigits (2^n + 5)).getLast? = some 0`.

**Weight.**  An exact restatement of the lane's headline as a last-digit question in a
fixed-radix numeration with a simple admissibility language.  Neither side is asserted true.
-/

namespace NormalNumbers.SqrtTwoRoutes.PellLastZero

open NormalNumbers.SqrtTwoRoutes.PellBeatty11 NormalNumbers.SqrtTwoRoutes.TripleCountFive
open NormalNumbers.SqrtTwoRoutes.PellGreedy

theorem mem_iff_last_zero (m : ℕ) (hm : 0 < m) :
    m ∈ S ↔ (greedyDigits (m + 1)).getLast? = some 0 := by
  rw [← beatty_iff_last_zero m hm]
  have hb : 0 ≤ beta := le_trans (by norm_num) beta_gt_one.le
  have floors (k : ℕ) : (⌊beta * k⌋₊ : ℤ) = ⌊(k : ℝ) * β⌋ := by
    change (⌊beta * k⌋₊ : ℤ) = ⌊(k : ℝ) * beta⌋
    rw [mul_comm (k : ℝ), Int.natCast_floor_eq_floor (mul_nonneg hb (Nat.cast_nonneg k))]
  constructor
  · rintro ⟨k, -, hk⟩
    exact ⟨k, by exact_mod_cast (floors k).trans hk⟩
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_, ?_⟩
    · by_contra! h
      have : k = 0 := by omega
      subst k
      simp at hk
      omega
    · rw [← floors, hk]

/-- **In unscaled `√2`, binary `11` recurs iff the shifted powers `2^n + 5` have arbitrarily
late terminal zeroes in their canonical greedy Pell expansions.** -/
theorem recurrence_iff_last_zero :
    Recurs (Real.sqrt 2) [1, 1] ↔ ∀ N : ℕ, ∃ n ≥ N,
      (greedyDigits (2 ^ n + 5)).getLast? = some 0 := by
  rw [eleven_iff_pow_mem_S]
  have h (n : ℕ) : (2 ^ n + 4 : ℕ) ∈ S ↔
      (greedyDigits (2 ^ n + 5)).getLast? = some 0 := mem_iff_last_zero _ (by positivity)
  simp only [h]

end NormalNumbers.SqrtTwoRoutes.PellLastZero
