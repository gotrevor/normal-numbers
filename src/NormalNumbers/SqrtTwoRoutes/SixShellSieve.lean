/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.ShellSieve
import NormalNumbers.SqrtTwoRoutes.TentGrid

/-!
# The shell sieve at `m = 6`, unconditionally

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", off-resonance sieve).

`ShellSieve.shell_rough_good` is conditional only on the `P = 1` tent mass `c 2^L ≤ A₁`.  At the
single precision `m = 6` the finite seed `TentGrid.uniform_six` (at `z = 0`) supplies it
with `c = 1/32768` for every `L ≥ 14`, so:

* `rough_good_six`: for any set `P` of odd primes `≤ 2^a` and the sieve parameters of
  `shell_rough_good`, every `L ≥ Lof (a t + 1) 6 s` has `S ⊆ range L` with `Good 6 (F_S, y)` and
  `y` free of `P`, as soon as `2^(a t) 2^-s < 2^-15/(2 (2a)^4)`, `t = 8b + 1`.
* `rough_good_six_explicit`: `a = 24`, `b = 6`, `s = 1216`: `y` free of EVERY odd prime
  `≤ 2^24 = 4^12`, the `RoughHeads.RoughCount` prime range at `m = 6`.

**POSITIVE (kernel), unconditional, one precision.**  `m = 6` only; the shell length
`Lof (24·49 + 1) 6 1216` is about `4.3·10^13`, far above the `2Rm + 2` of `RoughCount`, and nothing is counted.  A rate in `m`
needs an arithmetic source of covering bins (open).
-/

namespace NormalNumbers.SqrtTwoRoutes.SixShellSieve

open Finset

theorem fourteen_le_Lof (b' s : ℕ) : 14 ≤ ShellDiscrepancy.Lof b' 6 s := by
  unfold ShellDiscrepancy.Lof ShellDiscrepancy.eOf
  omega

theorem mass_six (L : ℕ) (hL : 14 ≤ L) :
    (1 / 32768 : ℝ) * 2 ^ L ≤ ∑ S ∈ (range L).powerset,
      CantorTent.wT ((1 / 2) ^ (6 + 3)) (((∑ i ∈ S, (4 : ℕ) ^ i : ℕ) : ℝ) / √2) := by
  have h := TentGrid.uniform_six hL 0
  simpa [TentGrid.mass, PrimeAvgDecay.Fv] using h

/-- **Rough `Good 6` pairs on an explicit shell, unconditionally.** -/
theorem rough_good_six (a b s L : ℕ) (P : Finset ℕ) (ha : 0 < a) (hb : 2 * a ≤ 2 ^ b)
    (hp : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, p ≠ 2) (hs : ∀ p ∈ P, p ≤ 2 ^ a)
    (hL : ShellDiscrepancy.Lof (a * (8 * b + 1) + 1) 6 s ≤ L)
    (hc : 2 ^ (a * (8 * b + 1)) * (1 / 2 : ℝ) ^ s < (1 / 32768) / (2 * (2 * (a : ℝ)) ^ 4)) :
    ∃ S ∈ (range L).powerset,
      AllPhasePell.Good 6 (∑ i ∈ S, (4 : ℕ) ^ i, CantorTent.yOf (∑ i ∈ S, (4 : ℕ) ^ i)) ∧
        ∀ p ∈ P, ¬ p ∣ CantorTent.yOf (∑ i ∈ S, (4 : ℕ) ^ i) :=
  ShellSieve.shell_rough_good 6 a b s L P ha hb hp hodd hs hL (1 / 32768)
    (mass_six L ((fourteen_le_Lof _ _).trans hL)) hc

-- v4.36 port: the `constructorNameAsVariable` linter recurses through the `Real` powers.
set_option linter.constructorNameAsVariable false in
open Classical in
/-- **`m = 6`, all odd primes up to `2^24`.** -/
theorem rough_good_six_explicit (L : ℕ)
    (hL : ShellDiscrepancy.Lof (24 * (8 * 6 + 1) + 1) 6 1216 ≤ L) :
    ∃ S ∈ (range L).powerset,
      AllPhasePell.Good 6 (∑ i ∈ S, (4 : ℕ) ^ i, CantorTent.yOf (∑ i ∈ S, (4 : ℕ) ^ i)) ∧
        ∀ p, p.Prime → p ≠ 2 → p ≤ 2 ^ 24 → ¬ p ∣ CantorTent.yOf (∑ i ∈ S, (4 : ℕ) ^ i) := by
  set P := (range (2 ^ 24 + 1)).filter (fun p => p.Prime ∧ p ≠ 2) with hP
  have hc6 : 2 ^ (24 * (8 * 6 + 1)) * (1 / 2 : ℝ) ^ 1216 <
      (1 / 32768) / (2 * (2 * ((24 : ℕ) : ℝ)) ^ 4) := by
    have e : (2 : ℝ) ^ (24 * (8 * 6 + 1)) * (1 / 2 : ℝ) ^ 1216 = (1 / 2) ^ 40 := by
      rw [show (1216 : ℕ) = 24 * (8 * 6 + 1) + 40 by norm_num, pow_add, ← mul_assoc, ← mul_pow]
      norm_num
    rw [e]; norm_num
  obtain ⟨S, hS, hgood, hrough⟩ := rough_good_six 24 6 1216 L P (by norm_num) (by norm_num)
    (fun p hp => (mem_filter.1 hp).2.1) (fun p hp => (mem_filter.1 hp).2.2)
    (fun p hp => by have := mem_range.1 (mem_filter.1 hp).1; omega) hL
    -- v4.36 port: check `hc6` at reducible transparency; at default the `<` unfolds to `Real.lt`
    -- and evaluates the powers.
    (by with_reducible exact hc6)
  refine ⟨S, hS, hgood, fun p hp hp2 hpl => hrough p ?_⟩
  exact mem_filter.2 ⟨mem_range.2 (by omega), hp, hp2⟩

end NormalNumbers.SqrtTwoRoutes.SixShellSieve
