/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.SUnitFloor
import NormalNumbers.SqrtTwoRoutes.SUnitTreeEnc
import NormalNumbers.SqrtTwoRoutes.BadAlternating

/-!
# Bad approximability and the `{2,3}` grid bound on one `00011` avoider

`sunit_bad_floor_00011`: one `x` that is badly approximable, avoids `00011` in every `3^i x` with
`i ≤ 10`, and obeys the denominator-only lower bound `|x - P / (2^a 3^c)| ≥ C / (q (a + c + 2)^416)`
on the whole grid `q = 2^a 3^c`.

Construction.  Use the `00011` two-block tree of
`PowThreeFloor`.  Every even physical bit takes the farther-child move against rationals, and every
odd physical bit is free (`BadAlternating.enc`).  So every encoded path is badly approximable
(`BadAlternating.xpt_enc_bad`).  `BadAlternating.enc_prefix` says encoded paths agree below `n`
exactly when free paths agree below `n / 2`.  `SUnitTreeEnc.exists_sunit_grid_lower_enc` uses that
to pick one free path by counting.  Avoidance holds on every path (`SUnitFloor.avoid_00011_tree`).

Scope.  A statement about one constructed real and the finite family `{3^i : i ≤ 10}`.  The
Diophantine side has exactly two parts: membership in `Bad`, and a lower bound for denominators
`2^a 3^c` only.  It makes no `p`-adic numerator condition and is not a Subspace-type statement.
Nothing here is about `√2`.
-/

namespace NormalNumbers.SqrtTwoRoutes.SUnitBadFloor

open NormalNumbers SchmidtGames

/-- **Bad, the `{2,3}` grid bound, and `00011` avoidance at once.**  So neither input, alone or
together, forces `00011` into some `3^i x`, `i ≤ 10`; the ceiling `M(00011) = 11` stands against
both.  Nothing about other denominators, `p`-adic numerator conditions, or `√2`. -/
theorem sunit_bad_floor_00011 : ∃ x : ℝ, x ∈ Bad ∧ Irrational x ∧
    (∀ i ≤ 10, ∀ n, ¬ OccursAt 2 ((3 : ℝ) ^ i * x) [0, 0, 0, 1, 1] n) ∧
    ∀ a c : ℕ, ∀ P : ℤ,
      1 / (8 * 64 ^ (2 * 52)) / (2 ^ a * 3 ^ c * ((a : ℝ) + c + 2) ^ (8 * 52)) ≤
        |x - P / (2 ^ a * 3 ^ c)| := by
  obtain ⟨f, hlow⟩ := SUnitTreeEnc.exists_sunit_grid_lower_enc (p := 52)
    (U := PowThreeFloor.blkAB) (U' := PowThreeFloor.blkBA) (Q := 32 * 3 ^ 10) (j₀ := 678306)
    (by norm_num) (by norm_num [PowThreeFloor.blkAB, PowThreeFloor.blkBA])
    (by norm_num [PowThreeFloor.blkBA]) (by norm_num)
    (by norm_num [PowThreeFloor.blkAB, PowThreeFloor.blkBA])
    (BadAlternating.enc (2 ^ 52)) (BadAlternating.enc_prefix (2 ^ 52))
  have hbad := BadAlternating.xpt_enc_bad (p := 52) (U := PowThreeFloor.blkAB)
    (U' := PowThreeFloor.blkBA) (Q := 32 * 3 ^ 10) (j₀ := 678306) (by norm_num)
    (by norm_num [PowThreeFloor.blkAB, PowThreeFloor.blkBA]) (by norm_num [PowThreeFloor.blkBA])
    (by norm_num) f
  refine ⟨SUnitTree.xpt 52 PowThreeFloor.blkAB PowThreeFloor.blkBA (32 * 3 ^ 10) 678306
    (BadAlternating.enc (2 ^ 52) f), ?_, ?_, ?_, hlow⟩
  · simpa [SUnitTree.xpt] using hbad
  · exact BadEscape.irrational_of_bad (by simpa [SUnitTree.xpt] using hbad)
  · have h := SUnitFloor.avoid_00011_tree (BadAlternating.enc (2 ^ 52) f)
    simpa [SUnitTree.xpt] using h

end NormalNumbers.SqrtTwoRoutes.SUnitBadFloor
