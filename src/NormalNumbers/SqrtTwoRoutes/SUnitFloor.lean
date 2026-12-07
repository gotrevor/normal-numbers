/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.PowThreeFloor
import NormalNumbers.SqrtTwoRoutes.SUnitTree

/-!
# Word avoidance on the whole two-block tree

`escape_of_walksQ` (in `PowThreeCells`) builds one witness from the powers-of-two selector.  Its walk
argument never uses the selector: any block sequence drawn from two return blocks keeps every
`3^i x`, `i ≤ M`, off the five-bit word.  `avoid_of_walksQ` states that, and `avoid_00011_tree`
specializes it to the `00011` blocks of `PowThreeFloor` and every path `f` of the
`BlockTreeGeometry` tree.  `sunit_floor_00011` combines that with `SUnitTree.exists_sunit_grid_lower`:
one irrational witness avoids `00011` under every `3^i`, `i ≤ 10`, and still obeys a denominator-only
lower bound `C / (q (a + c + 2)^208)` on the grid `q = 2^a 3^c`.

Scope.  A statement about the finite family `{3^i : i ≤ 10}` and the points
`(678306 + val f) / (32 · 3^10)`, and a lower bound on approximations with denominators `2^a 3^c` only
(no other denominators, no `p`-adic numerator condition, not `Bad`).  Nothing here is about `√2`.
-/

namespace NormalNumbers.SqrtTwoRoutes.SUnitFloor

open NormalNumbers TriplePin TwoFrequency PeriodicSound WindowedBlock FiveBitEscape
  DiophantineControl PowThreeCells

/-- **Selector-free escape**: if every block `B k` returns to `j₀` and avoids the code `w` for every
`3^i`, `i ≤ M`, then no `3^i · (j₀ + blockReal p B) / Q`, `i ≤ M`, ever shows the word. -/
theorem avoid_of_walksQ {M j₀ p : ℕ} (hj : j₀ < 32 * 3 ^ M) (hp : 1 ≤ p) {B : ℕ → ℕ}
    (hB : ∀ k, B k + 2 ≤ 2 ^ p) {b0 b1 b2 b3 b4 w : ℕ}
    (hw : 16 * b0 + 8 * b1 + 4 * b2 + 2 * b3 + b4 = w)
    (hcB : ∀ k, walkOKQ (32 * 3 ^ M) M j₀ p (B k) w = true) :
    ∀ i ≤ M, ∀ n, ¬ OccursAt 2 ((3 : ℝ) ^ i * ((j₀ + blockReal p B) / (32 * 3 ^ M : ℕ)))
      [b0, b1, b2, b3, b4] n := by
  set Q := 32 * 3 ^ M
  set t := blockReal p B
  have ht0 : 0 ≤ t := blockReal_nonneg
  have ht1 : t < 1 := blockReal_lt_one hp hB
  have hdig : ∀ k r, r < p → dg t (p * k + r) = bitP p (B k) r := by
    intro k r hr
    rw [dg_blockReal hp hB k r hr]; rfl
  have hwalk : ∀ k, (∀ r, r ≤ p → pathQ Q j₀ t (p * k + r) = walkQ Q j₀ p (B k) r) ∧
      pathQ Q j₀ t (p * k) = j₀ := by
    intro k
    induction k with
    | zero =>
      have h0 : pathQ Q j₀ t 0 = j₀ := rfl
      refine ⟨fun r hr => ?_, h0⟩
      induction r with
      | zero => show pathQ Q j₀ t (p * 0 + 0) = j₀; simpa using h0
      | succ r ihr =>
        show stepQ Q (pathQ Q j₀ t (p * 0 + r)) (dg t (p * 0 + r)) = stepQ Q (walkQ Q j₀ p (B 0) r) _
        rw [ihr (by omega), hdig 0 r (by omega)]
    | succ k ih =>
      have hstart : pathQ Q j₀ t (p * (k + 1)) = j₀ := by
        have := ih.1 p le_rfl
        rw [show p * k + p = p * (k + 1) by ring] at this
        rw [this]
        exact (walkOKQ_spec (hcB k)).1
      refine ⟨fun r hr => ?_, hstart⟩
      induction r with
      | zero => show pathQ Q j₀ t (p * (k + 1) + 0) = j₀; simpa using hstart
      | succ r ihr =>
        show stepQ Q (pathQ Q j₀ t (p * (k + 1) + r)) (dg t (p * (k + 1) + r))
          = stepQ Q (walkQ Q j₀ p (B (k + 1)) r) _
        rw [ihr (by omega), hdig (k + 1) r (by omega)]
  have hcode : ∀ n, ∀ i ≤ M, pathQ Q j₀ t n / 3 ^ (M - i) % 32 ≠ w := by
    intro n i hi
    have hn : n = p * (n / p) + n % p := (Nat.div_add_mod n p).symm
    rw [hn, (hwalk (n / p)).1 (n % p) (Nat.mod_lt _ (by omega)).le]
    exact (walkOKQ_spec (hcB (n / p))).2 (n % p) (Nat.mod_lt _ (by omega)) i hi
  intro i hi n hocc
  have hv := value_of_occurs hocc
  rw [hw] at hv
  have hmq : 32 * 3 ^ i * 3 ^ (M - i) = Q := by
    simp only [Q]; rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hi]
  have hb := bits5_pathQ hj ht0 ht1 n (3 ^ i) (3 ^ (M - i)) (by positivity) hmq
  push_cast at hb
  rw [hb] at hv
  exact hcode n i hi hv

/-- **Every path of the `00011` tree avoids `00011`** under every `3^i`, `i ≤ 10`. -/
theorem avoid_00011_tree (f : ℕ → Bool) :
    ∀ i ≤ 10, ∀ n, ¬ OccursAt 2 ((3 : ℝ) ^ i *
      ((678306 + BlockTreeGeometry.val 52 PowThreeFloor.blkAB PowThreeFloor.blkBA f) /
        (32 * 3 ^ 10 : ℕ))) [0, 0, 0, 1, 1] n := by
  have hUU' : PowThreeFloor.blkAB ≤ PowThreeFloor.blkBA := by
    norm_num [PowThreeFloor.blkAB, PowThreeFloor.blkBA]
  have hU' : PowThreeFloor.blkBA + 2 ≤ 2 ^ 52 := by norm_num [PowThreeFloor.blkBA]
  refine avoid_of_walksQ (M := 10) (j₀ := 678306) (p := 52) (by norm_num) (by norm_num)
    (BlockTreeGeometry.blk_add_two_le hUU' hU' f) (w := 3) (by norm_num) ?_
  intro k
  unfold BlockTreeGeometry.blk
  split
  · exact PowThreeFloor.walks_00011.2
  · exact PowThreeFloor.walks_00011.1

/-- **The `{2,3}`-grid lower bound does not beat the power-of-three floor for `00011`.**  One
irrational `x` such that no `3^i x`, `i ≤ 10`, ever shows `00011`, and yet `x` obeys the
denominator-only lower bound `|x - P / (2^a 3^c)| ≥ C / (q (a + c + 2)^208)` on the whole grid
`q = 2^a 3^c`, with `C = 1 / (8 · 64^52)`.  So every approximation exponent `> 1` that Ridout's theorem
gives an algebraic number for `{2,3}`-unit denominators also holds here; that input alone cannot
force `00011` into some `3^i x`, `i ≤ 10`.  Nothing about other denominators, `p`-adic numerator
conditions, `Bad`, or `√2`. -/
theorem sunit_floor_00011 : ∃ x : ℝ, Irrational x ∧
    (∀ i ≤ 10, ∀ n, ¬ OccursAt 2 ((3 : ℝ) ^ i * x) [0, 0, 0, 1, 1] n) ∧
    ∀ a c : ℕ, ∀ P : ℤ,
      1 / (8 * 64 ^ 52) / (2 ^ a * 3 ^ c * ((a : ℝ) + c + 2) ^ (4 * 52)) ≤
        |x - P / (2 ^ a * 3 ^ c)| := by
  obtain ⟨f, hirr, hlow⟩ := SUnitTree.exists_sunit_grid_lower (p := 52)
    (U := PowThreeFloor.blkAB) (U' := PowThreeFloor.blkBA) (Q := 32 * 3 ^ 10) (j₀ := 678306)
    (by norm_num) (by norm_num [PowThreeFloor.blkAB, PowThreeFloor.blkBA])
    (by norm_num [PowThreeFloor.blkBA]) (by norm_num)
    (by norm_num [PowThreeFloor.blkAB, PowThreeFloor.blkBA])
  refine ⟨_, hirr, ?_, hlow⟩
  have h := avoid_00011_tree f
  simpa using h

end NormalNumbers.SqrtTwoRoutes.SUnitFloor
