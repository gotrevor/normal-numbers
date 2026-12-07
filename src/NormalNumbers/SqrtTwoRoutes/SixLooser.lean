/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RotatedSharp
import NormalNumbers.SqrtTwoRoutes.SixPhase

/-!
# The six-stream theorem fails at tolerance `1/215`

`SixPhase.member_of_six_endpoint` holds at tolerance `3/1552`.  Here is the other side at the
tolerance of the eleven-stream theorem: an IRRATIONAL `x` such that the trio and the six streams
`S0` (phase `p₀ = 0`) are within `N/215` of `N/2` at every multiple of `P = 6304`, while no member
of `x, 3x, 5x` has all eight triples recurrent (`six_fails_215`).

The period word `W` is the digit word of one pass through the eight closed phase-zero
tours of maximal set 19 and their connectors (`six_phase_limiting_walk.json`;
decoded by `experiments/hexcount/six_looser_check.py`);
`W' = 2^12 W mod (2^P - 1)` is a rotation.  The argument is `RotatedSharp`'s (`blockCheck`,
`ones_blocks`, `tripleMissing`, `irrational_of_ne`) with a tolerance in place of exact balance
(`tol_holds`): the nine centered period sums are `32, -20, -40, -6, -28, -40, 28, 34, 34`, all
within `2P/215` (`counts_ok`).  `x` misses `010`, `3x` misses `000`, `5x` misses `101`.
Nothing about `√2`.
-/

namespace NormalNumbers.SqrtTwoRoutes.SixLooser

open NormalNumbers TriplePin OnesTransfer UniversalEscapeWord TranslateRecurrence RotatedSharp

/-- The period. -/
def P : ℕ := 6304

/-- The period word, little-endian in base `2^320`. -/
def W : ℕ := Nat.ofDigits (2 ^ 320) [
  0xcffccffccffccffccffccffccffccffccffccffccffccffcce7e7e7e7e7e7e7e7e7e7e7e7e7e7e6e,
  0xfffffffffffffffffffffffffffffffffffffffffffccffccffccffccffccffccffccffccffccffc,
  0x66666666666666666666666666666666666666666666666666667ccfffffffffffffffffffffffff,
  0x66666666666666666666666666666666666666666666666666666666666666666666666666666666,
  0x333333333333333333333333333e6666666666666666666666666666666666666666666666666666,
  0x33333333333333333333333333333333333333333333333333333333333333333333333333333333,
  0x33333333333333333333333333333333333333333333333333333333333333333333333333333333,
  0x33333333333333333333333333333333333333333333333333333333333333333333333333333333,
  0x33333333333333333333333333333333333333333333333333333333333333333333333333333333,
  0xcccccccccccccccccccccccccccccccccccccccc7333333333333333333333333333333333333333,
  0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
  0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
  0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
  0x3333333333333333333333333333333333333333330ccccccccccccccccccccccccccccccccccccc,
  0xdb8cdb8cdb8cdb8cdb8cdb8cdb8cdb8cdb8cdb8cdb8cdc3333333333333333333333333333333333,
  0x618618618618618618618618618618618618618618618618618618618618618618618618618cdb8c,
  0x18618618618618618618618618618618618618618618618618618618618618618618618618618618,
  0x86186186186186186186186186186186186186186186186186186186186186186186186186186186,
  0x61861861861861861861861861861861861861861861861861861861861861861861861861861861,
  0x18618618618618618618618618618618618618618618618618618618]

/-- Its rotation by 12 digits. -/
def W' : ℕ := W * 2 ^ 12 % (2 ^ P - 1)

theorem hc : blockCheck P W W' = true := by unfold P W'; decide +kernel

theorem ne : W ≠ W' := by
  intro h
  have : decide (W = W') = true := by rw [decide_eq_true_eq]; exact h
  revert this
  unfold W' P; decide +kernel

/-- A stream balanced within tolerance over each block is balanced at every multiple of `p`. -/
theorem tol_holds {p V V' : ℕ} (hp : 4 ≤ p) (h4 : 4 ∣ p) (hc : blockCheck p V V' = true)
    {m j : ℕ} (hs : (m, j) ∈ streams) (ht : 215 * ((2 * cnt p V m j : ℤ) - p).natAbs ≤ 2 * p)
    (L : ℕ) :
    |(onesCount (stream m j (x p V V')) (p * L) : ℝ) - ((p * L : ℕ) : ℝ) / 2| ≤
      ((p * L : ℕ) : ℝ) / 215 := by
  rw [ones_blocks hp h4 hc hs L]
  have hcz : (215 : ℤ) * |2 * (cnt p V m j : ℤ) - p| ≤ 2 * p := by
    have h1 : ((215 * ((2 * cnt p V m j : ℤ) - p).natAbs : ℕ) : ℤ) ≤ ((2 * p : ℕ) : ℤ) := by
      exact_mod_cast ht
    push_cast at h1
    exact h1
  have hr : (215 : ℝ) * |2 * (cnt p V m j : ℝ) - p| ≤ 2 * p := by exact_mod_cast hcz
  push_cast
  have hL : (0 : ℝ) ≤ L := by positivity
  rw [show (L : ℝ) * cnt p V m j - p * L / 2 = L * (2 * cnt p V m j - p) / 2 by ring, abs_div,
    abs_mul, abs_of_nonneg hL, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have := mul_le_mul_of_nonneg_left hr hL
  rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
  nlinarith [abs_nonneg (2 * (cnt p V m j : ℝ) - p)]

/-- The nine period counts are within tolerance (kernel check). -/
theorem counts_ok : SixPhase.streams9.all (fun s =>
    decide (215 * ((2 * cnt P W s.1 s.2 : ℤ) - P).natAbs ≤ 2 * P)) = true := by
  unfold P; decide +kernel

/-- The centered period sums (kernel check; none is zero). -/
theorem sums : SixPhase.streams9.map (fun s => 2 * (cnt P W s.1 s.2 : ℤ) - P) =
    [32, -20, -40, -6, -28, -40, 28, 34, 34] := by
  unfold P; decide +kernel

theorem missing_ok : (tripleMissing P W W' 1 2 && tripleMissing P W W' 3 0 &&
    tripleMissing P W W' 5 5) = true := by
  unfold W' P; decide +kernel

/-- **The six-stream theorem fails at `1/215`**, with an irrational witness. -/
theorem six_fails_215 : ∃ y : ℝ, Irrational y ∧
    (∀ L : ℕ, ∃ N ≥ L, ∀ s ∈ SixPhase.streams9,
      |(onesCount (stream s.1 s.2 y) N : ℝ) - N / 2| ≤ N / 215) ∧ ¬ Member y := by
  have hp : 4 ≤ P := by unfold P; norm_num
  have h4 : 4 ∣ P := by unfold P; norm_num
  refine ⟨x P W W', irrational_of_ne hp hc ne, fun L => ⟨P * L, by nlinarith, fun s hs => ?_⟩,
    not_member hp h4 hc (t1 := 2) (t3 := 0) (t5 := 5) (by norm_num) missing_ok⟩
  have hmem : s ∈ streams := by
    unfold SixPhase.streams9 at hs; unfold streams
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
    rcases hs with h | h | h | h | h | h | h | h | h <;> simp [h]
  have ht := List.all_eq_true.mp counts_ok s hs
  simp only [decide_eq_true_eq] at ht
  exact tol_holds hp h4 hc hmem ht L

end NormalNumbers.SqrtTwoRoutes.SixLooser
