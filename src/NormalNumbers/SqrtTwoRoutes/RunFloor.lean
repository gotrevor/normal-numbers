/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.SevenSheets
import NormalNumbers.SqrtTwoRoutes.MultObstruction

/-!
# Run floor on the trio-failure language (B1, failure-language half)

On the B1 design.  Under trio failure every late quint
of each member lies in a class list that avoids `0 = 00000` and `31 = 11111` (all four `x`
classes and all eight `3x`/`5x` lists).  A five-window that is not constant has an adjacent
change, so the digit stream has at least one change per disjoint five-block.

* `chg d M L`: adjacent changes of `d` at starts `M, ..., M + L - 1`.
* **`changes_floor`**: if no five-window at `n >= M` is constant, `T <= chg d M (5 T)`.
* `quint_nonconst`: a five-bit window of a real `z` with value outside `{0, 31}` is not
  constant.
* `bchg K a`: adjacent bit changes among the low `K` bits of `a`.
* `bchg_window`: for the `K`-bit window `A = floor(2^K orb z M)`, `bchg K A` equals the digit
  changes of `z` on `[M, M + K - 1)`.
* **`window_floor`**: if every five-bit window of `z` at `n >= M` avoids `{0, 31}`, the
  `(5 T + 1)`-bit window of `z` at `M` has at least `T` adjacent bit changes.

Weight.  The failure-language half of B1: a LINEAR run floor on every admissible prefix, with no
entropy count.  Composition with the unit-step inequality (each signed shifted unit
changes the run count by a bounded amount) turns it into a linear lower bound on every signed
term-count weight.  Not composed here.  Nothing about `sqrt 2`.
-/

namespace NormalNumbers.SqrtTwoRoutes.RunFloor

open NormalNumbers TriplePin TwoFrequency EightBridge MultPhase MultObstruction SevenSheets

/-- Adjacent changes of `d` at starts `M, ..., M + L - 1`. -/
def chg (d : ℕ → ℕ) (M L : ℕ) : ℕ :=
  ∑ i ∈ Finset.range L, if d (M + i) = d (M + i + 1) then 0 else 1

/-- The five-window of `d` at `n` is not constant. -/
def NonConst (d : ℕ → ℕ) (n : ℕ) : Prop :=
  ¬ (d n = d (n + 1) ∧ d (n + 1) = d (n + 2) ∧ d (n + 2) = d (n + 3) ∧ d (n + 3) = d (n + 4))

/-- **One change per disjoint five-block.** -/
theorem changes_floor (d : ℕ → ℕ) (M : ℕ) (h : ∀ n ≥ M, NonConst d n) (T : ℕ) :
    T ≤ chg d M (5 * T) := by
  induction T with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    have hs : chg d M (5 * (t + 1)) = chg d M (5 * t) +
        ∑ j ∈ Finset.range 5, (if d (M + (5 * t + j)) = d (M + (5 * t + j) + 1) then 0 else 1) := by
      unfold chg
      rw [show 5 * (t + 1) = 5 * t + 5 by ring, Finset.sum_range_add]
    have hn := h (M + 5 * t) (by omega)
    unfold NonConst at hn
    rw [hs]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero]
    simp only [add_assoc, Nat.reduceAdd] at hn ⊢
    split_ifs <;> omega

/-- A five-bit value outside `{0, 31}` is not constant. -/
theorem wk_nonconst : ∀ v < 32, v ≠ 0 → v ≠ 31 →
    ¬ (wk 5 v 0 = wk 5 v 1 ∧ wk 5 v 1 = wk 5 v 2 ∧ wk 5 v 2 = wk 5 v 3 ∧
      wk 5 v 3 = wk 5 v 4) := by
  decide

/-- **A five-bit window of `z` outside `{0, 31}` is not constant.** -/
theorem quint_nonconst {z : ℝ} {n v : ℕ} (h : ⌊(2 : ℝ) ^ 5 * orb z n⌋ = (v : ℤ)) (h0 : v ≠ 0)
    (h31 : v ≠ 31) : NonConst (dg z) n := by
  have hd := digits_of_code h
  have hv : v < 32 := by
    have := floor_pow_lt z n 5
    rw [h] at this
    exact_mod_cast this
  unfold NonConst
  rw [show n = n + 0 from rfl, hd 0 (by norm_num), hd 1 (by norm_num), hd 2 (by norm_num),
    hd 3 (by norm_num), hd 4 (by norm_num)]
  exact wk_nonconst v hv h0 h31

/-- Adjacent bit changes among the low `K` bits of `a`. -/
def bchg (K a : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (K - 1), if a.testBit j = a.testBit (j + 1) then 0 else 1

/-- **The bit changes of a `K`-bit window are the digit changes it reads.** -/
theorem bchg_window (z : ℝ) (M K : ℕ) :
    bchg K (⌊(2 : ℝ) ^ K * orb z M⌋.toNat) = chg (dg z) M (K - 1) := by
  set A := ⌊(2 : ℝ) ^ K * orb z M⌋.toNat
  have hA : ⌊(2 : ℝ) ^ K * orb z M⌋ = (A : ℤ) :=
    (Int.toNat_of_nonneg (floor_pow_nonneg z M K)).symm
  have hd := digits_of_code hA
  unfold bchg chg
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  rw [hd i (by omega), show M + i + 1 = M + (i + 1) by ring, hd (i + 1) (by omega),
    wk_testBit, wk_testBit, show K - 1 - (i + 1) = K - 1 - 1 - i by omega,
    show K - 1 - i = K - 1 - 1 - i + 1 by omega]
  by_cases hb : A.testBit (K - 1 - 1 - i) = A.testBit (K - 1 - 1 - i + 1)
  · rw [if_pos hb, if_pos (by rw [hb])]
  · rw [if_neg hb, if_neg (fun h => hb (by
      have := congrArg (fun b : ℕ => b = 1) h
      cases h1 : A.testBit (K - 1 - 1 - i) <;> cases h2 : A.testBit (K - 1 - 1 - i + 1) <;>
        simp_all))]

/-- **Linear run floor**: if every five-bit window of `z` at `n >= M` avoids `{0, 31}`, the
`(5 T + 1)`-bit window at `M` has at least `T` adjacent bit changes. -/
theorem window_floor {z : ℝ} {M : ℕ}
    (h : ∀ n ≥ M, ⌊(2 : ℝ) ^ 5 * orb z n⌋ ≠ 0 ∧ ⌊(2 : ℝ) ^ 5 * orb z n⌋ ≠ 31) (T : ℕ) :
    T ≤ bchg (5 * T + 1) (⌊(2 : ℝ) ^ (5 * T + 1) * orb z M⌋.toNat) := by
  rw [bchg_window, show 5 * T + 1 - 1 = 5 * T by omega]
  refine changes_floor _ M (fun n hn => ?_) T
  obtain ⟨h0, h31⟩ := h n hn
  set v := ⌊(2 : ℝ) ^ 5 * orb z n⌋.toNat
  have hv : ⌊(2 : ℝ) ^ 5 * orb z n⌋ = (v : ℤ) :=
    (Int.toNat_of_nonneg (floor_pow_nonneg z n 5)).symm
  exact quint_nonconst hv (fun e => h0 (by rw [hv, e]; rfl)) (fun e => h31 (by rw [hv, e]; rfl))

end NormalNumbers.SqrtTwoRoutes.RunFloor
