/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.SixPhaseData

/-!
# Six translate streams suffice at tolerance `1/518`

`TranslateRecurrence.member_of_translates` uses the plain trio and all eight translate streams
`m x + j/15` (`m = 1, 3`, `j ∈ {1, 2, 4, 8}`).  With phase-tracked potentials (`SixPhaseData`,
states `(fine cell, n mod 4)`) six translate streams suffice, at a smaller tolerance:

* `digit`: at time `n`, a stream `m x + j'/15` with `j' = 2^p₀ j mod 15` reads
  `tz m j ((n + p₀) mod 4)` in the fine cell, because `2^n mod 15` has period 4.
* `escape`: one certificate family for `S0 = (1,1), (1,2), (1,4), (3,1), (3,2), (3,8)` serves
  every initial phase `p₀`: the telescope runs along `(fine x n, (n + p₀) mod 4)`.
* `member_of_six p₀`: if at arbitrarily large `N` the plain trio and the six streams
  `m x + (2^p₀ j mod 15)/15`, `(m, j) ∈ S0`, have ones counts within `N/518` of `N/2`, then one
  fixed member of `x, 3x, 5x` has all eight triples recurrent.  `p₀ = 0, 1, 2, 3` give the four
  six-subsets that pass the phase LP (`experiments/hexcount/translate_min_subset.log`), a single
  orbit under `j ↦ 2j mod 15`.

The tolerance is the certified one, not `1/215`: on maximal set 19 an exact circulation of the
trapped phase graph has all nine stream means `±3/776`
(`experiments/hexcount/six_phase_circulation.py`), so no phase-potential certificate exists below
`D = 1552/3`; `518` is the least integer above it.  Whether an actual orbit defeats `1/215` is
not proved here.  Nothing about `√2`.
-/

namespace NormalNumbers.SqrtTwoRoutes.SixPhase

open NormalNumbers TriplePin OnesTransfer DepthOneKeys TrioMaximalComponents UniversalEscapeWord
  TranslateRecurrence

/-- The plain trio followed by `S0`. -/
def streams9 : List (ℕ × ℕ) :=
  [(1, 0), (3, 0), (5, 0), (1, 1), (1, 2), (1, 4), (3, 1), (3, 2), (3, 8)]

theorem pow15 (k : ℕ) : 2 ^ k % 15 = 2 ^ (k % 4) % 15 := by
  have h16 : 16 ^ (k / 4) % 15 = 1 := by rw [Nat.pow_mod]; norm_num
  conv_lhs => rw [← Nat.mod_add_div k 4]
  rw [pow_add, pow_mul, show (2 : ℕ) ^ 4 = 16 by norm_num, Nat.mul_mod, h16, mul_one, Nat.mod_mod]

theorem shift_mod (n p₀ j : ℕ) :
    2 ^ n * (2 ^ p₀ * j % 15) % 15 = 2 ^ ((n + p₀) % 4) * j % 15 := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← mul_assoc, ← pow_add, Nat.mul_mod, pow15,
    ← Nat.mul_mod]

/-- The digit of `m x + (2^p₀ j mod 15)/15` at time `n`, read at phase `(n + p₀) mod 4`. -/
theorem digit {p₀ m j : ℕ} (hm : valid m (2 ^ p₀ * j % 15)) (x : ℝ) (n : ℕ) :
    tz m j ((n + p₀) % 4) (fine x n) = Z m (2 ^ p₀ * j % 15) x n := by
  rw [← z_digit hm, z_mod, shift_mod]
  rfl

theorem valid1 (p₀ j : ℕ) : valid 1 (2 ^ p₀ * j % 15) := Or.inl rfl
theorem valid3 (p₀ j : ℕ) : valid 3 (2 ^ p₀ * j % 15) := Or.inr (Or.inl rfl)
theorem valid5 (p₀ : ℕ) : valid 5 (2 ^ p₀ * 0 % 15) := Or.inr (Or.inr ⟨rfl, by simp⟩)

theorem plain_digit (m : ℕ) (x : ℝ) (n : ℕ) (hm : valid m 0) :
    z m 0 (fine x n) = Z m 0 x n := by simpa using z_digit hm x n

/-- The prefix sum of `Z` for stream `(m, 2^p₀ j mod 15)`. -/
noncomputable def P6 (p₀ m j : ℕ) (x : ℝ) (N : ℕ) : ℤ := pre m (2 ^ p₀ * j % 15) x N

theorem decompose6 (q : C6) (p₀ : ℕ) (x : ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range N, score q (fine x n) ((n + p₀) % 4) =
      q.a * pre 1 0 x N + q.b * pre 3 0 x N + q.c * pre 5 0 x N +
      q.e1 * P6 p₀ 1 1 x N + q.e2 * P6 p₀ 1 2 x N + q.e4 * P6 p₀ 1 4 x N +
      q.f1 * P6 p₀ 3 1 x N + q.f2 * P6 p₀ 3 2 x N + q.f8 * P6 p₀ 3 8 x N := by
  simp only [score, plain_digit 1 x _ (by decide), plain_digit 3 x _ (by decide),
    plain_digit 5 x _ (by decide), digit (valid1 p₀ _), digit (valid3 p₀ _),
    Finset.sum_add_distrib, ← Finset.mul_sum, P6, pre]

private theorem bounded6 (w s b : ℤ) (h : denom * |s| ≤ b) : denom * (w * s) ≤ |w| * b := by
  calc
    _ ≤ denom * |w * s| := mul_le_mul_of_nonneg_left (le_abs_self _) (by decide)
    _ = |w| * (denom * |s|) := by rw [abs_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (abs_nonneg _)

theorem upper6 (q : C6) (p₀ : ℕ) (x : ℝ) (N : ℕ)
    (h0 : ∀ m, (m = 1 ∨ m = 3 ∨ m = 5) → denom * |pre m 0 x N| ≤ 2 * N)
    (h1 : ∀ m j, ((m = 1 ∧ (j = 1 ∨ j = 2 ∨ j = 4)) ∨ (m = 3 ∧ (j = 1 ∨ j = 2 ∨ j = 8))) →
      denom * |P6 p₀ m j x N| ≤ 2 * N) :
    denom * (∑ n ∈ Finset.range N, score q (fine x n) ((n + p₀) % 4)) ≤ cost q * N := by
  rw [decompose6, cost]
  linarith only [bounded6 q.a _ _ (h0 1 (by decide)), bounded6 q.b _ _ (h0 3 (by decide)),
    bounded6 q.c _ _ (h0 5 (by decide)), bounded6 q.e1 _ _ (h1 1 1 (by decide)),
    bounded6 q.e2 _ _ (h1 1 2 (by decide)), bounded6 q.e4 _ _ (h1 1 4 (by decide)),
    bounded6 q.f1 _ _ (h1 3 1 (by decide)), bounded6 q.f2 _ _ (h1 3 2 (by decide)),
    bounded6 q.f8 _ _ (h1 3 8 (by decide))]

/-- The telescope along `(fine x n, (n + p₀) mod 4)`. -/
theorem escape {q : C6} (hq : check q = true) (p₀ : ℕ) {x : ℝ}
    (freq : ∀ L, ∃ N ≥ L,
      denom * (∑ n ∈ Finset.range N, score q (fine x n) ((n + p₀) % 4)) ≤ cost q * N) :
    Escapes q.mask x := by
  by_contra hx
  obtain ⟨M, ht⟩ := BalanceDrift.trapped_of_not_escapes hx
  have ha (n : ℕ) (hn : M ≤ n) : active q (fine x n) = true := by
    simpa only [active, coarse] using ht n hn
  have edge (n : ℕ) (hn : M ≤ n) :
      height q (fine x (n + 1)) ((n + 1 + p₀) % 4) - height q (fine x n) ((n + p₀) % 4) ≤
        denom * score q (fine x n) ((n + p₀) % 4) - (cost q + 1) := by
    have one := (List.all_eq_true.mp hq) (fine x n) (List.mem_range.mpr (fine_bounds x n).2.2)
    simp only [ha n hn, Bool.not_true, Bool.false_or, List.all_eq_true] at one
    have two := one ((n + p₀) % 4) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
    have mem : fine x (n + 1) ∈ [2 * fine x n % 360, (2 * fine x n + 1) % 360] := by
      simpa using fine_succ x n
    have three := two _ mem
    simp only [ha (n + 1) (by omega), Bool.not_true, Bool.false_or, decide_eq_true_eq] at three
    rwa [show ((n + p₀) % 4 + 1) % 4 = (n + 1 + p₀) % 4 by omega] at three
  let F (N : ℕ) := denom * (∑ n ∈ Finset.range N, score q (fine x n) ((n + p₀) % 4)) -
    (cost q + 1) * N - height q (fine x N) ((N + p₀) % 4)
  have mono (N : ℕ) (hn : M ≤ N) : F M ≤ F N := by
    induction N, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      have e := edge n hn
      apply le_trans ih
      dsimp only [F]
      rw [Finset.sum_range_succ, Nat.cast_succ]
      linarith
  obtain ⟨N, hN, h2⟩ := freq (M + (F M).natAbs + 1)
  have h1 := mono N (by omega)
  have h3 : 0 ≤ height q (fine x N) ((N + p₀) % 4) := by unfold height; positivity
  have H : (F M) ≤ -(N : ℤ) := by
    calc
      _ ≤ F N := h1
      _ ≤ _ := by dsimp only [F]; linarith
  have habs : -(↑(F M).natAbs : ℤ) ≤ F M := by rw [Int.natCast_natAbs]; exact neg_abs_le _
  omega

theorem pre_bound {m j : ℕ} {x : ℝ} {N : ℕ}
    (h : |(onesCount (stream m j x) N : ℝ) - N / 2| ≤ N / 518) :
    denom * |pre m j x N| ≤ 2 * N := by
  have b := abs_le.mp h
  rw [pre_count, denom]
  have br : (518 : ℝ) * |2 * (onesCount (stream m j x) N : ℝ) - N| ≤ 2 * N := by
    rw [← abs_of_pos (show (0 : ℝ) < 518 by norm_num), ← abs_mul, abs_le]
    constructor <;> linarith [b.1, b.2]
  exact_mod_cast br

/-- **Six translate streams suffice at tolerance `1/518`**, for each initial phase `p₀`. -/
theorem member_of_six (p₀ : ℕ) {x : ℝ}
    (freq : ∀ L : ℕ, ∃ N ≥ L, ∀ s ∈ streams9,
      |(onesCount (stream s.1 (2 ^ p₀ * s.2 % 15) x) N : ℝ) - N / 2| ≤ N / 518) :
    (∀ t < 8, Rec3 x t) ∨ (∀ t < 8, Rec3 (3 * x) t) ∨ ∀ t < 8, Rec3 (5 * x) t := by
  rw [member_iff_escapes]
  intro p hp
  obtain ⟨q, hq, eq⟩ := List.any_eq_true.mp (List.all_eq_true.mp coverage p hp)
  rw [← beq_iff_eq.mp eq]
  apply escape (List.all_eq_true.mp all_checked q hq) p₀
  intro L
  obtain ⟨N, hn, hf⟩ := freq L
  refine ⟨N, hn, upper6 q p₀ x N (fun m hm => ?_) (fun m j hmj => ?_)⟩
  · have := hf (m, 0) (by unfold streams9; rcases hm with rfl | rfl | rfl <;> simp)
    simp only [mul_zero, Nat.zero_mod] at this
    exact pre_bound this
  · have := hf (m, j) (by
      unfold streams9
      rcases hmj with ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ <;> simp)
    exact pre_bound this

/-- The four six-subsets, explicitly: `(m, j) ↦ (m, 2^p₀ j mod 15)` applied to `S0`. -/
theorem six_subsets :
    (streams9.map fun s => (s.1, 2 ^ 1 * s.2 % 15)) =
      [(1, 0), (3, 0), (5, 0), (1, 2), (1, 4), (1, 8), (3, 2), (3, 4), (3, 1)] ∧
    (streams9.map fun s => (s.1, 2 ^ 2 * s.2 % 15)) =
      [(1, 0), (3, 0), (5, 0), (1, 4), (1, 8), (1, 1), (3, 4), (3, 8), (3, 2)] ∧
    (streams9.map fun s => (s.1, 2 ^ 3 * s.2 % 15)) =
      [(1, 0), (3, 0), (5, 0), (1, 8), (1, 1), (1, 2), (3, 8), (3, 1), (3, 4)] := by
  decide

end NormalNumbers.SqrtTwoRoutes.SixPhase
