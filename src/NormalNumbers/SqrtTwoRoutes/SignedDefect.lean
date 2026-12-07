/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RigidRatio

/-!
# `11` recurs in an irrational `x` iff `2 S_x(N) − S_(3x)(N) → ∞`

A single-stream criterion, checked and formalized.  Let `S_w(N)`
count the ones among the first `N` fractional binary digits of `w`, and let
`D_x(N) = 2 S_x(N) − S_(3x)(N)` be the signed digit-sum defect of `x + 2x = 3x`.

* `defect_identity`: summing the carry column `col_three` gives the exact identity
  `D_x(N) = Σ_(i<N) c_i + c_0 − c_N + x_0 − x_N`, with `c_i = c3 x i ∈ {0, 1}`.
* `carry_of_pair`: an `11` at `i` forces `c_i = 1`.
* `RigidRatio.carry_eventually_zero` (already in the repo): for irrational eventually
  `11`-free `x`, the carries vanish eventually, since a late carry propagates and forces an
  alternating tail.
* **`eleven_iff_defect`**: for irrational `x`, `11` occurs at arbitrarily late positions iff
  `D_x` is unbounded above.  `eleven_tendsto_defect`: and then `D_x(N) → ∞`.

**Weight: an exact single-stream reformulation (restatement), with a sharper sufficient
condition.**  It needs no pair share: any lower bound on `2 S_x − S_(3x)` tending to infinity
suffices, for instance `limsup S_(3x)(N)/S_x(N) < 2` along `S_x → ∞`.  Irrationality is
necessary: for `x = 1/3`, every carry is `1` and `D(N) ≈ N`, yet `x` has no `11`
(`experiments/pair_sqrt_count/potential.py`).  Lower bounds on `S_x` and `S_(3x)` taken
separately (BBCP-type) allow the ratio `2` and do not close the gap.  Nothing is claimed for
`√2` beyond the numerics (`D(2000) = 993`).
-/

namespace NormalNumbers.SqrtTwoRoutes.SignedDefect

open NormalNumbers TriplePin RigidRatio MultiImageRigidity
open scoped Classical

/-- `S_w(N)`: ones among the first `N` fractional digits of `w`. -/
noncomputable def ones (w : ℝ) (N : ℕ) : ℤ := ∑ i ∈ Finset.range N, (dg w i : ℤ)

/-- The signed defect `D_x(N) = 2 S_x(N) − S_(3x)(N)`. -/
noncomputable def defect (x : ℝ) (N : ℕ) : ℤ := 2 * ones x N - ones (3 * x) N

/-- Carries before `N`. -/
noncomputable def carries (x : ℝ) (N : ℕ) : ℤ := ∑ i ∈ Finset.range N, c3 x i

/-- **The exact identity** `D_x(N) = Σ_(i<N) c_i + c_0 − c_N + x_0 − x_N`. -/
theorem defect_identity (x : ℝ) (N : ℕ) :
    defect x N = carries x N + c3 x 0 - c3 x N + dg x 0 - dg x N := by
  induction N with
  | zero => simp [defect, ones, carries]
  | succ N ih =>
    have col := col_three x N
    simp only [defect, ones, carries, Finset.sum_range_succ] at ih ⊢
    linarith

/-- An `11` at `i` forces the carry `c_i = 1`. -/
theorem carry_of_pair (x : ℝ) (i : ℕ) (h : dg x i = 1 ∧ dg x (i + 1) = 1) : c3 x i = 1 := by
  have col := col_three x i
  rw [h.1, h.2] at col
  have := c3_bounds x i; have := c3_bounds x (i + 1); have := dg_le (3 * x) i
  push_cast at col
  omega

theorem pair_of_occurs (x : ℝ) (n : ℕ) (h : OccursAt 2 x [1, 1] n) :
    dg x n = 1 ∧ dg x (n + 1) = 1 :=
  ⟨by simpa [dg] using h 0 (by simp), by simpa [dg] using h 1 (by simp)⟩

theorem carries_nonneg (x : ℝ) (N : ℕ) : 0 ≤ carries x N :=
  Finset.sum_nonneg fun i _ => (c3_bounds x i).1

theorem carries_mono (x : ℝ) {M N : ℕ} (h : M ≤ N) : carries x M ≤ carries x N := by
  unfold carries
  rw [← Finset.sum_range_add_sum_Ico _ h]
  have : 0 ≤ ∑ i ∈ Finset.Ico M N, c3 x i := Finset.sum_nonneg fun i _ => (c3_bounds x i).1
  linarith

theorem defect_ge (x : ℝ) (N : ℕ) : carries x N - 2 ≤ defect x N := by
  rw [defect_identity]
  have := c3_bounds x 0; have := c3_bounds x N
  have := dg_le x N
  have : (0 : ℤ) ≤ dg x 0 := by positivity
  omega

theorem defect_le (x : ℝ) (N : ℕ) : defect x N ≤ carries x N + 2 := by
  rw [defect_identity]
  have := c3_bounds x 0; have := c3_bounds x N
  have := dg_le x 0
  have : (0 : ℤ) ≤ dg x N := by positivity
  omega

/-- Infinitely many `11`s give unboundedly many carries. -/
theorem carries_unbounded (x : ℝ) (h : ∀ M, ∃ n ≥ M, OccursAt 2 x [1, 1] n) :
    ∀ K : ℕ, ∃ N₀, ∀ N ≥ N₀, (K : ℤ) ≤ carries x N := by
  intro K
  induction K with
  | zero => exact ⟨0, fun N _ => by simpa using carries_nonneg x N⟩
  | succ K ih =>
    obtain ⟨N₀, hN₀⟩ := ih
    obtain ⟨n, hn, hocc⟩ := h N₀
    refine ⟨n + 1, fun N hN => ?_⟩
    have h1 := hN₀ N₀ le_rfl
    have hc := carry_of_pair x n (pair_of_occurs x n hocc)
    have hsplit : carries x N = carries x N₀ + ∑ i ∈ Finset.Ico N₀ N, c3 x i := by
      unfold carries
      exact (Finset.sum_range_add_sum_Ico (fun i => c3 x i) (show N₀ ≤ N by omega)).symm
    have hterm : c3 x n ≤ ∑ i ∈ Finset.Ico N₀ N, c3 x i :=
      Finset.single_le_sum (fun i _ => (c3_bounds x i).1)
        (Finset.mem_Ico.mpr ⟨hn, by omega⟩)
    push_cast
    linarith

/-- **For irrational `x`: `11` recurs iff the signed defect is unbounded above.** -/
theorem eleven_iff_defect {x : ℝ} (hx : Irrational x) :
    (∀ M, ∃ n ≥ M, OccursAt 2 x [1, 1] n) ↔ ∀ K : ℤ, ∃ N, K ≤ defect x N := by
  constructor
  · intro h K
    obtain ⟨N₀, hN₀⟩ := carries_unbounded x h (K + 2).toNat
    refine ⟨N₀, ?_⟩
    have := hN₀ N₀ le_rfl
    have := defect_ge x N₀
    have : (K + 2 : ℤ) ≤ ((K + 2).toNat : ℤ) := Int.self_le_toNat _
    linarith
  · intro h
    by_contra hno
    push Not at hno
    obtain ⟨M₀, hM₀⟩ := hno
    obtain ⟨M, hM⟩ := carry_eventually_zero hx ⟨M₀, fun n hn => hM₀ n hn⟩
    have hbound : ∀ N, carries x N ≤ M := by
      intro N
      unfold carries
      calc ∑ i ∈ Finset.range N, c3 x i
          ≤ ∑ i ∈ Finset.range N, (if i < M then 1 else 0 : ℤ) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have := c3_bounds x i
            split_ifs with hi
            · exact this.2
            · rw [hM i (by omega)]
        _ = ((Finset.range N).filter (· < M)).card := by rw [Finset.sum_boole]
        _ ≤ (Finset.range M).card := by
            exact_mod_cast Finset.card_le_card fun i hi =>
              Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
        _ = M := by simp
    obtain ⟨N, hN⟩ := h (M + 3)
    have := defect_le x N
    have := hbound N
    linarith

/-- **And then `D_x(N) → ∞`.** -/
theorem eleven_tendsto_defect (x : ℝ) (h : ∀ M, ∃ n ≥ M, OccursAt 2 x [1, 1] n) :
    Filter.Tendsto (defect x) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro K
  obtain ⟨N₀, hN₀⟩ := carries_unbounded x h (K + 2).toNat
  rw [Filter.eventually_atTop]
  refine ⟨N₀, fun N hN => ?_⟩
  have := hN₀ N hN
  have := defect_ge x N
  have : (K + 2 : ℤ) ≤ ((K + 2).toNat : ℤ) := Int.self_le_toNat _
  linarith

end NormalNumbers.SqrtTwoRoutes.SignedDefect
