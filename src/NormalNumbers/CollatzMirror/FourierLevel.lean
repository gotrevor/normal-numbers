/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.FourierSubset

/-!
# The `2^x` axis by levels: the content is decay in the level

Lane G, lap 2.  `pathC c x 0 k` is the level-`k` part of
the measure-free expansion of `ν̂(2^x)` (`FourierSubset.pathG_eq_sum_pathC`): paths that visit
exactly the levels `1, …, k`.

* `pathC_eq_zero_of_lt`, `norm_pathC_le`: `‖pathC c n j k‖ ≤ 2^{-n} C(n, k-j)` (and `0` for
  `k < j`): the trivial bound counts the `C(n, k-j)` subsets.
* `sum_norm_pathC_le_two`: summed over `x`, each level has mass at most `2`
  (`Σ_x 2^{-x} C(x, k) = 2`).  So no level is the problem; the content of the crux is decay in `k`.
* `LevelMassSummable c` (open node): the level masses `Σ_x ‖pathC c x 0 k‖` have a summable
  majorant in `k`.  Edge `subsetPhaseSummable_of_levelMassSummable` (Tonelli on finite sums).
-/

namespace NormalNumbers.ConjecturePoolCollatzFourier

open Finset

/-- Paths never return to a shallower level: `pathC c n j k = 0` for `k < j`. -/
theorem pathC_eq_zero_of_lt (c : ℕ) : ∀ n j k : ℕ, k < j → pathC c n j k = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro j k hk
    rw [pathC]
    have h1 : ∀ g : Fin n, pathC c (n - g.1 - 1) (j + 1) k = 0 := fun g =>
      ih _ (by have := g.2; omega) _ _ (by omega)
    simp [h1, show k ≠ j by omega]

/-- Hockey stick: `Σ_{m < n} C(m, r) = C(n, r + 1)`. -/
theorem sum_range_choose_eq (r : ℕ) : ∀ n : ℕ, ∑ m ∈ range n, m.choose r = n.choose (r + 1) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ]
    ring

/-- **The trivial level bound.**  `‖pathC c n j k‖ ≤ 2^{-n} C(n, k - j)` for `j ≤ k`. -/
theorem norm_pathC_le (c : ℕ) : ∀ n j k : ℕ, j ≤ k →
    ‖pathC c n j k‖ ≤ (1 / 2 : ℝ) ^ n * (n.choose (k - j) : ℝ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro j k hjk
    rw [pathC]
    have hterm : ∀ g : Fin n, ‖(1 / 2 : ℂ) ^ (g.1 + 1) * ex (sitePhase c (n - g.1 - 1) (j + 1)) *
        pathC c (n - g.1 - 1) (j + 1) k‖ = (1 / 2 : ℝ) ^ (g.1 + 1) *
          ‖pathC c (n - g.1 - 1) (j + 1) k‖ := by
      intro g
      rw [norm_mul, norm_mul, norm_ex, norm_pow]
      simp
    rcases Nat.lt_or_ge j k with hlt | hge
    · -- `j < k`: the indicator vanishes; each step lands one level deeper.
      have hne : k ≠ j := by omega
      simp only [hne, if_false, add_zero]
      refine (norm_sum_le _ _).trans ?_
      simp_rw [hterm]
      have hstep : ∀ g : Fin n, (1 / 2 : ℝ) ^ (g.1 + 1) * ‖pathC c (n - g.1 - 1) (j + 1) k‖ ≤
          (1 / 2 : ℝ) ^ n * ((n - 1 - g.1).choose (k - j - 1) : ℝ) := by
        intro g
        have hg := g.2
        have := ih (n - g.1 - 1) (by omega) (j + 1) k (by omega)
        calc (1 / 2 : ℝ) ^ (g.1 + 1) * ‖pathC c (n - g.1 - 1) (j + 1) k‖
            ≤ (1 / 2 : ℝ) ^ (g.1 + 1) * ((1 / 2 : ℝ) ^ (n - g.1 - 1) *
                ((n - g.1 - 1).choose (k - (j + 1)) : ℝ)) := by gcongr
          _ = (1 / 2 : ℝ) ^ n * ((n - 1 - g.1).choose (k - j - 1) : ℝ) := by
            rw [← mul_assoc, ← pow_add, show g.1 + 1 + (n - g.1 - 1) = n by omega,
              show n - g.1 - 1 = n - 1 - g.1 by omega, show k - (j + 1) = k - j - 1 by omega]
      refine (sum_le_sum fun g _ => hstep g).trans (le_of_eq ?_)
      rw [← mul_sum]
      congr 1
      rw [Fin.sum_univ_eq_sum_range (fun m => ((n - 1 - m).choose (k - j - 1) : ℝ)) n,
        sum_range_reflect (fun m => ((m.choose (k - j - 1) : ℕ) : ℝ)) n]
      rw [← Nat.cast_sum, sum_range_choose_eq, show k - j - 1 + 1 = k - j by omega]
    · -- `k = j`: every step lands below level `k`, only the indicator survives.
      have hkj : k = j := le_antisymm hge hjk
      subst hkj
      have h0 : ∀ g : Fin n, pathC c (n - g.1 - 1) (k + 1) k = 0 := fun g =>
        pathC_eq_zero_of_lt c _ _ _ (by omega)
      simp [h0]

/-- `Σ_{x < N} 2^{-x} C(x, k) ≤ 2` (the negative-binomial series at `1/2` sums to `2`). -/
theorem sum_range_half_pow_mul_choose_le_two : ∀ k N : ℕ,
    ∑ x ∈ range N, (1 / 2 : ℝ) ^ x * (x.choose k : ℝ) ≤ 2 := by
  intro k
  induction k with
  | zero => intro N; simpa using sum_geometric_two_le N
  | succ k ih =>
    intro N
    set A := ∑ x ∈ range N, (1 / 2 : ℝ) ^ x * (x.choose (k + 1) : ℝ)
    set B := ∑ x ∈ range N, (1 / 2 : ℝ) ^ x * (x.choose k : ℝ)
    have hid : ∑ x ∈ range (N + 1), (1 / 2 : ℝ) ^ x * (x.choose (k + 1) : ℝ) =
        (1 / 2) * B + (1 / 2) * A := by
      rw [sum_range_succ']
      simp only [Nat.choose_succ_succ, Nat.cast_add, pow_succ]
      simp only [Nat.choose_zero_succ, Nat.cast_zero, mul_zero, add_zero, B, A, mul_sum]
      rw [← sum_add_distrib]
      refine sum_congr rfl fun x _ => by ring
    have hmono : A ≤ ∑ x ∈ range (N + 1), (1 / 2 : ℝ) ^ x * (x.choose (k + 1) : ℝ) := by
      rw [sum_range_succ]
      have : 0 ≤ (1 / 2 : ℝ) ^ N * (N.choose (k + 1) : ℝ) := by positivity
      linarith
    have hB := ih N
    linarith

/-- **Each level has mass at most `2`.**  `Σ_{x < N} ‖pathC c x 0 k‖ ≤ 2`. -/
theorem sum_norm_pathC_le_two (c k N : ℕ) :
    ∑ x ∈ range N, ‖pathC c x 0 k‖ ≤ 2 := by
  have hle : ∀ x, ‖pathC c x 0 k‖ ≤ (1 / 2 : ℝ) ^ x * (x.choose k : ℝ) := fun x => by
    simpa using norm_pathC_le c x 0 k (Nat.zero_le k)
  exact (sum_le_sum fun x _ => hle x).trans (sum_range_half_pow_mul_choose_le_two k N)

/-- **Open node (the crux, by levels).**  The level masses `Σ_x ‖pathC c x 0 k‖` have a summable
majorant in `k`.

Evidence: `experiments/collatz_mirror/dual_syracuse_level_probe.py` (level masses decay about
`0.76^k`, `k ≤ 14`, length-conditioned) and `dual_tao_majorant_probe.py` (the pairing majorant
`FourierPairing`, which dominates the level masses, decays about `0.8` per two levels for
`k ≤ 13`).  Believed true.  Mechanism: Tao's §7 pairing, for the reflected walk
(`FourierPairing`). -/
def LevelMassSummable (c : ℕ) : Prop :=
  ∃ M : ℕ → ℝ, Summable M ∧ ∀ k N : ℕ, ∑ x ∈ range N, ‖pathC c x 0 k‖ ≤ M k

/-- **Edge: level decay gives the measure-free node** (Tonelli on finite sums). -/
@[blueprint (title := "Collatz mirror: summable level masses imply the measure-free axis node")]
theorem subsetPhaseSummable_of_levelMassSummable {c : ℕ} (h : LevelMassSummable c) :
    SubsetPhaseSummable c := by
  obtain ⟨M, hM, hle⟩ := h
  have hM0 : ∀ k, 0 ≤ M k := fun k => by simpa using hle k 0
  refine summable_of_sum_range_le (c := ∑' k, M k)
    (fun x => sum_nonneg fun k _ => norm_nonneg _) (fun N => ?_)
  calc ∑ x ∈ range N, ∑ k ∈ range (x + 1), ‖pathC c x 0 k‖
      ≤ ∑ x ∈ range N, ∑ k ∈ range N, ‖pathC c x 0 k‖ := by
        refine sum_le_sum fun x hx => ?_
        refine sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => norm_nonneg _
        intro k hk
        simp only [mem_range] at hx hk ⊢
        omega
    _ = ∑ k ∈ range N, ∑ x ∈ range N, ‖pathC c x 0 k‖ := sum_comm
    _ ≤ ∑ k ∈ range N, M k := sum_le_sum fun k _ => hle k N
    _ ≤ ∑' k, M k := hM.sum_le_tsum _ fun k _ => hM0 k

/-- The level node gives the first conjunct of `AxisSummable`. -/
theorem summable_axis_of_levelMassSummable {ν : MeasureTheory.Measure ℝ}
    (hν : NormalNumbers.CollatzMirror.IsTwoMapMeasure ν) (h : LevelMassSummable 1) :
    Summable fun x : ℕ => ‖NormalNumbers.CollatzMirror.nuHat ν ((2 : ℝ) ^ x)‖ :=
  summable_axis_of_subsetPhaseSummable hν (subsetPhaseSummable_of_levelMassSummable h)

end NormalNumbers.ConjecturePoolCollatzFourier
