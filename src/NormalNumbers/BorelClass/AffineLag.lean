/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.RadicalDerivative

/-!
# Fixed-lag cancellation for affine quadratic Fourier moments

The tail second moment is reorganized before taking absolute values.  At each
positive lag `d`, all observation times are summed with their signs intact.
This is the finite statistic that a live cancellation argument must control;
the ambient set remains the full set of bounded-height quadratic roots.

No cancellation estimate is asserted here.  In particular, the singleton
`{0}` is recorded as a coherent control showing that such an estimate cannot
hold for arbitrary finite sets.
-/

namespace NormalNumbers.BorelClass.AffineLag

open NormalNumbers AffineFourier AffineSecondMoment RadicalDerivative DecayAeNormal
open scoped BigOperators
attribute [local instance] Classical.propDecidable

private lemma sum_range_square_symmetric {R : Type*} [CommSemiring R]
    (K : ℕ → ℕ → R) (hsym : ∀ i j, K i j = K j i) (N : ℕ) :
    (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, K i j) =
      (∑ i ∈ Finset.range N, K i i) +
        2 * ∑ j ∈ Finset.range N, ∑ i ∈ Finset.range j, K i j := by
  induction N with
  | zero => simp
  | succ N ih =>
      have hswap : (∑ i ∈ Finset.range N, K i N) =
          ∑ i ∈ Finset.range N, K N i := by
        apply Finset.sum_congr rfl
        intro i _
        exact hsym i N
      calc
        (∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1), K i j) =
            (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, K i j) +
              (∑ i ∈ Finset.range N, K i N) +
              (∑ j ∈ Finset.range N, K N j) + K N N := by
                rw [Finset.sum_range_succ]
                simp_rw [Finset.sum_range_succ]
                rw [Finset.sum_add_distrib]
                ring
        _ = ((∑ i ∈ Finset.range N, K i i) +
              2 * ∑ j ∈ Finset.range N, ∑ i ∈ Finset.range j, K i j) +
              (∑ i ∈ Finset.range N, K i N) +
              (∑ j ∈ Finset.range N, K N j) + K N N := by rw [ih]
        _ = (∑ i ∈ Finset.range (N + 1), K i i) +
              2 * ∑ j ∈ Finset.range (N + 1),
                ∑ i ∈ Finset.range j, K i j := by
                rw [Finset.sum_range_succ, Finset.sum_range_succ, hswap]
                ring

private lemma sum_upper_eq_sum_lags {R : Type*} [AddCommMonoid R]
    (F : ℕ → ℕ → R) (N : ℕ) :
    ∑ p ∈ ((Finset.range N ×ˢ Finset.range N).filter (fun p => p.1 < p.2)),
        F p.1 p.2 =
      ∑ d ∈ Finset.Ico 1 N, ∑ i ∈ Finset.range (N - d), F i (i + d) := by
  classical
  let S := ((Finset.Ico 1 N ×ˢ Finset.range N).filter
    (fun p => p.2 < N - p.1))
  have hright :
      (∑ p ∈ S, F p.2 (p.2 + p.1)) =
        ∑ d ∈ Finset.Ico 1 N, ∑ i ∈ Finset.range (N - d), F i (i + d) := by
    simp only [S, Finset.sum_filter, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro d hd
    rw [← Finset.sum_filter]
    apply Finset.sum_congr
    · ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    · intro i _
      rfl
  rw [← hright]
  refine Finset.sum_bij (fun p _ => (p.2 - p.1, p.1)) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_product] at hp ⊢
    rcases hp with ⟨⟨hp1, hp2⟩, hlt⟩
    rw [Finset.mem_range] at hp1 hp2
    exact ⟨⟨Finset.mem_Ico.2 ⟨Nat.sub_pos_of_lt hlt, by omega⟩,
      Finset.mem_range.2 hp1⟩, by omega⟩
  · intro p hp q hq heq
    rw [Finset.mem_filter, Finset.mem_product] at hp hq
    rcases hp with ⟨⟨_, _⟩, hplt⟩
    rcases hq with ⟨⟨_, _⟩, hqlt⟩
    have hfirst : p.1 = q.1 := congrArg Prod.snd heq
    have hdiff : p.2 - p.1 = q.2 - q.1 := congrArg Prod.fst heq
    apply Prod.ext hfirst
    omega
  · intro q hq
    simp only [S, Finset.mem_filter, Finset.mem_product] at hq
    rcases hq with ⟨⟨hqd, hqi⟩, hlt⟩
    let p : ℕ × ℕ := (q.2, q.2 + q.1)
    have hd := Finset.mem_Ico.1 hqd
    have hi := Finset.mem_range.1 hqi
    refine ⟨p, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨Finset.mem_range.2 (by dsimp [p]; omega),
        Finset.mem_range.2 (by dsimp [p]; omega)⟩, by dsimp [p]; omega⟩
    · apply Prod.ext
      · dsimp [p]
        omega
      · rfl
  · intro p hp
    rw [Finset.mem_filter] at hp
    rcases hp with ⟨_, hlt⟩
    simp only
    congr 1
    omega

private lemma sum_nested_upper_eq_sum_lags {R : Type*} [AddCommMonoid R]
    (F : ℕ → ℕ → R) (N : ℕ) :
    (∑ j ∈ Finset.range N, ∑ i ∈ Finset.range j, F i j) =
      ∑ d ∈ Finset.Ico 1 N, ∑ i ∈ Finset.range (N - d), F i (i + d) := by
  rw [← sum_upper_eq_sum_lags F N, Finset.sum_filter, Finset.sum_product,
    Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [show Finset.range j = (Finset.range N).filter (fun i => i < j) by
    ext i
    simp only [Finset.mem_range, Finset.mem_filter]
    constructor
    · intro hij
      exact ⟨hij.trans (Finset.mem_range.1 hj), hij⟩
    · exact fun hi => hi.2]
  rw [Finset.sum_filter]

/-- The signed sum over all observation times at one positive lag. -/
noncomputable def lagSum (S : Finset ℝ) (b N T : ℕ) (h : ℤ) (d : ℕ) : ℂ :=
  ∑ n ∈ Finset.range (N - T - d),
    rootSum S ((h : ℝ) *
      ((b : ℝ) ^ (T + n + d) - (b : ℝ) ^ (T + n)))

/-- The tail-moment majorant obtained by taking a norm only after summing all
times at a fixed lag. -/
noncomputable def lagMomentCost (S : Finset ℝ) (b N T : ℕ) (h : ℤ) : ℝ :=
  (((N - T : ℕ) : ℝ) * S.card +
      2 * ∑ d ∈ Finset.Ico 1 (N - T), ‖lagSum S b N T h d‖) /
    (N : ℝ) ^ 2

private theorem rootSum_neg_re (S : Finset ℝ) (t : ℝ) :
    (rootSum S (-t)).re = (rootSum S t).re := by
  classical
  simp only [rootSum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [show (-t) * x = -(t * x) by ring, ← conj_ee]
  simp

/-- Exact fixed-lag expansion of the tail numerator.  The observation prefix
is shifted away, but normalization remains by the original horizon `N`. -/
@[blueprint (title := "Quadratic-root tail moments reorganize into signed fixed-lag sums")]
theorem tailMoment_eq_lags (S : Finset ℝ) (b N T : ℕ) (h : ℤ) :
    tailMoment S b N T h =
      (((N - T : ℕ) : ℝ) * S.card +
          2 * ∑ d ∈ Finset.Ico 1 (N - T), (lagSum S b N T h d).re) /
        (N : ℝ) ^ 2 := by
  rw [tailMoment_eq]
  congr 1
  let K : ℕ → ℕ → ℝ := fun i j =>
    (rootSum S ((h : ℝ) *
      ((b : ℝ) ^ (T + i) - (b : ℝ) ^ (T + j)))).re
  have hsym : ∀ i j, K i j = K j i := by
    intro i j
    simp only [K]
    rw [show (h : ℝ) * ((b : ℝ) ^ (T + j) - (b : ℝ) ^ (T + i)) =
      -((h : ℝ) * ((b : ℝ) ^ (T + i) - (b : ℝ) ^ (T + j))) by ring,
      rootSum_neg_re]
  have hshift : (∑ m ∈ Finset.Ico T N, ∑ n ∈ Finset.Ico T N,
      (rootSum S ((h : ℝ) * ((b : ℝ) ^ m - (b : ℝ) ^ n))).re) =
      ∑ i ∈ Finset.range (N - T), ∑ j ∈ Finset.range (N - T), K i j := by
    rw [Finset.sum_Ico_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_Ico_eq_sum_range]
  rw [hshift]
  rw [sum_range_square_symmetric K hsym (N - T)]
  have hdiag : (∑ i ∈ Finset.range (N - T), K i i) =
      ((N - T : ℕ) : ℝ) * S.card := by
    simp [K, rootSum, ee]
  have hupper : (∑ j ∈ Finset.range (N - T),
      ∑ i ∈ Finset.range j, K i j) =
      ∑ d ∈ Finset.Ico 1 (N - T), (lagSum S b N T h d).re := by
    rw [sum_nested_upper_eq_sum_lags K (N - T)]
    apply Finset.sum_congr rfl
    intro d hd
    simp only [lagSum, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro n hn
    simp only [K, Nat.add_assoc]
    convert rootSum_neg_re S ((h : ℝ) *
      ((b : ℝ) ^ (T + (n + d)) - (b : ℝ) ^ (T + n))) using 1 <;> ring_nf
  rw [hdiag, hupper]

/-- The fixed-lag norm cost is a genuine upper bound for the tail moment. -/
theorem tailMoment_le_lagMomentCost (S : Finset ℝ) (b N T : ℕ) (h : ℤ) :
    tailMoment S b N T h ≤ lagMomentCost S b N T h := by
  rw [tailMoment_eq_lags]
  unfold lagMomentCost
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  gcongr with d hd
  exact Complex.re_le_norm _

/-- A fixed-lag budget, with the full root set and all allowed signed modes,
implies the existing finite Fourier exception bound. -/
@[blueprint (title := "Signed fixed-lag cancellation controls quadratic Fourier exceptions")]
theorem fourierBadPoints_lt_of_lag_budget {b N T R H M : ℕ} (hTN : T ≤ N)
    {delta : ℝ} (hd : 0 < delta)
    (hbudget : 2 * (modes R).card * (roots H).card * ((T : ℝ) / N) ^ 2 +
      2 * (∑ h ∈ modes R, lagMomentCost (roots H) b N T h) <
        (M : ℝ) ^ 2 * delta ^ 2) :
    (fourierBadPoints b N R delta H).ncard < M ^ 2 := by
  apply fourierBadPoints_lt_of_tail_budget hTN hd
  apply lt_of_le_of_lt _ hbudget
  gcongr with h hh
  exact tailMoment_le_lagMomentCost _ _ _ _ _

/-- The rational singleton is completely coherent at every lag.  This is a
control against claiming signed fixed-lag cancellation for arbitrary sets. -/
@[blueprint (title := "A rational singleton has no fixed-lag cancellation")]
theorem lagSum_singleton_zero (b N T : ℕ) (h : ℤ) (d : ℕ) :
    lagSum {0} b N T h d = ((N - T - d : ℕ) : ℂ) := by
  classical
  simp [lagSum, rootSum, ee]

end NormalNumbers.BorelClass.AffineLag
