/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.FourierDualAsymp
import NormalNumbers.CollatzMirror.FourierThreeAxis
import NormalNumbers.CollatzMirror.FourierTelescope

/-!
# The `3^y` axis read bottom-up: the dual walk with a budget

Lane G, lap 6.

Unroll `ν̂(3^N/2^M)` completely: with `M = Q_0 < Q_1 < ⋯ < Q_N = Q`,

    ν̂(3^N/2^M) = Σ 2^{-(Q-M)} e(Σ_j 3^{N-j}/2^{Q_j}) ν̂(2^{-Q}).

Tao's pairing frees every other level.  Read from the *bottom* (from `Q` down to `M`), the pair
phases are `x_s = 3^{2s+c+1}/2^{P_s - 1}` with `x_{s+1} = 9·2^{b_s} x_s`: the dual cosine walk
`cosF` (`FourierDualWalk`), started at the dyadic phase `3^{c+1}/2^{Q-1}`, run until its total
gap is exactly `Q - M`.  Summing over `N` first (this is what `Σ_t thD` does) removes the
constraint on the number of steps, so the `3^N` side is the budget walk

    budH 0 D x = [D = 0],
    budH (t+1) D x = Σ_{b ≤ D} 2^{-b} realWgt x b · budH t (D - b) (9·2^b x),
    budG D x = Σ_t budH t D x,

at `x = 3^{c+1}/2^D` (`thD_le_tsum_budH`, path reversal by `budH_concat`).  Numerics
(`experiments/collatz_mirror/three_budget_walk_probe.py`): the reversal identity holds to `1e-16`;
`sup_u budG D (u/2^D)` over sampled odd `u` is `0.23, 0.18, 0.10, 0.053` at `D = 10, 40, 100, 160`.

The node `BudgetDecay` (`budG D (u/2^D) ≤ C (D+1)^{-A}`, `A > 1`, every odd `u`) gives
`ThreeWalkSummable`, hence `Σ_y ‖ν̂(3^y)‖ < ∞` and `AxisSummable ν`.  Its proof is a strong
induction on the budget `D`:
* a deep black start (`n`-th shell, `n ≥ N0`) runs `n ≤ (D - 10)/log₂ 36` steps with
  `cosF n x ≤ 1/8` (`cosF_deep_all`, lap 4's `deepDecay` without admissibility); the walk spends
  about `4n ≤ 0.774 D` of the budget, so outside a Chernoff event `D/7` remains, and
  `7^A/8 < 1`;
* every other start reaches a white point within `N0` steps along the all-`b = 2` path, so
  `cosF (N0 + 1) x ≤ 1 - 4^{-N0} γ`, against budget losses `O(1/D)`.
-/

namespace NormalNumbers.ConjecturePoolCollatzFourier

open MeasureTheory Filter Topology Finset
open NormalNumbers.CollatzMirror

/-! ## The budget walk -/

/-- **The budget walk**: `t` pair steps whose gaps sum to exactly `D`, from the phase `x`. -/
noncomputable def budH : ℕ → ℕ → ℝ → ℝ
  | 0, D, _ => if D = 0 then 1 else 0
  | t + 1, D, x => ∑ b ∈ range (D + 1),
      (1 / 2 : ℝ) ^ b * realWgt x b * budH t (D - b) (9 * 2 ^ b * x)

/-- The Pascal law of the gap sum: `P(B_t = D)` for gaps `b ~ (b - 1) 2^{-b}`. -/
noncomputable def pasH : ℕ → ℕ → ℝ
  | 0, D => if D = 0 then 1 else 0
  | t + 1, D => ∑ b ∈ range (D + 1), (1 / 2 : ℝ) ^ b * ((b - 1 : ℕ) : ℝ) * pasH t (D - b)

/-- **The budget walk summed over its length**: the walk killed at total gap exactly `D`. -/
noncomputable def budG (D : ℕ) (x : ℝ) : ℝ := ∑ t ∈ range (D + 1), budH t D x

theorem budH_zero (D : ℕ) (x : ℝ) : budH 0 D x = if D = 0 then 1 else 0 := by rw [budH]

theorem budH_succ (t D : ℕ) (x : ℝ) : budH (t + 1) D x = ∑ b ∈ range (D + 1),
    (1 / 2 : ℝ) ^ b * realWgt x b * budH t (D - b) (9 * 2 ^ b * x) := by rw [budH]

theorem pasH_zero (D : ℕ) : pasH 0 D = if D = 0 then 1 else 0 := by rw [pasH]

theorem pasH_succ (t D : ℕ) : pasH (t + 1) D = ∑ b ∈ range (D + 1),
    (1 / 2 : ℝ) ^ b * ((b - 1 : ℕ) : ℝ) * pasH t (D - b) := by rw [pasH]

theorem realWgt_eq_zero_of_le_one {b : ℕ} (hb : b ≤ 1) (x : ℝ) : realWgt x b = 0 := by
  unfold realWgt
  rw [if_neg (by omega), Nat.sub_eq_zero_of_le hb, Nat.cast_zero]

theorem budH_nonneg (t D : ℕ) (x : ℝ) : 0 ≤ budH t D x := by
  induction t generalizing D x with
  | zero => rw [budH_zero]; split_ifs <;> norm_num
  | succ t ih =>
    rw [budH_succ]
    exact sum_nonneg fun b _ =>
      mul_nonneg (mul_nonneg (by positivity) (realWgt_nonneg x b)) (ih _ _)

theorem pasH_nonneg (t D : ℕ) : 0 ≤ pasH t D := by
  induction t generalizing D with
  | zero => rw [pasH_zero]; split_ifs <;> norm_num
  | succ t ih =>
    rw [pasH_succ]
    exact sum_nonneg fun b _ => mul_nonneg (by positivity) (ih _)

theorem budH_le_pasH (t D : ℕ) (x : ℝ) : budH t D x ≤ pasH t D := by
  induction t generalizing D x with
  | zero => rw [budH_zero, pasH_zero]
  | succ t ih =>
    rw [budH_succ, pasH_succ]
    refine sum_le_sum fun b _ => ?_
    have h1 := realWgt_le x b
    have h2 := ih (D - b) (9 * 2 ^ b * x)
    have h3 := budH_nonneg t (D - b) (9 * 2 ^ b * x)
    have h4 := realWgt_nonneg x b
    have h5 : (0 : ℝ) ≤ (1 / 2) ^ b := by positivity
    have h6 : (0 : ℝ) ≤ ((b - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    calc (1 / 2 : ℝ) ^ b * realWgt x b * budH t (D - b) (9 * 2 ^ b * x)
        ≤ (1 / 2 : ℝ) ^ b * ((b - 1 : ℕ) : ℝ) * budH t (D - b) (9 * 2 ^ b * x) := by gcongr
      _ ≤ (1 / 2 : ℝ) ^ b * ((b - 1 : ℕ) : ℝ) * pasH t (D - b) := by gcongr

/-- Every step spends at least `2` of the budget. -/
theorem budH_eq_zero_of_lt {t D : ℕ} (h : D < 2 * t) (x : ℝ) : budH t D x = 0 := by
  induction t generalizing D x with
  | zero => omega
  | succ t ih =>
    rw [budH_succ]
    refine sum_eq_zero fun b hb => ?_
    rw [mem_range] at hb
    by_cases hb1 : b ≤ 1
    · rw [realWgt_eq_zero_of_le_one hb1, mul_zero, zero_mul]
    · rw [ih (by omega), mul_zero]

theorem pasH_eq_zero_of_lt {t D : ℕ} (h : D < 2 * t) : pasH t D = 0 := by
  induction t generalizing D with
  | zero => omega
  | succ t ih =>
    rw [pasH_succ]
    refine sum_eq_zero fun b hb => ?_
    rw [mem_range] at hb
    by_cases hb1 : b ≤ 1
    · rw [Nat.sub_eq_zero_of_le hb1, Nat.cast_zero, mul_zero, zero_mul]
    · rw [ih (by omega), mul_zero]

theorem budH_one (d : ℕ) (y : ℝ) : budH 1 d y = (1 / 2 : ℝ) ^ d * realWgt y d := by
  rw [budH_succ, Finset.sum_eq_single d]
  · rw [Nat.sub_self, budH_zero, if_pos rfl, mul_one]
  · intro b hb hbd
    rw [mem_range] at hb
    rw [budH_zero, if_neg (by omega), mul_zero]
  · intro h; simp at h

/-- **Concatenation**: the phase after `n` steps depends only on the budget spent. -/
theorem budH_concat (n s D : ℕ) (x : ℝ) : budH (n + s) D x =
    ∑ a ∈ range (D + 1), budH n a x * budH s (D - a) (9 ^ n * 2 ^ a * x) := by
  induction n generalizing D x with
  | zero =>
    rw [Nat.zero_add, Finset.sum_eq_single 0]
    · simp [budH_zero]
    · intro a _ ha; rw [budH_zero, if_neg ha, zero_mul]
    · intro h; simp at h
  | succ n ih =>
    rw [show n + 1 + s = (n + s) + 1 by ring, budH_succ]
    set g : ℕ → ℕ → ℝ := fun b a => (1 / 2 : ℝ) ^ b * realWgt x b *
      (budH n a (9 * 2 ^ b * x) * budH s (D - b - a) (9 ^ n * 2 ^ a * (9 * 2 ^ b * x))) with hg
    calc ∑ b ∈ range (D + 1), (1 / 2 : ℝ) ^ b * realWgt x b * budH (n + s) (D - b) (9 * 2 ^ b * x)
        = ∑ b ∈ range (D + 1), ∑ a ∈ range (D + 1 - b), g b a := by
          refine sum_congr rfl fun b hb => ?_
          rw [mem_range] at hb
          rw [ih, mul_sum, show D - b + 1 = D + 1 - b by omega]
      _ = ∑ m ∈ range (D + 1), ∑ k ∈ range (m + 1), g k (m - k) :=
          (Finset.sum_range_diag_flip (D + 1) g).symm
      _ = ∑ m ∈ range (D + 1), budH (n + 1) m x * budH s (D - m) (9 ^ (n + 1) * 2 ^ m * x) := by
          refine sum_congr rfl fun m hm => ?_
          rw [mem_range] at hm
          rw [budH_succ, sum_mul]
          refine sum_congr rfl fun k hk => ?_
          rw [mem_range] at hk
          simp only [hg]
          have h1 : D - k - (m - k) = D - m := by omega
          have h2 : (9 : ℝ) ^ n * 2 ^ (m - k) * (9 * 2 ^ k * x) = 9 ^ (n + 1) * 2 ^ m * x := by
            have : (2 : ℝ) ^ (m - k) * 2 ^ k = 2 ^ m := by
              rw [← pow_add, Nat.sub_add_cancel (by omega)]
            rw [pow_succ]
            calc (9 : ℝ) ^ n * 2 ^ (m - k) * (9 * 2 ^ k * x)
                = 9 ^ n * 9 * (2 ^ (m - k) * 2 ^ k) * x := by ring
              _ = 9 ^ n * 9 * 2 ^ m * x := by rw [this]
          rw [h1, h2]
          ring

/-- The last step: `budH (t+1) D x = Σ_a budH t a x 2^{-(D-a)} realWgt (9^t 2^a x) (D-a)`. -/
theorem budH_last (t D : ℕ) (x : ℝ) : budH (t + 1) D x = ∑ a ∈ range (D + 1),
    budH t a x * ((1 / 2 : ℝ) ^ (D - a) * realWgt (9 ^ t * 2 ^ a * x) (D - a)) := by
  rw [budH_concat t 1 D x]
  refine sum_congr rfl fun a _ => ?_
  rw [budH_one]

/-- The budget walk is below the free walk. -/
theorem sum_budH_le_cosF (t L : ℕ) (x : ℝ) : ∑ D ∈ range L, budH t D x ≤ cosF t x := by
  induction t generalizing L x with
  | zero =>
    rw [cosF_zero]
    rcases Nat.eq_zero_or_pos L with h | h
    · subst h; simp
    · rw [Finset.sum_eq_single 0]
      · rw [budH_zero, if_pos rfl]
      · intro b _ hb; rw [budH_zero, if_neg hb]
      · intro h0; simp at h0; omega
  | succ t ih =>
    simp_rw [budH_succ]
    set f : ℕ → ℕ → ℝ := fun b k => (1 / 2 : ℝ) ^ b * realWgt x b * budH t k (9 * 2 ^ b * x)
      with hf
    have hc : ∀ b, 0 ≤ (1 / 2 : ℝ) ^ b * realWgt x b := fun b =>
      mul_nonneg (by positivity) (realWgt_nonneg x b)
    calc ∑ D ∈ range L, ∑ b ∈ range (D + 1), (1 / 2 : ℝ) ^ b * realWgt x b *
          budH t (D - b) (9 * 2 ^ b * x)
        = ∑ b ∈ range L, ∑ k ∈ range (L - b), f b k := Finset.sum_range_diag_flip L f
      _ = ∑ b ∈ range L, (1 / 2 : ℝ) ^ b * realWgt x b *
            ∑ k ∈ range (L - b), budH t k (9 * 2 ^ b * x) := by
          simp_rw [hf, mul_sum]
      _ ≤ ∑ b ∈ range L, (1 / 2 : ℝ) ^ b * realWgt x b * cosF t (9 * 2 ^ b * x) := by
          refine sum_le_sum fun b _ => ?_
          exact mul_le_mul_of_nonneg_left (ih _ _) (hc b)
      _ ≤ ∑' b, (1 / 2 : ℝ) ^ b * realWgt x b * cosF t (9 * 2 ^ b * x) :=
          (cosF_bounds t x).2.2.sum_le_tsum _
            (fun b _ => mul_nonneg (hc b) (cosF_nonneg _ _))
      _ = cosF (t + 1) x := (cosF_succ t x).symm

/-- The hitting probability of a level is at most one. -/
theorem sum_range_pasH_le_one (D : ℕ) : ∀ L : ℕ, ∑ t ∈ range L, pasH t D ≤ 1 := by
  induction D using Nat.strong_induction_on with
  | _ D ih =>
    intro L
    rcases Nat.eq_zero_or_pos L with hL | hL
    · subst hL; simp
    obtain ⟨L, rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
    rw [Finset.sum_range_succ']
    simp_rw [pasH_succ]
    rw [Finset.sum_comm]
    have hp : ∀ b, 0 ≤ (1 / 2 : ℝ) ^ b * ((b - 1 : ℕ) : ℝ) := fun b => by positivity
    have hmain : ∑ b ∈ range (D + 1), ∑ t ∈ range L,
        (1 / 2 : ℝ) ^ b * ((b - 1 : ℕ) : ℝ) * pasH t (D - b)
          ≤ ∑ b ∈ range (D + 1), (1 / 2 : ℝ) ^ b * ((b - 1 : ℕ) : ℝ) := by
      refine sum_le_sum fun b hb => ?_
      rw [← mul_sum]
      rcases Nat.eq_zero_or_pos b with h0 | hpos
      · subst h0; simp
      · rw [mem_range] at hb
        rcases Nat.eq_zero_or_pos D with hD | hD
        · omega
        exact mul_le_of_le_one_right (hp b) (ih (D - b) (by omega) L)
    have htot : ∑ b ∈ range (D + 1), (1 / 2 : ℝ) ^ b * ((b - 1 : ℕ) : ℝ) ≤ 1 := by
      exact (summable_pascal.sum_le_tsum _ (fun b _ => hp b)).trans_eq tsum_pascal
    rcases Nat.eq_zero_or_pos D with hD | hD
    · subst hD
      have h0 : ∑ b ∈ range (0 + 1), ∑ t ∈ range L,
          (1 / 2 : ℝ) ^ b * ((b - 1 : ℕ) : ℝ) * pasH t (0 - b) = 0 := by simp
      rw [h0, pasH_zero, if_pos rfl]; norm_num
    · rw [pasH_zero, if_neg (by omega), add_zero]
      exact hmain.trans htot

theorem budG_le_one (D : ℕ) (x : ℝ) : budG D x ≤ 1 :=
  (sum_le_sum fun t _ => budH_le_pasH t D x).trans (sum_range_pasH_le_one D (D + 1))

theorem budG_nonneg (D : ℕ) (x : ℝ) : 0 ≤ budG D x :=
  sum_nonneg fun t _ => budH_nonneg t D x

/-- The truncation of `budG` at any length is below `budG`. -/
theorem sum_range_budH_le_budG (N D : ℕ) (y : ℝ) : ∑ s ∈ range N, budH s D y ≤ budG D y := by
  unfold budG
  rcases le_total N (D + 1) with h | h
  · exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 h)
      (fun s _ _ => budH_nonneg s D y)
  · rw [← Finset.sum_range_add_sum_Ico _ h]
    have : ∑ s ∈ Ico (D + 1) N, budH s D y = 0 :=
      sum_eq_zero fun s hs => budH_eq_zero_of_lt (by rw [mem_Ico] at hs; omega) y
    rw [this, add_zero]

/-- One gap: `E r^b = (r/(2-r))^2` (partial sums). -/
theorem sum_pascal_mul_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr2 : r < 2) (L : ℕ) :
    ∑ b ∈ range L, (1 / 2 : ℝ) ^ b * ((b - 1 : ℕ) : ℝ) * r ^ b ≤ (r / (2 - r)) ^ 2 := by
  set q : ℝ := r / 2 with hq
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  have hq1 : q < 1 := by rw [hq, div_lt_one (by norm_num)]; exact hr2
  have hgeo : Summable (fun c : ℕ => (c : ℝ) * q ^ c) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1
      (by rw [Real.norm_eq_abs, abs_of_nonneg hq0]; exact hq1)
  calc ∑ b ∈ range L, (1 / 2 : ℝ) ^ b * ((b - 1 : ℕ) : ℝ) * r ^ b
      = ∑ b ∈ range L, ((b - 1 : ℕ) : ℝ) * q ^ b := by
        refine sum_congr rfl fun b _ => ?_
        rw [hq, div_eq_mul_one_div r 2, mul_pow]; ring
    _ ≤ ∑ b ∈ range (L + 1), ((b - 1 : ℕ) : ℝ) * q ^ b :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
          (fun _ _ _ => by positivity)
    _ = q * ∑ c ∈ range L, (c : ℝ) * q ^ c := by
        rw [sum_range_succ', mul_sum]
        simp only [Nat.zero_sub, Nat.cast_zero, zero_mul, add_zero, Nat.add_sub_cancel]
        refine sum_congr rfl fun c _ => ?_
        ring
    _ ≤ q * (q / (1 - q) ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ hq0
        rw [← tsum_coe_mul_geometric_of_norm_lt_one
          (by rw [Real.norm_eq_abs, abs_of_nonneg hq0]; exact hq1)]
        exact hgeo.sum_le_tsum _ (fun c _ => by positivity)
    _ = (r / (2 - r)) ^ 2 := by
        have h2 : (2 : ℝ) - r ≠ 0 := by linarith
        have h1 : (1 : ℝ) - q ≠ 0 := by linarith
        rw [hq]
        field_simp

/-- **The exponential moment of the gap sum**: `E r^{B_t} ≤ (r/(2-r))^{2t}` for `0 ≤ r < 2`. -/
theorem sum_pasH_mul_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr2 : r < 2) (t L : ℕ) :
    ∑ D ∈ range L, pasH t D * r ^ D ≤ (r / (2 - r)) ^ (2 * t) := by
  induction t generalizing L with
  | zero =>
    rw [mul_zero, pow_zero]
    rcases Nat.eq_zero_or_pos L with h | h
    · subst h; simp
    · rw [Finset.sum_eq_single 0]
      · rw [pasH_zero, if_pos rfl, pow_zero, mul_one]
      · intro b _ hb; rw [pasH_zero, if_neg hb, zero_mul]
      · intro h0; simp at h0; omega
  | succ t ih =>
    set f : ℕ → ℕ → ℝ := fun b k => (1 / 2 : ℝ) ^ b * ((b - 1 : ℕ) : ℝ) * r ^ b *
      (pasH t k * r ^ k) with hf
    have hp : ∀ b, 0 ≤ (1 / 2 : ℝ) ^ b * ((b - 1 : ℕ) : ℝ) * r ^ b := fun b => by positivity
    calc ∑ D ∈ range L, pasH (t + 1) D * r ^ D
        = ∑ D ∈ range L, ∑ b ∈ range (D + 1), f b (D - b) := by
          refine sum_congr rfl fun D _ => ?_
          rw [pasH_succ, sum_mul]
          refine sum_congr rfl fun b hb => ?_
          rw [mem_range] at hb
          simp only [hf]
          rw [show r ^ D = r ^ b * r ^ (D - b) by rw [← pow_add, Nat.add_sub_cancel' (by omega)]]
          ring
      _ = ∑ b ∈ range L, ∑ k ∈ range (L - b), f b k := Finset.sum_range_diag_flip L f
      _ = ∑ b ∈ range L, (1 / 2 : ℝ) ^ b * ((b - 1 : ℕ) : ℝ) * r ^ b *
            ∑ k ∈ range (L - b), pasH t k * r ^ k := by simp_rw [hf, mul_sum]
      _ ≤ ∑ b ∈ range L, (1 / 2 : ℝ) ^ b * ((b - 1 : ℕ) : ℝ) * r ^ b *
            (r / (2 - r)) ^ (2 * t) :=
          sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (ih _) (hp b)
      _ = (∑ b ∈ range L, (1 / 2 : ℝ) ^ b * ((b - 1 : ℕ) : ℝ) * r ^ b) *
            (r / (2 - r)) ^ (2 * t) := by rw [sum_mul]
      _ ≤ (r / (2 - r)) ^ 2 * (r / (2 - r)) ^ (2 * t) :=
          mul_le_mul_of_nonneg_right (sum_pascal_mul_pow_le hr0 hr2 L) (by
            have : 0 ≤ r / (2 - r) := div_nonneg hr0 (by linarith)
            positivity)
      _ = (r / (2 - r)) ^ (2 * (t + 1)) := by rw [← pow_add]; ring_nf

/-- **Chernoff**: `P(B_t ≥ m) ≤ (r/(2-r))^{2t} / r^m` for `1 ≤ r < 2`. -/
theorem sum_pasH_tail_le {r : ℝ} (hr1 : 1 ≤ r) (hr2 : r < 2) (t m L : ℕ) :
    ∑ D ∈ Ico m L, pasH t D ≤ (r / (2 - r)) ^ (2 * t) / r ^ m := by
  have hr0 : 0 < r := by linarith
  rw [le_div_iff₀ (by positivity), sum_mul]
  calc ∑ D ∈ Ico m L, pasH t D * r ^ m ≤ ∑ D ∈ Ico m L, pasH t D * r ^ D := by
        refine sum_le_sum fun D hD => ?_
        rw [mem_Ico] at hD
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr1 hD.1) (pasH_nonneg t D)
    _ ≤ ∑ D ∈ range L, pasH t D * r ^ D :=
        sum_le_sum_of_subset_of_nonneg (fun D hD => by
          rw [mem_Ico] at hD; rw [mem_range]; exact hD.2)
          (fun D _ _ => mul_nonneg (pasH_nonneg t D) (by positivity))
    _ ≤ (r / (2 - r)) ^ (2 * t) := sum_pasH_mul_pow_le hr0.le hr2 t L

/-- **Splitting the killed walk after `K` steps.** -/
theorem budG_le_split (K D : ℕ) (x : ℝ) : budG D x ≤ ∑ t ∈ range K, pasH t D +
    ∑ a ∈ range (D + 1), budH K a x * budG (D - a) (9 ^ K * 2 ^ a * x) := by
  calc budG D x ≤ ∑ t ∈ range (K + (D + 1)), budH t D x := by
        unfold budG
        exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
          (fun t _ _ => budH_nonneg t D x)
    _ = ∑ t ∈ range K, budH t D x + ∑ s ∈ range (D + 1), budH (K + s) D x := sum_range_add _ _ _
    _ ≤ ∑ t ∈ range K, pasH t D + ∑ a ∈ range (D + 1),
          budH K a x * budG (D - a) (9 ^ K * 2 ^ a * x) := by
        refine add_le_add (sum_le_sum fun t _ => budH_le_pasH t D x) ?_
        simp_rw [budH_concat]
        rw [Finset.sum_comm]
        refine sum_le_sum fun a _ => ?_
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_range_budH_le_budG _ _ _) (budH_nonneg K a x)

/-! ## The edge to `ThreeWalkSummable` -/

/-- The pair weight is below the dual-walk weight at gap `n + 2`, phase written bottom-up. -/
theorem thW_le_realWgt (N M n : ℕ) :
    thW N M n ≤ realWgt (2 * 3 ^ (N + 1) / 2 ^ (M + (n + 2))) (n + 2) := by
  rcases n with _ | _ | n
  · simp [thW, realWgt]
  · have hph : (2 : ℝ) * 3 ^ (N + 1) / 2 ^ (M + (0 + 1 + 2)) = 3 ^ (N + 1) / 2 ^ (M + (0 + 1) + 1) := by
      rw [show M + (0 + 1 + 2) = (M + (0 + 1) + 1) + 1 by omega, pow_succ]
      field_simp
      ring
    unfold thW realWgt
    rw [if_neg (by omega), if_pos (by omega), hph]
    simp
  · have h1 := thW_le N M (n + 1 + 1)
    have h2 : realWgt (2 * 3 ^ (N + 1) / 2 ^ (M + (n + 1 + 1 + 2))) (n + 1 + 1 + 2) =
        ((n + 1 + 1 : ℕ) : ℝ) + 1 := by
      unfold realWgt
      rw [if_neg (by omega), show n + 1 + 1 + 2 - 1 = (n + 1 + 1) + 1 by omega]
      push_cast; ring
    rw [h2]; exact h1

/-- The budget walk is summable in its budget, at any budget-dependent phase. -/
theorem summable_budH (t : ℕ) (φ : ℕ → ℝ) : Summable (fun D => budH t D (φ D)) := by
  refine summable_of_sum_range_le (c := 1) (fun D => budH_nonneg _ _ _) (fun L => ?_)
  calc ∑ D ∈ range L, budH t D (φ D) ≤ ∑ D ∈ range L, pasH t D * (1 : ℝ) ^ D :=
        sum_le_sum fun D _ => by rw [one_pow, mul_one]; exact budH_le_pasH _ _ _
    _ ≤ (1 / (2 - 1)) ^ (2 * t) := sum_pasH_mul_pow_le (by norm_num) (by norm_num) t L
    _ = 1 := by norm_num

/-- **Path reversal**: the top-down cosine majorant of `ν̂(3^{2t+c}/2^M)` is the bottom-up budget
walk summed over the final exponent `M + D`. -/
theorem thD_le_tsum_budH (c t M : ℕ) :
    thD c t M ≤ ∑' D : ℕ, budH t D (2 * 3 ^ (c + 1) / 2 ^ (M + D)) := by
  induction t generalizing M with
  | zero =>
    rw [thD_zero, tsum_eq_single 0 (fun D hD => by rw [budH_zero, if_neg hD]), budH_zero,
      if_pos rfl]
  | succ t ih =>
    set F : ℕ → ℕ → ℝ := fun b k => (1 / 2 : ℝ) ^ b *
      realWgt (2 * 3 ^ (2 * t + c + 1) / 2 ^ (M + b)) b *
      budH t k (2 * 3 ^ (c + 1) / 2 ^ (M + b + k)) with hF
    have hF0 : ∀ b k, 0 ≤ F b k := fun b k =>
      mul_nonneg (mul_nonneg (by positivity) (realWgt_nonneg _ _)) (budH_nonneg _ _ _)
    have hdiag : ∀ D, budH (t + 1) D (2 * 3 ^ (c + 1) / 2 ^ (M + D)) =
        ∑ b ∈ range (D + 1), F b (D - b) := by
      intro D
      rw [budH_last, ← Finset.sum_range_reflect]
      refine sum_congr rfl fun b hb => ?_
      rw [mem_range] at hb
      simp only [hF]
      have e1 : D + 1 - 1 - b = D - b := by omega
      have e2 : D - (D - b) = b := by omega
      have e3 : M + b + (D - b) = M + D := by omega
      have e4 : (9 : ℝ) ^ t * 2 ^ (D - b) * (2 * 3 ^ (c + 1) / 2 ^ (M + D)) =
          2 * 3 ^ (2 * t + c + 1) / 2 ^ (M + b) := by
        have h2 : (2 : ℝ) ^ (M + D) = 2 ^ (M + b) * 2 ^ (D - b) := by
          rw [← pow_add]; congr 1; omega
        have h3 : (3 : ℝ) ^ (2 * t + c + 1) = 9 ^ t * 3 ^ (c + 1) := by
          rw [show 2 * t + c + 1 = 2 * t + (c + 1) by ring, pow_add, pow_mul]; norm_num
        rw [h2, h3]
        field_simp
      rw [e1, e2, e3, e4]
      ring
    have hsumm1 : Summable (fun D => budH (t + 1) D (2 * 3 ^ (c + 1) / 2 ^ (M + D))) :=
      summable_budH _ _
    rw [thD_succ]
    refine Real.tsum_le_of_sum_range_le
      (fun n => mul_nonneg (mul_nonneg (by positivity) (thW_nonneg _ _ _))
        (thD_bounds c t _).1) (fun L => ?_)
    have hin : ∀ n, Summable (fun k => F (n + 2) k) := fun n =>
      (summable_budH t (fun k => 2 * 3 ^ (c + 1) / 2 ^ (M + (n + 2) + k))).mul_left _
    calc ∑ n ∈ range L, (1 / 2 : ℝ) ^ (n + 2) * thW (2 * t + c) M n * thD c t (M + n + 2)
        ≤ ∑ n ∈ range L, ∑' k, F (n + 2) k := by
          refine sum_le_sum fun n _ => ?_
          rw [show M + n + 2 = M + (n + 2) by omega]
          simp only [hF]
          rw [tsum_mul_left]
          have hw := thW_le_realWgt (2 * t + c) M n
          have hd := ih (M + (n + 2))
          have h0 := (thD_bounds c t (M + (n + 2))).1
          exact mul_le_mul (mul_le_mul_of_nonneg_left hw (by positivity)) hd h0
            (mul_nonneg (by positivity) (realWgt_nonneg _ _))
      _ = ∑' k, ∑ n ∈ range L, F (n + 2) k := (Summable.tsum_finsetSum fun n _ => hin n).symm
      _ ≤ ∑' D, budH (t + 1) D (2 * 3 ^ (c + 1) / 2 ^ (M + D)) := by
          refine Real.tsum_le_of_sum_range_le (fun k => sum_nonneg fun n _ => hF0 _ _)
            (fun K => ?_)
          set P := L + 2 + K
          set H : ℕ → ℝ := fun b => ∑ k ∈ range (P - b), F b k with hH
          have hH0 : ∀ b, 0 ≤ H b := fun b => sum_nonneg fun k _ => hF0 _ _
          calc ∑ k ∈ range K, ∑ n ∈ range L, F (n + 2) k
              = ∑ n ∈ range L, ∑ k ∈ range K, F (n + 2) k := Finset.sum_comm
            _ ≤ ∑ n ∈ range L, H (n + 2) := by
                refine sum_le_sum fun n hn => ?_
                rw [mem_range] at hn
                exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
                  (fun k _ _ => hF0 _ _)
            _ ≤ ∑ b ∈ range (L + 2), H b := by
                rw [sum_range_succ', sum_range_succ']
                have := hH0 0; have := hH0 (0 + 1)
                linarith
            _ ≤ ∑ b ∈ range P, H b :=
                sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
                  (fun b _ _ => hH0 b)
            _ = ∑ D ∈ range P, ∑ b ∈ range (D + 1), F b (D - b) :=
                (Finset.sum_range_diag_flip P F).symm
            _ = ∑ D ∈ range P, budH (t + 1) D (2 * 3 ^ (c + 1) / 2 ^ (M + D)) := by
                simp_rw [hdiag]
            _ ≤ _ := hsumm1.sum_le_tsum _ (fun D _ => budH_nonneg _ _ _)

/-- **Node (lap 6): the budget walk decays at dyadic starts.**  Proved: `budgetDecay` (lap 6), with
`A = 21/20`; edge to `ThreeWalkSummable`: `threeWalkSummable_of_budgetDecay` (lap 7).  Plan in the
module docstring.  Evidence:
`three_budget_walk_probe.py` (path-reversal control `1e-16`; sampled sup `0.053` at `D = 160`). -/
def BudgetDecay : Prop :=
  ∃ C A : ℝ, 1 < A ∧ ∀ D : ℕ, ∀ u : ℤ, Odd u →
    budG D ((u : ℝ) / 2 ^ D) ≤ C / ((D : ℝ) + 1) ^ A

/-- **Edge: `BudgetDecay → ThreeWalkSummable`.** -/
theorem threeWalkSummable_of_budgetDecay (h : BudgetDecay) : ThreeWalkSummable := by
  obtain ⟨C, A, hA, hC⟩ := h
  intro c _
  set f : ℕ × ℕ → ℝ := fun p => budH p.1 p.2 (2 * 3 ^ (c + 1) / 2 ^ (1 + p.2)) with hf
  have hf0 : 0 ≤ f := fun p => budH_nonneg _ _ _
  have hodd : Odd ((3 : ℤ) ^ (c + 1)) := Odd.pow (by decide)
  have hphase : ∀ D : ℕ, (2 : ℝ) * 3 ^ (c + 1) / 2 ^ (1 + D) =
      (((3 : ℤ) ^ (c + 1) : ℤ) : ℝ) / 2 ^ D := by
    intro D; push_cast; rw [pow_add]; field_simp; ring
  have hcol : ∀ D, ∑' t, f (t, D) = budG D ((((3 : ℤ) ^ (c + 1) : ℤ) : ℝ) / 2 ^ D) := by
    intro D
    rw [tsum_eq_sum (s := range (D + 1)) (fun t ht => by
      rw [mem_range] at ht
      exact budH_eq_zero_of_lt (by omega) _)]
    unfold budG
    simp only [hf, hphase]
  have hp : Summable (fun D : ℕ => C / ((D : ℝ) + 1) ^ A) := by
    have h1 := (Real.summable_one_div_nat_add_rpow 1 A).2 hA
    refine (h1.mul_left C).congr fun D => ?_
    rw [abs_of_pos (by positivity)]
    ring
  have hg : Summable (fun p : ℕ × ℕ => f p.swap) := by
    rw [summable_prod_of_nonneg (f := fun p : ℕ × ℕ => f p.swap) (fun p => hf0 p.swap)]
    refine ⟨fun D => summable_of_ne_finset_zero (s := range (D + 1)) (fun t ht => by
      rw [mem_range] at ht
      exact budH_eq_zero_of_lt (by simp only [Prod.swap_prod_mk]; omega) _), ?_⟩
    refine Summable.of_nonneg_of_le (fun D => tsum_nonneg fun t => hf0 _) (fun D => ?_) hp
    simp only [Prod.swap_prod_mk]
    rw [hcol]
    exact hC D _ hodd
  have hfs : Summable f := by simpa using hg.prod_symm
  have hrow := ((summable_prod_of_nonneg hf0).1 hfs).2
  exact Summable.of_nonneg_of_le (fun t => (thD_bounds c t 1).1)
    (fun t => thD_le_tsum_budH c t 1) hrow

/-! ## The budget induction -/

/-- A white point along the all-`b = 2` path: if `36^k x` is white, the walk loses `γ/4^k` within
`k + 1` steps. -/
theorem cosF_le_of_white_iter (k : ℕ) : ∀ x : ℝ, epsW < |36 ^ k * x - round (36 ^ k * x)| →
    ∀ t : ℕ, k + 1 ≤ t → cosF t x ≤ 1 - gamW / 4 ^ k := by
  induction k with
  | zero =>
    intro x hx t ht
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    rw [pow_zero, one_mul] at hx
    have h1 := cosF_succ_le s x 1 (fun b => cosF_le_one s _)
    have hcos := abs_cos_le_of_white hx
    have : 1 - (1 - |Real.cos (Real.pi * x)|) / 4 ≤ 1 - gamW := by unfold gamW; linarith
    rw [pow_zero, div_one]
    linarith
  | succ k ih =>
    intro x hx t ht
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    have hchild : cosF s (9 * 2 ^ 2 * x) ≤ 1 - gamW / 4 ^ k := by
      refine ih _ ?_ s (by omega)
      have : (36 : ℝ) ^ k * (9 * 2 ^ 2 * x) = 36 ^ (k + 1) * x := by rw [pow_succ]; ring
      rw [this]; exact hx
    rw [cosF_succ]
    have hsI : Summable (fun b : ℕ => if b = 2 then gamW / 4 ^ (k + 1) else 0) :=
      summable_of_ne_finset_zero (s := {2}) (fun b hb => by
        simp only [Finset.mem_singleton] at hb
        simp [hb])
    have hle : ∀ b : ℕ, (1 / 2 : ℝ) ^ b * realWgt x b * cosF s (9 * 2 ^ b * x) ≤
        (1 / 2 : ℝ) ^ b * realWgt x b - (if b = 2 then gamW / 4 ^ (k + 1) else 0) := by
      intro b
      split_ifs with hb
      · subst hb
        have hw : realWgt x 2 = 1 := by unfold realWgt; norm_num
        rw [hw]
        have : (4 : ℝ) ^ (k + 1) = 4 ^ k * 4 := pow_succ 4 k
        rw [this]
        have h4 : (0 : ℝ) < 4 ^ k := by positivity
        have e : (1 / 2 : ℝ) ^ 2 * 1 - gamW / (4 ^ k * 4) = (1 / 4) * (1 - gamW / 4 ^ k) := by
          field_simp; ring
        rw [e]
        nlinarith
      · have := cosF_le_one s (9 * 2 ^ b * x)
        have h0 := mul_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2) ^ b) (realWgt_nonneg x b)
        nlinarith
    calc ∑' b : ℕ, (1 / 2 : ℝ) ^ b * realWgt x b * cosF s (9 * 2 ^ b * x)
        ≤ ∑' b : ℕ, ((1 / 2 : ℝ) ^ b * realWgt x b - (if b = 2 then gamW / 4 ^ (k + 1) else 0)) :=
          (cosF_bounds s x).2.2.tsum_le_tsum hle ((summable_realWgt x).sub hsI)
      _ = ∑' b : ℕ, (1 / 2 : ℝ) ^ b * realWgt x b - gamW / 4 ^ (k + 1) := by
          rw [Summable.tsum_sub (summable_realWgt x) hsI, tsum_ite_eq]
      _ ≤ 1 - gamW / 4 ^ (k + 1) := by
          rw [tsum_realWgt]
          have := Real.abs_cos_le_one (Real.pi * x)
          linarith

/-- At a dyadic phase with odd numerator the distance to the nearest integer is `≥ 2^{-D}`. -/
theorem abs_sub_round_dyadic {D : ℕ} (hD : 1 ≤ D) {u : ℤ} (hu : Odd u) :
    1 / (2 : ℝ) ^ D ≤ |(u : ℝ) / 2 ^ D - round ((u : ℝ) / 2 ^ D)| := by
  set k := round ((u : ℝ) / 2 ^ D)
  have h2 : (0 : ℝ) < 2 ^ D := by positivity
  have e : (u : ℝ) / 2 ^ D - k = ((u - 2 ^ D * k : ℤ) : ℝ) / 2 ^ D := by
    push_cast; field_simp
  rw [e, abs_div, abs_of_pos h2, div_le_div_iff_of_pos_right h2]
  have hne : u - 2 ^ D * k ≠ 0 := by
    intro h
    have h2u : (2 : ℤ) ∣ u := by
      rw [sub_eq_zero] at h
      rw [h]
      exact Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) k
    exact (Int.not_even_iff_odd.mpr hu) (even_iff_two_dvd.mpr h2u)
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs hne

/-- The child phases stay dyadic with odd numerator. -/
theorem child_dyadic (K D a : ℕ) (ha : a ≤ D) (u : ℤ) :
    9 ^ K * 2 ^ a * ((u : ℝ) / 2 ^ D) = (((9 : ℤ) ^ K * u : ℤ) : ℝ) / 2 ^ (D - a) := by
  have h : (2 : ℝ) ^ D = 2 ^ a * 2 ^ (D - a) := by rw [← pow_add, Nat.add_sub_cancel' ha]
  rw [h]
  push_cast
  field_simp

/-- The main sum after a split, against a bound `B1` below the cut `m` and `1` above it. -/
theorem sum_budH_mul_le {K D m : ℕ} (hK : 1 ≤ K) (hm : m ≤ D + 1) (x : ℝ) {F : ℕ → ℝ} {B1 : ℝ}
    (hB1 : 0 ≤ B1) (hF1 : ∀ a, F a ≤ 1) (hFm : ∀ a, 1 ≤ a → a < m → F a ≤ B1) :
    ∑ a ∈ range (D + 1), budH K a x * F a ≤ B1 * cosF K x + ∑ a ∈ Ico m (D + 1), pasH K a := by
  rw [← sum_range_add_sum_Ico _ hm]
  refine add_le_add ?_ ?_
  · calc ∑ a ∈ range m, budH K a x * F a ≤ ∑ a ∈ range m, budH K a x * B1 := by
          refine sum_le_sum fun a ha => ?_
          rcases Nat.eq_zero_or_pos a with h0 | hpos
          · subst h0; rw [budH_eq_zero_of_lt (by omega) x]; simp
          · exact mul_le_mul_of_nonneg_left (hFm a hpos (mem_range.1 ha)) (budH_nonneg _ _ _)
      _ = B1 * ∑ a ∈ range m, budH K a x := by rw [← sum_mul, mul_comm]
      _ ≤ B1 * cosF K x := mul_le_mul_of_nonneg_left (sum_budH_le_cosF K m x) hB1
  · refine sum_le_sum fun a _ => ?_
    calc budH K a x * F a ≤ budH K a x * 1 :=
          mul_le_mul_of_nonneg_left (hF1 a) (budH_nonneg _ _ _)
      _ ≤ pasH K a := by rw [mul_one]; exact budH_le_pasH K a x

/-- Chernoff for one level, `r = 9/8`. -/
theorem sum_Ico_pasH_le (t m L : ℕ) :
    ∑ a ∈ Ico m L, pasH t a ≤ (9 / 7 : ℝ) ^ (2 * t) * (8 / 9) ^ m := by
  have h := sum_pasH_tail_le (r := 9 / 8) (by norm_num) (by norm_num) t m L
  have e : ((9 / 8 : ℝ) / (2 - 9 / 8)) = 9 / 7 := by norm_num
  rw [e] at h
  refine h.trans (le_of_eq ?_)
  rw [div_eq_mul_inv, ← inv_pow]
  norm_num

/-- The two small terms of a split. -/
theorem split_small_le {K D m : ℕ} (hmD : m ≤ D) :
    ∑ t ∈ range K, pasH t D + ∑ a ∈ Ico m (D + 1), pasH K a ≤
      ((K : ℝ) + 1) * ((9 / 7 : ℝ) ^ (2 * K) * (8 / 9) ^ m) := by
  have hK : ∑ t ∈ range K, pasH t D ≤ ∑ t ∈ range K, (9 / 7 : ℝ) ^ (2 * K) * (8 / 9) ^ m := by
    refine sum_le_sum fun t ht => ?_
    rw [mem_range] at ht
    have h1 := sum_Ico_pasH_le t D (D + 1)
    rw [Nat.Ico_succ_singleton, sum_singleton] at h1
    refine h1.trans ?_
    apply mul_le_mul
    · exact pow_le_pow_right₀ (by norm_num) (by omega)
    · exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hmD
    · positivity
    · positivity
  have h2 := sum_Ico_pasH_le K m (D + 1)
  rw [sum_const, card_range, nsmul_eq_mul] at hK
  nlinarith

/-- The exponent `A = 21/20` of the budget decay. -/
noncomputable def budA : ℝ := 21 / 20

theorem one_lt_budA : 1 < budA := by unfold budA; norm_num

theorem budA_le_two : budA ≤ 2 := by unfold budA; norm_num

theorem budA_nonneg : 0 ≤ budA := by unfold budA; norm_num

theorem seven_rpow_budA_le : (7 : ℝ) ^ budA ≤ 39 / 5 := by
  have h0 : (0 : ℝ) ≤ 7 ^ budA := by positivity
  have h1 : ((7 : ℝ) ^ budA) ^ (20 : ℕ) = 7 ^ (21 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show budA * ((20 : ℕ) : ℝ) = ((21 : ℕ) : ℝ) by unfold budA; norm_num, Real.rpow_natCast]
  have h2 : ((7 : ℝ) ^ budA) ^ (20 : ℕ) ≤ (39 / 5) ^ (20 : ℕ) := by rw [h1]; norm_num
  exact (pow_le_pow_iff_left₀ h0 (by norm_num) (by norm_num)).1 h2

theorem rpow_budA_le_sq {y : ℝ} (hy : 1 ≤ y) : y ^ budA ≤ y ^ 2 := by
  have := Real.rpow_le_rpow_of_exponent_le hy budA_le_two
  rwa [show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this

/-- The ratio of the decay profile: `C/y^A ≤ c^A C/z^A` when `z ≤ c y`. -/
theorem div_rpow_le_of_le_mul {y z c C : ℝ} (hy : 0 < y) (hz : 0 < z) (hc : 0 < c) (hC : 0 ≤ C)
    (h : z ≤ c * y) : C / y ^ budA ≤ c ^ budA * C / z ^ budA := by
  have h1 : z ^ budA ≤ c ^ budA * y ^ budA := by
    rw [← Real.mul_rpow hc.le hy.le]; exact Real.rpow_le_rpow hz.le h budA_nonneg
  have hyA : 0 < y ^ budA := Real.rpow_pos_of_pos hy _
  have hzA : 0 < z ^ budA := Real.rpow_pos_of_pos hz _
  rw [div_le_div_iff₀ hyA hzA]
  calc C * z ^ budA ≤ C * (c ^ budA * y ^ budA) := mul_le_mul_of_nonneg_left h1 hC
    _ = c ^ budA * C * y ^ budA := by ring

theorem shell_bound {n D : ℕ} (h : (36 : ℝ) ^ n ≤ 2 ^ D) : 154 * n ≤ 30 * D := by
  have h' : 36 ^ n ≤ 2 ^ D := by exact_mod_cast h
  have h2 : 36 ^ (154 * n) ≤ 36 ^ (30 * D) := by
    calc 36 ^ (154 * n) = (36 ^ n) ^ 154 := by rw [← pow_mul, mul_comm]
      _ ≤ (2 ^ D) ^ 154 := Nat.pow_le_pow_left h' _
      _ = (2 ^ 154) ^ D := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (36 ^ 30) ^ D := Nat.pow_le_pow_left (by norm_num) _
      _ = 36 ^ (30 * D) := by rw [← pow_mul]
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h2

-- v4.36 port: `Real` arithmetic is no longer opaque to this non-`module` file; proof text unchanged
set_option maxRecDepth 4000 in
/-- The deep-case tail rate: `(9/7)^{2n} (8/9)^m ≤ σ^D` once `n ≤ 15D/77`, `m ≥ 6D/7`. -/
theorem deep_tail_rate : ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧ ∀ n m D : ℕ, 154 * n ≤ 30 * D →
    6 * D ≤ 7 * m → (9 / 7 : ℝ) ^ (2 * n) * (8 / 9) ^ m ≤ σ ^ D := by
  set ρ : ℝ := (9 / 7) ^ 30 * (8 / 9) ^ 66 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := by rw [hρ]; norm_num
  refine ⟨ρ ^ ((77 : ℕ) : ℝ)⁻¹, Real.rpow_pos_of_pos hρ0 _,
    Real.rpow_lt_one hρ0.le hρ1 (by positivity), fun n m D h1 h2 => ?_⟩
  have hσ77 : (ρ ^ ((77 : ℕ) : ℝ)⁻¹) ^ 77 = ρ := Real.rpow_inv_natCast_pow hρ0.le (by norm_num)
  have hT0 : 0 ≤ (9 / 7 : ℝ) ^ (2 * n) * (8 / 9) ^ m := by positivity
  refine (pow_le_pow_iff_left₀ hT0 (by positivity) (by norm_num : (77 : ℕ) ≠ 0)).1 ?_
  have hL : ((9 / 7 : ℝ) ^ (2 * n) * (8 / 9) ^ m) ^ 77 =
      (9 / 7 : ℝ) ^ (154 * n) * (8 / 9) ^ (77 * m) := by ring
  have hR : ((ρ ^ ((77 : ℕ) : ℝ)⁻¹) ^ D) ^ 77 = (9 / 7 : ℝ) ^ (30 * D) * (8 / 9) ^ (66 * D) := by
    rw [← pow_mul, mul_comm D 77, pow_mul, hσ77, hρ, mul_pow, ← pow_mul, ← pow_mul]
  rw [hL, hR]
  apply mul_le_mul
  · exact pow_le_pow_right₀ (by norm_num) (by omega)
  · exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  · positivity
  · positivity

/-- A geometric sequence in `D/q` beats any polynomial. -/
theorem eventually_geom_small {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) {q : ℕ} (hq : 1 ≤ q)
    (K' c : ℝ) (hK' : 0 ≤ K') (hc : 0 < c) :
    ∃ D1 : ℕ, ∀ D : ℕ, D1 ≤ D → K' * ((D : ℝ) + 1) * σ ^ (D / q) ≤ c / ((D : ℝ) + 1) ^ 2 := by
  have ht := tendsto_pow_const_mul_const_pow_of_abs_lt_one 3
    (by rw [abs_of_pos hσ0]; exact hσ1)
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hε : 0 < c / (8 * (q : ℝ) ^ 3 * (K' + 1)) := by positivity
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.1 ((tendsto_order.1 ht).2 _ hε)
  refine ⟨q * (J + 1), fun D hD => ?_⟩
  set j := D / q with hjdef
  have hj : J + 1 ≤ j := (Nat.le_div_iff_mul_le (by omega)).2 (by rw [mul_comm]; exact hD)
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
  have hDq : (D : ℝ) + 1 ≤ 2 * q * j := by
    have h1 : D < q * (j + 1) := Nat.lt_mul_div_succ D (by omega)
    have h2 : (D : ℝ) + 1 ≤ q * ((j : ℝ) + 1) := by exact_mod_cast h1
    nlinarith
  have hsmall := (hJ j (by omega)).le
  have hD0 : (0 : ℝ) < (D : ℝ) + 1 := by positivity
  rw [le_div_iff₀ (by positivity)]
  have hp : (0 : ℝ) ≤ σ ^ j := by positivity
  have hcube : ((D : ℝ) + 1) ^ 3 ≤ (2 * q * j) ^ 3 := pow_le_pow_left₀ hD0.le hDq 3
  calc K' * ((D : ℝ) + 1) * σ ^ j * ((D : ℝ) + 1) ^ 2 = K' * (((D : ℝ) + 1) ^ 3 * σ ^ j) := by ring
    _ ≤ K' * ((2 * q * j) ^ 3 * σ ^ j) := by gcongr
    _ = K' * (8 * (q : ℝ) ^ 3) * ((j : ℝ) ^ 3 * σ ^ j) := by ring
    _ ≤ (K' + 1) * (8 * (q : ℝ) ^ 3) * (c / (8 * (q : ℝ) ^ 3 * (K' + 1))) := by
        have : (0 : ℝ) ≤ (j : ℝ) ^ 3 * σ ^ j := by positivity
        gcongr
        linarith
    _ = c := by field_simp

set_option maxHeartbeats 2000000 in
/-- **The induction step of the budget decay.** -/
theorem budG_step : ∃ D1 : ℕ, ∀ C : ℝ, 1 ≤ C → ∀ D : ℕ, D1 ≤ D →
    (∀ D' < D, ∀ u : ℤ, Odd u → budG D' ((u : ℝ) / 2 ^ D') ≤ C / ((D' : ℝ) + 1) ^ budA) →
    ∀ u : ℤ, Odd u → budG D ((u : ℝ) / 2 ^ D) ≤ C / ((D : ℝ) + 1) ^ budA := by
  classical
  obtain ⟨N0, hdeep⟩ := cosF_deep_all
  set N1 := N0 + 1 with hN1
  set η : ℝ := gamW / 4 ^ N1 with hη
  have hη0 : 0 < η := by rw [hη]; exact div_pos gamW_pos (by positivity)
  have hη1 : η ≤ 1 := by
    rw [hη, div_le_one (by positivity)]
    exact gamW_le_one.trans (one_le_pow₀ (by norm_num))
  set q : ℕ := ⌈8 / η⌉₊ + 3 with hq
  have hq3 : 3 ≤ q := by omega
  have hqη : 8 / η ≤ q := by
    have := Nat.le_ceil (8 / η)
    have h3 : ((⌈8 / η⌉₊ : ℕ) : ℝ) ≤ q := by rw [hq]; push_cast; linarith
    linarith
  obtain ⟨σ, hσ0, hσ1, hσ⟩ := deep_tail_rate
  obtain ⟨Da, hDa⟩ := eventually_geom_small hσ0 hσ1 (le_refl 1) 1 (1 / 40) (by norm_num)
    (by norm_num)
  obtain ⟨Db, hDb⟩ := eventually_geom_small (σ := 8 / 9) (by norm_num) (by norm_num)
    (by omega : 1 ≤ q) ((((N1 + 1 : ℕ) : ℝ) + 1) * (9 / 7 : ℝ) ^ (2 * (N1 + 1))) (η / 2)
    (by positivity) (by positivity)
  refine ⟨Da + Db + 1, fun C hC D hD hIH u hu => ?_⟩
  set x : ℝ := (u : ℝ) / 2 ^ D with hx
  set y := x - round x with hy
  have hD1 : 1 ≤ D := by omega
  have hDpos : (0 : ℝ) < (D : ℝ) + 1 := by positivity
  have hf0 : 0 < C / ((D : ℝ) + 1) ^ budA := div_pos (by linarith) (Real.rpow_pos_of_pos hDpos _)
  -- `C / (D+1)^A ≥ 1/(D+1)^2`
  have hflow : 1 / ((D : ℝ) + 1) ^ 2 ≤ C / ((D : ℝ) + 1) ^ budA := by
    have h1 : ((D : ℝ) + 1) ^ budA ≤ ((D : ℝ) + 1) ^ 2 := rpow_budA_le_sq (by linarith)
    have h2 : 0 < ((D : ℝ) + 1) ^ budA := Real.rpow_pos_of_pos hDpos _
    rw [div_le_div_iff₀ (by positivity) h2]
    nlinarith
  have hy_low : 1 / (2 : ℝ) ^ D ≤ |y| := abs_sub_round_dyadic hD1 hu
  have hy_pos : 0 < |y| := lt_of_lt_of_le (by positivity) hy_low
  -- children: `F a = budG (D - a) (9^K 2^a x) ≤ C/(D-a+1)^A` for `1 ≤ a ≤ D`
  have hchild : ∀ K a : ℕ, 1 ≤ a → a ≤ D →
      budG (D - a) (9 ^ K * 2 ^ a * x) ≤ C / (((D - a : ℕ) : ℝ) + 1) ^ budA := by
    intro K a ha1 haD
    rw [hx, child_dyadic K D a haD u]
    exact hIH (D - a) (by omega) _ (Odd.mul (Odd.pow (by decide)) hu)
  -- the generic split
  have hsplit : ∀ K m : ℕ, 1 ≤ K → m ≤ D → ∀ B1 : ℝ, 0 ≤ B1 →
      (∀ a, 1 ≤ a → a < m → budG (D - a) (9 ^ K * 2 ^ a * x) ≤ B1) →
      budG D x ≤ ((K : ℝ) + 1) * ((9 / 7 : ℝ) ^ (2 * K) * (8 / 9) ^ m) + B1 * cosF K x := by
    intro K m hK hmD B1 hB1 hFm
    have h1 := budG_le_split K D x
    have h2 := sum_budH_mul_le (m := m) (D := D) hK (by omega) x
      (F := fun a => budG (D - a) (9 ^ K * 2 ^ a * x)) hB1
      (fun a => budG_le_one _ _) hFm
    have h3 := split_small_le (K := K) hmD
    linarith
  by_cases hdp : 36 ^ N1 * |y| ≤ epsW
  · -- deep: the shell index `n ≥ N1`
    have hex : ∃ n : ℕ, epsW < 36 ^ (n + 1) * |y| := by
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (epsW / |y|) (by norm_num : (1 : ℝ) < 36)
      refine ⟨n, ?_⟩
      rw [div_lt_iff₀ hy_pos] at hn
      have : (36 : ℝ) ^ n ≤ 36 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      nlinarith
    set n := Nat.find hex with hn
    have hn_exit : epsW < 36 ^ (n + 1) * |y| := Nat.find_spec hex
    have hnN : N1 ≤ n := by
      by_contra hlt
      push_neg at hlt
      have : (36 : ℝ) ^ (n + 1) ≤ 36 ^ N1 := pow_le_pow_right₀ (by norm_num) (by omega)
      have := mul_le_mul_of_nonneg_right this (abs_nonneg y)
      linarith
    have hn_run : 36 ^ n * |y| ≤ epsW := by
      have hpos : 0 < n := by omega
      have := Nat.find_min hex (show n - 1 < n by omega)
      push_neg at this
      rwa [show n - 1 + 1 = n by omega] at this
    have hcos : cosF n x ≤ 1 / 8 := hdeep n (by omega) x hn_run hn_exit
    -- `36^n ≤ 2^D`
    have h36 : (36 : ℝ) ^ n ≤ 2 ^ D := by
      have hε1 : epsW ≤ 1 := by unfold epsW; norm_num
      have : (36 : ℝ) ^ n * (1 / 2 ^ D) ≤ 1 :=
        (mul_le_mul_of_nonneg_left hy_low (by positivity)).trans (hn_run.trans hε1)
      rw [mul_one_div, div_le_one (by positivity)] at this
      exact this
    have h154 := shell_bound h36
    set m := D - D / 7 with hm
    have hmD : m ≤ D := by omega
    have h7m : 6 * D ≤ 7 * m := by omega
    have hB1 : ∀ a, 1 ≤ a → a < m → budG (D - a) (9 ^ n * 2 ^ a * x) ≤
        7 ^ budA * C / ((D : ℝ) + 1) ^ budA := by
      intro a ha1 ham
      refine (hchild n a ha1 (by omega)).trans ?_
      refine div_rpow_le_of_le_mul (by positivity) hDpos (by norm_num) (by linarith) ?_
      have : D + 1 ≤ 7 * (D - a + 1) := by omega
      have : ((D : ℝ) + 1) ≤ 7 * (((D - a : ℕ) : ℝ) + 1) := by exact_mod_cast this
      exact this
    have hmain := hsplit n m (by omega) hmD _ (by positivity) hB1
    have htail : ((n : ℝ) + 1) * ((9 / 7 : ℝ) ^ (2 * n) * (8 / 9) ^ m) ≤
        1 * ((D : ℝ) + 1) * σ ^ (D / 1) := by
      rw [Nat.div_one, one_mul]
      have hnD : (n : ℝ) + 1 ≤ (D : ℝ) + 1 := by
        have : n ≤ D := by omega
        exact_mod_cast (by omega : n + 1 ≤ D + 1)
      exact mul_le_mul hnD (hσ n m D h154 h7m) (by positivity) hDpos.le
    have hsmall := hDa D (by omega)
    have h7 := seven_rpow_budA_le
    have hCD : 0 ≤ C / ((D : ℝ) + 1) ^ budA := hf0.le
    have hprod : 7 ^ budA * C / ((D : ℝ) + 1) ^ budA * cosF n x ≤
        (39 / 40) * (C / ((D : ℝ) + 1) ^ budA) := by
      rw [mul_div_assoc]
      have hc0 := cosF_nonneg n x
      calc 7 ^ budA * (C / ((D : ℝ) + 1) ^ budA) * cosF n x
          ≤ (39 / 5) * (C / ((D : ℝ) + 1) ^ budA) * (1 / 8) := by gcongr
        _ = (39 / 40) * (C / ((D : ℝ) + 1) ^ budA) := by ring
    have hsm : 1 / 40 / ((D : ℝ) + 1) ^ 2 ≤ (1 / 40) * (C / ((D : ℝ) + 1) ^ budA) := by
      calc 1 / 40 / ((D : ℝ) + 1) ^ 2 = (1 / 40) * (1 / ((D : ℝ) + 1) ^ 2) := by ring
        _ ≤ (1 / 40) * (C / ((D : ℝ) + 1) ^ budA) :=
            mul_le_mul_of_nonneg_left hflow (by norm_num)
    linarith
  · -- not deep: a white point within `N1` steps of the all-`b = 2` path
    push_neg at hdp
    have hwhite : ∃ k : ℕ, k ≤ N1 ∧ epsW < |36 ^ k * y - round (36 ^ k * y)| := by
      have hry : round y = 0 := by
        rw [hy, round_sub_intCast, sub_self]
      by_cases hw : epsW < |y|
      · refine ⟨0, by omega, ?_⟩
        rw [pow_zero, one_mul, hry, Int.cast_zero, sub_zero]
        exact hw
      · push_neg at hw
        have hex : ∃ k : ℕ, epsW < 36 ^ k * |y| := ⟨N1, hdp⟩
        set k := Nat.find hex with hk
        have hk_spec : epsW < 36 ^ k * |y| := Nat.find_spec hex
        have hkN : k ≤ N1 := Nat.find_min' hex hdp
        have hk1 : 1 ≤ k := by
          by_contra h0
          have : k = 0 := by omega
          rw [this, pow_zero, one_mul] at hk_spec
          linarith
        have hprev : 36 ^ (k - 1) * |y| ≤ epsW := by
          have := Nat.find_min hex (show k - 1 < k by omega)
          push_neg at this
          exact this
        have hup : 36 ^ k * |y| ≤ 36 * epsW := by
          have : (36 : ℝ) ^ k = 36 * 36 ^ (k - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel hk1]
          rw [this, mul_assoc]
          linarith
        have hεs : 36 * epsW < 1 / 2 := by unfold epsW; norm_num
        refine ⟨k, hkN, ?_⟩
        have habs : |36 ^ k * y| = 36 ^ k * |y| := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 36 ^ k)]
        have hr0 : round (36 ^ k * y) = 0 := by
          rw [round_eq_zero_iff, Set.mem_Ico]
          obtain ⟨h1, h2⟩ := abs_lt.mp (show |36 ^ k * y| < 1 / 2 by rw [habs]; linarith)
          constructor <;> linarith
        rw [hr0, Int.cast_zero, sub_zero, habs]
        exact hk_spec
    obtain ⟨k, hkN, hkw⟩ := hwhite
    set K := N1 + 1 with hK
    have hcos : cosF K x ≤ 1 - η := by
      rw [← cosF_sub_round]
      refine (cosF_le_of_white_iter k y hkw K (by omega)).trans ?_
      have : gamW / 4 ^ N1 ≤ gamW / 4 ^ k :=
        div_le_div_of_nonneg_left gamW_pos.le (by positivity)
          (pow_le_pow_right₀ (by norm_num) hkN)
      rw [hη]
      linarith
    set m := D / q with hm
    have hmD : m ≤ D := Nat.div_le_self D q
    have hB1 : ∀ a, 1 ≤ a → a < m → budG (D - a) (9 ^ K * 2 ^ a * x) ≤
        (1 + 4 / q) * (C / ((D : ℝ) + 1) ^ budA) := by
      intro a ha1 ham
      have hqa : q * a ≤ D := by
        have := Nat.div_mul_le_self D q
        nlinarith
      have hqR : (3 : ℝ) ≤ q := by exact_mod_cast hq3
      have hc : (0 : ℝ) < q / (q - 1) := div_pos (by linarith) (by linarith)
      refine (hchild K a ha1 (by omega)).trans ?_
      refine (div_rpow_le_of_le_mul (by positivity) hDpos hc (by linarith) ?_).trans ?_
      · -- `(q-1)(D+1) ≤ q (D - a + 1)`
        rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
        have : ((D - a : ℕ) : ℝ) = (D : ℝ) - a := by rw [Nat.cast_sub (by omega)]
        rw [this]
        have : (q : ℝ) * a ≤ D := by exact_mod_cast hqa
        nlinarith
      · rw [mul_div_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hf0.le
        have hc1 : (1 : ℝ) ≤ q / (q - 1) := by
          rw [le_div_iff₀ (by linarith)]; linarith
        refine (rpow_budA_le_sq hc1).trans ?_
        have hq1 : (0 : ℝ) < q - 1 := by linarith
        have hqpos : (0 : ℝ) < q := by linarith
        have key : (q : ℝ) ^ 2 * q ≤ (q + 4) * (q - 1) ^ 2 := by
          nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ q - 3) (by linarith : (0 : ℝ) ≤ 2 * q - 1)]
        rw [div_pow, show (1 : ℝ) + 4 / q = (q + 4) / q by field_simp,
          div_le_div_iff₀ (by positivity) hqpos]
        linarith
    have hmain := hsplit K m (by omega) hmD _ (by positivity) hB1
    have htail : ((K : ℝ) + 1) * ((9 / 7 : ℝ) ^ (2 * K) * (8 / 9) ^ m) ≤
        (((N1 + 1 : ℕ) : ℝ) + 1) * (9 / 7 : ℝ) ^ (2 * (N1 + 1)) * ((D : ℝ) + 1) *
          (8 / 9) ^ (D / q) := by
      rw [hK, ← hm]
      have hD1' : (1 : ℝ) ≤ (D : ℝ) + 1 := by linarith
      have hX : (0 : ℝ) ≤ (((N1 + 1 : ℕ) : ℝ) + 1) *
          ((9 / 7 : ℝ) ^ (2 * (N1 + 1)) * (8 / 9) ^ m) := by positivity
      calc (((N1 + 1 : ℕ) : ℝ) + 1) * ((9 / 7 : ℝ) ^ (2 * (N1 + 1)) * (8 / 9) ^ m)
          = (((N1 + 1 : ℕ) : ℝ) + 1) * ((9 / 7 : ℝ) ^ (2 * (N1 + 1)) * (8 / 9) ^ m) * 1 := by
            ring
        _ ≤ (((N1 + 1 : ℕ) : ℝ) + 1) * ((9 / 7 : ℝ) ^ (2 * (N1 + 1)) * (8 / 9) ^ m) *
              ((D : ℝ) + 1) := mul_le_mul_of_nonneg_left hD1' hX
        _ = _ := by ring
    have hsmall := hDb D (by omega)
    have hqη' : 4 / (q : ℝ) ≤ η / 2 := by
      have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
      rw [div_le_iff₀ hqpos]
      have := (div_le_iff₀ hη0).1 hqη
      nlinarith
    have hprod : (1 + 4 / q) * (C / ((D : ℝ) + 1) ^ budA) * cosF K x ≤
        (1 - η / 2) * (C / ((D : ℝ) + 1) ^ budA) := by
      have hc0 := cosF_nonneg K x
      have h4q : (0 : ℝ) ≤ 4 / q := by positivity
      calc (1 + 4 / q) * (C / ((D : ℝ) + 1) ^ budA) * cosF K x
          ≤ (1 + 4 / q) * (C / ((D : ℝ) + 1) ^ budA) * (1 - η) := by gcongr
        _ = (C / ((D : ℝ) + 1) ^ budA) * ((1 + 4 / q) * (1 - η)) := by ring
        _ ≤ (C / ((D : ℝ) + 1) ^ budA) * (1 - η / 2) := by
            refine mul_le_mul_of_nonneg_left ?_ hf0.le
            nlinarith
        _ = (1 - η / 2) * (C / ((D : ℝ) + 1) ^ budA) := by ring
    have hsm : η / 2 / ((D : ℝ) + 1) ^ 2 ≤ (η / 2) * (C / ((D : ℝ) + 1) ^ budA) := by
      rw [div_eq_mul_one_div (η / 2)]
      exact mul_le_mul_of_nonneg_left hflow (by positivity)
    linarith

/-- **`BudgetDecay` holds.** -/
theorem budgetDecay : BudgetDecay := by
  obtain ⟨D1, hstep⟩ := budG_step
  set C : ℝ := ((D1 : ℝ) + 1) ^ 2 with hC
  have hC1 : 1 ≤ C := by rw [hC]; nlinarith [(Nat.cast_nonneg D1 : (0 : ℝ) ≤ D1)]
  refine ⟨C, budA, one_lt_budA, fun D => ?_⟩
  induction D using Nat.strong_induction_on with
  | _ D ih =>
    intro u hu
    by_cases hD : D1 ≤ D
    · exact hstep C hC1 D hD (fun D' hD' u' hu' => ih D' hD' u' hu') u hu
    · push_neg at hD
      refine (budG_le_one _ _).trans ?_
      have hDpos : (0 : ℝ) < (D : ℝ) + 1 := by positivity
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hDpos _), one_mul]
      refine (rpow_budA_le_sq (by linarith)).trans ?_
      rw [hC]
      have : (D : ℝ) + 1 ≤ (D1 : ℝ) + 1 := by exact_mod_cast (by omega : D + 1 ≤ D1 + 1)
      exact pow_le_pow_left₀ hDpos.le this 2

/-! ## Consequences -/

theorem threeWalkSummable : ThreeWalkSummable :=
  threeWalkSummable_of_budgetDecay budgetDecay

/-- **`Σ_y ‖ν̂(3^y/2)‖ < ∞`** for the two-map measure. -/
theorem summable_nuHat_three_pow_half {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) :
    Summable (fun y : ℕ => ‖nuHat ν ((3 : ℝ) ^ y / 2)‖) :=
  summable_nuHat_three_pow_half_of_threeWalkSummable threeWalkSummable hν

/-- **Summability on the `3^y` axis**: `Σ_y ‖ν̂(3^y)‖ < ∞` for the two-map measure. -/
@[blueprint (title := "Collatz mirror: the 3^y axis of the two-map measure is absolutely summable")]
theorem summable_nuHat_three_pow {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) :
    Summable (fun y : ℕ => ‖nuHat ν ((3 : ℝ) ^ y)‖) := by
  have h := summable_nuHat_three_pow_half hν
  have hs : Summable (fun y : ℕ => ‖nuHat ν ((3 : ℝ) ^ (y + 1))‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun y => ?_)
      (((summable_nat_add_iff 1).mpr h).add h)
    rw [nuHat_three_pow_succ hν]
    refine (norm_sub_le _ _).trans ?_
    simp only [norm_mul]
    have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [h2]
    have := norm_nonneg (nuHat ν ((3 : ℝ) ^ (y + 1) / 2))
    have := norm_nonneg (nuHat ν ((3 : ℝ) ^ y / 2))
    linarith
  exact (summable_nat_add_iff 1).mp hs

/-- **`AxisSummable ν` holds** for every two-map measure: the lane's original crux. -/
@[blueprint (title := "Collatz mirror: both axes of the two-map measure are absolutely summable (AxisSummable)")]
theorem axisSummable {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) : AxisSummable ν :=
  ⟨summable_nuHat_two_pow hν, summable_nuHat_three_pow hν⟩

/-- The original drift law (`FourierExit.tendsto_sqrt_mul_nuHat_drift`), now unconditional:
`√(πa) ν̂(12^a) → ½ Σ_x ν̂(2^x) + Σ_{y ≥ 1} ν̂(3^y)`. -/
theorem tendsto_sqrt_mul_nuHat_driftConstant {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) :
    Tendsto (fun a : ℕ => (Real.sqrt (Real.pi * a) : ℂ) * nuHat ν ((2 : ℝ) ^ (2 * a) * 3 ^ a))
      atTop (𝓝 (driftConstant ν)) :=
  tendsto_sqrt_mul_nuHat_drift hν (axisSummable hν)

end NormalNumbers.ConjecturePoolCollatzFourier
