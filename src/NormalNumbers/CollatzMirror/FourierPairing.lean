/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.FourierLevel

/-!
# Tao's pairing for the dual Syracuse variable: the crux as a cosine-walk majorant

Lane G, lap 2.

`pathC c x 0 k` sums `2^{-x} e(Σ_i c 2^{m_i}/3^i)` over `x > m_1 > ⋯ > m_k ≥ 0`.  Fix the
positions at the even levels `2, 4, …` (and the top `x`).  The odd level `2t+1` then ranges freely
over the open interval between its two fixed neighbours, and enters the phase in one term only.  So
the sum factors, and

    ‖pathC c n j k‖ ≤ Σ_{m < n} 2^{-(n-m)} ‖freeSum c (j+1) m n‖ ‖pathC c m (j+2) k‖
                                                          (`norm_pathC_le_two_step`, `j + 2 ≤ k`),

where `freeSum c i m n = Σ_{m < m' < n} e(c 2^{m'}/3^i)` is a geometric-progression sum of length
`n - m - 1`.  Iterating from the top gives the **pairing majorant** `pairW c s m`:

    pairW c 0 m = 1,
    pairW c (t+1) m = Σ_b 2^{-b} ‖freeSum c (2t+1) m (m+b)‖ pairW c t (m+b),

and `sum_norm_pathC_le_pairW`: `Σ_x ‖pathC c x 0 k‖ ≤ Σ_m pairW c s m ‖pathC c m (2s) k‖` for
`2s ≤ k`; with the trivial level bound, `Σ_x ‖pathC c x 0 k‖ ≤ 2 sup_m pairW c s m`.

**This is Tao's §7.1 pairing (Tao 2019, (7.4)–(7.6)) for the dual variable.**  Writing
`2^{-b}(b-1) = P(b)` (the law of a sum of two geometric gaps) and
`y = c 2^{m+1}/3^{2t+1}`, the normalized free sum is `|(1/(b-1)) Σ_{g<b} e(2^{g-1} y)|`, equal to
`|cos(π y)|` at `b = 3` (Tao's Lemma 7.2 factor), and the walk moves `y ↦ 9·2^b·y`.  The phase
`y` is Tao's `θ(j, l)` (`tao-collatz`, `Sec7/Setup.lean`, `θq`) at `l = -m`: the same black set,
the same triangles (his Lemma 7.4), with the walk's `l`-direction reversed.  So the recorded crux
"Tao's Proposition 1.17 has multiplier `2^{-1}`, the mirror `2`" is not an obstruction for the
*method*: what is needed is Tao's Proposition 7.3 for the reflected walk (`DualPairDecay`).

Numerics (`experiments/collatz_mirror/dual_tao_majorant_probe.py`, control: the brute-force
characteristic function lies below the majorant for every unit at `J = 5, 6, 7` and reproduces the
level probe's values): `sup_m pairW` (as `V_r`, depth `r = 2s - 1`) decays by about `0.78` per pair
step through depth 13 (`0.642` at depth 1, `0.152` at depth 13); Tao's cruder majorant (cosine at
`b = 3` only) decays by about `0.95` per step.
-/

namespace NormalNumbers.ConjecturePoolCollatzFourier

open Finset

/-- The free sum at level `i` strictly between fixed positions `m < n`. -/
noncomputable def freeSum (c i m n : ℕ) : ℂ := ∑ m' ∈ Ioo m n, ex (sitePhase c m' i)

theorem norm_freeSum_le (c i m b : ℕ) : ‖freeSum c i m (m + b)‖ ≤ b := by
  unfold freeSum
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_ex, sum_const, Nat.card_Ioo, nsmul_eq_mul, mul_one]
  exact_mod_cast (by omega : m + b - m - 1 ≤ b)

/-- **The pairing majorant.** -/
noncomputable def pairW (c : ℕ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | t + 1, m => ∑' b : ℕ, (1 / 2 : ℝ) ^ b * ‖freeSum c (2 * t + 1) m (m + b)‖ * pairW c t (m + b)

theorem pairW_zero (c m : ℕ) : pairW c 0 m = 1 := by rw [pairW]

theorem pairW_succ (c t m : ℕ) : pairW c (t + 1) m =
    ∑' b : ℕ, (1 / 2 : ℝ) ^ b * ‖freeSum c (2 * t + 1) m (m + b)‖ * pairW c t (m + b) := by
  rw [pairW]

/-- `0 ≤ pairW ≤ 2^t`, and the defining series is summable. -/
theorem pairW_bounds (c : ℕ) : ∀ t m : ℕ, 0 ≤ pairW c t m ∧ pairW c t m ≤ 2 ^ t ∧
    Summable (fun b : ℕ => (1 / 2 : ℝ) ^ b * ‖freeSum c (2 * t + 1) m (m + b)‖ *
      pairW c t (m + b)) := by
  have hgeo : Summable (fun b : ℕ => (b : ℝ) * (1 / 2 : ℝ) ^ b) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1
      (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
  have hgeo_sum : ∑' b : ℕ, (b : ℝ) * (1 / 2 : ℝ) ^ b = 2 := by
    rw [tsum_coe_mul_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)]
    norm_num
  intro t
  induction t with
  | zero =>
    intro m
    refine ⟨by rw [pairW_zero]; norm_num, by rw [pairW_zero]; simp, ?_⟩
    refine Summable.of_nonneg_of_le (fun b => by rw [pairW_zero]; positivity) (fun b => ?_) hgeo
    rw [pairW_zero, mul_one, mul_comm]
    gcongr
    exact norm_freeSum_le c 1 m b
  | succ t ih =>
    have hS : ∀ m, Summable (fun b : ℕ => (1 / 2 : ℝ) ^ b * ‖freeSum c (2 * t + 1) m (m + b)‖ *
        pairW c t (m + b)) := fun m => (ih m).2.2
    have hle : ∀ m b, (1 / 2 : ℝ) ^ b * ‖freeSum c (2 * t + 1) m (m + b)‖ * pairW c t (m + b) ≤
        2 ^ t * ((b : ℝ) * (1 / 2 : ℝ) ^ b) := by
      intro m b
      have h1 := norm_freeSum_le c (2 * t + 1) m b
      have h2 := (ih (m + b)).2.1
      have h3 := (ih (m + b)).1
      calc (1 / 2 : ℝ) ^ b * ‖freeSum c (2 * t + 1) m (m + b)‖ * pairW c t (m + b)
          ≤ (1 / 2 : ℝ) ^ b * b * 2 ^ t := by gcongr
        _ = 2 ^ t * ((b : ℝ) * (1 / 2 : ℝ) ^ b) := by ring
    intro m
    refine ⟨?_, ?_, ?_⟩
    · rw [pairW_succ]
      exact tsum_nonneg fun b => mul_nonneg (by positivity) (ih _).1
    · rw [pairW_succ]
      calc ∑' b : ℕ, (1 / 2 : ℝ) ^ b * ‖freeSum c (2 * t + 1) m (m + b)‖ * pairW c t (m + b)
          ≤ ∑' b : ℕ, 2 ^ t * ((b : ℝ) * (1 / 2 : ℝ) ^ b) :=
            (hS m).tsum_le_tsum (hle m) (hgeo.mul_left _)
        _ = 2 ^ (t + 1) := by rw [tsum_mul_left, hgeo_sum, pow_succ]
    · have hnn : ∀ b, 0 ≤ pairW c (t + 1) (m + b) := fun b => by
        rw [pairW_succ]
        exact tsum_nonneg fun b' => mul_nonneg (by positivity) (ih _).1
      have hub : ∀ b, pairW c (t + 1) (m + b) ≤ 2 ^ (t + 1) := fun b => by
        rw [pairW_succ]
        calc ∑' b' : ℕ, (1 / 2 : ℝ) ^ b' * ‖freeSum c (2 * t + 1) (m + b) (m + b + b')‖ *
              pairW c t (m + b + b')
            ≤ ∑' b' : ℕ, 2 ^ t * ((b' : ℝ) * (1 / 2 : ℝ) ^ b') :=
              (hS (m + b)).tsum_le_tsum (hle (m + b)) (hgeo.mul_left _)
          _ = 2 ^ (t + 1) := by rw [tsum_mul_left, hgeo_sum, pow_succ]
      refine Summable.of_nonneg_of_le (fun b => mul_nonneg (by positivity) (hnn b))
        (fun b => ?_) (hgeo.mul_left (2 ^ (t + 1)))
      have e1 := norm_freeSum_le c (2 * (t + 1) + 1) m b
      have e2 := hub b
      have e3 := hnn b
      calc (1 / 2 : ℝ) ^ b * ‖freeSum c (2 * (t + 1) + 1) m (m + b)‖ * pairW c (t + 1) (m + b)
          ≤ (1 / 2 : ℝ) ^ b * b * 2 ^ (t + 1) := by gcongr
        _ = 2 ^ (t + 1) * ((b : ℝ) * (1 / 2 : ℝ) ^ b) := by ring

/-- The recursion of `pathC` indexed by the landing position. -/
theorem pathC_eq_range (c n j k : ℕ) : pathC c n j k =
    (∑ m ∈ range n, (1 / 2 : ℂ) ^ (n - m) * ex (sitePhase c m (j + 1)) * pathC c m (j + 1) k)
      + if k = j then (1 / 2 : ℂ) ^ n else 0 := by
  rw [pathC]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun g => (1 / 2 : ℂ) ^ (g + 1) *
      ex (sitePhase c (n - g - 1) (j + 1)) * pathC c (n - g - 1) (j + 1) k) n]
  rw [← sum_range_reflect (fun m => (1 / 2 : ℂ) ^ (n - m) * ex (sitePhase c m (j + 1)) *
      pathC c m (j + 1) k) n]
  refine sum_congr rfl fun g hg => ?_
  have hg' := mem_range.mp hg
  rw [show n - (n - 1 - g) = g + 1 by omega, show n - 1 - g = n - g - 1 by omega]

/-- **The pairing step.**  Two levels at once: the intermediate level ranges freely between its
fixed neighbours. -/
theorem norm_pathC_le_two_step (c n j k : ℕ) (hk : j + 2 ≤ k) :
    ‖pathC c n j k‖ ≤ ∑ m ∈ range n,
      (1 / 2 : ℝ) ^ (n - m) * ‖freeSum c (j + 1) m n‖ * ‖pathC c m (j + 2) k‖ := by
  have h1 : pathC c n j k = ∑ m ∈ range n, ∑ m' ∈ range m,
      (1 / 2 : ℂ) ^ (n - m') * ex (sitePhase c m (j + 1)) * ex (sitePhase c m' (j + 2)) *
        pathC c m' (j + 2) k := by
    rw [pathC_eq_range, if_neg (by omega), add_zero]
    refine sum_congr rfl fun m hm => ?_
    rw [pathC_eq_range, if_neg (by omega), add_zero, mul_sum]
    refine sum_congr rfl fun m' hm' => ?_
    have hm1 := mem_range.mp hm
    have hm2 := mem_range.mp hm'
    rw [show n - m' = (n - m) + (m - m') by omega, pow_add,
      show j + 1 + 1 = j + 2 by omega]
    ring
  have h2 : pathC c n j k = ∑ m' ∈ range n, ((1 / 2 : ℂ) ^ (n - m') *
      ex (sitePhase c m' (j + 2)) * pathC c m' (j + 2) k) * freeSum c (j + 1) m' n := by
    have hiff : ∀ m m' : ℕ, m ∈ range n ∧ m' ∈ range m ↔ m ∈ Ioo m' n ∧ m' ∈ range n := by
      intro m m'
      simp only [mem_range, mem_Ioo]
      omega
    rw [h1, sum_comm' hiff]
    unfold freeSum
    refine sum_congr rfl fun m' _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun m _ => ?_
    ring
  rw [h2]
  refine (norm_sum_le _ _).trans (sum_le_sum fun m' _ => ?_)
  rw [norm_mul, norm_mul, norm_mul, norm_ex, norm_pow]
  simp only [norm_div, norm_one, Complex.norm_ofNat, mul_one]
  exact le_of_eq (by ring)

/-- The finite inner sum of the iterated step is dominated by the next majorant. -/
theorem sum_Ioo_le_pairW_succ (c t m N : ℕ) :
    ∑ n ∈ Ioo m N, pairW c t n * ((1 / 2 : ℝ) ^ (n - m) * ‖freeSum c (2 * t + 1) m n‖) ≤
      pairW c (t + 1) m := by
  rw [pairW_succ]
  rcases Nat.lt_or_ge m N with hmN | hmN
  · have hmap : Ioo m N = (Ioo 0 (N - m)).map (addLeftEmbedding m) := by
      rw [map_add_left_Ioo]
      congr 1 <;> omega
    rw [hmap, sum_map]
    refine le_trans (le_of_eq (sum_congr rfl fun b _ => ?_))
      ((pairW_bounds c t m).2.2.sum_le_tsum _ fun b _ =>
        mul_nonneg (by positivity) (pairW_bounds c t _).1)
    simp only [addLeftEmbedding_apply, Nat.add_sub_cancel_left]
    ring
  · rw [Ioo_eq_empty (by omega), sum_empty]
    exact tsum_nonneg fun b => mul_nonneg (by positivity) (pairW_bounds c t _).1

/-- **The pairing majorant dominates the level masses.** -/
theorem sum_norm_pathC_le_pairW (c k : ℕ) : ∀ s : ℕ, 2 * s ≤ k → ∀ N : ℕ,
    ∑ x ∈ range N, ‖pathC c x 0 k‖ ≤ ∑ m ∈ range N, pairW c s m * ‖pathC c m (2 * s) k‖ := by
  intro s
  induction s with
  | zero => intro _ N; simp [pairW_zero]
  | succ s ih =>
    intro hs N
    refine (ih (by omega) N).trans ?_
    calc ∑ n ∈ range N, pairW c s n * ‖pathC c n (2 * s) k‖
        ≤ ∑ n ∈ range N, pairW c s n * ∑ m ∈ range n,
            (1 / 2 : ℝ) ^ (n - m) * ‖freeSum c (2 * s + 1) m n‖ *
              ‖pathC c m (2 * s + 2) k‖ :=
          sum_le_sum fun n _ => mul_le_mul_of_nonneg_left
            (norm_pathC_le_two_step c n (2 * s) k (by omega)) (pairW_bounds c s n).1
      _ = ∑ m ∈ range N, (∑ n ∈ Ioo m N, pairW c s n * ((1 / 2 : ℝ) ^ (n - m) *
            ‖freeSum c (2 * s + 1) m n‖)) * ‖pathC c m (2 * (s + 1)) k‖ := by
          have hiff : ∀ n m : ℕ, n ∈ range N ∧ m ∈ range n ↔ n ∈ Ioo m N ∧ m ∈ range N := by
            intro n m
            simp only [mem_range, mem_Ioo]
            omega
          simp_rw [mul_sum]
          rw [sum_comm' hiff]
          refine sum_congr rfl fun m _ => ?_
          rw [sum_mul]
          refine sum_congr rfl fun n _ => ?_
          rw [show 2 * (s + 1) = 2 * s + 2 by ring]
          ring
      _ ≤ ∑ m ∈ range N, pairW c (s + 1) m * ‖pathC c m (2 * (s + 1)) k‖ :=
          sum_le_sum fun m _ => mul_le_mul_of_nonneg_right
            (sum_Ioo_le_pairW_succ c s m N) (norm_nonneg _)

/-- With a uniform bound `B` on the majorant, every level has mass at most `2B`. -/
theorem sum_norm_pathC_le_of_pairW_le {c k s : ℕ} (hs : 2 * s ≤ k) {B : ℝ}
    (hB : ∀ m, pairW c s m ≤ B) (N : ℕ) : ∑ x ∈ range N, ‖pathC c x 0 k‖ ≤ 2 * B := by
  refine (sum_norm_pathC_le_pairW c k s hs N).trans ?_
  have hB0 : 0 ≤ B := (pairW_bounds c s 0).1.trans (hB 0)
  calc ∑ m ∈ range N, pairW c s m * ‖pathC c m (2 * s) k‖
      ≤ ∑ m ∈ range N, B * ((1 / 2 : ℝ) ^ m * (m.choose (k - 2 * s) : ℝ)) :=
        sum_le_sum fun m _ => mul_le_mul (hB m) (norm_pathC_le c m (2 * s) k hs)
          (norm_nonneg _) hB0
    _ = B * ∑ m ∈ range N, (1 / 2 : ℝ) ^ m * (m.choose (k - 2 * s) : ℝ) := by rw [mul_sum]
    _ ≤ B * 2 := mul_le_mul_of_nonneg_left
        (sum_range_half_pow_mul_choose_le_two (k - 2 * s) N) hB0
    _ = 2 * B := by ring

/-- **Open node: Tao's Proposition 7.3 for the reflected walk, as a majorant bound.**  The pairing
majorant decays at a summable polynomial rate, uniformly in the start (for `¬ 3 ∣ c`; false at
`c = 0`).

For `c = 1` the starts `m` run over all units mod `3^{2s-1}` (2 is a primitive root), so this is
the uniform-in-frequency statement.  Tao proves the analogue for his walk with every exponent `A`
(through the cruder cosine-at-`b = 3` majorant).  Evidence: `dual_tao_majorant_probe.py`
(exponential decay, ratio about `0.78` per pair step through depth 13, no drift towards `1`).
Believed true; it is the hard part, Tao-grade. -/
def DualPairDecay (c : ℕ) : Prop :=
  ∃ C A : ℝ, 1 < A ∧ ∀ s m : ℕ, pairW c s m ≤ C * ((s : ℝ) + 1) ^ (-A)

/-- **Edge: the dual Tao majorant bound gives summable level masses.** -/
@[blueprint (title := "Collatz mirror: Tao's pairing majorant for the dual Syracuse variable controls the 2^x axis")]
theorem levelMassSummable_of_dualPairDecay {c : ℕ} (h : DualPairDecay c) :
    LevelMassSummable c := by
  obtain ⟨C, A, hA, hle⟩ := h
  refine ⟨fun k => 2 * (C * (((k / 2 : ℕ) : ℝ) + 1) ^ (-A)), ?_, fun k N =>
    sum_norm_pathC_le_of_pairW_le (s := k / 2) (by omega) (fun m => hle (k / 2) m) N⟩
  -- `((k/2) + 1)^{-A} ≤ 2^A (k + 1)^{-A}`, a convergent `p`-series.
  have hp : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ (-A)) := by
    have := (Real.summable_nat_rpow.mpr (by linarith : -A < -1))
    exact (summable_nat_add_iff 1).mpr this |>.congr fun k => by push_cast; ring_nf
  refine Summable.mul_left 2 ?_
  refine Summable.mul_left C ?_
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) (hp.mul_left (2 ^ A))
  have hk : ((k : ℝ) + 1) / 2 ≤ ((k / 2 : ℕ) : ℝ) + 1 := by
    have : (k : ℝ) ≤ 2 * ((k / 2 : ℕ) : ℝ) + 1 := by
      have := Nat.lt_succ_iff.mp (Nat.lt_div_mul_add (a := k) (b := 2) (by norm_num))
      have h2 : k ≤ 2 * (k / 2) + 1 := by omega
      exact_mod_cast h2
    linarith
  calc (((k / 2 : ℕ) : ℝ) + 1) ^ (-A) ≤ (((k : ℝ) + 1) / 2) ^ (-A) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hk (by linarith)
    _ = 2 ^ A * ((k : ℝ) + 1) ^ (-A) := by
        rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
        field_simp

/-- **The drift-law chain from the dual Tao majorant** (with the cited Li–Sahlsten decay). -/
theorem summable_axis_of_dualPairDecay {ν : MeasureTheory.Measure ℝ}
    (hν : NormalNumbers.CollatzMirror.IsTwoMapMeasure ν) (h : DualPairDecay 1) :
    Summable fun x : ℕ => ‖NormalNumbers.CollatzMirror.nuHat ν ((2 : ℝ) ^ x)‖ :=
  summable_axis_of_levelMassSummable hν (levelMassSummable_of_dualPairDecay h)

end NormalNumbers.ConjecturePoolCollatzFourier
