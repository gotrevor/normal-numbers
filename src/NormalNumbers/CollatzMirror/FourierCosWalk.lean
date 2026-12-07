/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.FourierPairing

/-!
# The cosine walk: Tao's Proposition 7.3 for the reflected walk, as one open node

Lane G, lap 2.  Tao (2019, Lemma 7.2 and (7.10)) keeps only the pair sum `b = 3`, where the free
level takes two values and the pair average is a cosine, and bounds every other pair by `1`.  For
the dual variable the same step gives

    ‖freeSum c i m (m + 3)‖ = 2 |cos(π c 2^{m+1} / 3^i)|          (`norm_freeSum_three`),
    ‖freeSum c i m (m + b)‖ ≤ b - 1                                (`norm_freeSum_le_pred`),

hence `pairW ≤ cosW` (`pairW_le_cosW`), where `cosW` is the expectation of a product of cosines
over the times with `b = 3` along the pair walk `m ↦ m + b`, `b ~ (b-1) 2^{-b}`:

    cosW c 0 m = 1,
    cosW c (t+1) m = Σ_b 2^{-b} wgt(b) cosW c t (m+b),
    wgt(3) = 2 |cos(π c 2^{m+1}/3^{2t+1})|,  wgt(b) = b - 1 otherwise.

`CosWalkDecay c` (open): `cosW c t m ≤ C (t+1)^{-A}` for some `A > 1`, uniformly in `m`.  This is
exactly Tao's Proposition 7.3 transported to the dual walk: the phase `c 2^{m+1}/3^{2t+1}` is
Tao's `θ(j, l)` (`tao-collatz`, `Sec7/Setup.lean`, `θq`) with `l = -m`, so the black set is his
union of separated triangles (Lemma 7.4, which uses only the recursions `θ(j+1,l) = 9θ`,
`θ(j,l-1) = 2θ` and `3 ∤ ξ`); the walk moves `l ↦ l - b` instead of `l ↦ l + b`.  In Tao's walk
the drift (slope 4) beats the triangle diagonal (slope `log 9/log 2 ≈ 3.17`) and the walk exits
through the top edge; the dual walk runs along the triangle's cone and always exits through the
hypotenuse, after at most `(size)/log 36` steps.
Edge proved here: `CosWalkDecay c → DualPairDecay c`.

Numerics (`dual_tao_majorant_probe.py`, column CRUDE): the supremum over starts decays by about
`0.94`–`0.96` per pair step through depth 12 (`0.875` at depth 1, `0.747` at depth 12).
-/

namespace NormalNumbers.ConjecturePoolCollatzFourier

open Finset

/-- `‖1 + e(t)‖ = 2 |cos(π t)|`. -/
theorem norm_one_add_ex (t : ℝ) : ‖1 + ex t‖ = 2 * |Real.cos (Real.pi * t)| := by
  set w : ℂ := ex (t / 2)
  have hw : ex t = w ^ 2 := by
    simp only [w, ex, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hwn : ‖w‖ = 1 := norm_ex _
  have hconj : w * (starRingEnd ℂ) w = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hwn]
    simp
  have hre : w.re = Real.cos (Real.pi * t) := by
    simp only [w, ex]
    rw [show 2 * (Real.pi : ℂ) * Complex.I * ((t / 2 : ℝ) : ℂ) = ((Real.pi * t : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    rw [Complex.exp_ofReal_mul_I_re]
  have h1 : 1 + ex t = w * ((starRingEnd ℂ) w + w) := by
    rw [hw, mul_add, hconj]
    ring
  rw [h1, norm_mul, hwn, one_mul, add_comm, Complex.add_conj, hre, Complex.norm_real,
    Real.norm_eq_abs, abs_mul]
  norm_num

/-- The free sum over one gap: at most `b - 1` terms. -/
theorem norm_freeSum_le_pred (c i m b : ℕ) : ‖freeSum c i m (m + b)‖ ≤ ((b - 1 : ℕ) : ℝ) := by
  unfold freeSum
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_ex, sum_const, Nat.card_Ioo, nsmul_eq_mul, mul_one]
  exact_mod_cast (by omega : m + b - m - 1 ≤ b - 1)

/-- **Tao's Lemma 7.2 for the dual variable.**  At gap `3` the free level takes two values. -/
theorem norm_freeSum_three (c i m : ℕ) :
    ‖freeSum c i m (m + 3)‖ =
      2 * |Real.cos (Real.pi * (((c * 2 ^ (m + 1) : ℕ) : ℝ) / 3 ^ i))| := by
  unfold freeSum
  have hI : Ioo m (m + 3) = {m + 1, m + 2} := by
    ext x
    simp only [mem_Ioo, mem_insert, mem_singleton]
    omega
  rw [hI, sum_pair (by omega)]
  rw [← ex_eq_ex_sitePhase, ← ex_eq_ex_sitePhase]
  set t : ℝ := ((c * 2 ^ (m + 1) : ℕ) : ℝ) / 3 ^ i
  have h2 : (((c * 2 ^ (m + 2) : ℕ) : ℝ) / 3 ^ i) = t + t := by
    simp only [t]
    push_cast
    ring
  rw [h2]
  have hsplit : ex (t + t) = ex t * ex t := by
    unfold ex
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hsplit, show ex t + ex t * ex t = ex t * (1 + ex t) by ring, norm_mul, norm_ex, one_mul,
    norm_one_add_ex]

/-- The gap weight: `2|cos|` at gap `3`, the trivial count `b - 1` otherwise. -/
noncomputable def cosWgt (c i m b : ℕ) : ℝ :=
  if b = 3 then 2 * |Real.cos (Real.pi * (((c * 2 ^ (m + 1) : ℕ) : ℝ) / 3 ^ i))|
  else ((b - 1 : ℕ) : ℝ)

theorem norm_freeSum_le_cosWgt (c i m b : ℕ) : ‖freeSum c i m (m + b)‖ ≤ cosWgt c i m b := by
  unfold cosWgt
  split_ifs with h
  · subst h; exact (norm_freeSum_three c i m).le
  · exact norm_freeSum_le_pred c i m b

theorem cosWgt_nonneg (c i m b : ℕ) : 0 ≤ cosWgt c i m b := by
  unfold cosWgt
  split_ifs <;> positivity

theorem cosWgt_le (c i m b : ℕ) : cosWgt c i m b ≤ b := by
  unfold cosWgt
  split_ifs with h
  · subst h
    have := Real.abs_cos_le_one (Real.pi * (((c * 2 ^ (m + 1) : ℕ) : ℝ) / 3 ^ i))
    push_cast at this ⊢
    linarith
  · have : ((b - 1 : ℕ) : ℝ) ≤ b := by exact_mod_cast Nat.sub_le b 1
    exact this

/-- **The cosine walk** (Tao's majorant for the dual walk). -/
noncomputable def cosW (c : ℕ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | t + 1, m => ∑' b : ℕ, (1 / 2 : ℝ) ^ b * cosWgt c (2 * t + 1) m b * cosW c t (m + b)

theorem cosW_zero (c m : ℕ) : cosW c 0 m = 1 := by rw [cosW]

theorem cosW_succ (c t m : ℕ) : cosW c (t + 1) m =
    ∑' b : ℕ, (1 / 2 : ℝ) ^ b * cosWgt c (2 * t + 1) m b * cosW c t (m + b) := by
  rw [cosW]

/-- `0 ≤ cosW ≤ 2^t` and the defining series is summable. -/
theorem cosW_bounds (c : ℕ) : ∀ t m : ℕ, 0 ≤ cosW c t m ∧ cosW c t m ≤ 2 ^ t ∧
    Summable (fun b : ℕ => (1 / 2 : ℝ) ^ b * cosWgt c (2 * t + 1) m b * cosW c t (m + b)) := by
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
    refine ⟨by rw [cosW_zero]; norm_num, by rw [cosW_zero]; simp, ?_⟩
    refine Summable.of_nonneg_of_le (fun b => by
        rw [cosW_zero]; exact mul_nonneg (mul_nonneg (by positivity) (cosWgt_nonneg _ _ _ _))
          zero_le_one) (fun b => ?_) hgeo
    rw [cosW_zero, mul_one, mul_comm]
    gcongr
    exact cosWgt_le c _ m b
  | succ t ih =>
    have hle : ∀ m b, (1 / 2 : ℝ) ^ b * cosWgt c (2 * t + 1) m b * cosW c t (m + b) ≤
        2 ^ t * ((b : ℝ) * (1 / 2 : ℝ) ^ b) := by
      intro m b
      have h1 := cosWgt_le c (2 * t + 1) m b
      have h1' := cosWgt_nonneg c (2 * t + 1) m b
      have h2 := (ih (m + b)).2.1
      have h3 := (ih (m + b)).1
      calc (1 / 2 : ℝ) ^ b * cosWgt c (2 * t + 1) m b * cosW c t (m + b)
          ≤ (1 / 2 : ℝ) ^ b * b * 2 ^ t := by gcongr
        _ = 2 ^ t * ((b : ℝ) * (1 / 2 : ℝ) ^ b) := by ring
    have hval : ∀ m, 0 ≤ cosW c (t + 1) m ∧ cosW c (t + 1) m ≤ 2 ^ (t + 1) := by
      intro m
      rw [cosW_succ]
      refine ⟨tsum_nonneg fun b => mul_nonneg (mul_nonneg (by positivity)
        (cosWgt_nonneg _ _ _ _)) (ih _).1, ?_⟩
      calc ∑' b : ℕ, (1 / 2 : ℝ) ^ b * cosWgt c (2 * t + 1) m b * cosW c t (m + b)
          ≤ ∑' b : ℕ, 2 ^ t * ((b : ℝ) * (1 / 2 : ℝ) ^ b) :=
            (ih m).2.2.tsum_le_tsum (hle m) (hgeo.mul_left _)
        _ = 2 ^ (t + 1) := by rw [tsum_mul_left, hgeo_sum, pow_succ]
    intro m
    refine ⟨(hval m).1, (hval m).2, ?_⟩
    refine Summable.of_nonneg_of_le (fun b => mul_nonneg (mul_nonneg (by positivity)
      (cosWgt_nonneg _ _ _ _)) (hval _).1) (fun b => ?_) (hgeo.mul_left (2 ^ (t + 1)))
    have h1 := cosWgt_le c (2 * (t + 1) + 1) m b
    have h1' := cosWgt_nonneg c (2 * (t + 1) + 1) m b
    have e2 := (hval (m + b)).2
    have e3 := (hval (m + b)).1
    calc (1 / 2 : ℝ) ^ b * cosWgt c (2 * (t + 1) + 1) m b * cosW c (t + 1) (m + b)
        ≤ (1 / 2 : ℝ) ^ b * b * 2 ^ (t + 1) := by gcongr
      _ = 2 ^ (t + 1) * ((b : ℝ) * (1 / 2 : ℝ) ^ b) := by ring

/-- **Tao's majorant dominates the pairing majorant.** -/
theorem pairW_le_cosW (c : ℕ) : ∀ t m : ℕ, pairW c t m ≤ cosW c t m := by
  intro t
  induction t with
  | zero => intro m; rw [pairW_zero, cosW_zero]
  | succ t ih =>
    intro m
    rw [pairW_succ, cosW_succ]
    refine (pairW_bounds c t m).2.2.tsum_le_tsum (fun b => ?_) (cosW_bounds c t m).2.2
    have h1 := norm_freeSum_le_cosWgt c (2 * t + 1) m b
    have h2 := ih (m + b)
    have h3 := (pairW_bounds c t (m + b)).1
    have h4 := cosWgt_nonneg c (2 * t + 1) m b
    gcongr

/-- **Open node: Tao's Proposition 7.3 for the reflected (dual) walk.**  The cosine walk decays at
a summable polynomial rate, uniformly in the start.  Meant for `¬ 3 ∣ c` (at `c = 0` every
weight is trivial and the node is false); the chain uses `c = 1`.

Tao proves the analogue for his walk (`l ↦ l + b`) with every exponent `A`; the black set here is
his (same phase `θ`), the walk direction in `l` is reversed.  Evidence:
`dual_tao_majorant_probe.py`, CRUDE column (ratio `0.94`–`0.96` per pair step, depth ≤ 12).
The architecture of Tao §7.3–7.4 (holding times, `Q_m` monotonicity, three cases)
should transfer, with Cases 2–3 and Lemma 7.10 re-proved for exits through the hypotenuse. -/
def CosWalkDecay (c : ℕ) : Prop :=
  ∃ C A : ℝ, 1 < A ∧ ∀ t m : ℕ, cosW c t m ≤ C * ((t : ℝ) + 1) ^ (-A)

/-- Edge: the cosine-walk bound gives the pairing-majorant bound. -/
theorem dualPairDecay_of_cosWalkDecay {c : ℕ} (h : CosWalkDecay c) : DualPairDecay c := by
  obtain ⟨C, A, hA, hle⟩ := h
  exact ⟨C, A, hA, fun t m => (pairW_le_cosW c t m).trans (hle t m)⟩

/-- **The chain to the `2^x` axis from the dual Proposition 7.3.** -/
@[blueprint (title := "Collatz mirror: Tao's Proposition 7.3 for the reflected walk gives summability on the 2^x axis")]
theorem summable_axis_of_cosWalkDecay {ν : MeasureTheory.Measure ℝ}
    (hν : NormalNumbers.CollatzMirror.IsTwoMapMeasure ν) (h : CosWalkDecay 1) :
    Summable fun x : ℕ => ‖NormalNumbers.CollatzMirror.nuHat ν ((2 : ℝ) ^ x)‖ :=
  summable_axis_of_dualPairDecay hν (dualPairDecay_of_cosWalkDecay h)

end NormalNumbers.ConjecturePoolCollatzFourier
