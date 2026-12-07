/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.EnsembleTwelveLower
import NormalNumbers.CollatzMirror.DualSyracuseRatioPos

/-!
# Collatz integers in base 12: the discrepancy is at least `c/√t`

Lane G, lap 28.  `collatz_ensemble_twelve_weyl_lower` gives a
Weyl coefficient `≥ c/√t`; a finite Abel summation converts it into an interval:

**`norm_sum_ex_le_disc`** (finite samples): for points `x_i ∈ [0,1)`, `i ∈ s`, an integer `k`, and
`J > |k|`, if every count `#{i : x_i < j/J}` is within `D` of `|s| j/J` (`j ≤ J`), then
`‖Σ_i e(k x_i)‖ ≤ 2π|k| (D + |s|/J)`.  (Round `x_i` down to the grid `j/J`, regroup by cells, sum
by parts, and use `Σ_{j<J} e(kj/J) = 0`.)

**`collatz_ensemble_twelve_disc_lower`**: there is `c > 0` such that for every large `t` and all
large `K` some `v ∈ [0,1]` has `|scaleRatio (12^t) K 0 v − v| ≥ c/√t`: the share of odd `N < 2^K`
with `fract(12^t · mirrorNat N) < v` misses `v` by at least `c/√t`.  With
`collatz_ensemble_twelve_rate` (`≤ C log t/√t`) the base-12 fixed-time discrepancy of Collatz
integer mirrors is `t^{-1/2}` up to the logarithm.
-/

namespace NormalNumbers.CollatzMirror

open Finset Filter Topology
open NormalNumbers.ConjecturePoolCollatzFourier
open NormalNumbers.CollatzMirror.Ratio

open private oddSample oddSample_card from NormalNumbers.CollatzMirror.MirrorMeasure

/-- Summation by parts. -/
theorem sum_mul_sub_eq (e G : ℕ → ℂ) : ∀ n : ℕ,
    ∑ j ∈ range n, e j * (G (j + 1) - G j)
      = e n * G n - e 0 * G 0 - ∑ j ∈ range n, (e (j + 1) - e j) * G (j + 1)
  | 0 => by simp
  | n + 1 => by
    rw [sum_range_succ, sum_range_succ, sum_mul_sub_eq e G n]
    ring

theorem norm_ex_sub_ex_le (a b : ℝ) : ‖ex a - ex b‖ ≤ 2 * Real.pi * |a - b| := by
  have e : ex a - ex b = ex b * (ex (a - b) - 1) := by
    rw [mul_sub, ← ex_add', mul_one]
    congr 2
    ring
  rw [e, norm_mul, norm_ex, one_mul]
  exact norm_ex_sub_one_le _

/-- **The finite Koksma-type bound.** -/
theorem norm_sum_ex_le_disc {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → ℝ)
    (hx0 : ∀ i ∈ s, 0 ≤ x i) (hx1 : ∀ i ∈ s, x i < 1) {k : ℤ} (hk0 : k ≠ 0) (J : ℕ)
    (hJ : k.natAbs < J)
    {D : ℝ}
    (hD : ∀ j ≤ J, |((s.filter fun i => x i < (j : ℝ) / J).card : ℝ) - s.card * ((j : ℝ) / J)| ≤ D) :
    ‖∑ i ∈ s, ex ((k : ℝ) * x i)‖ ≤ 2 * Real.pi * |(k : ℝ)| * (D + s.card / J) := by
  have hJpos : 0 < J := lt_of_le_of_lt (Nat.zero_le _) hJ
  have hJR : (0 : ℝ) < J := by exact_mod_cast hJpos
  have hk : 0 ≤ 2 * Real.pi * |(k : ℝ)| := by positivity
  -- the grid index
  set idx : ι → ℕ := fun i => ⌊(J : ℝ) * x i⌋₊ with hidx
  have hidx_le : ∀ i ∈ s, (idx i : ℝ) ≤ J * x i := fun i hi =>
    Nat.floor_le (mul_nonneg hJR.le (hx0 i hi))
  have hidx_lt : ∀ i ∈ s, (J : ℝ) * x i < idx i + 1 := fun i _ => Nat.lt_floor_add_one _
  have hidx_mem : ∀ i ∈ s, idx i ∈ range J := by
    intro i hi
    rw [mem_range]
    have h1 : (J : ℝ) * x i < J := by
      have := hx1 i hi
      nlinarith
    have : (idx i : ℝ) < J := lt_of_le_of_lt (hidx_le i hi) h1
    exact_mod_cast this
  -- step 1: rounding
  have hround : ‖∑ i ∈ s, ex ((k : ℝ) * x i) - ∑ i ∈ s, ex ((k : ℝ) * ((idx i : ℝ) / J))‖
      ≤ 2 * Real.pi * |(k : ℝ)| * (s.card / J) := by
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ i ∈ s, ‖ex ((k : ℝ) * x i) - ex ((k : ℝ) * ((idx i : ℝ) / J))‖
        ≤ 2 * Real.pi * |(k : ℝ)| * (1 / J) := by
      intro i hi
      refine (norm_ex_sub_ex_le _ _).trans ?_
      rw [show (k : ℝ) * x i - (k : ℝ) * ((idx i : ℝ) / J) = (k : ℝ) * (x i - (idx i : ℝ) / J) by
        ring, abs_mul, ← mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hk
      have h1 : (idx i : ℝ) / J ≤ x i := by
        rw [div_le_iff₀ hJR]; linarith [hidx_le i hi]
      have h2 : x i - (idx i : ℝ) / J < 1 / J := by
        have : x i < ((idx i : ℝ) + 1) / J := by
          rw [lt_div_iff₀ hJR]; linarith [hidx_lt i hi]
        rw [add_div] at this
        linarith
      rw [abs_of_nonneg (by linarith)]
      exact h2.le
    refine (sum_le_sum hterm).trans (le_of_eq ?_)
    rw [sum_const, nsmul_eq_mul]
    ring
  -- step 2: regroup by cells
  set F : ℕ → ℕ := fun j => (s.filter fun i => x i < (j : ℝ) / J).card with hF
  have hcell : ∀ j, (s.filter fun i => idx i = j).card + F j = F (j + 1) := by
    intro j
    simp only [hF]
    rw [← card_union_of_disjoint]
    · congr 1
      ext i
      simp only [mem_union, mem_filter]
      constructor
      · rintro (⟨hi, h⟩ | ⟨hi, h⟩)
        · refine ⟨hi, ?_⟩
          rw [lt_div_iff₀ hJR]
          have := hidx_lt i hi
          rw [h] at this
          push_cast
          linarith
        · refine ⟨hi, lt_of_lt_of_le h ?_⟩
          gcongr
          push_cast
          linarith
      · rintro ⟨hi, h⟩
        by_cases hlt : x i < (j : ℝ) / J
        · exact Or.inr ⟨hi, hlt⟩
        · refine Or.inl ⟨hi, ?_⟩
          rw [not_lt, div_le_iff₀ hJR] at hlt
          rw [lt_div_iff₀ hJR] at h
          have hge : j ≤ idx i := by
            apply Nat.le_floor
            linarith
          have hlt2 : idx i < j + 1 := by
            have : (idx i : ℝ) < j + 1 := by
              push_cast at h
              linarith [hidx_le i hi]
            exact_mod_cast this
          omega
    · rw [disjoint_filter]
      intro i hi h hlt
      rw [lt_div_iff₀ hJR] at hlt
      have := hidx_le i hi
      rw [h] at this
      linarith
  -- step 3: the uniform part and summation by parts
  set G : ℕ → ℂ := fun j => ((F j : ℝ) - s.card * ((j : ℝ) / J) : ℝ) with hG
  set e : ℕ → ℂ := fun j => ex ((j : ℝ) * k / J) with he
  have hregroup : ∑ i ∈ s, ex ((k : ℝ) * ((idx i : ℝ) / J))
      = ∑ j ∈ range J, e j * ((((F (j + 1) : ℝ) - (F j : ℝ)) : ℝ) : ℂ) := by
    rw [← sum_fiberwise_of_maps_to hidx_mem]
    refine sum_congr rfl fun j _ => ?_
    have hc : ((s.filter fun i => idx i = j).card : ℝ) = (F (j + 1) : ℝ) - F j := by
      have := hcell j
      have h' : ((s.filter fun i => idx i = j).card : ℝ) + F j = F (j + 1) := by
        exact_mod_cast this
      linarith
    rw [sum_congr rfl (fun i hi => by
      rw [(mem_filter.mp hi).2, show (k : ℝ) * ((j : ℝ) / J) = (j : ℝ) * k / J by ring]),
      sum_const, nsmul_eq_mul, ← hc]
    simp only [he]
    push_cast
    ring
  have hF0 : F 0 = 0 := by
    simp only [hF]
    rw [card_eq_zero, filter_eq_empty_iff]
    intro i hi
    simp only [Nat.cast_zero, zero_div, not_lt]
    exact hx0 i hi
  have hFJ : F J = s.card := by
    simp only [hF]
    congr 1
    rw [filter_eq_self]
    intro i hi
    rw [div_self hJR.ne']
    exact hx1 i hi
  have hG0 : G 0 = 0 := by simp [hG, hF0]
  have hGJ : G J = 0 := by
    simp only [hG, hFJ]
    rw [div_self hJR.ne']
    simp
  have hsplit : ∑ j ∈ range J, e j * ((((F (j + 1) : ℝ) - (F j : ℝ)) : ℝ) : ℂ)
      = ∑ j ∈ range J, e j * (G (j + 1) - G j)
        + ((s.card : ℂ) / J) * ∑ j ∈ range J, e j := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp only [hG]
    push_cast
    field_simp
    ring
  have hzero : ∑ j ∈ range J, e j = 0 := by
    simp only [he]
    rw [sum_range_ex_mul J hJpos k, if_neg]
    rintro ⟨m, hm⟩
    have h1 := congrArg Int.natAbs hm
    rw [Int.natAbs_mul, Int.natAbs_natCast] at h1
    have hm0 : m.natAbs ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at h1
      exact hk0 (Int.natAbs_eq_zero.mp h1)
    have : J ≤ k.natAbs := by
      rw [h1]
      exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hm0)
    omega
  have hparts : ‖∑ j ∈ range J, e j * (G (j + 1) - G j)‖ ≤ 2 * Real.pi * |(k : ℝ)| * D := by
    rw [sum_mul_sub_eq e G J, hG0, hGJ, mul_zero, mul_zero, sub_zero, zero_sub, norm_neg]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ j ∈ range J, ‖(e (j + 1) - e j) * G (j + 1)‖
        ≤ 2 * Real.pi * |(k : ℝ)| * (1 / J) * D := by
      intro j hj
      rw [norm_mul]
      have h1 : ‖e (j + 1) - e j‖ ≤ 2 * Real.pi * |(k : ℝ)| * (1 / J) := by
        simp only [he]
        refine (norm_ex_sub_ex_le _ _).trans (le_of_eq ?_)
        rw [show ((j + 1 : ℕ) : ℝ) * k / J - (j : ℝ) * k / J = (k : ℝ) * (1 / J) by
          push_cast; ring, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / J)]
        ring
      have h2 : ‖G (j + 1)‖ ≤ D := by
        simp only [hG, Complex.norm_real, Real.norm_eq_abs]
        exact hD (j + 1) (by rw [mem_range] at hj; omega)
      exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    refine (sum_le_sum hterm).trans (le_of_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]
    field_simp
  -- assemble
  have hmain : ∑ i ∈ s, ex ((k : ℝ) * ((idx i : ℝ) / J))
      = ∑ j ∈ range J, e j * (G (j + 1) - G j) := by
    rw [hregroup, hsplit, hzero, mul_zero, add_zero]
  calc ‖∑ i ∈ s, ex ((k : ℝ) * x i)‖
      ≤ ‖∑ i ∈ s, ex ((k : ℝ) * x i) - ∑ i ∈ s, ex ((k : ℝ) * ((idx i : ℝ) / J))‖
        + ‖∑ i ∈ s, ex ((k : ℝ) * ((idx i : ℝ) / J))‖ := norm_le_norm_sub_add _ _
    _ ≤ 2 * Real.pi * |(k : ℝ)| * (s.card / J) + 2 * Real.pi * |(k : ℝ)| * D :=
        add_le_add hround (by rw [hmain]; exact hparts)
    _ = 2 * Real.pi * |(k : ℝ)| * (D + s.card / J) := by ring

/-- `ensembleWeyl` in terms of `ex`. -/
theorem ensembleWeyl_eq_ex (a : ℝ) (k : ℤ) (K : ℕ) :
    ensembleWeyl a k K = (∑ N ∈ oddSample K, ex ((k : ℝ) * Int.fract (a * mirrorNat N)))
      / 2 ^ (K - 1) := by
  unfold ensembleWeyl oddSample ex
  -- v4.36 port: `congr 1` unfolds the complex arithmetic; name the congruences instead
  refine congrArg₂ (· / ·) ?_ rfl
  refine sum_congr rfl fun N _ => ?_
  refine congrArg Complex.exp ?_
  push_cast
  ring

/-- **Collatz integers, base 12, discrepancy lower bound (unconditional).**  For every large `t`
and all large `K` some `v ∈ [0,1]` has `|scaleRatio (12^t) K 0 v − v| ≥ c/√t`. -/
@[blueprint (title := "Collatz integers: the base-12 fixed-time discrepancy of the mirrors is at least c/sqrt t (unconditional; sharp up to log t)")]
theorem collatz_ensemble_twelve_disc_lower : ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℕ in atTop, ∃ K₀ : ℕ,
    ∀ K, K₀ ≤ K → ∃ v : ℝ, 0 ≤ v ∧ v ≤ 1 ∧
      c / √(t : ℝ) ≤ |scaleRatio ((12 : ℝ) ^ t) K 0 v - v| := by
  obtain ⟨k, hk, c, hc, hev⟩ := collatz_ensemble_twelve_weyl_lower
  have hkabs : (0 : ℝ) < |(k : ℝ)| := abs_pos.mpr (by exact_mod_cast hk)
  refine ⟨c / (8 * Real.pi * |(k : ℝ)|), by positivity, ?_⟩
  filter_upwards [hev, eventually_gt_atTop 0] with t ht ht0
  obtain ⟨K₀, hK₀⟩ := ht
  refine ⟨max K₀ 1, fun K hK => ?_⟩
  have hK1 : 1 ≤ K := le_trans (le_max_right _ _) hK
  have hW := hK₀ K (le_trans (le_max_left _ _) hK)
  have hs : 0 < √(t : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast ht0)
  -- the grid
  set J : ℕ := ⌈4 * Real.pi * |(k : ℝ)| * √(t : ℝ) / c⌉₊ + k.natAbs + 1 with hJ
  have hJk : k.natAbs < J := by omega
  have hJR : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hJbig : 4 * Real.pi * |(k : ℝ)| * √(t : ℝ) / c < J := by
    have h1 := Nat.le_ceil (4 * Real.pi * |(k : ℝ)| * √(t : ℝ) / c)
    have h2 : (⌈4 * Real.pi * |(k : ℝ)| * √(t : ℝ) / c⌉₊ : ℝ) < J := by
      rw [hJ]; push_cast; linarith [(Nat.cast_nonneg k.natAbs : (0 : ℝ) ≤ k.natAbs)]
    linarith
  by_contra hcon
  push_neg at hcon
  set M : ℕ := (oddSample K).card with hM
  have hMval : (M : ℝ) = 2 ^ (K - 1) := by rw [hM, oddSample_card hK1]; push_cast; rfl
  have hMpos : (0 : ℝ) < M := by rw [hMval]; positivity
  set x : ℕ → ℝ := fun N => Int.fract ((12 : ℝ) ^ t * mirrorNat N) with hx
  -- every grid count is close
  have hD : ∀ j ≤ J, |(((oddSample K).filter fun N => x N < (j : ℝ) / J).card : ℝ)
      - (oddSample K).card * ((j : ℝ) / J)| ≤ M * (c / (8 * Real.pi * |(k : ℝ)|) / √(t : ℝ)) := by
    intro j hj
    have hv0 : (0 : ℝ) ≤ (j : ℝ) / J := by positivity
    have hv1 : (j : ℝ) / J ≤ 1 := by
      rw [div_le_one hJR]; exact_mod_cast hj
    have h := (hcon ((j : ℝ) / J) hv0 hv1).le
    have hcard : (((oddSample K).filter fun N => x N < (j : ℝ) / J).card : ℝ)
        = scaleRatio ((12 : ℝ) ^ t) K 0 ((j : ℝ) / J) * M := by
      unfold scaleRatio
      rw [hMval, div_mul_cancel₀ _ (by positivity)]
      congr 2
      unfold oddSample
      rw [filter_filter]
      refine filter_congr fun N _ => ?_
      simp only [hx, Set.mem_Ico, Int.fract_nonneg, true_and]
    rw [hcard, ← hM, show scaleRatio ((12 : ℝ) ^ t) K 0 ((j : ℝ) / J) * M - M * ((j : ℝ) / J)
        = M * (scaleRatio ((12 : ℝ) ^ t) K 0 ((j : ℝ) / J) - (j : ℝ) / J) by ring, abs_mul,
      abs_of_pos hMpos]
    exact mul_le_mul_of_nonneg_left h hMpos.le
  have hbound := norm_sum_ex_le_disc (oddSample K) x (fun N _ => Int.fract_nonneg _)
    (fun N _ => Int.fract_lt_one _) hk J hJk hD
  rw [← hM] at hbound
  -- the Weyl coefficient is too small
  have hWle : ‖ensembleWeyl ((12 : ℝ) ^ t) k K‖
      ≤ 2 * Real.pi * |(k : ℝ)| * (c / (8 * Real.pi * |(k : ℝ)|) / √(t : ℝ) + 1 / J) := by
    rw [ensembleWeyl_eq_ex, norm_div, show ‖(2 : ℂ) ^ (K - 1)‖ = (M : ℝ) by
      rw [hMval, norm_pow]; simp]
    rw [div_le_iff₀ hMpos]
    refine hbound.trans (le_of_eq ?_)
    field_simp
  have hfirst : 2 * Real.pi * |(k : ℝ)| * (c / (8 * Real.pi * |(k : ℝ)|) / √(t : ℝ))
      = c / √(t : ℝ) / 4 := by
    field_simp
    ring
  have h4 : 4 * Real.pi * |(k : ℝ)| * √(t : ℝ) < J * c := by
    have := hJbig
    rwa [div_lt_iff₀ hc] at this
  have hsecond : 2 * Real.pi * |(k : ℝ)| * (1 / J) < c / √(t : ℝ) / 2 := by
    rw [mul_one_div, div_div, div_lt_div_iff₀ hJR (by positivity)]
    linarith [h4]
  have hsplit : 2 * Real.pi * |(k : ℝ)| * (c / (8 * Real.pi * |(k : ℝ)|) / √(t : ℝ) + 1 / J)
      = 2 * Real.pi * |(k : ℝ)| * (c / (8 * Real.pi * |(k : ℝ)|) / √(t : ℝ))
        + 2 * Real.pi * |(k : ℝ)| * (1 / J) := by ring
  have hcpos : 0 < c / √(t : ℝ) := by positivity
  linarith

end NormalNumbers.CollatzMirror
