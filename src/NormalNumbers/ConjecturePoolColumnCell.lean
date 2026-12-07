/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjecturePoolTwist
import NormalNumbers.ConjecturePoolStrips
import Architect

/-!
# Theorem A discharges `ColumnCellBound`: the lowest `log₃ N` ternary digits of `2^n` are normal on average

`Twist.ColumnCellBound` (strips.md A3) entered `ConjecturePoolTwist.lean` as a hypothesis
in an earlier module, with the remark that it is proved elsewhere and "not re-proved here".  Both
modules are now in this repository, so the hypothesis is a theorem.

* `filter_cell_eq_stripWord`: the exponents `n ∈ [s, s + T)` whose site point at column `j` lies
  in the depth-`r` cell `w` are those whose word `stripWord n j r` is `w`.
* `columnCellBound`: **`ColumnCellBound` is a theorem**, from Theorem A
  (`abs_stripWord_card_sub_le`, the bottom strip) and `point_mem_cell_iff_stripWord`.
* `lowDigitNormality`: `LowDigitNormality J` for every `J → ∞` with `3^(J/2) (J+1)² = o(N)`, with
  no hypothesis (it was `lowDigitNormality_of_columnCellBound`).
* `lowDigitNormality_log`: the instance `J N = ⌊log₃ N⌋`.  For every interval `[l, u) ⊆ [0, 1)`,
  the share of the sites `(n, j)`, `n ≤ N`, `j ≤ ⌊log₃ N⌋`, whose point `2^n / 3^j mod 1` lies in
  `[l, u)` tends to `u - l`: the lowest `⌊log₃ N⌋` ternary digits of `2^n`, `n ≤ N`, are normal on
  average.

The strip holds a vanishing share of the triangle (`J = o(N)`), so this says nothing about the
crux of the twist lane (`TwistZones.ZoneWeight (natDigits 1)`); it is the bottom strip of
strips.md, Part A, now unconditional.
-/

namespace NormalNumbers.ConjecturePoolDigits.Twist

open Finset Filter Asymptotics

/-- The exponents of a block whose site point at column `j` lies in the depth-`r` cell `w` are the
exponents whose word of length `r` below position `j` is `w`. -/
theorem filter_cell_eq_stripWord {j r : ℕ} (hrj : r ≤ j) (w s T : ℕ) :
    ((range T).image (· + s)).filter
        (fun n => point 2 3 n j ∈ Set.Ico ((w : ℚ) / 3 ^ r) (((w : ℚ) + 1) / 3 ^ r)) =
      (Finset.Ico s (s + T)).filter (fun n => stripWord n j r = w) := by
  ext n
  simp only [mem_filter, mem_image, mem_range, mem_Ico, point_mem_cell_iff_stripWord hrj]
  constructor
  · rintro ⟨⟨m, hm, rfl⟩, h⟩
    exact ⟨⟨by omega, by omega⟩, h⟩
  · rintro ⟨⟨h1, h2⟩, h⟩
    exact ⟨⟨n - s, by omega, by omega⟩, h⟩

/-- **`ColumnCellBound` is a theorem** (Theorem A of the strips note, `abs_stripWord_card_sub_le`):
over `T` consecutive exponents the number of `n` whose point at column `j` lies in the depth-`r`
cell `w` is `T/3^r` up to `3^⌈j/2⌉ (1 + j log 3)²`, for `1 ≤ r < j`. -/
@[blueprint (title := "ColumnCellBound (Theorem A, bottom strip) is a theorem")]
theorem columnCellBound : ColumnCellBound := by
  intro j r h2j hr hrj w hw s T
  rw [filter_cell_eq_stripWord hrj.le]
  exact abs_stripWord_card_sub_le h2j hr hrj hw s T

/-- **`LowDigitNormality J`, unconditionally**, whenever `J → ∞` and `3^(J/2) (J+1)² = o(N)`. -/
theorem lowDigitNormality {J : ℕ → ℕ} (hJ : Tendsto J atTop atTop)
    (hsmall : Tendsto (fun N : ℕ => (3 : ℝ) ^ ((J N : ℝ) / 2) * ((J N : ℝ) + 1) ^ 2 / N)
      atTop (nhds 0)) :
    LowDigitNormality J :=
  lowDigitNormality_of_columnCellBound columnCellBound hJ hsmall

/-- `⌊log₃ N⌋ → ∞`. -/
theorem tendsto_log_three : Tendsto (fun N : ℕ => Nat.log 3 N) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b => ⟨3 ^ b, fun _ hN => Nat.le_log_of_pow_le (by norm_num) hN⟩

/-- `(log x + 1)² / √x → 0`. -/
theorem tendsto_log_add_one_sq_div_sqrt :
    Tendsto (fun x : ℝ => (Real.log x + 1) ^ 2 / x ^ ((1 : ℝ) / 2)) atTop (nhds 0) := by
  have hq : (0 : ℝ) < 1 / 4 := by norm_num
  have h1 : (fun x : ℝ => Real.log x + 1) =o[atTop] fun x => x ^ ((1 : ℝ) / 4) := by
    refine (isLittleO_log_rpow_atTop hq).add ?_
    refine (isLittleO_one_left_iff ℝ).mpr ?_
    refine (tendsto_rpow_atTop hq).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with x hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hx _)]
  have h2 : (fun x : ℝ => (Real.log x + 1) ^ 2) =o[atTop] fun x => x ^ ((1 : ℝ) / 2) := by
    have h3 := h1.mul h1
    refine (h3.congr' ?_ ?_)
    · filter_upwards with x
      ring
    · filter_upwards [eventually_ge_atTop 0] with x hx
      rw [← Real.rpow_add' hx (by norm_num)]
      norm_num
  exact h2.tendsto_div_nhds_zero

/-- The error term at `J N = ⌊log₃ N⌋` is at most `(log N + 1)² / √N`. -/
theorem logThree_err_le {N : ℕ} (hN : 1 ≤ N) :
    (3 : ℝ) ^ ((Nat.log 3 N : ℝ) / 2) * ((Nat.log 3 N : ℝ) + 1) ^ 2 / N ≤
      (Real.log N + 1) ^ 2 / (N : ℝ) ^ ((1 : ℝ) / 2) := by
  set J := Nat.log 3 N with hJ
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hpow : (3 : ℝ) ^ J ≤ N := by
    have := Nat.pow_log_le_self 3 (show N ≠ 0 by omega)
    exact_mod_cast this
  -- `3^(J/2) ≤ √N`
  have hsqrt : (3 : ℝ) ^ ((J : ℝ) / 2) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by
    have e : (3 : ℝ) ^ ((J : ℝ) / 2) = ((3 : ℝ) ^ J) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      ring_nf
    rw [e]
    exact Real.rpow_le_rpow (by positivity) hpow (by norm_num)
  -- `J ≤ log N`
  have hlog3 : 1 < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith
  have hJlog : (J : ℝ) ≤ Real.log N := by
    have h1 : Real.log ((3 : ℝ) ^ J) ≤ Real.log N := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at h1
    have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
    nlinarith
  have hsq : ((J : ℝ) + 1) ^ 2 ≤ (Real.log N + 1) ^ 2 := by
    have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
    have : (J : ℝ) + 1 ≤ Real.log N + 1 := by linarith
    exact pow_le_pow_left₀ (by linarith) this 2
  have hs0 : (0 : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hNpos _
  have hNsplit : (N : ℝ) = (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_add hNpos]
    norm_num
  rw [div_le_div_iff₀ hNpos hs0]
  calc (3 : ℝ) ^ ((J : ℝ) / 2) * ((J : ℝ) + 1) ^ 2 * (N : ℝ) ^ ((1 : ℝ) / 2)
      ≤ (N : ℝ) ^ ((1 : ℝ) / 2) * (Real.log N + 1) ^ 2 * (N : ℝ) ^ ((1 : ℝ) / 2) := by
        gcongr
    _ = (Real.log N + 1) ^ 2 * ((N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 2)) := by ring
    _ = (Real.log N + 1) ^ 2 * N := by rw [← hNsplit]

/-- The error condition of `lowDigitNormality` holds at `J N = ⌊log₃ N⌋`. -/
theorem logThree_small :
    Tendsto (fun N : ℕ => (3 : ℝ) ^ ((Nat.log 3 N : ℝ) / 2) * ((Nat.log 3 N : ℝ) + 1) ^ 2 / N)
      atTop (nhds 0) := by
  have hf := tendsto_log_add_one_sq_div_sqrt.comp tendsto_natCast_atTop_atTop
  refine squeeze_zero' (Eventually.of_forall fun N => by positivity) ?_ hf
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact logThree_err_le hN

/-- **The lowest `⌊log₃ N⌋` ternary digits of `2^n`, `n ≤ N`, are normal on average**,
unconditionally: for every `[l, u) ⊆ [0, 1)`, the share of the sites `(n, j)` with `n ≤ N` and
`j ≤ ⌊log₃ N⌋` whose point `2^n / 3^j mod 1` lies in `[l, u)` tends to `u - l`. -/
@[blueprint (title := "The lowest log_3 N ternary digits of 2^n (n ≤ N) are normal on average")]
theorem lowDigitNormality_log : LowDigitNormality fun N => Nat.log 3 N :=
  lowDigitNormality tendsto_log_three logThree_small

end NormalNumbers.ConjecturePoolDigits.Twist
