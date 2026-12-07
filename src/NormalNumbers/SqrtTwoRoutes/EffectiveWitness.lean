/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.EscapeBlocks
import NormalNumbers.SqrtTwoRoutes.CantorSubsetRotation

/-!
# An effective `sqrtTwo_witness`: explicit height for the fibbinary approximation

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts").  Assembled
from `EscapeBlocks.witness_effective`.

* `witness_params`: if `P (H + P) ≤ 2·4^C` and `2H (15/16)^t + 1/(4Hδ²) < 1` with
  `δ = 1/(8√2 · 2^m P)`, there are a fibbinary `F = Σ_{j∈S} 4^j`, `S ⊆ [B, a_t)`, and
  `y ≡ 1 (mod P)` with `F < y√2`, `2^m (y√2 - F) < 1/4` and `4^B ≤ F < 4^(a_t)`
  (`a_t = EscapeBlocks.blk B C t`).
* `witness_explicit`: with `L = log₂ P + 1` (`P < 2^L`), the closed-form choice
  `H = 128·4^m P²`, `C = m + 4 + 2L`, `t = 11 (11 + 2m + 2L)` meets those inequalities, and
  `blk_lt` bounds `a_t < (B + C + 1) 2^t`, so `log₄ F < (B + m + 2L + 5) 2^(22m + 22L + 121)`:
  bit length polynomial in `P` and `2^m` for fixed `B`.

**POSITIVE (kernel), unconditional.**  The same conclusion as
`CantorSubsetRotation.sqrtTwo_witness` with an explicit height: bit length polynomial in `P 2^m`
(height doubly exponential in `m`).
An effective baseline only, far from the height linear in `m` that a growing-gap endpoint needs,
and nothing uniform in the odd cut core.
-/

namespace NormalNumbers.SqrtTwoRoutes.EffectiveWitness

open Finset EscapeBlocks

/-- Closeness to `z` inside `[0, 1]` pins the fractional part. -/
theorem fract_mem_of_dn {t z δ : ℝ} (h : dn (t - z) < δ) (h0 : 0 ≤ z - δ) (h1 : z + δ ≤ 1) :
    Int.fract t ∈ Set.Ioo (z - δ) (z + δ) := by
  set k := round (t - z)
  have hlt := abs_lt.1 (show |t - z - k| < δ from h)
  have hfr : Int.fract t = t - k := by
    rw [Int.fract_eq_iff]
    exact ⟨by linarith, by linarith, ⟨k, by ring⟩⟩
  rw [hfr]; constructor <;> linarith

theorem blk_add_lt (B C t : ℕ) : blk B C t + C + 1 ≤ (B + C + 1) * 2 ^ t := by
  induction t with
  | zero => simp [blk]
  | succ t ih =>
    show 2 * blk B C t + C + 1 + C + 1 ≤ (B + C + 1) * 2 ^ (t + 1)
    rw [pow_succ]; nlinarith

theorem blk_lt (B C t : ℕ) : blk B C t < (B + C + 1) * 2 ^ t := by
  have := blk_add_lt B C t; omega

/-- **From a hit in the arc below `1/P` to the witness** (shared by `witness_params` and the
averaged route, `FejerAverage`). -/
theorem witness_of_hit (P m B J : ℕ) (hP : 0 < P) (S : Finset ℕ) (hS : S ∈ (Ico B J).powerset)
    (hdn : dn (∑ j ∈ S, ((4 ^ j : ℕ) : ℝ) / (P * √2) - (1 - 1 / (4 * 2 ^ m * √2) / 2) / P) <
      1 / (8 * √2 * 2 ^ m * P)) :
    ∃ F y : ℕ, F &&& (F >>> 1) = 0 ∧ 4 ^ B ≤ F ∧ F < 4 ^ J ∧ 0 < y ∧
      (∃ k : ℕ, y = 1 + P * k) ∧ (F : ℝ) < y * √2 ∧ (2 : ℝ) ^ m * (y * √2 - F) < 1 / 4 := by
  have hs1 : (1 : ℝ) < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have h2m : (0 : ℝ) < 2 ^ m := by positivity
  set η : ℝ := 1 / (4 * 2 ^ m * √2) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η < 1 := by
    rw [hη, div_lt_one (by positivity)]
    have : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
    nlinarith
  set δ : ℝ := 1 / (8 * √2 * 2 ^ m * P) with hδ
  have hδη : δ = η / 2 / P := by rw [hδ, hη]; field_simp; ring
  have hδ0 : 0 < δ := by positivity
  set z : ℝ := (1 - η / 2) / P with hz
  have hlo0 : z - δ = (1 - η) / P := by rw [hz, hδη]; field_simp; ring
  have hhi0 : z + δ = 1 / P := by rw [hz, hδη]; field_simp; ring
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hfr := fract_mem_of_dn hdn (by rw [hlo0]; exact div_nonneg (by linarith) hP'.le)
    (by rw [hhi0]; exact (div_le_one hP').2 hP1)
  rw [hlo0, hhi0] at hfr
  set F : ℕ := ∑ j ∈ S, 4 ^ j with hF
  set T : ℝ := ∑ j ∈ S, ((4 ^ j : ℕ) : ℝ) / (P * √2) with hT
  have hTF : T = F / (P * √2) := by rw [hT, hF, ← sum_div]; push_cast; rfl
  have hT0 : 0 ≤ T := by rw [hTF]; positivity
  -- S is nonempty
  have hSne : S.Nonempty := by
    by_contra hs
    rw [not_nonempty_iff_eq_empty] at hs
    have : T = 0 := by rw [hT, hs, sum_empty]
    rw [this, Int.fract_zero] at hfr
    have : 0 < (1 - η) / P := div_pos (by linarith) hP'
    linarith [hfr.1]
  obtain ⟨i, hi⟩ := hSne
  have hSsub := mem_powerset.1 hS
  set k := ⌊T⌋₊ with hk
  refine ⟨F, 1 + P * k, CantorSubsetRotation.sum_four_no_pair S, ?_, ?_, by omega, ⟨k, rfl⟩, ?_⟩
  · have hiB : B ≤ i := (mem_Ico.1 (hSsub hi)).1
    calc 4 ^ B ≤ 4 ^ i := Nat.pow_le_pow_right (by norm_num) hiB
      _ ≤ F := single_le_sum (f := fun j => 4 ^ j) (fun _ _ => Nat.zero_le _) hi
  · exact Nat.geomSum_lt (by norm_num) fun j hj => (mem_Ico.1 (hSsub hj)).2
  · have he : (k : ℝ) = T - Int.fract T := by
      rw [hk, show ((⌊T⌋₊ : ℕ) : ℝ) = ((⌊T⌋ : ℤ) : ℝ) from natCast_floor_eq_intCast_floor hT0,
        Int.fract]; ring
    have hlo := (div_lt_iff₀ hP').1 hfr.1
    have hhi := (lt_div_iff₀ hP').1 hfr.2
    have hPT : (P : ℝ) * T * √2 = F := by rw [hTF]; field_simp
    have hy : ((1 + P * k : ℕ) : ℝ) * √2 - F = (1 - P * Int.fract T) * √2 := by
      push_cast; rw [he, ← hPT]; ring
    have hpos : 0 < 1 - P * Int.fract T := by nlinarith
    have hsmall : 1 - P * Int.fract T < η := by nlinarith
    constructor
    · have : 0 < ((1 + P * k : ℕ) : ℝ) * √2 - F := by rw [hy]; positivity
      linarith
    · rw [hy]
      have hηe : (2 : ℝ) ^ m * (η * √2) = 1 / 4 := by rw [hη]; field_simp
      calc (2 : ℝ) ^ m * ((1 - P * Int.fract T) * √2) < 2 ^ m * (η * √2) := by
            apply mul_lt_mul_of_pos_left _ h2m
            exact mul_lt_mul_of_pos_right hsmall (by positivity)
        _ = 1 / 4 := hηe

/-- **Effective witness from admissible parameters.** -/
theorem witness_params (P m B H C t : ℕ) (hP : 0 < P) (hH : 0 < H)
    (hC : P * (H + P) ≤ 2 * 4 ^ C)
    (hbal : 2 * H * (15 / 16 : ℝ) ^ t + 1 / (4 * H * (1 / (8 * √2 * 2 ^ m * P)) ^ 2) < 1) :
    ∃ F y : ℕ, F &&& (F >>> 1) = 0 ∧ 4 ^ B ≤ F ∧ F < 4 ^ blk B C t ∧ 0 < y ∧
      (∃ k : ℕ, y = 1 + P * k) ∧ (F : ℝ) < y * √2 ∧ (2 : ℝ) ^ m * (y * √2 - F) < 1 / 4 := by
  obtain ⟨S, hS, hdn⟩ := witness_effective P H B C t (1 / (8 * √2 * 2 ^ m * P))
    ((1 - 1 / (4 * 2 ^ m * √2) / 2) / P) hP hH (by positivity) hC hbal
  exact witness_of_hit P m B (blk B C t) hP S hS hdn

theorem lt_two_pow_logL (P : ℕ) : P < 2 ^ (Nat.log 2 P + 1) :=
  Nat.lt_pow_succ_log_self (by norm_num) P

theorem pow_cube_le (P : ℕ) : P ^ 3 ≤ 4 ^ (2 * (Nat.log 2 P + 1)) := by
  set L := Nat.log 2 P + 1
  have h := (lt_two_pow_logL P).le
  calc P ^ 3 ≤ (2 ^ L) ^ 3 := Nat.pow_le_pow_left h 3
    _ ≤ (2 ^ L) ^ 4 := Nat.pow_le_pow_right (by positivity) (by norm_num)
    _ = 4 ^ (2 * L) := by
      rw [← pow_mul, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]; ring_nf

theorem sq_le_four_pow (P : ℕ) : P ^ 2 ≤ 2 ^ (2 * (Nat.log 2 P + 1)) := by
  have h := (lt_two_pow_logL P).le
  rw [pow_mul']
  exact Nat.pow_le_pow_left h 2

/-- **Effective `sqrtTwo_witness`, closed form, polynomial in `P` and `2^m`**:
with `L = log₂ P + 1`, `log₄ F < (B + m + 2L + 5) 2^(22m + 22L + 121)`. -/
theorem witness_explicit (P m B : ℕ) (hP : 0 < P) :
    ∃ F y : ℕ, F &&& (F >>> 1) = 0 ∧ 4 ^ B ≤ F ∧
      F < 4 ^ ((B + (m + 4 + 2 * (Nat.log 2 P + 1)) + 1) *
        2 ^ (11 * (11 + 2 * m + 2 * (Nat.log 2 P + 1)))) ∧ 0 < y ∧
      (∃ k : ℕ, y = 1 + P * k) ∧ (F : ℝ) < y * √2 ∧ (2 : ℝ) ^ m * (y * √2 - F) < 1 / 4 := by
  set L := Nat.log 2 P + 1 with hL
  set H := 128 * 4 ^ m * P ^ 2 with hHdef
  set C := m + 4 + 2 * L with hCdef
  set s := 11 + 2 * m + 2 * L with hs
  set t := 11 * s with ht
  have hH : 0 < H := by positivity
  have hC : P * (H + P) ≤ 2 * 4 ^ C := by
    have h1 : P ≤ H := by
      rw [hHdef]
      have : P ≤ P ^ 2 := by nlinarith
      have : 1 ≤ 128 * 4 ^ m := by have := Nat.one_le_pow m 4 (by norm_num); omega
      nlinarith
    have h3 := pow_cube_le P
    calc P * (H + P) ≤ P * (2 * H) := Nat.mul_le_mul_left _ (by omega)
      _ = 256 * 4 ^ m * P ^ 3 := by rw [hHdef]; ring
      _ ≤ 256 * 4 ^ m * 4 ^ (2 * L) := Nat.mul_le_mul_left _ h3
      _ ≤ 2 * 4 ^ C := by
          rw [hCdef, pow_add, pow_add]
          nlinarith [Nat.zero_le (4 ^ m * 4 ^ (2 * L))]
  have hHR : (H : ℝ) = 128 * 4 ^ m * P ^ 2 := by rw [hHdef]; push_cast; ring
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hq : 1 / (4 * H * (1 / (8 * √2 * 2 ^ m * P)) ^ 2) = (1 : ℝ) / 4 := by
    rw [hHR]
    have h4 : (4 : ℝ) ^ m = (2 ^ m) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h4]
    field_simp
    rw [h2]; ring
  have h11 : (15 / 16 : ℝ) ^ 11 < 1 / 2 := by norm_num
  have hts : (15 / 16 : ℝ) ^ t < (1 / 2) ^ s := by
    rw [ht, pow_mul]
    exact pow_lt_pow_left₀ h11 (by positivity) (by omega)
  have hsH : (8 : ℝ) * H < 2 ^ s := by
    have hP2 := sq_le_four_pow P
    have hP2' : ((P : ℝ)) ^ 2 ≤ 2 ^ (2 * L) := by exact_mod_cast hP2
    rw [hHR, hs, pow_add, pow_add, show (4 : ℝ) ^ m = 2 ^ (2 * m) by rw [pow_mul]; norm_num]
    have h0 : (0 : ℝ) < 2 ^ (2 * m) := by positivity
    have := mul_le_mul_of_nonneg_left hP2' h0.le
    have h2P : (0 : ℝ) < 2 ^ (2 * L) := by positivity
    nlinarith
  have hbal : 2 * H * (15 / 16 : ℝ) ^ t + 1 / (4 * H * (1 / (8 * √2 * 2 ^ m * P)) ^ 2) < 1 := by
    rw [hq]
    have hH0 : (0 : ℝ) < H := by exact_mod_cast hH
    have h2s : (0 : ℝ) < 2 ^ s := by positivity
    have : 2 * (H : ℝ) * (1 / 2) ^ s < 1 / 4 := by
      rw [one_div_pow, mul_one_div, div_lt_iff₀ h2s]; linarith
    nlinarith
  obtain ⟨F, y, hfib, hB, hFt, hy, hk, hlo, hhi⟩ := witness_params P m B H C t hP hH hC hbal
  refine ⟨F, y, hfib, hB, hFt.trans_le (Nat.pow_le_pow_right (by norm_num) (blk_lt B C t).le),
    hy, hk, hlo, hhi⟩

end NormalNumbers.SqrtTwoRoutes.EffectiveWitness
