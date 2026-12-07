/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.HexCount

/-!
# One translate stream catches the all-multiples obstruction

`HexCount.ones_tendsto` gives every multiple `m X` ones-frequency `1/2`, and `never_member` says
no member of `X, 3X, 5X` ever has all eight triples.  `TranslateRecurrence.member_of_translates`
therefore forces at least one of its eleven translate streams to be unbalanced at `X`.  This file
exhibits one exactly: `X + 1/15` has hexadecimal digits `7` (three ones) and `A` (two ones), with
no carries, and the square-root selector has as many ones as zeros up to `O(√K)`.

* `sel_dev`: `|Σ_{k<K} (2 sel k - 1)| ≤ 3 Nat.sqrt K` (each stage has equal halves).
* `translate_digits`: `X + 1/15 = realOfDigits 16 (7 + 3 sel)`.
* `translate_dev`: `|8 onesCount (X + 1/15) N - 5N| ≤ 27 Nat.sqrt N`.
* `translate_tendsto`: the ones-frequency of `X + 1/15` tends to `5/8`.

Numerics (`experiments/hexcount/translate_witness.py`): of the eleven streams exactly four are
unbalanced at `X`, `(m, j) = (1, 1), (1, 4), (3, 2), (3, 8)`, all near `5/8`.  Nothing about `√2`.
-/

namespace NormalNumbers.SqrtTwoRoutes.HexSixNine

open NormalNumbers TriplePin OnesTransfer Filter

/-! ## Balance of the selector -/

/-- Centered selector count. -/
def selDev (K : ℕ) : ℤ := ∑ k ∈ Finset.range K, (2 * (sel k : ℤ) - 1)

theorem selDev_stages (j : ℕ) : selDev (j * (j + 1)) = 0 := by
  induction j with
  | zero => simp [selDev]
  | succ j ih =>
    unfold selDev at ih ⊢
    rw [show (j + 1) * (j + 1 + 1) = j * (j + 1) + ((j + 1) + (j + 1)) by ring,
      Finset.sum_range_add, ih, zero_add, Finset.sum_range_add]
    have h6 : ∑ i ∈ Finset.range (j + 1), (2 * (sel (j * (j + 1) + i) : ℤ) - 1) =
        ∑ _i ∈ Finset.range (j + 1), (-1 : ℤ) :=
      Finset.sum_congr rfl fun i hi => by
        rw [sel_six (by have := Finset.mem_range.1 hi; omega)]; norm_num
    have h9 : ∑ i ∈ Finset.range (j + 1), (2 * (sel (j * (j + 1) + (j + 1 + i)) : ℤ) - 1) =
        ∑ _i ∈ Finset.range (j + 1), (1 : ℤ) :=
      Finset.sum_congr rfl fun i hi => by
        rw [← add_assoc, sel_nine (by have := Finset.mem_range.1 hi; omega)]; norm_num
    rw [h6, h9]; simp

theorem selDev_step (p d : ℕ) : |selDev (p + d) - selDev p| ≤ d := by
  unfold selDev
  rw [Finset.sum_range_add, add_sub_cancel_left]
  calc _ ≤ ∑ i ∈ Finset.range d, |2 * (sel (p + i) : ℤ) - 1| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range d, (1 : ℤ) := Finset.sum_le_sum fun i _ => by
        have := sel_lt (p + i)
        rcases (by omega : sel (p + i) = 0 ∨ sel (p + i) = 1) with h | h <;> rw [h] <;> norm_num
    _ = d := by simp

theorem sel_dev (K : ℕ) : |selDev K| ≤ 3 * Nat.sqrt K := by
  have h1 := Nat.sqrt_le K
  have h2 := Nat.lt_succ_sqrt K
  rcases hs : Nat.sqrt K with _ | s
  · rw [hs] at h2
    have : K = 0 := by simpa using h2
    subst this; simp [selDev]
  · rw [hs] at h1 h2
    have hp : s * (s + 1) ≤ K := by nlinarith
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hp
    have hd : d ≤ 3 * s + 3 := by simp only [Nat.succ_eq_add_one] at h2; nlinarith
    have b := selDev_step (s * (s + 1)) d
    rw [selDev_stages, sub_zero] at b
    have hd' : (d : ℤ) ≤ 3 * s + 3 := by exact_mod_cast hd
    push_cast
    linarith

/-! ## The digits of `X + 1/15` -/

theorem translate_digits : X + 1 / 15 = realOfDigits 16 (fun k => 7 + 3 * sel k) := by
  unfold X xe
  rw [rod_affine 6 3 sel_lt, rod_affine 7 3 sel_lt]
  push_cast; ring

theorem translate_dg (k r : ℕ) (hr : r < 4) :
    dg (X + 1 / 15) (4 * k + r) = nib (7 + 3 * sel k) r := by
  have hs : ∀ i, 7 + 3 * sel i < 16 := fun i => by have := sel_lt i; omega
  have hp := proper_small (s := fun i => 7 + 3 * sel i) fun i => by have := sel_lt i; omega
  have := bin_of (y := X + 1 / 15) (k := 0) (by rw [translate_digits]; simp) hs hp (4 * k + r)
  rw [show (4 * k + r) / 4 = k by omega, show (4 * k + r) % 4 = r by omega] at this
  exact this

theorem translate_nibble (k : ℕ) :
    ∑ r ∈ Finset.range 4, (dg (X + 1 / 15) (4 * k + r) : ℤ) = 3 - sel k := by
  rw [Finset.sum_congr rfl fun r hr => by rw [translate_dg k r (Finset.mem_range.1 hr)]]
  have := sel_lt k
  rcases (by omega : sel k = 0 ∨ sel k = 1) with h | h <;> rw [h] <;> decide

theorem translate_nibbles (K : ℕ) :
    2 * ∑ n ∈ Finset.range (4 * K), (dg (X + 1 / 15) n : ℤ) = 5 * K - selDev K := by
  induction K with
  | zero => simp [selDev]
  | succ K ih =>
    rw [show 4 * (K + 1) = 4 * K + 4 by ring, Finset.sum_range_add, mul_add, ih,
      translate_nibble]
    unfold selDev
    rw [Finset.sum_range_succ]
    push_cast; ring

/-- **Square-root discrepancy at `5/8`.** -/
theorem translate_dev (N : ℕ) :
    |8 * (onesCount (X + 1 / 15) N : ℤ) - 5 * N| ≤ 27 * Nat.sqrt N := by
  have hN : N = 4 * (N / 4) + N % 4 := (Nat.div_add_mod N 4).symm
  set K := N / 4
  set r := N % 4
  have hr : r < 4 := Nat.mod_lt _ (by norm_num)
  rw [onesCount_int, hN, Finset.sum_range_add]
  have hK := translate_nibbles K
  have hpart : 0 ≤ ∑ i ∈ Finset.range r, (dg (X + 1 / 15) (4 * K + i) : ℤ) ∧
      ∑ i ∈ Finset.range r, (dg (X + 1 / 15) (4 * K + i) : ℤ) ≤ r := by
    refine ⟨Finset.sum_nonneg fun i _ => by positivity, ?_⟩
    calc _ ≤ ∑ _i ∈ Finset.range r, (1 : ℤ) :=
          Finset.sum_le_sum fun i _ => by exact_mod_cast dg_le _ _
      _ = r := by simp
  have hS := sel_dev K
  have hsq : ((Nat.sqrt K : ℕ) : ℤ) ≤ Nat.sqrt N := by
    exact_mod_cast Nat.sqrt_le_sqrt (Nat.div_le_self N 4)
  rw [← hN]
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · subst h0; simp [K, r]
  have hs1 : (1 : ℤ) ≤ Nat.sqrt N := by exact_mod_cast Nat.sqrt_pos.2 hpos
  have hNe : (N : ℤ) = 4 * K + r := by exact_mod_cast hN
  rw [abs_le] at hS ⊢
  obtain ⟨p1, p2⟩ := hpart
  have hr' : (r : ℤ) ≤ 3 := by exact_mod_cast (by omega : r ≤ 3)
  constructor <;> nlinarith

/-- **`X + 1/15` has ones-frequency `5/8`.** -/
theorem translate_tendsto :
    Tendsto (fun N : ℕ => (onesCount (X + 1 / 15) N : ℝ) / N) atTop (nhds (5 / 8)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set M := ⌈27 / ε⌉₊ + 1
  refine ⟨M * M, fun N hN => ?_⟩
  have hsM : M ≤ Nat.sqrt N := Nat.le_sqrt.2 hN
  have hM1 : 1 ≤ M := by omega
  have hNpos : 0 < N := lt_of_lt_of_le (Nat.mul_pos hM1 hM1) hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hss : ((Nat.sqrt N : ℕ) : ℝ) * Nat.sqrt N ≤ N := by exact_mod_cast Nat.sqrt_le N
  have hcs : 27 / ε < Nat.sqrt N := by
    have := Nat.le_ceil (27 / ε)
    have : ((M : ℕ) : ℝ) ≤ Nat.sqrt N := by exact_mod_cast hsM
    push_cast [M] at this
    linarith
  have hes : 27 < ε * Nat.sqrt N := by rwa [div_lt_iff₀ hε, mul_comm] at hcs
  have hdev' : |8 * (onesCount (X + 1 / 15) N : ℝ) - 5 * N| ≤ 27 * Nat.sqrt N := by
    have : ((|8 * (onesCount (X + 1 / 15) N : ℤ) - 5 * N| : ℤ) : ℝ) ≤
        ((27 * Nat.sqrt N : ℤ) : ℝ) := by exact_mod_cast translate_dev N
    push_cast at this
    exact this
  rw [Real.dist_eq]
  have e : (onesCount (X + 1 / 15) N : ℝ) / N - 5 / 8 =
      (8 * (onesCount (X + 1 / 15) N : ℝ) - 5 * N) / (8 * N) := by
    field_simp
  rw [e, abs_div, abs_of_pos (show (0 : ℝ) < 8 * N by linarith), div_lt_iff₀ (by linarith)]
  have hs0 : (0 : ℝ) < Nat.sqrt N := by
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM1
    have : ((M : ℕ) : ℝ) ≤ Nat.sqrt N := by exact_mod_cast hsM
    linarith
  have a1 := mul_lt_mul_of_pos_right hes hs0
  have a2 := mul_le_mul_of_nonneg_left hss hε.le
  nlinarith

end NormalNumbers.SqrtTwoRoutes.HexSixNine
