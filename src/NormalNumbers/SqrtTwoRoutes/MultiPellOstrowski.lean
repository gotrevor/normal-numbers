/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.MultiPell

/-!
# Ostrowski words in Pell pairs: sharp anchor annuli

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", off-resonance sieve).

Put `r = √2 - 1`, so `r² + 2r = 1`.  A digit function `b` is *admissible* (`Adm`) when every digit
is `≤ 2` and a `2` at index `i + 1` forces a `0` at index `i` (the Ostrowski condition for
`√2 = [1; 2, 2, ...]`).  For the word `b j, ..., b (j + L)` put `F = Σ b i px i`, `y = Σ b i py i`.

* `tail_bounds`: the normalized tail `U = Σ_{i ≤ L} b (k + i) (-r)^i` satisfies `-1 < U`,
  `U < b k + r`, and `b k - r - r² < U` when `b k ≥ 1`.  One step: `U_k = b k - r U_(k+1)`.
* `err_eq`: `y √2 - F = -(-r)^j U`, from `MultiPell.conj`.
* `anchor_annulus`: if the anchor `j` is odd and `a = b j ≥ 1`, then
  `(a - r - r²) r^j < y √2 - F < (a + r) r^j`.  For `a = 1` this is `(r^(j+1), (1 + r) r^j)`, for
  `a = 2` it is `((1 + r) r^j, r^(j-1))` (`anchor_annulus_one`, `anchor_annulus_two`), so
  `r^(j+1) < y √2 - F < r^(j-1)` (`anchor_between`) and distinct odd anchors give disjoint annuli.
* `good_of_ostrowski`: a fibbinary `F` with `2^m r^(j-1) < 1/4` gives `AllPhasePell.Good m`.

**POSITIVE (kernel), elementary.**  This replaces the `{0,1}` family of `MultiPell.subset_gap`
by all admissible digit words with an odd anchor.  It says nothing about fibbinary membership of
`F`, coprimality of `y`, or how many such words exist; the counts in
`experiments/allphase/ostrowski_enum.py` are for the anchor-restricted subfamily only.
-/

namespace NormalNumbers.SqrtTwoRoutes.MultiPellOstrowski

open Finset MultiPell

/-- The Ostrowski admissibility condition for `√2`. -/
def Adm (b : ℕ → ℕ) : Prop := (∀ i, b i ≤ 2) ∧ ∀ i, b (i + 1) = 2 → b i = 0

/-- Normalized tail of the word starting at `k` of length `L`. -/
noncomputable def U (b : ℕ → ℕ) (k L : ℕ) : ℝ :=
  ∑ i ∈ range L, (b (k + i) : ℝ) * (-(√2 - 1)) ^ i

theorem r_facts : 0 < √2 - 1 ∧ (√2 - 1) ^ 2 + 2 * (√2 - 1) = 1 := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs1 : (1 : ℝ) < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  exact ⟨by linarith, by nlinarith⟩

theorem U_succ (b : ℕ → ℕ) (k L : ℕ) :
    U b k (L + 1) = b k - (√2 - 1) * U b (k + 1) L := by
  unfold U
  rw [sum_range_succ', mul_sum]
  have h : ∑ i ∈ range L, (b (k + (i + 1)) : ℝ) * (-(√2 - 1)) ^ (i + 1) =
      ∑ i ∈ range L, -((√2 - 1) * ((b (k + 1 + i) : ℝ) * (-(√2 - 1)) ^ i)) :=
    sum_congr rfl fun i _ => by rw [show k + (i + 1) = k + 1 + i by omega, pow_succ]; ring
  rw [h, sum_neg_distrib]
  simp only [add_zero, pow_zero, mul_one]
  ring

/-- **Tail bounds** for admissible words (nonempty, length `L + 1`). -/
theorem tail_bounds {b : ℕ → ℕ} (hb : Adm b) (L : ℕ) : ∀ k,
    -1 < U b k (L + 1) ∧ U b k (L + 1) < b k + (√2 - 1) ∧
      (1 ≤ b k → (b k : ℝ) - (√2 - 1) - (√2 - 1) ^ 2 < U b k (L + 1)) := by
  obtain ⟨hr0, hrr⟩ := r_facts
  set r : ℝ := √2 - 1 with hr
  induction L with
  | zero =>
    intro k
    have hU : U b k 1 = b k := by simp [U]
    rw [hU]
    have : (0 : ℝ) ≤ b k := Nat.cast_nonneg _
    refine ⟨by linarith, by linarith, fun _ => by nlinarith⟩
  | succ L ih =>
    intro k
    obtain ⟨hlo, hhi, _⟩ := ih (k + 1)
    rw [U_succ]
    have hbk : (0 : ℝ) ≤ b k := Nat.cast_nonneg _
    have hb2 : (b (k + 1) : ℝ) ≤ 2 := by exact_mod_cast hb.1 (k + 1)
    have href : 1 ≤ b k → (b k : ℝ) - r - r ^ 2 < b k - r * U b (k + 1) (L + 1) := by
      intro h1
      have hne : b (k + 1) ≠ 2 := fun h2 => by have := hb.2 k h2; omega
      have hle : (b (k + 1) : ℝ) ≤ 1 := by
        have := hb.1 (k + 1)
        exact_mod_cast (show b (k + 1) ≤ 1 by omega)
      nlinarith
    refine ⟨?_, by nlinarith, href⟩
    rcases Nat.eq_zero_or_pos (b k) with h0 | h1
    · rw [h0, Nat.cast_zero]
      nlinarith
    · have h1' : (1 : ℝ) ≤ b k := by exact_mod_cast h1
      have := href h1
      nlinarith

/-- The signed error of a word is the normalized tail times `-(-r)^j`. -/
theorem err_eq (b : ℕ → ℕ) (j L : ℕ) :
    (∑ i ∈ range L, (b (j + i) : ℝ) * py (j + i)) * √2 -
        ∑ i ∈ range L, (b (j + i) : ℝ) * px (j + i) =
      -(-(√2 - 1)) ^ j * U b j L := by
  unfold U
  rw [sum_mul, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hc := conj (j + i)
  have e : (1 - √2) = -(√2 - 1) := by ring
  rw [e, pow_add] at hc
  linear_combination (-(b (j + i) : ℝ)) * hc

/-- **Sharp anchor annulus.** -/
theorem anchor_annulus {b : ℕ → ℕ} (hb : Adm b) {j : ℕ} (hj : j % 2 = 1) (ha : 1 ≤ b j)
    (L : ℕ) :
    ((b j : ℝ) - (√2 - 1) - (√2 - 1) ^ 2) * (√2 - 1) ^ j <
        (∑ i ∈ range (L + 1), (b (j + i) : ℝ) * py (j + i)) * √2 -
          ∑ i ∈ range (L + 1), (b (j + i) : ℝ) * px (j + i) ∧
      (∑ i ∈ range (L + 1), (b (j + i) : ℝ) * py (j + i)) * √2 -
          ∑ i ∈ range (L + 1), (b (j + i) : ℝ) * px (j + i) <
        ((b j : ℝ) + (√2 - 1)) * (√2 - 1) ^ j := by
  obtain ⟨hr0, _⟩ := r_facts
  obtain ⟨_, hhi, hlo⟩ := tail_bounds hb L j
  have hlo := hlo ha
  rw [err_eq]
  have hsign : -(-(√2 - 1)) ^ j = (√2 - 1) ^ j := by
    rw [Odd.neg_pow ⟨j / 2, by omega⟩, neg_neg]
  rw [hsign]
  have hp : 0 < (√2 - 1) ^ j := pow_pos hr0 _
  constructor
  · nlinarith
  · nlinarith

theorem anchor_annulus_one {b : ℕ → ℕ} (hb : Adm b) {j : ℕ} (hj : j % 2 = 1) (ha : b j = 1)
    (L : ℕ) :
    (√2 - 1) ^ (j + 1) <
        (∑ i ∈ range (L + 1), (b (j + i) : ℝ) * py (j + i)) * √2 -
          ∑ i ∈ range (L + 1), (b (j + i) : ℝ) * px (j + i) ∧
      (∑ i ∈ range (L + 1), (b (j + i) : ℝ) * py (j + i)) * √2 -
          ∑ i ∈ range (L + 1), (b (j + i) : ℝ) * px (j + i) < √2 * (√2 - 1) ^ j := by
  obtain ⟨_, hrr⟩ := r_facts
  have h := anchor_annulus hb hj ha.ge L
  rw [ha, Nat.cast_one] at h
  have e1 : (1 - (√2 - 1) - (√2 - 1) ^ 2) * (√2 - 1) ^ j = (√2 - 1) ^ (j + 1) := by
    rw [pow_succ]; linear_combination (-(√2 - 1) ^ j) * hrr
  have e2 : (1 + (√2 - 1)) * (√2 - 1) ^ j = √2 * (√2 - 1) ^ j := by ring
  rw [e1, e2] at h
  exact h

theorem anchor_annulus_two {b : ℕ → ℕ} (hb : Adm b) {j : ℕ} (hj : j % 2 = 1) (ha : b j = 2)
    (L : ℕ) :
    √2 * (√2 - 1) ^ j <
        (∑ i ∈ range (L + 1), (b (j + i) : ℝ) * py (j + i)) * √2 -
          ∑ i ∈ range (L + 1), (b (j + i) : ℝ) * px (j + i) ∧
      (∑ i ∈ range (L + 1), (b (j + i) : ℝ) * py (j + i)) * √2 -
          ∑ i ∈ range (L + 1), (b (j + i) : ℝ) * px (j + i) < (√2 - 1) ^ (j - 1) := by
  obtain ⟨_, hrr⟩ := r_facts
  have h := anchor_annulus hb hj (by omega) L
  rw [ha, Nat.cast_ofNat] at h
  have e1 : (2 - (√2 - 1) - (√2 - 1) ^ 2) * (√2 - 1) ^ j = √2 * (√2 - 1) ^ j := by
    linear_combination (-(√2 - 1) ^ j) * hrr
  have e2 : (2 + (√2 - 1)) * (√2 - 1) ^ j = (√2 - 1) ^ (j - 1) := by
    rw [show j = j - 1 + 1 by omega, pow_succ, Nat.add_sub_cancel]
    linear_combination ((√2 - 1) ^ (j - 1)) * hrr
  rw [e1, e2] at h
  exact h

/-- Every odd-anchored admissible word lies in the annulus `(r^(j+1), r^(j-1))`. -/
theorem anchor_between {b : ℕ → ℕ} (hb : Adm b) {j : ℕ} (hj : j % 2 = 1) (ha : 1 ≤ b j)
    (L : ℕ) :
    (√2 - 1) ^ (j + 1) <
        (∑ i ∈ range (L + 1), (b (j + i) : ℝ) * py (j + i)) * √2 -
          ∑ i ∈ range (L + 1), (b (j + i) : ℝ) * px (j + i) ∧
      (∑ i ∈ range (L + 1), (b (j + i) : ℝ) * py (j + i)) * √2 -
          ∑ i ∈ range (L + 1), (b (j + i) : ℝ) * px (j + i) < (√2 - 1) ^ (j - 1) := by
  obtain ⟨hr0, hrr⟩ := r_facts
  have hs1 : (1 : ℝ) < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hpj : (√2 - 1) ^ (j + 1) < √2 * (√2 - 1) ^ j := by
    rw [pow_succ]; nlinarith [pow_pos hr0 j]
  have hjm : √2 * (√2 - 1) ^ j < (√2 - 1) ^ (j - 1) := by
    rw [show j = j - 1 + 1 by omega, pow_succ, Nat.add_sub_cancel]
    nlinarith [pow_pos hr0 (j - 1)]
  have h2 := hb.1 j
  rcases (show b j = 1 ∨ b j = 2 by omega) with h | h
  · obtain ⟨h1, h2⟩ := anchor_annulus_one hb hj h L
    exact ⟨h1, h2.trans hjm⟩
  · obtain ⟨h1, h2⟩ := anchor_annulus_two hb hj h L
    exact ⟨hpj.trans h1, h2⟩

/-- **A fibbinary Ostrowski numerator at sufficient accuracy is a `Good m` pair.** -/
theorem good_of_ostrowski (m : ℕ) {b : ℕ → ℕ} (hb : Adm b) {j : ℕ} (hj : j % 2 = 1)
    (ha : 1 ≤ b j) (L : ℕ) (hacc : 2 ^ m * (√2 - 1) ^ (j - 1) < 1 / 4)
    (hfib : (∑ i ∈ range (L + 1), b (j + i) * px (j + i)) &&&
        ((∑ i ∈ range (L + 1), b (j + i) * px (j + i)) >>> 1) = 0) :
    AllPhasePell.Good m (∑ i ∈ range (L + 1), b (j + i) * px (j + i),
      ∑ i ∈ range (L + 1), b (j + i) * py (j + i)) := by
  obtain ⟨hr0, _⟩ := r_facts
  obtain ⟨hlo, hhi⟩ := anchor_between hb hj ha L
  have hp : 0 < (√2 - 1) ^ (j + 1) := pow_pos hr0 _
  have hF : (0 : ℝ) ≤ ∑ i ∈ range (L + 1), (b (j + i) : ℝ) * px (j + i) :=
    sum_nonneg fun _ _ => by positivity
  refine ⟨?_, hfib, ?_, ?_⟩
  · by_contra h0
    have hy : ∑ i ∈ range (L + 1), b (j + i) * py (j + i) = 0 := by omega
    have hy' : ∑ i ∈ range (L + 1), (b (j + i) : ℝ) * py (j + i) = 0 := by exact_mod_cast hy
    rw [hy'] at hlo
    linarith
  · push_cast; linarith
  · push_cast
    calc (2 : ℝ) ^ m * ((∑ i ∈ range (L + 1), (b (j + i) : ℝ) * py (j + i)) * √2 -
          ∑ i ∈ range (L + 1), (b (j + i) : ℝ) * px (j + i))
        ≤ 2 ^ m * (√2 - 1) ^ (j - 1) := mul_le_mul_of_nonneg_left hhi.le (by positivity)
      _ < 1 / 4 := hacc

end NormalNumbers.SqrtTwoRoutes.MultiPellOstrowski
