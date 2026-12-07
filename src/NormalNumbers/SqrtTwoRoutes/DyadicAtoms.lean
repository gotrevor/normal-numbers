/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.SwitchGrid

/-!
# Dyadic atoms: two per bin give a net (four-run design, piece 2)

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", fibbinary cover).

* `greedy`: nonnegative atoms `α i`, `i < n`, each at most `δ` plus the sum of all LATER atoms:
  every `y ∈ [0, Σ α + δ]` has a subset sum in `[y - δ, y]` (greedy, no sorting needed).
* `two_per_bin`: atoms `α (2s), α (2s+1) ∈ [2^(-s-2), 2^(-s-1))`, `s < L`: the hypothesis of
  `greedy` holds with `δ = 2^-L` (only the strictly finer bins are counted), and
  the total is `≥ 1 - 2^-L`.
* `circle_net`: hence every point of the circle is within `2^-L` of a subset sum, mod 1.
* `run_bins`: a doubling sequence `ρ 2^i` with `0 < ρ < 2^(-L-1)` that reaches `1/2` has, for
  every bin `s < L`, the position `i* - s` in bin `s`, at consecutive positions.

**POSITIVE (kernel), elementary.**  Scope: the real-number bookkeeping of the four-run branch.
Signs, legality of alternating positions and transport by `P_final / P_i` are the schedule's.
-/

namespace NormalNumbers.SqrtTwoRoutes.DyadicAtoms

open Finset

/-- **Greedy subset sums.**  If each atom is at most `δ` plus the sum of the later atoms, every
`y ∈ [0, Σ + δ]` is approximated from below within `δ`. -/
theorem greedy (α : ℕ → ℝ) (n : ℕ) {δ : ℝ} (hα : ∀ i < n, 0 ≤ α i)
    (hcond : ∀ i < n, α i ≤ ∑ j ∈ Ico (i + 1) n, α j + δ) :
    ∀ i ≤ n, ∀ y : ℝ, 0 ≤ y → y ≤ ∑ j ∈ Ico i n, α j + δ →
      ∃ S ⊆ Ico i n, y - δ ≤ ∑ j ∈ S, α j ∧ ∑ j ∈ S, α j ≤ y := by
  intro i hi
  induction h : n - i generalizing i with
  | zero =>
    have : i = n := by omega
    subst this
    intro y hy0 hy
    simp only [Ico_self, sum_empty, zero_add] at hy
    exact ⟨∅, by simp, by simp; linarith, by simp; linarith⟩
  | succ k ih =>
    intro y hy0 hy
    have hin : i < n := by omega
    have hsplit : ∑ j ∈ Ico i n, α j = α i + ∑ j ∈ Ico (i + 1) n, α j := by
      rw [← sum_eq_sum_Ico_succ_bot hin]
    by_cases hya : α i ≤ y
    · obtain ⟨S, hS, h1, h2⟩ := ih (i + 1) (by omega) (by omega) (y - α i) (by linarith)
        (by linarith)
      have hiS : i ∉ S := fun hmem => by have := hS hmem; simp at this
      refine ⟨insert i S, ?_, ?_, ?_⟩
      · intro j hj
        rcases mem_insert.mp hj with rfl | hj
        · simp; omega
        · have := mem_Ico.mp (hS hj); exact mem_Ico.mpr ⟨by omega, this.2⟩
      · rw [sum_insert hiS]; linarith
      · rw [sum_insert hiS]; linarith
    · have := hcond i hin
      obtain ⟨S, hS, h1, h2⟩ := ih (i + 1) (by omega) (by omega) y hy0 (by linarith)
      refine ⟨S, fun j hj => ?_, h1, h2⟩
      have := mem_Ico.mp (hS hj); exact mem_Ico.mpr ⟨by omega, this.2⟩

/-- Lower bound for the tail of a two-per-bin family. -/
theorem tail_ge (α : ℕ → ℝ) (L : ℕ)
    (hbin : ∀ i < 2 * L, (1 / 2 : ℝ) ^ (i / 2 + 2) ≤ α i) :
    ∀ s ≤ L, (1 / 2 : ℝ) ^ s - (1 / 2) ^ L ≤ ∑ j ∈ Ico (2 * s) (2 * L), α j := by
  intro s hs
  induction h : L - s generalizing s with
  | zero =>
    have : s = L := by omega
    subst this; simp
  | succ k ih =>
    have hsL : s < L := by omega
    have hrec := ih (s + 1) (by omega) (by omega)
    have e : ∑ j ∈ Ico (2 * s) (2 * L), α j =
        α (2 * s) + α (2 * s + 1) + ∑ j ∈ Ico (2 * (s + 1)) (2 * L), α j := by
      rw [sum_eq_sum_Ico_succ_bot (by omega : 2 * s < 2 * L),
        sum_eq_sum_Ico_succ_bot (by omega : 2 * s + 1 < 2 * L),
        show 2 * s + 1 + 1 = 2 * (s + 1) by ring]
      ring
    have h0 := hbin (2 * s) (by omega)
    have h1 := hbin (2 * s + 1) (by omega)
    rw [show 2 * s / 2 = s by omega] at h0
    rw [show (2 * s + 1) / 2 = s by omega] at h1
    rw [e]
    have : (1 / 2 : ℝ) ^ s = 2 * (1 / 2) ^ (s + 2) + (1 / 2) ^ (s + 1) := by
      rw [pow_succ, pow_succ]; ring
    linarith

/-- **Two atoms per dyadic bin satisfy the greedy condition with `δ = 2^-L`**, and the total is
at least `1 - 2^-L`. -/
theorem two_per_bin (α : ℕ → ℝ) (L : ℕ)
    (hbin : ∀ i < 2 * L, (1 / 2 : ℝ) ^ (i / 2 + 2) ≤ α i ∧ α i < (1 / 2) ^ (i / 2 + 1)) :
    (∀ i < 2 * L, 0 ≤ α i) ∧
      (∀ i < 2 * L, α i ≤ ∑ j ∈ Ico (i + 1) (2 * L), α j + (1 / 2) ^ L) ∧
      1 - (1 / 2 : ℝ) ^ L ≤ ∑ j ∈ range (2 * L), α j := by
  have hlo : ∀ i < 2 * L, (1 / 2 : ℝ) ^ (i / 2 + 2) ≤ α i := fun i hi => (hbin i hi).1
  have hnn : ∀ i < 2 * L, 0 ≤ α i := fun i hi => le_trans (by positivity) (hlo i hi)
  refine ⟨hnn, fun i hi => ?_, ?_⟩
  · set s := i / 2
    have hs : s + 1 ≤ L := by omega
    have htail := tail_ge α L hlo (s + 1) hs
    have hmono : ∑ j ∈ Ico (2 * (s + 1)) (2 * L), α j ≤ ∑ j ∈ Ico (i + 1) (2 * L), α j := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro j hj; have := mem_Ico.mp hj; exact mem_Ico.mpr ⟨by omega, this.2⟩
      · intro j hj _; exact hnn j (mem_Ico.mp hj).2
    have := (hbin i hi).2
    linarith
  · have := tail_ge α L hlo 0 (Nat.zero_le _)
    rw [pow_zero, mul_zero] at this
    rw [range_eq_Ico]; exact this

/-- **Every point of the circle is within `2^-L` of a subset sum** of a two-per-bin family. -/
theorem circle_net (α : ℕ → ℝ) (L : ℕ)
    (hbin : ∀ i < 2 * L, (1 / 2 : ℝ) ^ (i / 2 + 2) ≤ α i ∧ α i < (1 / 2) ^ (i / 2 + 1))
    (z : ℝ) : ∃ S ⊆ range (2 * L), ∃ k : ℤ,
      |∑ j ∈ S, α j - z - k| ≤ (1 / 2) ^ L := by
  obtain ⟨hnn, hcond, htot⟩ := two_per_bin α L hbin
  have hy0 := Int.fract_nonneg z
  have hy1 := Int.fract_lt_one z
  obtain ⟨S, hS, h1, h2⟩ := greedy α (2 * L) hnn hcond 0 (Nat.zero_le _) (Int.fract z) hy0
    (by rw [← range_eq_Ico]; linarith)
  refine ⟨S, by rwa [range_eq_Ico], -⌊z⌋, ?_⟩
  rw [abs_le]
  have : Int.fract z = z - ⌊z⌋ := rfl
  push_cast
  constructor <;> linarith

/-- **Bins along a doubling run.**  If `0 < ρ < 2^(-L-1)` and `ρ 2^N ≥ 1/2`, some `i*` puts
`ρ 2^(i* - s)` in bin `s` for every `s < L`, with `L ≤ i*`. -/
theorem run_bins (ρ : ℝ) (L N : ℕ) (hρ : 0 < ρ) (hsmall : ρ < (1 / 2) ^ (L + 1))
    (hbig : 1 / 2 ≤ ρ * 2 ^ N) :
    ∃ istar : ℕ, L ≤ istar ∧ ∀ s < L, (1 / 2 : ℝ) ^ (s + 2) ≤ ρ * 2 ^ (istar - s) ∧
      ρ * 2 ^ (istar - s) < (1 / 2) ^ (s + 1) := by
  have hex : ∃ i, (1 / 4 : ℝ) ≤ ρ * 2 ^ i := ⟨N, by linarith⟩
  classical
  set i0 := Nat.find hex with hi0
  have hge : (1 / 4 : ℝ) ≤ ρ * 2 ^ i0 := Nat.find_spec hex
  have hhalf : (1 / 2 : ℝ) ^ (L + 1) ≤ 1 / 2 :=
    pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
  have hlt : ρ * 2 ^ i0 < 1 / 2 := by
    rcases Nat.eq_zero_or_pos i0 with h | h
    · rw [h]; simp; linarith
    · have := Nat.find_min hex (show i0 - 1 < i0 by omega)
      rw [not_le] at this
      have e : (2 : ℝ) ^ i0 = 2 * 2 ^ (i0 - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [e]; linarith
  have hLi : L ≤ i0 := by
    rcases lt_or_ge i0 L with hc | hc
    · exfalso
      have hp : (2 : ℝ) ^ i0 ≤ 2 ^ (L - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      have e : (1 / 2 : ℝ) ^ (L + 1) * 2 ^ (L - 1) = 1 / 4 := by
        rw [show L + 1 = (L - 1) + 2 by omega, pow_add, mul_comm, ← mul_assoc, ← mul_pow]
        norm_num
      have : ρ * 2 ^ i0 < 1 / 4 := by
        calc ρ * 2 ^ i0 ≤ ρ * 2 ^ (L - 1) := by gcongr
          _ < (1 / 2) ^ (L + 1) * 2 ^ (L - 1) := by gcongr
          _ = 1 / 4 := e
      linarith
    · exact hc
  refine ⟨i0, hLi, fun s hs => ?_⟩
  have e : ρ * 2 ^ i0 = ρ * 2 ^ (i0 - s) * 2 ^ s := by
    rw [mul_assoc, ← pow_add]; congr 2; omega
  have h2s : (0 : ℝ) < 2 ^ s := by positivity
  have hq : (1 / 2 : ℝ) ^ s * 2 ^ s = 1 := by rw [← mul_pow]; norm_num
  constructor
  · have : (1 / 2 : ℝ) ^ (s + 2) * 2 ^ s = 1 / 4 := by
      rw [pow_add, mul_comm ((1 / 2 : ℝ) ^ s), mul_assoc, hq]; norm_num
    nlinarith
  · have : (1 / 2 : ℝ) ^ (s + 1) * 2 ^ s = 1 / 2 := by
      rw [pow_succ, mul_comm ((1 / 2 : ℝ) ^ s), mul_assoc, hq]; norm_num
    nlinarith

end NormalNumbers.SqrtTwoRoutes.DyadicAtoms
