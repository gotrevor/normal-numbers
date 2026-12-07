/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjecturePoolTwistBlocks
import NormalNumbers.ConjecturePoolColumnCell
import Architect

/-!
# The proved side of the digit-boundary gap: `N log N` boundaries for the powers of two

`TwistBlocks.powTwo_share_lt_one_iff` says that the weakest open form of the crux at `c = 1` (the
near share of the triangle of `2^n` stays below `1 - κ`) is equivalent to a *quadratic* count:
the broken sites (a ternary digit `1`, or the start of a new block) of `2^n`, `n ≤ N`, number at
least `κ' · #sites ≍ κ' N²`.  This file proves the count that is within reach, with no
hypothesis: at least `N ⌊log₃ N⌋ / 12` broken sites.  It comes from the bottom strip, whose digits
are normal on average (`Twist.lowDigitNormality_log`, Theorem A): a third of its sites carry a
digit `1`, and a site whose digit below is `1` is broken.

* `isBroken_one_of_point_mem`: a site whose point `2^n / 3^j mod 1` lies in `[1/3, 2/3)` is broken.
* `lowSites_one_subset_brokenSites`: the bottom-strip sites with a digit `1` are broken sites.
* `brokenSites_one_ge_log`: **eventually `N ⌊log₃ N⌋ / 12 ≤ #brokenSites 1 N`.**

So the gap a mechanism for `ZoneWeight (natDigits 1)` has to cross is, in Lean, between
`brokenSites_one_ge_log` (order `N log N`) and the right side of `powTwo_share_lt_one_iff` (order
`N²`).  Per row, the cited lower bounds of Stewart (1980) and Bugeaud-Cipu-Mignotte are of order
`log n / log log n` (context only; see `ConjecturePoolTwistBlocks`); the average here is of the same
logarithmic order and is elementary.
-/

namespace NormalNumbers.ConjecturePoolDigits.TwistBlocks

open Filter Finset

/-- A site whose point lies in `[1/3, 2/3)` is broken: the ternary digit of `2^n` just below
position `j` is `1`. -/
theorem isBroken_one_of_point_mem {n j : ℕ} (hj : 1 ≤ j)
    (h : point 2 3 n j ∈ Set.Ico (1 / 3 : ℚ) (2 / 3)) : IsBroken 1 (n, j) := by
  left
  have h' : point 2 3 n j ∈
      Set.Ico (((1 : ℕ) : ℚ) / 3 ^ 1) ((((1 : ℕ) : ℚ) + 1) / 3 ^ 1) := by
    convert h using 2 <;> norm_num
  rw [point_mem_cell_iff_stripWord hj] at h'
  show tdigit 1 n (j - 1) = 1
  rw [tdigit_eq_of_lt 1 n (by omega : j - 1 < j), one_mul]
  unfold stripWord at h'
  rw [h']

/-- The bottom-strip sites (columns `j ≤ ⌊log₃ N⌋`) with a digit `1` just below are broken. -/
theorem lowSites_one_subset_brokenSites (N : ℕ) :
    Twist.lowSites (fun N => Nat.log 3 N) N (Set.Ico (1 / 3 : ℚ) (2 / 3)) ⊆ brokenSites 1 N := by
  classical
  rintro ⟨n, j⟩ hp
  simp only [Twist.lowSites, Finset.mem_filter] at hp
  obtain ⟨hn, hnN, hj, hpow, hE⟩ := (mem_sites (by norm_num : 2 ≤ 3)).mp hp.1
  exact mem_brokenSites.mpr ⟨mem_sites_iff.mpr ⟨hn, hnN, hj, hpow⟩,
    isBroken_one_of_point_mem hj hE⟩

/-- **The powers of two have at least `N ⌊log₃ N⌋ / 12` ternary digit boundaries through row
`N`**, unconditionally.  Compare `powTwo_share_lt_one_iff`: no atom at `0` for the triangle of
`2^n` is equivalent to a count of order `N²`. -/
@[blueprint (title := "Unconditionally, the ternary digits of 2^n, n ≤ N, have at least N log_3 N / 12 boundaries")]
theorem brokenSites_one_ge_log : ∀ᶠ N : ℕ in atTop,
    (N : ℝ) * Nat.log 3 N / 12 ≤ (brokenSites 1 N).card := by
  have hlim := Twist.lowDigitNormality_log (1 / 3) (2 / 3) (by norm_num) (by norm_num)
    (by norm_num)
  have hev := hlim.eventually (lt_mem_nhds (show (1 / 6 : ℚ) < 2 / 3 - 1 / 3 by norm_num))
  filter_upwards [hev, Twist.eventually_four_mul_le Twist.logThree_small] with N hN h4
  set C := (Twist.lowSites (fun N => Nat.log 3 N) N (Set.Ico (1 / 3 : ℚ) (2 / 3))).card with hC
  set D := (Twist.lowSites (fun N => Nat.log 3 N) N Set.univ).card with hD
  have hDeq : D = ∑ j ∈ Icc 1 (Nat.log 3 N), (N + 1 - Twist.colStart j) := by
    simp only [hD, Twist.card_lowSites_eq, Twist.card_colSet_univ]
  have hDlow : (Nat.log 3 N : ℝ) * N / 2 ≤ D := by
    rw [hDeq, Nat.cast_sum]
    exact Twist.colStart_bound_sum h4
  have hDpos : (0 : ℚ) < D := by
    rcases Nat.eq_zero_or_pos D with h0 | h0
    · rw [h0, Nat.cast_zero, div_zero] at hN
      norm_num at hN
    · exact_mod_cast h0
  have hnat : D < 6 * C := by
    have : (D : ℚ) < 6 * C := by
      rw [lt_div_iff₀ hDpos] at hN
      linarith
    exact_mod_cast this
  have hnatR : (D : ℝ) ≤ 6 * C := by exact_mod_cast hnat.le
  have hsub : (C : ℝ) ≤ (brokenSites 1 N).card := by
    exact_mod_cast Finset.card_le_card (lowSites_one_subset_brokenSites N)
  linarith

end NormalNumbers.ConjecturePoolDigits.TwistBlocks
