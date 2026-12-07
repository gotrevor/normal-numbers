/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.CoverBad
import NormalNumbers.SqrtTwoRoutes.TwoCoverBlocks
import NormalNumbers.SqrtTwoRoutes.BlockIntervalBit
import NormalNumbers.SqrtTwoRoutes.SixLimitPhase
import NormalNumbers.SqrtTwoRoutes.SevenSheets

/-!
# Linear lag counts of eight multiples on the badly approximable two-gap stream

This assembles the block certificates (`TwoCoverBlocks.both_counts`) and
interval bridge (`BlockIntervalBit.digit_sound`) on the stream `CoverBad.y`.

* `halves` (kernel): the two 33-bit halves of each superblock are `UA` (first) and `UA` or `V`
  (second).
* **`phase`**: at every half start `n = 66 k + 33 h` the phase of `y` lies in the cell
  `a <= D orb(y, n) < a + 1`, `a = 2 2^33 + W`, `D = 96 2^33`, `W` that half's walk.
* `digit_mult`: `dg (m y) (n + i) = dg (m orb(y, n)) i`; `certified`: a certified `dbit` is the
  actual digit of `m y`.
* **`mult_floor`**: for every `m` in `{1,3,5,7,9,15,17,127}` and lag `1 <= k <= 16`, the lag-`k`
  mismatches AND agreements of `m y` among the first `66 T` starts are each `>= 6 T`.

With `x = 3 y` (badly approximable, class 1, `CoverBad.joint_control`), `m = 3, 9, 15` are the
members `x, 3x, 5x`.  Weight: replaces the earlier finite numerics on multiples by an all-prefix
kernel theorem, for exactly these eight multipliers and sixteen lags.  Nothing about `sqrt 2`.
-/

namespace NormalNumbers.SqrtTwoRoutes.CoverMultiples

open NormalNumbers TriplePin TwoFrequency PeriodicSound WindowedBlock DiophantineControl
open PowThreeCells PowThreeBridge MenuCount MultPhase SevenSheets CoverBad TwoCoverBlocks

theorem V_eq : TwoCoverBlocks.V = CoverBad.V := rfl

/-- The halves of both superblocks. -/
theorem halves : ∀ i < 33, bitP 66 VA i = wk 33 CoverControl.UA i ∧
    bitP 66 VA (33 + i) = wk 33 CoverControl.UA i ∧ bitP 66 VB i = wk 33 CoverControl.UA i ∧
    bitP 66 VB (33 + i) = wk 33 CoverBad.V i := by decide +kernel

/-- The word of half `h` of superblock `k`. -/
noncomputable def hw (k h : ℕ) : ℕ := if h = 0 ∨ B k = VA then CoverControl.UA else CoverBad.V

theorem hw_mem (k h : ℕ) : hw k h = CoverControl.UA ∨ hw k h = CoverBad.V := by
  unfold hw; split_ifs <;> simp

theorem hw_bits (k h i : ℕ) (hh : h < 2) (hi : i < 33) :
    bitP 66 (B k) (33 * h + i) = wk 33 (hw k h) i := by
  obtain ⟨a1, a2, b1, b2⟩ := halves i hi
  unfold hw
  interval_cases h
  · rcases B_cases k with e | e <;> rw [e] <;> simp [a1, b1]
  · rcases B_cases k with e | e <;> rw [e]
    · simp [a2]
    · have : VB ≠ VA := by decide
      simp [this, b2]

theorem hw_lt (k h : ℕ) : hw k h < 2 ^ 33 := by
  rcases hw_mem k h with e | e <;> rw [e] <;> decide

theorem start_cell (k h : ℕ) (hh : h < 2) : pathQ 96 2 t (66 * k + 33 * h) = 2 := by
  have hw : pathQ 96 2 t (66 * k + 33 * h) = walkQ 96 2 66 (B k) (33 * h) :=
    (walk_blocks_gen (by norm_num) B hB (fun k => (blockOK_spec (hBok k)).1) k).1
      (33 * h) (by omega)
  rw [hw]
  interval_cases h
  · rfl
  · rcases B_cases k with e | e <;> rw [e]
    · rw [(prefix_UA 33 (by norm_num)).1]; decide
    · rw [(prefix_UA 33 (by norm_num)).2]; decide

/-- **The phase at every half start lies in the half's cell.** -/
theorem phase (k h : ℕ) (hh : h < 2) :
    ((2 * 2 ^ 33 + hw k h : ℕ) : ℝ) ≤ ((96 * 2 ^ 33 : ℕ) : ℝ) * orb y (66 * k + 33 * h) ∧
    ((96 * 2 ^ 33 : ℕ) : ℝ) * orb y (66 * k + 33 * h) < ((2 * 2 ^ 33 + hw k h : ℕ) : ℝ) + 1 := by
  set n := 66 * k + 33 * h
  have key := orb_eq_pathQ (Q := 96) (j₀ := 2) (by norm_num) t_nonneg t_lt_one n
  push_cast at key
  rw [show ((2 : ℝ) + t) / 96 = y from rfl, start_cell k h hh] at key
  -- the 33 digits of `t` at `n` spell `hw k h`
  have hdig : ∀ i < 33, dg t (n + i) = wk 33 (hw k h) i := by
    intro i hi
    have := dg_blockReal (p := 66) (B := B) (by norm_num) hB k (33 * h + i) (by omega)
    rw [show 66 * k + (33 * h + i) = n + i by omega] at this
    rw [t, this]
    exact hw_bits k h i hh hi
  set v := ⌊(2 : ℝ) ^ 33 * orb t n⌋.toNat
  have hv : ⌊(2 : ℝ) ^ 33 * orb t n⌋ = (v : ℤ) :=
    (Int.toNat_of_nonneg (EightBridge.floor_pow_nonneg t n 33)).symm
  have hcode := digits_of_code hv
  have hvlt : v < 2 ^ 33 := by
    have := EightBridge.floor_pow_lt t n 33
    omega
  have hvw : v = hw k h := by
    rw [← valk 33 v hvlt, ← valk 33 (hw k h) (hw_lt k h)]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    rw [← hcode i hi', hdig i hi']
  rw [hvw] at hv
  have h1 : ((hw k h : ℕ) : ℝ) ≤ (2 : ℝ) ^ 33 * orb t n := by
    have := Int.floor_le ((2 : ℝ) ^ 33 * orb t n)
    rw [hv] at this; exact_mod_cast this
  have h2 : (2 : ℝ) ^ 33 * orb t n < (hw k h : ℕ) + 1 := by
    have := Int.lt_floor_add_one ((2 : ℝ) ^ 33 * orb t n)
    rw [hv] at this; exact_mod_cast this
  have e : ((96 * 2 ^ 33 : ℕ) : ℝ) * orb y n = 2 * 2 ^ 33 + (2 : ℝ) ^ 33 * orb t n := by
    push_cast
    have : (96 : ℝ) * orb y n = 2 + orb t n := by exact_mod_cast key
    linear_combination (2 : ℝ) ^ 33 * this
  rw [e]
  push_cast
  constructor <;> linarith

/-- The digit of `m y` at `n + i` is the digit of `m orb(y, n)` at `i`. -/
theorem digit_mult (m n i : ℕ) : dg ((m : ℝ) * y) (n + i) = dg ((m : ℝ) * orb y n) i := by
  rw [← SixLimitPhase.dg_pow_mul]
  have : (2 : ℝ) ^ n * ((m : ℝ) * y) =
      (m : ℝ) * orb y n + ((m * ⌊(2 : ℝ) ^ n * y⌋ : ℤ) : ℝ) := by
    unfold orb
    push_cast
    rw [Int.fract]
    ring
  rw [this, SixLimitPhase.dg_add_int]

/-- **A certified bit is the actual digit of `m y`.** -/
theorem certified {k h m i b : ℕ} (hh : h < 2) (hm : 0 < m)
    (hb : dbit (hw k h) m i = some b) : dg ((m : ℝ) * y) (66 * k + 33 * h + i) = b := by
  unfold dbit at hb
  simp only at hb
  split_ifs at hb with heq
  · obtain ⟨hl, hu⟩ := phase k h hh
    rw [digit_mult, BlockIntervalBit.digit_sound m i _ _ hm (by norm_num) heq hl hu]
    exact Option.some.inj hb

/-- Filter length is at most the sum of an indicator dominating the filter. -/
theorem filter_le_sum (P : ℕ → Bool) (f : ℕ → ℕ) (L : ℕ) (hP : ∀ i < L, P i = true → 1 ≤ f i) :
    ((List.range L).filter P).length ≤ ∑ i ∈ Finset.range L, f i := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [List.range_succ, List.filter_append, List.length_append, Finset.sum_range_succ]
    have := ih (fun i hi => hP i (by omega))
    by_cases hL : P L = true
    · simp [hL]; have := hP L (by omega) hL; omega
    · simp [hL]; omega

/-- The lag-`k` indicator of `m y` (`same = true`: agreement). -/
noncomputable def ind (m k : ℕ) (same : Bool) (j : ℕ) : ℕ :=
  if decide (dg ((m : ℝ) * y) j = dg ((m : ℝ) * y) (j + k)) = same then 1 else 0

/-- A half contains at least `tally` certified events. -/
theorem half_count (k h m L : ℕ) (same : Bool) (hh : h < 2) (hm : 0 < m) (hL : L ≤ 33) :
    tally (hw k h) m L same ≤
      ∑ i ∈ Finset.range 33, ind m L same (66 * k + 33 * h + i) := by
  unfold tally
  refine (filter_le_sum _ (fun i => ind m L same (66 * k + 33 * h + i)) (33 - L)
    (fun i hi hP => ?_)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset.2 fun x hx => Finset.mem_range.2 (by omega))
      (fun _ _ _ => Nat.zero_le _))
  rcases h1 : dbit (hw k h) m i with _ | a <;> rcases h2 : dbit (hw k h) m (i + L) with _ | b <;>
    rw [h1, h2] at hP <;> simp only [Bool.false_eq_true] at hP
  have ea := certified hh hm h1
  have eb := certified hh hm h2
  unfold ind
  rw [show 66 * k + 33 * h + i + L = 66 * k + 33 * h + (i + L) by ring, ea, eb]
  simp only [beq_iff_eq] at hP
  cases same <;> simp_all

/-- `both_counts`, unpacked. -/
theorem tally_ge (W : ℕ) (hW : W = CoverControl.UA ∨ W = CoverBad.V) (m : ℕ) (hm : m ∈ mults)
    (L : ℕ) (hL : L ∈ Finset.Icc 1 16) (same : Bool) : 3 ≤ tally W m L same := by
  have hc := both_counts
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
  have hWm : W ∈ [CoverControl.UA, TwoCoverBlocks.V] := by
    rcases hW with e | e <;> simp [e, V_eq]
  have := hc W hWm m hm (L - 1) (List.mem_range.2 (by have := (Finset.mem_Icc.1 hL); omega))
  rw [show L - 1 + 1 = L by have := (Finset.mem_Icc.1 hL).1; omega] at this
  cases same
  · exact this.2
  · exact this.1

/-- **Lag-`k` mismatches and agreements of `m y`, eight multipliers, are each `>= 6 T`.** -/
theorem mult_floor (m : ℕ) (hm : m ∈ mults) (L : ℕ) (hL : L ∈ Finset.Icc 1 16) (same : Bool)
    (T : ℕ) : 6 * T ≤ ∑ j ∈ Finset.range (66 * T), ind m L same j := by
  have hm0 : 0 < m := by simp [mults] at hm; omega
  have hL33 : L ≤ 33 := by have := (Finset.mem_Icc.1 hL).2; omega
  induction T with
  | zero => simp
  | succ k ih =>
    have hs : ∑ j ∈ Finset.range (66 * (k + 1)), ind m L same j =
        ∑ j ∈ Finset.range (66 * k), ind m L same j +
          (∑ i ∈ Finset.range 33, ind m L same (66 * k + 33 * 0 + i) +
            ∑ i ∈ Finset.range 33, ind m L same (66 * k + 33 * 1 + i)) := by
      rw [show 66 * (k + 1) = 66 * k + 33 + 33 by ring, Finset.sum_range_add,
        Finset.sum_range_add]
      simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one, add_assoc]
    have h0 := (tally_ge _ (hw_mem k 0) m hm L hL same).trans
      (half_count k 0 m L same (by norm_num) hm0 hL33)
    have h1 := (tally_ge _ (hw_mem k 1) m hm L hL same).trans
      (half_count k 1 m L same (by norm_num) hm0 hL33)
    rw [hs]
    omega

end NormalNumbers.SqrtTwoRoutes.CoverMultiples
