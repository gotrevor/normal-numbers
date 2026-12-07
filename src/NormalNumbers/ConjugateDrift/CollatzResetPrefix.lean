/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjugateDrift.CollatzResetRealization

/-! # Prefix stability for the signed reset expansion -/

namespace NormalNumbers.ConjugateDrift.CollatzResetRealization

open Finset Filter Topology Polynomial
open NormalNumbers.ConjugateDrift.CollatzRunReset
open NormalNumbers.ConjugateDrift.CollatzResetLinear
open NormalNumbers.ConjugateDrift.CollatzTransitionCarrier

theorem resetCoeffQ_congr (q : ℕ) (b c : ℕ → Bool) (n : ℕ)
    (h : ∀ i, i ≤ n → b i = c i) : resetCoeffQ q b n = resetCoeffQ q c n := by
  have hc : zeroOneCount b n = zeroOneCount c n := by
    unfold zeroOneCount
    congr 1
    apply filter_congr
    intro i hi
    rw [h i (by simpa using (mem_range.mp hi).le), h (i + 1) (by simpa using mem_range.mp hi)]
  have hj : jump b n = jump c n := by
    cases n with
    | zero => simp [jump, h 0 le_rfl]
    | succ n => simp [jump, h n (by omega), h (n + 1) le_rfl]
  simp only [resetCoeffQ, hc, hj]

/-- At the first different bit, one coefficient vanishes and the other is a unit. -/
theorem norm_resetCoeffQ_sub_of_first_difference (q : ℕ) (hq : Odd q)
    (b c : ℕ → Bool) (n : ℕ) (h : ∀ i, i < n → b i = c i) (hn : b n ≠ c n) :
    ‖(resetCoeffQ q b n : ℚ_[2]) - (resetCoeffQ q c n : ℚ_[2])‖ = 1 := by
  cases n with
  | zero =>
    cases hb : b 0 <;> cases hc : c 0 <;>
      simp_all [resetCoeffQ, jump, zeroOneCount]
  | succ n =>
    have hp := h n (by omega)
    cases hb : b n <;> cases hb' : b (n + 1) <;> cases hc' : c (n + 1) <;>
      simp_all [resetCoeffQ, jump, norm_inv, norm_pow, norm_natCast_odd q hq]

theorem norm_sub_le_of_bounds (u v : ℚ_[2]) (r : ℝ) (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) :
    ‖u - v‖ ≤ r := by
  simpa only [sub_eq_add_neg, norm_neg] using
    (Padic.nonarchimedean u (-v)).trans (max_le hu (by simpa using hv))

/-- Agreement modulo 2^N of reset values forces agreement of the first N bits. -/
@[blueprint (title := "Signed reset values determine their bit prefixes at the same dyadic precision")]
theorem reset_prefix_eq_of_close (q : ℕ) (hq : Odd q) (b c : ℕ → Bool)
    (y w : ℚ_[2])
    (hy : HasSum (fun e => (resetCoeffQ q b e : ℚ_[2]) * 2 ^ e) y)
    (hw : HasSum (fun e => (resetCoeffQ q c e : ℚ_[2]) * 2 ^ e) w)
    (N : ℕ) (hclose : ‖y - w‖ ≤ ((2 : ℝ)⁻¹) ^ N) :
    ∀ n, n < N → b n = c n := by
  have hle (a : ℕ → Bool) (e : ℕ) : ‖(resetCoeffQ q a e : ℚ_[2])‖ ≤ 1 := by
    rcases resetCoeffQ_zero_or_unit q hq a e with h | h <;> simp [h]
  intro n hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_contra hne
    have hprev : ∀ i, i < n → b i = c i := fun i hi => ih i hi (by omega)
    have hcoeff : ∀ i ∈ range n, resetCoeffQ q b i = resetCoeffQ q c i := by
      intro i hi
      exact resetCoeffQ_congr q b c i (fun j hj => hprev j (by have := mem_range.mp hi; omega))
    let B := ∑ e ∈ range (n + 1), (resetCoeffQ q b e : ℚ_[2]) * 2 ^ e
    let C := ∑ e ∈ range (n + 1), (resetCoeffQ q c e : ℚ_[2]) * 2 ^ e
    have hBC : B - C = ((resetCoeffQ q b n : ℚ_[2]) -
        (resetCoeffQ q c n : ℚ_[2])) * 2 ^ n := by
      have hs : (∑ e ∈ range n, (resetCoeffQ q b e : ℚ_[2]) * 2 ^ e) =
          ∑ e ∈ range n, (resetCoeffQ q c e : ℚ_[2]) * 2 ^ e := by
        apply sum_congr rfl
        intro i hi
        rw [hcoeff i hi]
      dsimp [B, C]
      rw [sum_range_succ, sum_range_succ, hs]
      ring
    have hsmall : ‖B - C‖ ≤ ((2 : ℝ)⁻¹) ^ (n + 1) := by
      have ht := norm_sub_le_of_bounds (y - B) (w - C) _
        (norm_dyadic_tail_le _ (hle b) y hy (n + 1))
        (norm_dyadic_tail_le _ (hle c) w hw (n + 1))
      have hc : ‖y - w‖ ≤ ((2 : ℝ)⁻¹) ^ (n + 1) := hclose.trans
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
      have he := norm_sub_le_of_bounds (y - w) ((y - B) - (w - C)) _ hc ht
      convert he using 1 <;> congr 1 <;> ring
    rw [hBC, norm_mul, norm_pow, norm_resetCoeffQ_sub_of_first_difference q hq b c n hprev hne,
      one_mul, norm_two_padic, pow_succ] at hsmall
    have hp : (0 : ℝ) < ((2 : ℝ)⁻¹) ^ n := by positivity
    norm_num at hsmall

@[blueprint (title := "The signed reset expansion of a 2-adic value is unique")]
theorem reset_expansion_unique (q : ℕ) (hq : Odd q) (b c : ℕ → Bool) (y : ℚ_[2])
    (hb : HasSum (fun e => (resetCoeffQ q b e : ℚ_[2]) * 2 ^ e) y)
    (hc : HasSum (fun e => (resetCoeffQ q c e : ℚ_[2]) * 2 ^ e) y) : b = c := by
  funext n
  exact reset_prefix_eq_of_close q hq b c y y hb hc (n + 1) (by simp) n (by omega)

@[blueprint (title := "Every 2-adic integer has exactly one signed reset expansion")]
theorem existsUnique_reset_hasSum (q : ℕ) (hq : Odd q) (y : ℤ_[2]) :
    ∃! b : ℕ → Bool,
      HasSum (fun e => (resetCoeffQ q b e : ℚ_[2]) * 2 ^ e) (y : ℚ_[2]) := by
  obtain ⟨b, hb⟩ := exists_reset_hasSum q hq y
  exact ⟨b, hb, fun c hc => reset_expansion_unique q hq c b _ hc hb⟩

/-- The reset preserves the precision of every finite prefix in both directions. -/
@[blueprint (title := "Reset congruence modulo 2^N is equivalent to agreement of N bits")]
theorem reset_close_iff_prefix (q : ℕ) (hq : Odd q) (b c : ℕ → Bool)
    (y w : ℚ_[2])
    (hy : HasSum (fun e => (resetCoeffQ q b e : ℚ_[2]) * 2 ^ e) y)
    (hw : HasSum (fun e => (resetCoeffQ q c e : ℚ_[2]) * 2 ^ e) w) (N : ℕ) :
    ‖y - w‖ ≤ ((2 : ℝ)⁻¹) ^ N ↔ ∀ n, n < N → b n = c n := by
  refine ⟨reset_prefix_eq_of_close q hq b c y w hy hw N, ?_⟩
  intro h
  have hle (a : ℕ → Bool) (e : ℕ) : ‖(resetCoeffQ q a e : ℚ_[2])‖ ≤ 1 := by
    rcases resetCoeffQ_zero_or_unit q hq a e with h | h <;> simp [h]
  have hp : (∑ e ∈ range N, (resetCoeffQ q b e : ℚ_[2]) * 2 ^ e) =
      ∑ e ∈ range N, (resetCoeffQ q c e : ℚ_[2]) * 2 ^ e := by
    apply sum_congr rfl
    intro e he
    rw [resetCoeffQ_congr q b c e (fun i hi => h i (by have := mem_range.mp he; omega))]
  have ht := norm_sub_le_of_bounds _ _ _
    (norm_dyadic_tail_le _ (hle b) y hy N) (norm_dyadic_tail_le _ (hle c) w hw N)
  rwa [hp, sub_sub_sub_cancel_right] at ht

end NormalNumbers.ConjugateDrift.CollatzResetRealization
