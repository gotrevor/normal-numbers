/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.CriticalPoint

/-!
# Newton strata of the degenerate gaps (lane G, lap 31)

For `3 ∣ e` the disk polynomial `F = pairPolyS e w w'` has `3^3 ∣ c_1`, `3^5 ∣ c_2` and
`3^{2k} ∣ c_k`.  Sort the word pairs by the Newton polygon of `F` on the disk:

* **linear** (`v_3(c_1) ≤ 5`, and `v_3(c_1) < v_3(c_2)` when `v_3(c_1) = 5`): the linear
  coefficient dominates, at most `81` disk roots (`diskCount_le_of_linear`);
* **quadratic** `QuadStratum`: `3^5 ∣ c_1`, `v_3(c_2) = 5`;
* **deep** `DeepStratum`: `3^6 ∣ c_1`, `3^6 ∣ c_2` (Newton height `≥ 6`; for `v_3(e) = 1` the
  height is exactly `6` and the Weierstrass degree `3`, by `newton_height`).

`diskColl_le_strata`: `diskColl e n ≤ 243 + diskCollQuad e n + diskCollDeep e n` for `3 ∣ e`.

This replaces the `τ`-stratification of lap 30 (`HighStratumBounded`): the edge
`degenerateGapBounded_of_strata` needs only `QuadStratumBounded` and `DeepStratumBounded`.  The
quadratic stratum is reduced (`CriticalPoint.lean`) to the tail of one critical value, open node
`QuadCriticalTail`, which has an English proof by first-letter parity (docstring).

Probe (`experiments/collatz_mirror/sibling_l2/newton.py`, `n = 9`, exact disk counts):
`e = 3`: quadratic stratum frequency `0.044`, mass `0.148`; deep `0.004`, `0.011` (of `4.40`);
`e = 6`: quadratic `0.061`, `0.31`; deep `0.004`, `0.12` (of `4.15`); `e = 9` (`v_3 = 2`):
quadratic `0.077`, `0.00`; deep `0.030`, `0.55` (of `5.64`).
-/

namespace NormalNumbers.CollatzMirror.Sibling

open Finset Polynomial
open NormalNumbers.CollatzMirror.Ratio (wt wt_nonneg)

/-- `3 ∣ e` forces `3^5 ∣ c_2` (`C(2e, 2) ≡ 0 mod 3`, Lucas). -/
theorem three_pow_five_dvd_coeff_two {e : ℕ} (he : 3 ∣ e) (w w' : List ℕ) :
    (3 : ℤ) ^ 5 ∣ (pairPolyS e w w').coeff 2 := by
  have hc : (3 : ℤ) ∣ ((2 * e).choose 2 : ℤ) := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hl := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 3) (n := 2 * e) (k := 2)
    rw [show 2 * e % 3 = 0 by omega, show 2 % 3 = 2 from rfl,
      Nat.choose_eq_zero_of_lt (by norm_num : 0 < 2), zero_mul] at hl
    exact_mod_cast Nat.modEq_zero_iff_dvd.1 hl
  obtain ⟨m, hm⟩ := coeff_pairPolyS (e := e) (k := 2) (by norm_num) w w'
  obtain ⟨t, ht⟩ := hc
  rw [hm, ht]
  exact ⟨-(2 ^ (2 * e - 2) * t) + m, by ring⟩

/-- The deep stratum: Newton height at least `6`. -/
def DeepStratum (e : ℕ) (w w' : List ℕ) : Prop :=
  (3 : ℤ) ^ 6 ∣ (pairPolyS e w w').coeff 1 ∧ (3 : ℤ) ^ 6 ∣ (pairPolyS e w w').coeff 2

/-- **Linear stratum.**  For `3 ∣ e`, a pair in neither the quadratic nor the deep stratum has at
most `81` disk roots mod `3^{n+1}`. -/
theorem diskCount_le_of_linear {e : ℕ} (he : 3 ∣ e) (n : ℕ) (w w' : List ℕ)
    (hq : ¬ QuadStratum e w w') (hd : ¬ DeepStratum e w w') : diskCount e n w w' ≤ 81 := by
  by_cases h5 : (3 : ℤ) ^ 5 ∣ (pairPolyS e w w').coeff 1
  swap
  · exact (diskCount_le_of_low he n w w' h5).trans (by norm_num)
  have h52 := three_pow_five_dvd_coeff_two he w w'
  have h62 : (3 : ℤ) ^ 6 ∣ (pairPolyS e w w').coeff 2 := by
    by_contra h; exact hq ⟨h5, h52, h⟩
  have h61 : ¬ (3 : ℤ) ^ 6 ∣ (pairPolyS e w w').coeff 1 := fun h => hd ⟨h, h62⟩
  obtain ⟨u, hu⟩ := h5
  have hu3 : ¬ (3 : ℤ) ∣ u := by
    intro ⟨t, ht⟩; apply h61; exact ⟨t, by rw [hu, ht]; ring⟩
  have h1 : (pairPolyS e w w').coeff 1 = u * 3 ^ 5 := by rw [hu]; ring
  have hk : ∀ k, 2 ≤ k → (3 : ℤ) ^ (5 + 1) ∣ (pairPolyS e w w').coeff k := by
    intro k hk
    rcases Nat.lt_or_ge k 3 with h | h
    · obtain rfl : k = 2 := by omega
      exact h62
    · exact dvd_trans (pow_dvd_pow 3 (by omega)) (three_pow_dvd_coeff_pairPolyS e k w w')
  obtain ⟨G, hG⟩ := taylorForm_of_coeff h1 hk
  rcases Nat.lt_or_ge n 4 with hn | hn
  · refine (diskCount_le_pow e n w w').trans ?_
    calc 3 ^ n ≤ 3 ^ 4 := Nat.pow_le_pow_right (by norm_num) hn.le
      _ = 81 := by norm_num
  rw [diskCount_eq_card_pairPolyS]
  refine (card_roots_le_of_taylor hG hu3 (L := n + 1) (by omega) n).trans ?_
  split_ifs
  · rw [show n + 5 - (n + 1) = 4 by omega]; norm_num
  · norm_num

open Classical in
/-- The disk collision count restricted to the quadratic stratum. -/
noncomputable def diskCollQuad (e n : ℕ) : ℝ :=
  ∑' p : (Fin n → ℕ) × (Fin n → ℕ), wt p.1 * wt p.2 *
    (if QuadStratum e (List.ofFn p.1) (List.ofFn p.2) then
      (3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) / 3 ^ n else 0)

open Classical in
/-- The disk collision count restricted to the deep stratum. -/
noncomputable def diskCollDeep (e n : ℕ) : ℝ :=
  ∑' p : (Fin n → ℕ) × (Fin n → ℕ), wt p.1 * wt p.2 *
    (if DeepStratum e (List.ofFn p.1) (List.ofFn p.2) then
      (3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) / 3 ^ n else 0)

open Classical in
theorem stratum_term_nonneg (Q : Prop) (e n : ℕ) (p : (Fin n → ℕ) × (Fin n → ℕ)) :
    0 ≤ wt p.1 * wt p.2 * (if Q then
      (3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) / 3 ^ n else 0) := by
  have := wt_nonneg p.1; have := wt_nonneg p.2
  split_ifs <;> positivity

open Classical in
theorem stratum_term_le (Q : Prop) (e n : ℕ) (p : (Fin n → ℕ) × (Fin n → ℕ)) :
    wt p.1 * wt p.2 * (if Q then
      (3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) / 3 ^ n else 0) ≤
      wt p.1 * wt p.2 *
        ((3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) / 3 ^ n) := by
  split_ifs
  · exact le_rfl
  · rw [mul_zero]; exact diskColl_term_nonneg e n p

open Classical in
theorem summable_stratum_term (P : List ℕ → List ℕ → Prop) (e n : ℕ) :
    Summable (fun p : (Fin n → ℕ) × (Fin n → ℕ) => wt p.1 * wt p.2 *
      (if P (List.ofFn p.1) (List.ofFn p.2) then
      (3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) / 3 ^ n else 0)) :=
  Summable.of_nonneg_of_le (fun p => stratum_term_nonneg (P (List.ofFn p.1) (List.ofFn p.2)) e n p)
    (fun p => stratum_term_le (P (List.ofFn p.1) (List.ofFn p.2)) e n p)
    (summable_diskColl_term e n)

open Classical in
theorem diskColl_term_le_strata {e : ℕ} (he : 3 ∣ e) (n : ℕ) (p : (Fin n → ℕ) × (Fin n → ℕ)) :
    wt p.1 * wt p.2 *
      ((3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) / 3 ^ n) ≤
      243 * (wt p.1 * wt p.2) +
      (wt p.1 * wt p.2 * (if QuadStratum e (List.ofFn p.1) (List.ofFn p.2) then
        (3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) / 3 ^ n else 0) +
      wt p.1 * wt p.2 * (if DeepStratum e (List.ofFn p.1) (List.ofFn p.2) then
        (3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) / 3 ^ n else 0)) := by
  have hw : 0 ≤ wt p.1 * wt p.2 := mul_nonneg (wt_nonneg _) (wt_nonneg _)
  have hq0 := stratum_term_nonneg (QuadStratum e (List.ofFn p.1) (List.ofFn p.2)) e n p
  have hd0 := stratum_term_nonneg (DeepStratum e (List.ofFn p.1) (List.ofFn p.2)) e n p
  by_cases hq : QuadStratum e (List.ofFn p.1) (List.ofFn p.2)
  · rw [if_pos hq]; linarith
  by_cases hd : DeepStratum e (List.ofFn p.1) (List.ofFn p.2)
  · rw [if_pos hd]; linarith
  have hc : (diskCount e n (List.ofFn p.1) (List.ofFn p.2) : ℝ) ≤ 81 := by
    exact_mod_cast diskCount_le_of_linear he n _ _ hq hd
  have h3n : (0 : ℝ) < 3 ^ n := by positivity
  have h3 : (3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) / 3 ^ n ≤ 243 := by
    rw [div_le_iff₀ h3n, pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left hc h3n.le]
  rw [if_neg hq, if_neg hd, mul_zero, add_zero, add_zero]
  calc _ ≤ wt p.1 * wt p.2 * 243 := mul_le_mul_of_nonneg_left h3 hw
    _ = _ := by ring

open Classical in
/-- **The degenerate gaps split into Newton strata.**  For `3 ∣ e`,
`diskColl e n ≤ 243 + diskCollQuad e n + diskCollDeep e n` at every depth. -/
@[blueprint (title := "Objective B: for 3 | e the disk collision count is at most 243 plus its quadratic and deep Newton strata")]
theorem diskColl_le_strata {e : ℕ} (he : 3 ∣ e) (n : ℕ) :
    diskColl e n ≤ 243 + diskCollQuad e n + diskCollDeep e n := by
  unfold diskColl diskCollQuad diskCollDeep
  have hs243 : Summable (fun p : (Fin n → ℕ) × (Fin n → ℕ) => 243 * (wt p.1 * wt p.2)) :=
    (hasSum_wt_prod n).summable.mul_left 243
  have hsq := summable_stratum_term (QuadStratum e) e n
  have hsd := summable_stratum_term (DeepStratum e) e n
  calc _ ≤ ∑' p : (Fin n → ℕ) × (Fin n → ℕ), (243 * (wt p.1 * wt p.2) +
        (wt p.1 * wt p.2 * (if QuadStratum e (List.ofFn p.1) (List.ofFn p.2) then
          (3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) / 3 ^ n else 0) +
        wt p.1 * wt p.2 * (if DeepStratum e (List.ofFn p.1) (List.ofFn p.2) then
          (3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) / 3 ^ n else 0))) :=
        Summable.tsum_le_tsum (diskColl_term_le_strata he n) (summable_diskColl_term e n)
          (hs243.add (hsq.add hsd))
    _ = _ := by
      rw [Summable.tsum_add hs243 (hsq.add hsd), Summable.tsum_add hsq hsd, tsum_mul_left,
        (hasSum_wt_prod n).tsum_eq, mul_one, add_assoc]

/-- **Open node: the quadratic stratum is bounded.**  Implied by `QuadCriticalTail` (edge to be
built: per pair, `card_roots_le_of_critical` at the critical point of `quadStratum_localQuad`
bounds the contribution by `2·3^{(K+5)/2}`, `K` the valuation of the critical value). -/
def QuadStratumBounded : Prop := ∃ C : ℝ, ∀ e n : ℕ, 3 ∣ e → diskCollQuad e n ≤ C * (e + 1)

/-- **Open node: the deep stratum is bounded.**  For `v_3(e) = 1` this is the cubic stratum
(Newton height `6`, Weierstrass degree `3`, by `newton_height`): two critical points, whose
critical values are again driven by first-letter parity; for `v_3(e) ≥ 2` the degree can reach
`3^{v_3(e)}`.  Probe masses (`n = 9`): `e = 3`: `0.011`; `e = 6`: `0.12`; `e = 9`: `0.55`. -/
def DeepStratumBounded : Prop := ∃ C : ℝ, ∀ e n : ℕ, 3 ∣ e → diskCollDeep e n ≤ C * (e + 1)

/-- **Edge: the Newton strata close `DegenerateGapBounded`.** -/
@[blueprint (title := "Objective B: DegenerateGapBounded follows from bounds on the quadratic and deep Newton strata")]
theorem degenerateGapBounded_of_strata (hq : QuadStratumBounded) (hd : DeepStratumBounded) :
    DegenerateGapBounded := by
  obtain ⟨A, hA⟩ := hq
  obtain ⟨B, hB⟩ := hd
  refine ⟨243 + |A| + |B|, fun e n => ?_⟩
  have he1 : (1 : ℝ) ≤ e + 1 := by have : (0 : ℝ) ≤ e := e.cast_nonneg; linarith
  have hAa : A * (e + 1) ≤ |A| * (e + 1) := mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity)
  have hBa : B * (e + 1) ≤ |B| * (e + 1) := mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity)
  have hA0 : (0 : ℝ) ≤ |A| := abs_nonneg A
  have hB0 : (0 : ℝ) ≤ |B| := abs_nonneg B
  by_cases he : 3 ∣ e
  · have := diskColl_le_strata he n
    have := hA e n he
    have := hB e n he
    nlinarith
  · have := diskColl_le_nine he n
    nlinarith

theorem diskMeanBounded_of_strata (hq : QuadStratumBounded) (hd : DeepStratumBounded) :
    DiskMeanBounded :=
  diskMeanBounded_of_degenerate (degenerateGapBounded_of_strata hq hd)

open Classical in
/-- **Open node (lap 31): the critical value tail of the quadratic stratum.**

For a pair in `QuadStratum` let `V = F(s*)` be the value of its disk polynomial at its critical
point (an `s₀` with `3^{K+5} ∣ F'(s₀)` lies within `3^K` of `s*`, and then `F(s₀) ≡ V mod 3^{2K+5}`).
The node: `P(QuadStratum ∧ 3^K ∣ V) ≤ C κ^{⌊K/2⌋}` with `3κ < 1` (the form the edge
`quadStratumBounded_of_tail` uses; `(5/9)^K ≤ (25/81)^{⌊K/2⌋}`).

English proof.  Let `F_k` be the disk polynomial of the `k`-letter prefixes, `s*_k`
its critical point and `V_k = F_k(s*_k)`.  `F − F_k` has coefficients divisible by `3^{k+1}·9^j`,
so for `k ≥ 2` the prefix is in the quadratic stratum with the same `v_3(c_2) = 5`, and its
derivative has slope valuation `5`.  Then `F'_{k+1}(s*_k) = 3^{k+1}·9·(⋯)`, so
`v_3(s*_k − s*_{k+1}) ≥ k − 2`, and `F_{k+1}(s*_k) − F_{k+1}(s*_{k+1})` (quadratic in the
displacement) has valuation `≥ 2k + 1 ≥ k + 2`.  Hence
`V_{k+1} ≡ V_k + 3^{k+1}((−1)^{A_{k+1}} − (−1)^{B'_{k+1}}) mod 3^{k+2}` (`r ≡ −1 mod 3`), and
`V ≡ V_{k+1} mod 3^{k+2}`.  The digit `k + 1` of `V` is a function of the first `k` letters plus
the parity of the fresh letters, so it vanishes with conditional probability `≤ 5/9`:
`P(QuadStratum ∧ 3^K ∣ V) ≤ (5/9)^{K−3}`, and `3·(5/9)² = 25/27 < 1`.

Evidence (`experiments/collatz_mirror/sibling_l2/crit.py`, `e = 3`, 200k pairs with
`v_3 h''(2)/2 = 1`): the discriminant tail `P(v_3 D ≥ K)` has ratios `0.30, 0.46, 0.27, 0.35,
0.32, 0.31, 0.32, 0.32` (`K = 3..10`), i.e. the true rate is `1/3`, well inside `5/9`; and the per-pair
contribution equals `2·3^{2 + v_3(D)/2}` exactly when `v_3 D ≥ 6` and `D` is a square (300/300). -/
def QuadCriticalTail : Prop :=
  ∃ C κ : ℝ, 0 ≤ κ ∧ 3 * κ < 1 ∧ ∀ e n K : ℕ, 3 ∣ e →
    (∑' p : (Fin n → ℕ) × (Fin n → ℕ), wt p.1 * wt p.2 *
      (if QuadStratum e (List.ofFn p.1) (List.ofFn p.2) ∧ ∃ s₀ : ℤ,
          (3 : ℤ) ^ (K + 5) ∣ (pairPolyS e (List.ofFn p.1) (List.ofFn p.2)).derivative.eval s₀ ∧
          (3 : ℤ) ^ K ∣ (pairPolyS e (List.ofFn p.1) (List.ofFn p.2)).eval s₀
        then (1 : ℝ) else 0)) ≤ C * κ ^ (K / 2)

end NormalNumbers.CollatzMirror.Sibling
