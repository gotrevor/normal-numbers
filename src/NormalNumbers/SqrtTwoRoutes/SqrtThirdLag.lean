/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.ChangePoly
import NormalNumbers.SqrtTwoRoutes.ParityWords
import NormalNumbers.SqrtTwoRoutes.SixLimitPhase
import NormalNumbers.SqrtTwoRoutes.PowThreeBridge

/-!
# An unconditional lag-7 lower bound for `√2 / 3` from its algebraic equation

The mechanism pays for the lag term of
`ParityWords.word_lower` with an algebraic equation instead of a decorrelation hypothesis.

* **`changes_le_lag`** (every real `z`, every `k`, `H = 2^k - 1`):
  `changeCount (H z) N ≤ 2 · lagc (dg z) k (N + 1)`.  A digit change of `H z` at `n` keeps
  `2^n H z` at least `1/4` from every integer (`ChangeTransfer.quarter_of_change`).  But
  `2^n H z = 2^(n+k) z - 2^n z` is an integer plus `orb z (n+k) - orb z n`, and if the two-bit
  windows of `z` at `n` and `n + k` agree, both orbits lie in one quarter-interval, so that
  difference is below `1/4`.  Hence a lag-`k` mismatch at `n` or at `n + 1`.
* **`sqrt_third_lag`** (unconditional): with `z = √2 / 3`, there is `K` with
  `N ≤ K (lagc (dg z) 7 N + 1)^2` for every `N`, i.e. at least `c √N` lag-7 mismatches among the
  first `N` starts, at EVERY `N`.  Arithmetic: `127 z = 59 + y`, `y ∈ (0, 1)`,
  `y^2 + 118 y = 929 / 9` (`2 · 127^2 - 9 · 59^2 = 929`), and `3 ∤ 929 · 2^n`, so
  `ChangePoly.changes_of_poly` (`D = 2`) gives `N ≤ K (changeCount y N + 1)^2`; the integer
  shift does not change digits (`SixLimitPhase.dg_add_int`).  No normality, decorrelation,
  Ridout, or conjecture is used.

The order `√N` is the classical order for changes of a quadratic irrational (Bailey, Borwein,
Crandall, Pomerance style counting, here through `ChangePoly`); the new content is the transfer
from changes of `127 z` to lag-7 mismatches of `z` itself.  Nothing here says the lag count is
linear in `N`, which is what `ParityWords.words_recur` would need.

Synthesis with `ParityWords`, signed and per word.

* `word_lower_signed`: `lagc k N - 2 - Pen_w N ≤ 2^k occ_w N`, with the signed penalty
  `Pen_w N = -Σ_{proper t} (Π_{i∈t} sg w_i) S_t N`, so cancellations across proper moments count.
* `recurs_of_unbounded`: `lagc k N - Pen_w N` unbounded above forces `w` to recur (any digits).
* **`SmallPenalty w`** (OPEN, the one hypothesis): for every `C` some `N` has
  `C (max(Pen_w N, 0) + C) ≤ √N`.  It holds if `Pen_w N ≤ 0` at arbitrarily large `N`, or if
  `Pen_w N = o(√N)` from above along one sequence.  `unbounded_of_small` combines it with the
  unconditional `sqrt_third_lag`.
* `pull`: if `z` reads `lift W` (the bits of `u = 11 W mod 32`, then `00`) at `n`, then `√2 = 3 z`
  reads `W` at `n` (`3 u ≡ W mod 32`; `PowThreeBridge.occurs_of_code` with the level-96 cell).
* **`sqrt_two_word`**: `SmallPenalty (lift W)` makes the five-bit word `W` recur in `√2`;
  `sqrt_two_all`: the 32 premises give all 32 five-bit words in `√2`.

Weight.  The arithmetic leg is unconditional; everything about `√2`'s words is conditional on
`SmallPenalty`, a fluctuation statement at scale `√N`.  Numerics
(`experiments/sqrt_third_lag/penalty.py`, `N = 2^20`): `Pen_w N / √N` ranges over about
`[-36, 28]` for `z`, the same as i.i.d. bits (`[-42, 31]`), and 24 of 32 lifts reach
`Pen_w ≤ 0` in `[N/2, N]` (random: 25); the avoiding control keeps `Pen ≥ lagc - 2 ≈ N/2`.  So
the premise is random-walk recurrence of a signed moment sum, untested beyond what a random
sequence also shows, and the gap is a factor `√N` short of what `lagc ≍ N/2` would give.
-/

namespace NormalNumbers.SqrtTwoRoutes.SqrtThirdLag

open NormalNumbers TriplePin TwoFrequency EightBridge ChangeTransfer TripleParity ChangePoly
open PowThreeBridge

/-! ## Changes of `(2^k - 1) z` versus lag-`k` mismatches of `z` -/

/-- The two-bit window `⌊4 orb z n⌋`. -/
theorem floor_four (z : ℝ) (n : ℕ) :
    ⌊(4 : ℝ) * orb z n⌋ = 2 * (dg z n : ℤ) + dg z (n + 1) := by
  have hf := floor_pow_orb z n 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hf
  norm_num at hf
  rw [hf]

/-- Equal two-bit windows put the orbits within `1/4`. -/
theorem close_of_agree {z : ℝ} {n m : ℕ} (h0 : dg z n = dg z m)
    (h1 : dg z (n + 1) = dg z (m + 1)) : |orb z m - orb z n| < 1 / 4 := by
  have e : ⌊(4 : ℝ) * orb z n⌋ = ⌊(4 : ℝ) * orb z m⌋ := by rw [floor_four, floor_four, h0, h1]
  have a1 := Int.floor_le ((4 : ℝ) * orb z n)
  have a2 := Int.lt_floor_add_one ((4 : ℝ) * orb z n)
  have b1 := Int.floor_le ((4 : ℝ) * orb z m)
  have b2 := Int.lt_floor_add_one ((4 : ℝ) * orb z m)
  rw [e] at a1 a2
  rw [abs_lt]; constructor <;> linarith

/-- A change of `(2^k - 1) z` at `n` forces a lag-`k` mismatch of `z` at `n` or `n + 1`. -/
theorem mismatch_of_change (z : ℝ) (k : ℕ) {n : ℕ}
    (h : dg (((2 : ℝ) ^ k - 1) * z) n ≠ dg (((2 : ℝ) ^ k - 1) * z) (n + 1)) :
    dg z n ≠ dg z (n + k) ∨ dg z (n + 1) ≠ dg z (n + 1 + k) := by
  by_contra hc
  push Not at hc
  obtain ⟨h0, h1⟩ := hc
  have hq := quarter_of_change h (⌊(2 : ℝ) ^ (n + k) * z⌋ - ⌊(2 : ℝ) ^ n * z⌋)
  have hcl := close_of_agree (z := z) (n := n) (m := n + k) h0
    (by rw [show n + k + 1 = n + 1 + k by ring]; exact h1)
  have e : (2 : ℝ) ^ n * (((2 : ℝ) ^ k - 1) * z) -
      ((⌊(2 : ℝ) ^ (n + k) * z⌋ - ⌊(2 : ℝ) ^ n * z⌋ : ℤ) : ℝ) = orb z (n + k) - orb z n := by
    unfold orb Int.fract; push_cast; rw [pow_add]; ring
  rw [e] at hq
  linarith

/-- **Changes of `(2^k - 1) z` are paid by lag-`k` mismatches of `z`.** -/
theorem changes_le_lag (z : ℝ) (k N : ℕ) :
    changeCount (((2 : ℝ) ^ k - 1) * z) N ≤ 2 * lagc (dg z) k (N + 1) := by
  classical
  set A := (Finset.range N).filter fun n => dg z n ≠ dg z (n + k)
  set B := ((Finset.range N).filter fun n => dg z (n + 1) ≠ dg z (n + 1 + k))
  have hsub : (Finset.range N).filter (fun n => dg (((2 : ℝ) ^ k - 1) * z) n ≠
      dg (((2 : ℝ) ^ k - 1) * z) (n + 1)) ⊆ A ∪ B := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    rcases mismatch_of_change z k hn.2 with h | h
    · exact Or.inl ⟨hn.1, h⟩
    · exact Or.inr ⟨hn.1, h⟩
  have hA : A.card ≤ lagc (dg z) k (N + 1) := by
    unfold lagc
    exact Finset.card_le_card (Finset.filter_subset_filter _ (by simp))
  have hB : B.card ≤ lagc (dg z) k (N + 1) := by
    unfold lagc
    have : B.map ⟨(· + 1), add_left_injective 1⟩ ⊆
        (Finset.range (N + 1)).filter fun n => dg z n ≠ dg z (n + k) := by
      intro m hm
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk, B, Finset.mem_filter,
        Finset.mem_range] at hm
      obtain ⟨n, ⟨hn, hne⟩, rfl⟩ := hm
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hne⟩
    simpa using Finset.card_le_card this
  unfold changeCount
  calc _ ≤ (A ∪ B).card := Finset.card_le_card hsub
    _ ≤ A.card + B.card := Finset.card_union_le _ _
    _ ≤ _ := by omega

/-! ## The arithmetic of `√2 / 3` -/

/-- `z = √2 / 3`. -/
noncomputable def z : ℝ := Real.sqrt 2 / 3

/-- `y = 127 z - 59`. -/
noncomputable def y : ℝ := 127 * z - 59

theorem y_bounds : 0 ≤ y ∧ y < 1 := by
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hs := Real.sqrt_nonneg 2
  unfold y z
  constructor <;> nlinarith

theorem y_rel : (0 : ℝ) * y ^ 0 + 118 * y ^ 1 + 1 * y ^ 2 = (929 : ℕ) / (9 : ℕ) := by
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  unfold y z
  push_cast
  field_simp
  nlinarith

theorem not_dvd (n : ℕ) : ¬ 9 ∣ 929 * 2 ^ n := by
  intro h
  have h3 : 3 ∣ 929 * 2 ^ n := dvd_trans (by norm_num) h
  rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h3 with h | h
  · norm_num at h
  · have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h; norm_num at this

/-- `Ω(√N)` changes of `y`. -/
theorem y_changes : ∃ K : ℕ, ∀ N, N ≤ K * (changeCount y N + 1) ^ 2 := by
  obtain ⟨hy0, hy1⟩ := y_bounds
  refine changes_of_poly hy0 hy1 (D := 2) (by norm_num) (fun i => if i = 1 then 118 else
    if i = 2 then 1 else 0) (a := 929) (b := 9) (L := 4) (by norm_num) (by norm_num) ?_ not_dvd
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  have := y_rel
  push_cast at this ⊢
  simp only [zero_add] at this ⊢
  norm_num at this ⊢
  linarith

theorem changes_eq (N : ℕ) : changeCount (((2 : ℝ) ^ 7 - 1) * z) N = changeCount y N := by
  have e : ((2 : ℝ) ^ 7 - 1) * z = y + ((59 : ℤ) : ℝ) := by unfold y; push_cast; ring
  unfold changeCount
  simp only [e, SixLimitPhase.dg_add_int]

/-- **Unconditional lag-7 lower bound for `√2 / 3`**: `N ≤ K (lagc 7 N + 1)^2` for all `N`. -/
theorem sqrt_third_lag : ∃ K : ℕ, ∀ N, N ≤ K * (lagc (dg z) 7 N + 1) ^ 2 := by
  obtain ⟨K, hK⟩ := y_changes
  refine ⟨4 * K + 1, fun N => ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact Nat.zero_le _
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have h1 := hK M
  have h2 := changes_le_lag z 7 M
  rw [changes_eq] at h2
  set l := lagc (dg z) 7 (M + 1)
  have h3 : (changeCount y M + 1) ^ 2 ≤ 4 * (l + 1) ^ 2 := by
    have : changeCount y M + 1 ≤ 2 * (l + 1) := by omega
    calc _ ≤ (2 * (l + 1)) ^ 2 := Nat.pow_le_pow_left this 2
      _ = _ := by ring
  have h4 : 1 ≤ (l + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  calc M + 1 ≤ K * (4 * (l + 1) ^ 2) + 1 := by
        have := Nat.mul_le_mul_left K h3; omega
    _ ≤ _ := by nlinarith

/-! ## The signed penalty of one word -/

section Signed

variable (d : ℕ → ℕ)

open ParityWords

/-- The signed proper-moment penalty of the word `w`: `occ_moments` reads
`2^k occW = N + (top term) - Pen`. -/
def Pen (k : ℕ) (w : ℕ → ℕ) (N : ℕ) : ℤ :=
  -∑ t ∈ proper k, (∏ i ∈ t, sg (w i)) * S d t N

/-- **The one-sided finite inequality**: `lagc k N - 2 - Pen_w N ≤ 2^k occW`. -/
theorem word_lower_signed (hd : ∀ n, d n < 2) {k : ℕ} (hk : 1 ≤ k) (w : ℕ → ℕ)
    (hw : ∀ i, w i < 2) (N : ℕ) :
    (lagc d k N : ℤ) - 2 - Pen d k w N ≤ 2 ^ k * occW d k w N := by
  rw [occ_moments d hd k w hw N]
  set P := (Finset.range k).powerset
  set f : Finset ℕ → ℤ := fun t => (∏ i ∈ t, sg (w i)) * S d t N
  have hne : (∅ : Finset ℕ) ≠ Finset.range k := by
    intro h; have := congrArg Finset.card h; simp at this; omega
  have hsplit : ∑ t ∈ P, f t = f ∅ + f (Finset.range k) + ∑ t ∈ proper k, f t := by
    have h1 : ∅ ∈ P := Finset.empty_mem_powerset _
    have h2 : Finset.range k ∈ P.erase ∅ :=
      Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_powerset_self _⟩
    rw [← Finset.add_sum_erase P f h1, ← Finset.add_sum_erase _ f h2, add_assoc]
    congr 2
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext t
    simp only [proper, Finset.mem_erase, Finset.mem_filter, P]
    tauto
  rw [hsplit]
  have hf0 : f ∅ = N := by simp [f, S_empty]
  have htop : -|S d (Finset.range k) N| ≤ f (Finset.range k) :=
    neg_abs_le_mul (prod_pm _ w hw)
  have hP : Pen d k w N = -∑ t ∈ proper k, f t := rfl
  have := top_bound d hd k N
  linarith

/-- **Unbounded `lagc - Pen` forces the word to recur.** -/
theorem recurs_of_unbounded (hd : ∀ n, d n < 2) {k : ℕ} (hk : 1 ≤ k) (w : ℕ → ℕ)
    (hw : ∀ i, w i < 2) (h : ∀ B : ℤ, ∃ N, B ≤ (lagc d k N : ℤ) - 2 - Pen d k w N) :
    ∀ L : ℕ, ∃ n ≥ L, ∀ i < k, d (n + i) = w i := by
  intro L
  obtain ⟨N, hN⟩ := h (2 ^ k * L + 1)
  have key := word_lower_signed d hd hk w hw N
  have h2 : (0 : ℤ) < 2 ^ k := by positivity
  set F := (Finset.range N).filter fun n => ∀ i < k, d (n + i) = w i
  have e : occW d k w N = F.card := rfl
  rw [e] at key
  have hF : L < F.card := by
    by_contra hcon
    push Not at hcon
    have : (2 : ℤ) ^ k * F.card ≤ 2 ^ k * L :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hcon) h2.le
    linarith
  have : ¬ F ⊆ Finset.range L := fun hs => by
    have := Finset.card_le_card hs; simp at this; omega
  obtain ⟨n, hn, hnL⟩ := Finset.not_subset.mp this
  exact ⟨n, by simpa using hnL, (Finset.mem_filter.mp hn).2⟩

end Signed

/-! ## The open premise for `√2 / 3`, at the scale `√N` -/

open ParityWords in
/-- **OPEN premise** (one word, one-sided, signed).  For every `C` there is an `N` with
`C (max(Pen_w N, 0) + C) ≤ √N`.  It holds when `Pen_w N ≤ o(√N)` along one unbounded
sequence of `N`, and also whenever `Pen_w N ≤ 0` at arbitrarily large `N`. -/
def SmallPenalty (w : ℕ → ℕ) : Prop :=
  ∀ C : ℕ, ∃ N : ℕ, ((C : ℤ) * (max (Pen (dg z) 7 w N) 0 + C)) ^ 2 ≤ N

/-- The premise plus the unconditional `sqrt_third_lag` make `lagc - Pen` unbounded. -/
theorem unbounded_of_small {w : ℕ → ℕ} (h : SmallPenalty w) (B : ℤ) :
    ∃ N, B ≤ (lagc (dg z) 7 N : ℤ) - 2 - Pen (dg z) 7 w N := by
  obtain ⟨K, hK⟩ := sqrt_third_lag
  set C : ℕ := 2 * (K + 1) + B.toNat + 3
  obtain ⟨N, hN⟩ := h C
  refine ⟨N, ?_⟩
  set A : ℤ := max (Pen (dg z) 7 w N) 0 + C
  set l : ℤ := (lagc (dg z) 7 N : ℤ)
  have hl0 : 0 ≤ l := by positivity
  have hKN : (N : ℤ) ≤ (K + 1) * (l + 1) ^ 2 := by
    have h' : (N : ℤ) ≤ (K : ℤ) * (l + 1) ^ 2 := by simp only [l]; exact_mod_cast hK N
    nlinarith
  have hA : (C : ℤ) ≤ A := by simp only [A]; linarith [le_max_right (Pen (dg z) 7 w N) 0]
  have hPen : Pen (dg z) 7 w N ≤ A - C := by
    simp only [A]; linarith [le_max_left (Pen (dg z) 7 w N) 0]
  have hC : (2 * (K + 1) : ℤ) ≤ C := by simp only [C]; push_cast; linarith [B.self_le_toNat]
  have hCB : B + 3 ≤ (C : ℤ) := by simp only [C]; push_cast; linarith [B.self_le_toNat]
  have hK1 : (1 : ℤ) ≤ K + 1 := by linarith [(K : ℤ).le_refl, show (0 : ℤ) ≤ K by positivity]
  have hA0 : 0 ≤ A := le_trans (by positivity) hA
  -- `4 (K+1) A^2 ≤ C^2 A^2 ≤ N ≤ (K+1)(l+1)^2`
  have h4 : 4 * (K + 1) * A ^ 2 ≤ (K + 1) * (l + 1) ^ 2 := by
    have hC2 : (4 * (K + 1) : ℤ) ≤ (C : ℤ) ^ 2 := by nlinarith
    have : (4 * (K + 1) : ℤ) * A ^ 2 ≤ (C : ℤ) ^ 2 * A ^ 2 :=
      mul_le_mul_of_nonneg_right hC2 (sq_nonneg A)
    nlinarith
  have h5 : 4 * A ^ 2 ≤ (l + 1) ^ 2 := by
    exact le_of_mul_le_mul_left (a := (K + 1 : ℤ)) (by linarith [h4]) (by linarith)
  have h6 : 2 * A ≤ l + 1 := by nlinarith
  linarith

/-- The seven-bit lift of a five-bit value `W`: the bits of `u = 11 W mod 32`, then `00`. -/
def lift (W i : ℕ) : ℕ := if i < 5 then (11 * W % 32) / 2 ^ (4 - i) % 2 else 0

theorem lift_lt (W i : ℕ) : lift W i < 2 := by
  unfold lift; split_ifs <;> omega

theorem lift_sum (W : ℕ) (hW : W < 32) :
    64 * lift W 0 + 32 * lift W 1 + 16 * lift W 2 + 8 * lift W 3 + 4 * lift W 4 +
      2 * lift W 5 + lift W 6 = 4 * (11 * W % 32) := by
  revert W; decide

/-- **The pullback**: where `z` reads `lift W`, `√2 = 3 z` reads `W`. -/
theorem pull {n b0 b1 b2 b3 b4 : ℕ} (hb : b0 ≤ 1 ∧ b1 ≤ 1 ∧ b2 ≤ 1 ∧ b3 ≤ 1 ∧ b4 ≤ 1)
    (h : ∀ i < 7, dg z (n + i) = lift (16 * b0 + 8 * b1 + 4 * b2 + 2 * b3 + b4) i) :
    OccursAt 2 (Real.sqrt 2) [b0, b1, b2, b3, b4] n := by
  set W := 16 * b0 + 8 * b1 + 4 * b2 + 2 * b3 + b4
  set u := 11 * W % 32
  have hW : W < 32 := by omega
  have hf := floor_pow_orb z n 7
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hf
  have h0 := h 0 (by norm_num)
  rw [add_zero] at h0
  rw [add_zero, h0, h 1 (by norm_num), h 2 (by norm_num), h 3 (by norm_num),
    h 4 (by norm_num), h 5 (by norm_num), h 6 (by norm_num)] at hf
  have hs : ((64 * lift W 0 + 32 * lift W 1 + 16 * lift W 2 + 8 * lift W 3 + 4 * lift W 4 +
      2 * lift W 5 + lift W 6 : ℕ) : ℤ) = 4 * u := by exact_mod_cast lift_sum W hW
  have hv : ⌊(128 : ℝ) * orb z n⌋ = 4 * (u : ℤ) := by
    rw [show (128 : ℝ) = 2 ^ 7 by norm_num, hf, ← hs]
    push_cast
    norm_num
  rw [Int.floor_eq_iff] at hv
  push_cast at hv
  have hc : cellQ (32 * 3 ^ 1) z n % 32 = W := by
    have hq : cellQ (32 * 3 ^ 1) z n = 3 * u := by
      unfold cellQ
      rw [Nat.floor_eq_iff (by have := Int.fract_nonneg ((2 : ℝ) ^ n * z); unfold orb; positivity)]
      push_cast
      constructor <;> linarith [hv.1, hv.2]
    rw [hq]; omega
  have := PowThreeBridge.occurs_of_code (i := 1) hb (by rw [hc])
  have e : (3 : ℝ) ^ 1 * z = Real.sqrt 2 := by unfold z; ring
  rwa [e] at this

/-- **Conditional five-bit recurrence in `√2` itself.**  The arithmetic leg is unconditional
(`sqrt_third_lag`); the one open input is `SmallPenalty` for the single lift of the word. -/
theorem sqrt_two_word {b0 b1 b2 b3 b4 : ℕ} (hb : b0 ≤ 1 ∧ b1 ≤ 1 ∧ b2 ≤ 1 ∧ b3 ≤ 1 ∧ b4 ≤ 1)
    (h : SmallPenalty (lift (16 * b0 + 8 * b1 + 4 * b2 + 2 * b3 + b4))) :
    ∀ L : ℕ, ∃ n ≥ L, OccursAt 2 (Real.sqrt 2) [b0, b1, b2, b3, b4] n := by
  intro L
  obtain ⟨n, hn, hw⟩ := recurs_of_unbounded (dg z) (ParityWords.dg_lt z) (by norm_num) _
    (lift_lt _) (unbounded_of_small h) L
  exact ⟨n, hn, pull hb hw⟩

/-- **All 32 five-bit words recur in `√2`** under `SmallPenalty` for the 32 lifts. -/
theorem sqrt_two_all (h : ∀ W < 32, SmallPenalty (lift W)) (w : List ℕ) (hl : w.length = 5)
    (hw : ∀ b ∈ w, b < 2) : ∀ L : ℕ, ∃ n ≥ L, OccursAt 2 (Real.sqrt 2) w n := by
  match w, hl with
  | [b0, b1, b2, b3, b4], _ =>
    have hb : b0 ≤ 1 ∧ b1 ≤ 1 ∧ b2 ≤ 1 ∧ b3 ≤ 1 ∧ b4 ≤ 1 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> [have := hw b0; have := hw b1; have := hw b2;
        have := hw b3; have := hw b4] <;> simp at this <;> omega
    exact sqrt_two_word hb (h _ (by omega))

end NormalNumbers.SqrtTwoRoutes.SqrtThirdLag
