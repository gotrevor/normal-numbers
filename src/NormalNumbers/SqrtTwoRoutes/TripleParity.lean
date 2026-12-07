/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.UniversalEscapeWord

/-!
# Four statistics of one number force all eight triples in that number

A one-stream mechanism.  For a binary
digit sequence `d`, put `s n = 1 - 2 d n` and count, over starts `n < N`,

* `ones d N`: digits equal to `1`;
* `lagc d k N`: lag-`k` mismatches `d n ≠ d (n + k)`, for `k = 1, 2, 3`.

**Finite inequality** (`occ_lower`): for every triple `w`,
`8 occ(w) ≥ lagc 3 - 3 |N - 2 ones| - 2 |N - 2 lagc 1| - |N - 2 lagc 2| - 10`.

* `ind_expand`: `8 [match] = Π (1 + e_i s_(n+i))`, so `8 occ` is `N` plus seven signed moments.
* `shift_le`: a shifted moment differs from the unshifted one by at most `2i`.
* `parity_bound`: the top moment `u n = s n s(n+1) s(n+2)` changes exactly at a lag-3 mismatch
  (`u_change`), and a `±1` sequence with `c` changes has `c + |Σ u| ≤ N + 2`
  (`changes_sum`, a minority-run invariant).

**Consequence** (`all_triples`): if at arbitrarily large `N` the ones and the lag-1, lag-2,
lag-3 mismatches of `x` are each within `N/27` of `N/2`, then `432 occ(w) ≥ N - 540` there for
every triple `w`, so all eight triples recur in `x` itself.  Only the binary digits of `x` enter;
nothing is assumed or claimed for `√2`.
-/

namespace NormalNumbers.SqrtTwoRoutes.TripleParity

open NormalNumbers TriplePin UniversalEscapeWord

variable (d : ℕ → ℕ)

/-- The sign of a digit. -/
def sg (b : ℕ) : ℤ := 1 - 2 * b

/-- Starts `n < N` where `d` reads `a b c`. -/
def occ3 (N a b c : ℕ) : ℕ :=
  ((Finset.range N).filter fun n => d n = a ∧ d (n + 1) = b ∧ d (n + 2) = c).card

/-- Ones among the first `N` digits. -/
def ones (N : ℕ) : ℕ := ((Finset.range N).filter fun n => d n = 1).card

/-- Lag-`k` mismatches among starts `n < N`. -/
def lagc (k N : ℕ) : ℕ := ((Finset.range N).filter fun n => d n ≠ d (n + k)).card

/-! ## The expansion -/

theorem ind_expand {a b c w0 w1 w2 : ℕ} (ha : a < 2) (hb : b < 2) (hc : c < 2) (h0 : w0 < 2)
    (h1 : w1 < 2) (h2 : w2 < 2) :
    8 * (if a = w0 ∧ b = w1 ∧ c = w2 then (1 : ℤ) else 0) =
      (1 + sg w0 * sg a) * (1 + sg w1 * sg b) * (1 + sg w2 * sg c) := by
  interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases w0 <;>
    interval_cases w1 <;> interval_cases w2 <;> decide

theorem sg_cases {b : ℕ} (hb : b < 2) : sg b = 1 ∨ sg b = -1 := by
  interval_cases b <;> simp [sg]

theorem neg_abs_le_mul {e X : ℤ} (he : e = 1 ∨ e = -1) : -|X| ≤ e * X := by
  rcases he with rfl | rfl <;> linarith [neg_abs_le X, le_abs_self X]

theorem card_filter_succ (p : ℕ → Prop) [DecidablePred p] (N : ℕ) :
    (((Finset.range (N + 1)).filter p).card : ℤ) =
      ((Finset.range N).filter p).card + if p N then 1 else 0 := by
  rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ]
  push_cast
  split_ifs <;> simp

theorem pm_mul {a b : ℤ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) : a * b = 1 ∨ a * b = -1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp

/-- The moment sum over starts `n < N`. -/
def mom (f : ℕ → ℤ) (N : ℕ) : ℤ := ∑ n ∈ Finset.range N, f n

theorem occ_expand (hd : ∀ n, d n < 2) (N a b c : ℕ) (ha : a < 2) (hb : b < 2) (hc : c < 2) :
    8 * (occ3 d N a b c : ℤ) = N +
      sg a * mom (fun n => sg (d n)) N + sg b * mom (fun n => sg (d (n + 1))) N +
      sg c * mom (fun n => sg (d (n + 2))) N +
      sg a * sg b * mom (fun n => sg (d n) * sg (d (n + 1))) N +
      sg a * sg c * mom (fun n => sg (d n) * sg (d (n + 2))) N +
      sg b * sg c * mom (fun n => sg (d (n + 1)) * sg (d (n + 2))) N +
      sg a * sg b * sg c * mom (fun n => sg (d n) * sg (d (n + 1)) * sg (d (n + 2))) N := by
  induction N with
  | zero => simp [occ3, mom]
  | succ N ih =>
    have hocc : (occ3 d (N + 1) a b c : ℤ) = occ3 d N a b c +
        (if d N = a ∧ d (N + 1) = b ∧ d (N + 2) = c then 1 else 0) := by
      unfold occ3; exact card_filter_succ _ N
    have e := ind_expand (hd N) (hd (N + 1)) (hd (N + 2)) ha hb hc
    simp only [mom, Finset.sum_range_succ] at ih ⊢
    rw [hocc, mul_add, ih, e]
    push_cast
    ring

/-! ## Shifts and the parity bound -/

theorem shift_le (f : ℕ → ℤ) (hf : ∀ n, |f n| ≤ 1) (N i : ℕ) :
    |mom (fun n => f (n + i)) N - mom f N| ≤ 2 * i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have tel : mom (fun n => f (n + (i + 1))) N = mom (fun n => f (n + i)) N + f (N + i) - f i := by
      simp only [mom]
      have := Finset.sum_range_succ (fun n => f (n + i)) N
      have h2 := Finset.sum_range_succ' (fun n => f (n + i)) N
      simp only [show ∀ n, n + 1 + i = n + (i + 1) by intro n; ring, zero_add] at h2
      linarith
    rw [tel]
    have a1 := abs_le.mp (hf (N + i))
    have a2 := abs_le.mp (hf i)
    have a3 := abs_le.mp ih
    rw [abs_le]
    push_cast
    constructor <;> linarith

/-- The number of changes of `u` among starts `n < N`. -/
def chg (u : ℕ → ℤ) (N : ℕ) : ℕ := ((Finset.range N).filter fun n => u n ≠ u (n + 1)).card

theorem chg_succ (u : ℕ → ℤ) (N : ℕ) :
    (chg u (N + 1) : ℤ) = chg u N + if u N ≠ u (N + 1) then 1 else 0 := by
  unfold chg; exact card_filter_succ _ N

/-- **A `±1` sequence with `c` changes**: `c + |Σ_(n ≤ N) u n| ≤ N + 1` (minority runs). -/
theorem changes_sum (u : ℕ → ℤ) (hu : ∀ n, u n = 1 ∨ u n = -1) (N : ℕ) :
    (chg u N : ℤ) + |mom u (N + 1)| ≤ N + 1 := by
  have key : ∀ N, 2 * (chg u N : ℤ) ≤ 2 * (N + 1) - 2 * mom u (N + 1) - (1 - u N) ∧
      2 * (chg u N : ℤ) ≤ 2 * (N + 1) + 2 * mom u (N + 1) - (1 + u N) := by
    intro N
    induction N with
    | zero =>
      have c0 : chg u 0 = 0 := by simp [chg]
      have m0 : mom u (0 + 1) = u 0 := by simp [mom]
      rw [c0, m0]
      rcases hu 0 with h | h <;> rw [h] <;> norm_num
    | succ N ih =>
      rw [chg_succ, show mom u (N + 1 + 1) = mom u (N + 1) + u (N + 1) by
        simp [mom, Finset.sum_range_succ]]
      push_cast
      rcases hu N with h1 | h1 <;> rcases hu (N + 1) with h2 | h2 <;>
        simp only [h1, h2, ne_eq, not_true_eq_false, if_false, reduceCtorEq, not_false_eq_true,
          if_true] at ih ⊢ <;> omega
  obtain ⟨k1, k2⟩ := key N
  rcases hu N with h | h <;> rw [h] at k1 k2 <;>
    rcases abs_cases (mom u (N + 1)) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> linarith

theorem sg_sq {b : ℕ} (hb : b < 2) : sg b * sg b = 1 := by
  interval_cases b <;> decide

/-- The top moment changes exactly at a lag-3 mismatch. -/
theorem u_change (hd : ∀ n, d n < 2) (n : ℕ) :
    (sg (d n) * sg (d (n + 1)) * sg (d (n + 2)) ≠
      sg (d (n + 1)) * sg (d (n + 1 + 1)) * sg (d (n + 1 + 2))) ↔ d n ≠ d (n + 3) := by
  have h0 := hd n; have h1 := hd (n + 1); have h2 := hd (n + 2); have h3 := hd (n + 3)
  rw [show n + 1 + 1 = n + 2 by ring, show n + 1 + 2 = n + 3 by ring]
  generalize d n = a at *; generalize d (n + 1) = b at *; generalize d (n + 2) = c at *
  generalize d (n + 3) = e at *
  interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases e <;> decide

/-- **The parity bound** on the top moment. -/
theorem parity_bound (hd : ∀ n, d n < 2) (N : ℕ) :
    (lagc d 3 N : ℤ) + |mom (fun n => sg (d n) * sg (d (n + 1)) * sg (d (n + 2))) N| ≤ N + 2 := by
  set u : ℕ → ℤ := fun n => sg (d n) * sg (d (n + 1)) * sg (d (n + 2))
  have hu (n : ℕ) : u n = 1 ∨ u n = -1 :=
    pm_mul (pm_mul (sg_cases (hd n)) (sg_cases (hd (n + 1)))) (sg_cases (hd (n + 2)))
  have hc : chg u N = lagc d 3 N := by
    unfold chg lagc
    congr 1
    exact Finset.filter_congr fun n _ => u_change d hd n
  have := changes_sum u hu N
  rw [hc] at this
  have hs : mom u (N + 1) = mom u N + u N := by simp [mom, Finset.sum_range_succ]
  rw [hs] at this
  have hb : |u N| ≤ 1 := by rcases hu N with h | h <;> simp [h]
  rcases abs_cases (mom u N) with ⟨e1, f1⟩ | ⟨e1, f1⟩ <;>
    rcases abs_cases (mom u N + u N) with ⟨e2, f2⟩ | ⟨e2, f2⟩ <;>
    rcases abs_le.mp hb with ⟨b1, b2⟩ <;> linarith

/-! ## Moments as counts -/

theorem mom_ones (N : ℕ) (hd : ∀ n, d n < 2) :
    mom (fun n => sg (d n)) N = N - 2 * ones d N := by
  induction N with
  | zero => simp [mom, ones]
  | succ N ih =>
    have : (ones d (N + 1) : ℤ) = ones d N + if d N = 1 then 1 else 0 := by
      unfold ones; exact card_filter_succ _ N
    simp only [mom, Finset.sum_range_succ] at ih ⊢
    rw [ih, this]
    have := hd N
    interval_cases (d N) <;> simp [sg] <;> ring

theorem mom_lag (k N : ℕ) (hd : ∀ n, d n < 2) :
    mom (fun n => sg (d n) * sg (d (n + k))) N = N - 2 * lagc d k N := by
  induction N with
  | zero => simp [mom, lagc]
  | succ N ih =>
    have : (lagc d k (N + 1) : ℤ) = lagc d k N + if d N ≠ d (N + k) then 1 else 0 := by
      unfold lagc; exact card_filter_succ _ N
    simp only [mom, Finset.sum_range_succ] at ih ⊢
    rw [ih, this]
    have h1 := hd N; have h2 := hd (N + k)
    generalize d N = a at *; generalize d (N + k) = b at *
    interval_cases a <;> interval_cases b <;> simp [sg] <;> ring

/-! ## The finite inequality -/

theorem abs_sg_le (b : ℕ) (hb : b < 2) : |sg b| ≤ 1 := by
  rcases sg_cases hb with h | h <;> simp [h]

theorem abs_sg_mul {a b : ℕ} (ha : a < 2) (hb : b < 2) : |sg a * sg b| ≤ 1 := by
  rcases sg_cases ha with h | h <;> rcases sg_cases hb with h' | h' <;> simp [h, h']

/-- **The finite inequality** for one triple `a b c`. -/
theorem occ_lower (hd : ∀ n, d n < 2) (N a b c : ℕ) (ha : a < 2) (hb : b < 2) (hc : c < 2) :
    (lagc d 3 N : ℤ) - 3 * |(N : ℤ) - 2 * ones d N| - 2 * |(N : ℤ) - 2 * lagc d 1 N| -
      |(N : ℤ) - 2 * lagc d 2 N| - 10 ≤ 8 * occ3 d N a b c := by
  rw [occ_expand d hd N a b c ha hb hc]
  have sa := sg_cases ha; have sb := sg_cases hb; have sc := sg_cases hc
  set A0 := mom (fun n => sg (d n)) N
  set A1 := mom (fun n => sg (d (n + 1))) N
  set A2 := mom (fun n => sg (d (n + 2))) N
  set P01 := mom (fun n => sg (d n) * sg (d (n + 1))) N
  set P02 := mom (fun n => sg (d n) * sg (d (n + 2))) N
  set P12 := mom (fun n => sg (d (n + 1)) * sg (d (n + 2))) N
  set U := mom (fun n => sg (d n) * sg (d (n + 1)) * sg (d (n + 2))) N
  have hA1 : |A1 - A0| ≤ 2 := by
    have := shift_le (fun n => sg (d n)) (fun n => abs_sg_le _ (hd n)) N 1; simpa using this
  have hA2 : |A2 - A0| ≤ 4 := by
    have := shift_le (fun n => sg (d n)) (fun n => abs_sg_le _ (hd n)) N 2; simpa using this
  have hP12 : |P12 - P01| ≤ 2 := by
    have := shift_le (fun n => sg (d n) * sg (d (n + 1)))
      (fun n => abs_sg_mul (hd n) (hd (n + 1))) N 1
    have e : (fun n => sg (d (n + 1)) * sg (d (n + 1 + 1))) =
        fun n => sg (d (n + 1)) * sg (d (n + 2)) := by funext n; rfl
    simp only [e] at this
    exact this
  have hU := parity_bound d hd N
  have e0 : A0 = N - 2 * ones d N := mom_ones d N hd
  have e1 : P01 = N - 2 * lagc d 1 N := mom_lag d 1 N hd
  have e2 : P02 = N - 2 * lagc d 2 N := mom_lag d 2 N hd
  rw [← e0, ← e1, ← e2]
  have t1 := neg_abs_le_mul (X := A0) sa
  have t2 := neg_abs_le_mul (X := A1) sb
  have t3 := neg_abs_le_mul (X := A2) sc
  have t4 := neg_abs_le_mul (X := P01) (pm_mul sa sb)
  have t5 := neg_abs_le_mul (X := P02) (pm_mul sa sc)
  have t6 := neg_abs_le_mul (X := P12) (pm_mul sb sc)
  have t7 := neg_abs_le_mul (X := U) (pm_mul (pm_mul sa sb) sc)
  have q1 : |A1| ≤ |A0| + 2 := by
    have := abs_sub_abs_le_abs_sub A1 A0; linarith
  have q2 : |A2| ≤ |A0| + 4 := by
    have := abs_sub_abs_le_abs_sub A2 A0; linarith
  have q3 : |P12| ≤ |P01| + 2 := by
    have := abs_sub_abs_le_abs_sub P12 P01; linarith
  linarith

/-! ## Digits of a real -/

/-- **The four-statistic count**: at a prefix where ones and lag-1, lag-2, lag-3 mismatches of
`x` are within `N/27` of `N/2`, every triple occurs at least `(N - 540)/432` times. -/
theorem occ_of_stats {x : ℝ} {N : ℕ} {a b c : ℕ} (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (h0 : |(ones (dg x) N : ℝ) - N / 2| ≤ N / 27)
    (h1 : |(lagc (dg x) 1 N : ℝ) - N / 2| ≤ N / 27)
    (h2 : |(lagc (dg x) 2 N : ℝ) - N / 2| ≤ N / 27)
    (h3 : |(lagc (dg x) 3 N : ℝ) - N / 2| ≤ N / 27) :
    (N : ℤ) - 540 ≤ 432 * occ3 (dg x) N a b c := by
  have hd : ∀ n, dg x n < 2 := fun n => Nat.lt_succ_of_le (dg_le x n)
  have key := occ_lower (dg x) hd N a b c ha hb hc
  have cv (c' : ℕ) (h : |(c' : ℝ) - N / 2| ≤ N / 27) : 27 * |(N : ℤ) - 2 * c'| ≤ 2 * N := by
    have b := abs_le.mp h
    have br : (27 : ℝ) * |(N : ℝ) - 2 * c'| ≤ 2 * N := by
      rw [← abs_of_pos (show (0 : ℝ) < 27 by norm_num), ← abs_mul, abs_le]
      constructor <;> linarith [b.1, b.2]
    exact_mod_cast br
  have k0 := cv _ h0; have k1 := cv _ h1; have k2 := cv _ h2
  have k3 : 27 * (N : ℤ) ≤ 54 * lagc (dg x) 3 N + 2 * N := by
    have b := abs_le.mp h3
    have : (27 : ℝ) * N ≤ 54 * (lagc (dg x) 3 N : ℝ) + 2 * N := by linarith [b.1]
    exact_mod_cast this
  linarith

theorem occurs_of_mem {x : ℝ} {N n a b c : ℕ}
    (h : n ∈ (Finset.range N).filter fun n => dg x n = a ∧ dg x (n + 1) = b ∧ dg x (n + 2) = c) :
    OccursAt 2 x [a, b, c] n := by
  obtain ⟨-, h0, h1, h2⟩ := Finset.mem_filter.mp h
  intro j hj
  simp only [List.length_cons, List.length_nil] at hj
  interval_cases j
  · simpa [dg] using h0
  · simpa [dg] using h1
  · simpa [dg] using h2

/-- **All eight triples recur in `x` itself** when the four statistics of `x` are within `N/27` of
`N/2` at arbitrarily large `N`. -/
theorem all_triples {x : ℝ}
    (h : ∀ L : ℕ, ∃ N ≥ L, |(ones (dg x) N : ℝ) - N / 2| ≤ N / 27 ∧
      |(lagc (dg x) 1 N : ℝ) - N / 2| ≤ N / 27 ∧ |(lagc (dg x) 2 N : ℝ) - N / 2| ≤ N / 27 ∧
      |(lagc (dg x) 3 N : ℝ) - N / 2| ≤ N / 27) :
    ∀ t < 8, Rec3 x t := by
  intro t ht L
  obtain ⟨N, hN, h0, h1, h2, h3⟩ := h (432 * L + 541)
  have hk := occ_of_stats (a := t / 4 % 2) (b := t / 2 % 2) (c := t % 2) (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) h0 h1 h2 h3
  set F := (Finset.range N).filter fun n =>
    dg x n = t / 4 % 2 ∧ dg x (n + 1) = t / 2 % 2 ∧ dg x (n + 2) = t % 2
  have hF : L < F.card := by
    have : (N : ℤ) ≥ 432 * L + 541 := by exact_mod_cast hN
    have : (L : ℤ) < F.card := by unfold occ3 at hk; linarith
    exact_mod_cast this
  have : ¬ F ⊆ Finset.range L := fun hs => by
    have := Finset.card_le_card hs; simp at this; omega
  obtain ⟨n, hn, hnL⟩ := Finset.not_subset.mp this
  refine ⟨n, by simpa using hnL, ?_⟩
  have := occurs_of_mem hn
  simpa [DepthOneKeys.word3] using this

end NormalNumbers.SqrtTwoRoutes.TripleParity
