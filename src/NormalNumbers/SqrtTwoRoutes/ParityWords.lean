/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.TripleParity

/-!
# Lower-order moments plus one lag-`k` count force every `k`-bit word

The general form of the one-stream mechanism.
For a binary sequence `d` with signs `s n = 1 - 2 d n` and `I ⊆ {0, …, k-1}`, let
`S_I(N) = Σ_(n<N) Π_(i∈I) s(n+i)`.

**Finite inequality** (`word_lower`): for every `k ≥ 1` and every `k`-bit word `w`,
`2^k occ(w, N) ≥ lagc k N - 2 - Σ_(∅ ≠ I ⊊ {0..k-1}) |S_I(N)|`.

* `word_expand`: `2^k [match] = Π (1 + e_i s(n+i)) = Σ_I e_I Π_(i∈I) s(n+i)`.
* `top_change`: the top moment `Π_(i<k) s(n+i)` changes exactly at a lag-`k` mismatch, so
  `TripleParity.changes_sum` bounds it by `N + 2 - lagc k N` (`top_bound`).

The highest-order moment is never assumed small: one two-bit test (`lagc k`) controls it.  For
`k = 4, 5` the lower-order moments include non-consecutive index sets.

**Consequences.**  `words_recur`: if `N ≤ T (lagc k N - Σ |S_I|)` at arbitrarily large `N`
(some fixed `T`), every `k`-bit word recurs in `x`.  `words_of_moments`: it suffices that every
proper moment and the lag-`k` mismatch excess are within `N / 2^(k+2)` of balance.  Nothing is
assumed or claimed for `√2`.
-/

namespace NormalNumbers.SqrtTwoRoutes.ParityWords

open NormalNumbers TriplePin TripleParity

variable (d : ℕ → ℕ)

/-- The moment of index set `I` over starts `n < N`. -/
def S (I : Finset ℕ) (N : ℕ) : ℤ := ∑ n ∈ Finset.range N, ∏ i ∈ I, sg (d (n + i))

/-- Starts `n < N` where `d` reads the word `w` of length `k`. -/
def occW (k : ℕ) (w : ℕ → ℕ) (N : ℕ) : ℕ :=
  ((Finset.range N).filter fun n => ∀ i < k, d (n + i) = w i).card

/-- The proper nonempty index sets. -/
def proper (k : ℕ) : Finset (Finset ℕ) :=
  (Finset.range k).powerset.filter fun t => t ≠ ∅ ∧ t ≠ Finset.range k

theorem factor {a b : ℕ} (ha : a < 2) (hb : b < 2) :
    1 + sg b * sg a = 2 * (if a = b then 1 else 0) := by
  interval_cases a <;> interval_cases b <;> decide

/-- **The expansion** of one indicator. -/
theorem word_expand (hd : ∀ n, d n < 2) (k : ℕ) (w : ℕ → ℕ) (hw : ∀ i, w i < 2) (n : ℕ) :
    2 ^ k * (if ∀ i < k, d (n + i) = w i then (1 : ℤ) else 0) =
      ∑ t ∈ (Finset.range k).powerset, (∏ i ∈ t, sg (w i)) * ∏ i ∈ t, sg (d (n + i)) := by
  have h1 : ∏ i ∈ Finset.range k, (1 + sg (w i) * sg (d (n + i))) =
      2 ^ k * (if ∀ i < k, d (n + i) = w i then (1 : ℤ) else 0) := by
    rw [Finset.prod_congr rfl fun i _ => factor (hd (n + i)) (hw i), Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_range, Finset.prod_boole]
    simp only [Finset.mem_range]
  rw [← h1, Finset.prod_one_add]
  exact Finset.sum_congr rfl fun t _ => Finset.prod_mul_distrib

theorem prod_pm (t : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ i, f i < 2) :
    ∏ i ∈ t, sg (f i) = 1 ∨ ∏ i ∈ t, sg (f i) = -1 := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    exact pm_mul (sg_cases (hf a)) ih

/-- `2^k occ` as a signed sum of moments. -/
theorem occ_moments (hd : ∀ n, d n < 2) (k : ℕ) (w : ℕ → ℕ) (hw : ∀ i, w i < 2) (N : ℕ) :
    2 ^ k * (occW d k w N : ℤ) =
      ∑ t ∈ (Finset.range k).powerset, (∏ i ∈ t, sg (w i)) * S d t N := by
  have : (occW d k w N : ℤ) =
      ∑ n ∈ Finset.range N, if ∀ i < k, d (n + i) = w i then 1 else 0 := by
    unfold occW; rw [Finset.card_filter]; push_cast; rfl
  rw [this, Finset.mul_sum, Finset.sum_congr rfl fun n _ => word_expand d hd k w hw n,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  unfold S
  rw [Finset.mul_sum]

/-! ## The top moment -/

theorem top_step (hd : ∀ n, d n < 2) (k n : ℕ) :
    ∏ i ∈ Finset.range k, sg (d (n + 1 + i)) =
      (∏ i ∈ Finset.range k, sg (d (n + i))) * (sg (d (n + k)) * sg (d n)) := by
  have e : (∏ i ∈ Finset.range k, sg (d (n + i))) * sg (d (n + k)) =
      sg (d n) * ∏ i ∈ Finset.range k, sg (d (n + 1 + i)) := by
    have hc : ∏ i ∈ Finset.range k, sg (d (n + (i + 1))) =
        ∏ i ∈ Finset.range k, sg (d (n + 1 + i)) :=
      Finset.prod_congr rfl fun i _ => by rw [show n + (i + 1) = n + 1 + i by ring]
    rw [← Finset.prod_range_succ (fun i => sg (d (n + i))) k,
      Finset.prod_range_succ' (fun i => sg (d (n + i))) k, hc, add_zero]
    ring
  have hs := sg_sq (hd n)
  calc
    _ = (sg (d n) * sg (d n)) * ∏ i ∈ Finset.range k, sg (d (n + 1 + i)) := by rw [hs, one_mul]
    _ = sg (d n) * ((∏ i ∈ Finset.range k, sg (d (n + i))) * sg (d (n + k))) := by rw [e]; ring
    _ = _ := by ring

theorem top_change (hd : ∀ n, d n < 2) (k n : ℕ) :
    (∏ i ∈ Finset.range k, sg (d (n + i)) ≠ ∏ i ∈ Finset.range k, sg (d (n + 1 + i))) ↔
      d n ≠ d (n + k) := by
  rw [top_step d hd]
  have hP := prod_pm (Finset.range k) (fun i => d (n + i)) (fun i => hd _)
  have h0 := hd n; have hk := hd (n + k)
  generalize ∏ i ∈ Finset.range k, sg (d (n + i)) = P at hP ⊢
  generalize d n = a at *; generalize d (n + k) = b at *
  rcases hP with rfl | rfl <;> interval_cases a <;> interval_cases b <;> decide

/-- **The top moment is controlled by lag-`k` mismatches.** -/
theorem top_bound (hd : ∀ n, d n < 2) (k N : ℕ) :
    (lagc d k N : ℤ) + |S d (Finset.range k) N| ≤ N + 2 := by
  set u : ℕ → ℤ := fun n => ∏ i ∈ Finset.range k, sg (d (n + i))
  have hu (n : ℕ) : u n = 1 ∨ u n = -1 := prod_pm _ (fun i => d (n + i)) (fun i => hd _)
  have hc : chg u N = lagc d k N := by
    unfold chg lagc
    congr 1
    refine Finset.filter_congr fun n _ => ?_
    have := top_change d hd k n
    simp only [u] at this ⊢
    exact this
  have := changes_sum u hu N
  rw [hc] at this
  have hs : mom u (N + 1) = mom u N + u N := by simp [mom, Finset.sum_range_succ]
  have hS : S d (Finset.range k) N = mom u N := rfl
  rw [hs] at this
  rw [hS]
  have hb : |u N| ≤ 1 := by rcases hu N with h | h <;> simp [h]
  rcases abs_cases (mom u N) with ⟨e1, f1⟩ | ⟨e1, f1⟩ <;>
    rcases abs_cases (mom u N + u N) with ⟨e2, f2⟩ | ⟨e2, f2⟩ <;>
    rcases abs_le.mp hb with ⟨b1, b2⟩ <;> linarith

/-! ## The finite inequality -/

theorem S_empty (N : ℕ) : S d ∅ N = N := by simp [S]

/-- **The finite inequality** for every `k`-bit word. -/
theorem word_lower (hd : ∀ n, d n < 2) {k : ℕ} (hk : 1 ≤ k) (w : ℕ → ℕ) (hw : ∀ i, w i < 2)
    (N : ℕ) :
    (lagc d k N : ℤ) - 2 - ∑ t ∈ proper k, |S d t N| ≤ 2 ^ k * occW d k w N := by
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
  have hrest : -∑ t ∈ proper k, |S d t N| ≤ ∑ t ∈ proper k, f t := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun t _ => neg_abs_le_mul (prod_pm t w hw)
  have := top_bound d hd k N
  linarith

/-! ## Digits of a real -/

theorem dg_lt (x : ℝ) (n : ℕ) : dg x n < 2 := Nat.lt_succ_of_le (dg_le x n)

/-- **Every `k`-bit word recurs** when `N ≤ T (lagc k N - Σ |S_I|)` at arbitrarily large `N`. -/
theorem words_recur {x : ℝ} {k T : ℕ} (hk : 1 ≤ k)
    (h : ∀ L : ℕ, ∃ N ≥ L, (N : ℤ) ≤ T * ((lagc (dg x) k N : ℤ) - ∑ t ∈ proper k, |S (dg x) t N|))
    (w : List ℕ) (hl : w.length = k) (hw : ∀ b ∈ w, b < 2) :
    ∀ L : ℕ, ∃ n ≥ L, OccursAt 2 x w n := by
  intro L
  have hwf : ∀ i, w.getD i 0 < 2 := fun i => by
    rw [List.getD_eq_getElem?_getD]
    cases hv : w[i]? with
    | none => simp
    | some a => exact hw a (List.mem_of_getElem? hv)
  obtain ⟨N, hN, hb⟩ := h (T * (2 ^ k * L + 3) + 1)
  have key := word_lower (dg x) (dg_lt x) hk (fun i => w.getD i 0) hwf N
  set F := (Finset.range N).filter fun n => ∀ i < k, dg x (n + i) = w.getD i 0
  have hF : L < F.card := by
    have hN' : ((T * (2 ^ k * L + 3) + 1 : ℕ) : ℤ) ≤ N := by exact_mod_cast hN
    push_cast at hN'
    have hT : (0 : ℤ) ≤ T := by positivity
    have h2 : (0 : ℤ) < 2 ^ k := by positivity
    have hgap : (2 ^ k * L + 3 : ℤ) < (lagc (dg x) k N : ℤ) - ∑ t ∈ proper k, |S (dg x) t N| := by
      by_contra hcon
      push Not at hcon
      have := mul_le_mul_of_nonneg_left hcon hT
      linarith
    have e : occW (dg x) k (fun i => w.getD i 0) N = F.card := rfl
    rw [e] at key
    by_contra hcon
    push Not at hcon
    have : (2 : ℤ) ^ k * F.card ≤ 2 ^ k * L :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hcon) h2.le
    linarith
  have : ¬ F ⊆ Finset.range L := fun hs => by
    have := Finset.card_le_card hs; simp at this; omega
  obtain ⟨n, hn, hnL⟩ := Finset.not_subset.mp this
  refine ⟨n, by simpa using hnL, fun j hj => ?_⟩
  have hm := (Finset.mem_filter.mp hn).2 j (hl ▸ hj)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at hm
  exact hm

/-- **Moments within `N / 2^(k+2)` of balance force every `k`-bit word.**  If at arbitrarily
large `N` every proper moment satisfies `2^(k+2) |S_I(N)| ≤ N` and the lag-`k` mismatches
satisfy `2^(k+2) |N - 2 lagc k N| ≤ N`, every `k`-bit word recurs in `x`. -/
theorem words_of_moments {x : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (h : ∀ L : ℕ, ∃ N ≥ L, (∀ t ∈ proper k, 2 ^ (k + 2) * |S (dg x) t N| ≤ N) ∧
      2 ^ (k + 2) * |(N : ℤ) - 2 * lagc (dg x) k N| ≤ N)
    (w : List ℕ) (hl : w.length = k) (hw : ∀ b ∈ w, b < 2) :
    ∀ L : ℕ, ∃ n ≥ L, OccursAt 2 x w n := by
  refine words_recur (T := 8) hk (fun L => ?_) w hl hw
  obtain ⟨N, hN, hS, hD⟩ := h L
  refine ⟨N, hN, ?_⟩
  have hcard : ((proper k).card : ℤ) ≤ 2 ^ k - 2 := by
    have h1 : (proper k).card + 2 ≤ (Finset.range k).powerset.card := by
      have hne : (∅ : Finset ℕ) ≠ Finset.range k := by
        intro h; have := congrArg Finset.card h; simp at this; omega
      have hsub : proper k ⊆ ((Finset.range k).powerset.erase ∅).erase (Finset.range k) := by
        intro t ht
        simp only [proper, Finset.mem_filter] at ht
        simp only [Finset.mem_erase]
        exact ⟨ht.2.2, ht.2.1, ht.1⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm,
        Finset.mem_powerset_self _⟩),
        Finset.card_erase_of_mem (Finset.empty_mem_powerset _)] at this
      have hp : 2 ≤ (Finset.range k).powerset.card := by
        rw [Finset.card_powerset, Finset.card_range]
        exact le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk)
      omega
    rw [Finset.card_powerset, Finset.card_range] at h1
    have : ((proper k).card : ℤ) + 2 ≤ 2 ^ k := by exact_mod_cast h1
    linarith
  have hsum : 2 ^ (k + 2) * ∑ t ∈ proper k, |S (dg x) t N| ≤ (2 ^ k - 2) * N := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ t ∈ proper k, (N : ℤ) := Finset.sum_le_sum fun t ht => hS t ht
      _ = (proper k).card * N := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard (by positivity)
  have hpow : (2 : ℤ) ^ (k + 2) = 4 * 2 ^ k := by rw [pow_add]; ring
  have h2k : (2 : ℤ) ≤ 2 ^ k := by
    have : (2 : ℤ) ^ 1 ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
    simpa using this
  rw [hpow] at hsum hD
  have hDa : 4 * 2 ^ k * ((N : ℤ) - 2 * lagc (dg x) k N) ≤ N :=
    le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)) hD
  set P : ℤ := 2 ^ k
  set D : ℤ := (lagc (dg x) k N : ℤ)
  set Q : ℤ := ∑ t ∈ proper k, |S (dg x) t N|
  have hPN : 0 ≤ P * N := by positivity
  have hP : 0 < 4 * P := by positivity
  have key : 4 * P * N ≤ 4 * P * (8 * (D - Q)) := by nlinarith
  push_cast
  exact le_of_mul_le_mul_left key hP
end NormalNumbers.SqrtTwoRoutes.ParityWords
