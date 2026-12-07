/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.BBCPProof

/-!
# `Ω(√N)` binary digit changes in `√2 / 3`, and every word in one fixed `o √2 / (3H)` 🧮

The change bound is a special case of Kaneko, *On the binary
digits of algebraic numbers*, J. Aust. Math. Soc. (2010), Theorem 1.1
(doi:10.1017/S1446788710001503) for `9X² - 2`; here it has a short self-contained proof.

* `V n`: the number of bit changes of a natural number (`V (2m + b) = V m + [b ≠ m mod 2]`).
  `V_add_pow`: `V (n + 2^j)` and `V n` differ by at most `2`; `V_div_pow_le`: shifting right does
  not increase `V`.  `V_add_sum`, `V_sub_sum`: adding or subtracting `s` powers of two costs `2|s|`.
* `B N = ⌊2^(N+1) / 9⌋`: `B (N+6) = 64 B N + 7 (2^(N+1) mod 9)`, a non-constant 6-bit block, so
  `N / 6 ≤ V (B N)` (`B_lower`).
* `A = ⌊2^N u⌋`, `u = √2/3`: `A + SM = SP` with `SP, SM` sums of at most `changeCount u N + 2`
  powers of two (the signed digits `b_n - b_(n-1)`), so `V (A²) ≤ 2 (ch + 2)²`; and
  `A² / 2^N ≤ B N ≤ A² / 2^N + 2`.
* **`changes_sqrt_two_third`**: `N ≤ 65 (changeCount (√2/3) N + 1)²` for every `N`.
* **`word_fixed_multiplier`**: for every binary word `W` (length `k`), one fixed odd
  `o < 3 · 2^k` has `κ √T ≤ K · occCount (o √2 / (3 H)) W (T + C)` at arbitrarily large `T`,
  `H = ChangeTransfer.cH k`; `word_sum`: the menu sum is `≥ κ √T` for every large `T`.

Weight.  The change bound is prior art (Kaneko), proved here elementarily.  The word corollary
is for a rational multiple `o / (3H)` of `√2` depending on `W`; nothing transfers back to `√2`.
-/

namespace NormalNumbers.SqrtTwoRoutes.ChangeSqrt

open NormalNumbers TriplePin ChangeTransfer OnesTransfer QuadraticOnes
open scoped Classical

/-! ## Bit changes of a natural number -/

/-- The number of bit changes of `n` (its binary string padded with zeros). -/
def V (n : ℕ) : ℕ :=
  if h : n = 0 then 0 else V (n / 2) + (if n % 2 = (n / 2) % 2 then 0 else 1)
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by norm_num)

lemma V_zero : V 0 = 0 := by rw [V]; simp

lemma V_bit (m b : ℕ) (hb : b < 2) : V (2 * m + b) = V m + if b = m % 2 then 0 else 1 := by
  by_cases h : 2 * m + b = 0
  · have hm : m = 0 := by omega
    have hb0 : b = 0 := by omega
    subst hm; subst hb0; simp [V_zero]
  · rw [V, dif_neg h]
    have h1 : (2 * m + b) / 2 = m := by omega
    have h2 : (2 * m + b) % 2 = b := by omega
    rw [h1, h2]

lemma V_half_le (n : ℕ) : V (n / 2) ≤ V n := by
  have e : n = 2 * (n / 2) + n % 2 := by omega
  conv_rhs => rw [e]
  rw [V_bit _ _ (Nat.mod_lt _ (by norm_num))]
  omega

lemma V_div_pow_le (n t : ℕ) : V (n / 2 ^ t) ≤ V n := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
    exact (V_half_le _).trans ih

lemma V_succ (n : ℕ) : V (n + 1) ≤ V n + 1 ∧ V n ≤ V (n + 1) + 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
    · have h0 := V_bit m 0 (by norm_num)
      have h1 := V_bit m 1 (by norm_num)
      simp only [add_zero] at h0
      rw [h0, h1]
      split_ifs <;> omega
    · rw [show 2 * m + 1 + 1 = 2 * (m + 1) + 0 by ring, V_bit (m + 1) 0 (by norm_num),
        V_bit m 1 (by norm_num)]
      have := ih m (by omega)
      split_ifs <;> omega

lemma V_add_pow (j : ℕ) : ∀ n, V (n + 2 ^ j) ≤ V n + 2 ∧ V n ≤ V (n + 2 ^ j) + 2 := by
  induction j with
  | zero => intro n; have := V_succ n; simp only [pow_zero]; omega
  | succ j ih =>
    intro n
    obtain ⟨m, b, hb, rfl⟩ : ∃ m b, b < 2 ∧ n = 2 * m + b := ⟨n / 2, n % 2, Nat.mod_lt _ (by norm_num), by omega⟩
    rw [show 2 * m + b + 2 ^ (j + 1) = 2 * (m + 2 ^ j) + b by ring, V_bit _ _ hb, V_bit _ _ hb]
    rcases j with _ | j
    · have := V_succ m
      simp only [pow_zero]
      split_ifs <;> omega
    · have e : (m + 2 ^ (j + 1)) % 2 = m % 2 := by rw [pow_succ]; omega
      have := ih m
      rw [e]
      split_ifs <;> omega

lemma V_sub_pow {m e : ℕ} (h : 2 ^ e ≤ m) : V (m - 2 ^ e) ≤ V m + 2 := by
  have := (V_add_pow e (m - 2 ^ e)).2
  rwa [Nat.sub_add_cancel h] at this

lemma V_add_le (n e : ℕ) : V (n + e) ≤ V n + e := by
  induction e with
  | zero => simp
  | succ e ih => have := (V_succ (n + e)).1; rw [← add_assoc]; omega

lemma V_add_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ) (n : ℕ) :
    V (n + ∑ t ∈ s, 2 ^ f t) ≤ V n + 2 * s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha,
      show n + (2 ^ f a + ∑ t ∈ s, 2 ^ f t) = (n + ∑ t ∈ s, 2 ^ f t) + 2 ^ f a by ring]
    have := (V_add_pow (f a) (n + ∑ t ∈ s, 2 ^ f t)).1
    omega

lemma V_sub_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ) (n : ℕ) (h : ∑ t ∈ s, 2 ^ f t ≤ n) :
    V (n - ∑ t ∈ s, 2 ^ f t) ≤ V n + 2 * s.card := by
  induction s using Finset.induction_on generalizing n with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at h ⊢
    rw [Finset.card_insert_of_notMem ha, add_comm (2 ^ f a), ← Nat.sub_sub]
    have hc : 0 < 2 ^ f a := by positivity
    have h1 := ih n (by omega)
    have h2 := V_sub_pow (m := n - ∑ t ∈ s, 2 ^ f t) (e := f a) (by omega)
    omega

lemma V_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℕ) : V (∑ t ∈ s, 2 ^ f t) ≤ 2 * s.card := by
  have := V_add_sum s f 0
  rwa [zero_add, V_zero, zero_add] at this

/-! ## The changes of `2/9` -/

/-- `B N = ⌊2^(N+1) / 9⌋ = ⌊2^N · 2/9⌋`. -/
def Bn (N : ℕ) : ℕ := 2 ^ (N + 1) / 9

lemma V_change (n t : ℕ) :
    V (n / 2 ^ (t + 1)) + (if (n / 2 ^ t) % 2 = (n / 2 ^ (t + 1)) % 2 then 0 else 1) ≤ V n := by
  have h1 := V_div_pow_le n t
  set m := n / 2 ^ t
  have hm : n / 2 ^ (t + 1) = m / 2 := by
    simp only [m]; rw [pow_succ, Nat.div_div_eq_div_mul]
  have e : m = 2 * (m / 2) + m % 2 := by omega
  have h2 := V_bit (m / 2) (m % 2) (Nat.mod_lt _ (by norm_num))
  rw [← e] at h2
  rw [hm]
  have : (m / 2) % 2 = (m / 2) % 2 := rfl
  split_ifs at h2 ⊢ <;> omega

lemma block_change : ∀ c < 64, c ≠ 0 → c ≠ 63 → ∃ t < 5, (c / 2 ^ t) % 2 ≠ (c / 2 ^ (t + 1)) % 2 := by
  decide

lemma B_step (N : ℕ) : V (Bn N) + 1 ≤ V (Bn (N + 6)) := by
  set B := Bn N
  set r := 2 ^ (N + 1) % 9
  have hr9 : r < 9 := Nat.mod_lt _ (by norm_num)
  have hr0 : r ≠ 0 := by
    intro h0
    have h9 : 9 ∣ 2 ^ (N + 1) := Nat.dvd_of_mod_eq_zero h0
    have h3 : 3 ∣ 2 ^ (N + 1) := (show (3 : ℕ) ∣ 9 by norm_num).trans h9
    have := (Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3)
    omega
  have hdiv : 2 ^ (N + 1) = 9 * B + r := by simp only [B, Bn, r]; omega
  have hB6 : Bn (N + 6) = 64 * B + 7 * r := by
    simp only [Bn]
    rw [show N + 6 + 1 = (N + 1) + 6 by ring, pow_add, hdiv]
    omega
  set c := 7 * r
  obtain ⟨t, ht, hbit⟩ := block_change c (by omega) (by omega) (by omega)
  have key : ∀ s ≤ 5, (64 * B + c) / 2 ^ s % 2 = c / 2 ^ s % 2 := by
    intro s hs
    have e : 64 * B + c = c + 2 ^ s * (2 * (2 ^ (5 - s) * B)) := by
      rw [show 2 * (2 ^ (5 - s) * B) = 2 ^ (5 - s + 1) * B by ring, ← mul_assoc, ← pow_add,
        show s + (5 - s + 1) = 6 by omega]; ring
    rw [e, Nat.add_mul_div_left _ _ (by positivity)]
    omega
  set n := 64 * B + c
  have hb1 : (n / 2 ^ t) % 2 = (c / 2 ^ t) % 2 := key t (by omega)
  have hb2 : (n / 2 ^ (t + 1)) % 2 = (c / 2 ^ (t + 1)) % 2 := key (t + 1) (by omega)
  have hch := V_change n t
  rw [if_neg (by rw [hb1, hb2]; exact hbit)] at hch
  have hsh : V B ≤ V (n / 2 ^ (t + 1)) := by
    have e : B = (n / 2 ^ (t + 1)) / 2 ^ (5 - t) := by
      rw [Nat.div_div_eq_div_mul, ← pow_add, show t + 1 + (5 - t) = 6 by omega]
      simp only [n]; omega
    rw [e]; exact V_div_pow_le _ _
  rw [hB6]
  omega

lemma B_mono (N : ℕ) : V (Bn N) ≤ V (Bn (N + 1)) := by
  have e : Bn (N + 1) / 2 = Bn N := by
    simp only [Bn]
    rw [Nat.div_div_eq_div_mul, show N + 1 + 1 = (N + 1) + 1 by ring, pow_succ]
    omega
  rw [← e]; exact V_half_le _

lemma B_lower (N : ℕ) : N / 6 ≤ V (Bn N) := by
  have h6 : ∀ q, q ≤ V (Bn (6 * q)) := by
    intro q
    induction q with
    | zero => omega
    | succ q ih =>
      have := B_step (6 * q)
      rw [show 6 * (q + 1) = 6 * q + 6 by ring]; omega
  have hmono : ∀ a b, a ≤ b → V (Bn a) ≤ V (Bn b) := by
    intro a b hab
    induction b with
    | zero => have : a = 0 := by omega
              subst this; exact le_rfl
    | succ b ih =>
      rcases Nat.lt_or_ge a (b + 1) with h | h
      · exact (ih (by omega)).trans (B_mono b)
      · have : a = b + 1 := by omega
        subst this; exact le_rfl
  exact (h6 (N / 6)).trans (hmono _ _ (Nat.mul_div_le N 6))

/-! ## The signed digits of `A = ⌊2^N u⌋` -/

section signed

variable (u : ℝ) (N : ℕ)

/-- The first `N` digits as a natural number. -/
noncomputable def Acode : ℕ := ∑ j ∈ Finset.range N, 2 ^ (N - 1 - j) * dg u j

/-- Digits `b n` (zero at `n = N`) and `b (n - 1)` (zero at `n = 0`). -/
noncomputable def bb (n : ℕ) : ℕ := if n < N then dg u n else 0

noncomputable def pv (n : ℕ) : ℕ := if n = 0 then 0 else bb u N (n - 1)

noncomputable def Up : Finset ℕ := (Finset.range (N + 1)).filter fun n => bb u N n = 1 ∧ pv u N n = 0

noncomputable def Dn : Finset ℕ := (Finset.range (N + 1)).filter fun n => bb u N n = 0 ∧ pv u N n = 1

lemma bb_le (n : ℕ) : bb u N n ≤ 1 := by unfold bb; split_ifs; exact dg_le u n; omega

lemma pv_le (n : ℕ) : pv u N n ≤ 1 := by unfold pv; split_ifs; omega; exact bb_le u N _

lemma sum_bb : ∑ n ∈ Finset.range (N + 1), bb u N n * 2 ^ (N - n) = 2 * Acode u N := by
  rw [Finset.sum_range_succ]
  have hN : bb u N N = 0 := by simp [bb]
  rw [hN, zero_mul, add_zero]
  unfold Acode; rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro n hn
  have hn' := Finset.mem_range.1 hn
  have : bb u N n = dg u n := by simp only [bb]; rw [if_pos hn']
  rw [this, show N - n = (N - 1 - n) + 1 by omega, pow_succ]; ring

lemma sum_pv : ∑ n ∈ Finset.range (N + 1), pv u N n * 2 ^ (N - n) = Acode u N := by
  rw [Finset.sum_range_succ']
  have h0 : pv u N 0 = 0 := by simp [pv]
  rw [h0, zero_mul, add_zero]
  unfold Acode
  apply Finset.sum_congr rfl; intro m hm
  have hm' := Finset.mem_range.1 hm
  have : pv u N (m + 1) = dg u m := by
    simp only [pv, bb, Nat.add_sub_cancel]; rw [if_neg (by omega), if_pos hm']
  rw [this, show N - (m + 1) = N - 1 - m by omega]; ring

/-- `A + SM = SP`. -/
lemma signed_identity : Acode u N + ∑ n ∈ Dn u N, 2 ^ (N - n) = ∑ n ∈ Up u N, 2 ^ (N - n) := by
  have h1 := sum_bb u N
  have h2 := sum_pv u N
  have hpt : ∀ n ∈ Finset.range (N + 1),
      bb u N n * 2 ^ (N - n) + (if bb u N n = 0 ∧ pv u N n = 1 then 2 ^ (N - n) else 0) =
        pv u N n * 2 ^ (N - n) + (if bb u N n = 1 ∧ pv u N n = 0 then 2 ^ (N - n) else 0) := by
    intro n _
    have := bb_le u N n
    have := pv_le u N n
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (bb_le u N n) with hb | hb <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (pv_le u N n) with hp | hp <;> simp [hb, hp]
  have hs := Finset.sum_congr rfl hpt
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h1, h2, ← Finset.sum_filter,
    ← Finset.sum_filter] at hs
  simp only [Up, Dn]
  omega

lemma card_up_dn : (Up u N).card + (Dn u N).card ≤ changeCount u N + 2 := by
  have hdisj : Disjoint (Up u N) (Dn u N) := by
    simp only [Up, Dn]; rw [Finset.disjoint_filter]; intro n _ h1 h2; omega
  rw [← Finset.card_union_of_disjoint hdisj]
  have hsub : Up u N ∪ Dn u N ⊆ {0, N} ∪
      ((Finset.range N).filter fun n => dg u n ≠ dg u (n + 1)).image (· + 1) := by
    intro n hn
    simp only [Finset.mem_union, Up, Dn, Finset.mem_filter, Finset.mem_range] at hn
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_filter, Finset.mem_range]
    by_cases h0 : n = 0
    · exact Or.inl (Or.inl h0)
    by_cases hN : n = N
    · exact Or.inl (Or.inr hN)
    right
    refine ⟨n - 1, ⟨by omega, ?_⟩, by omega⟩
    have hb : bb u N n = dg u n := by simp only [bb]; rw [if_pos (by omega)]
    have hp : pv u N n = dg u (n - 1) := by
      simp only [pv, bb]; rw [if_neg h0, if_pos (by omega)]
    rw [show n - 1 + 1 = n by omega]
    rcases hn with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ <;> omega
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ({0, N} : Finset ℕ).card + _ := Finset.card_union_le _ _
    _ ≤ 2 + ((Finset.range N).filter fun n => dg u n ≠ dg u (n + 1)).card :=
        Nat.add_le_add (Finset.card_le_two) Finset.card_image_le
    _ = changeCount u N + 2 := by unfold changeCount; ring

/-- The exponent of a product term. -/
def ex (N : ℕ) (p : ℕ × ℕ) : ℕ := (N - p.1) + (N - p.2)

/-- **`V (A²) ≤ 2 (ch + 2)²`.** -/
lemma V_sq_le : V (Acode u N ^ 2) ≤ 2 * (changeCount u N + 2) ^ 2 := by
  have hid := signed_identity u N
  have hprod : ∀ (s t : Finset ℕ), (∑ n ∈ s, 2 ^ (N - n)) * (∑ n ∈ t, 2 ^ (N - n)) =
      ∑ p ∈ s ×ˢ t, 2 ^ ex N p := by
    intro s t; rw [Finset.sum_mul_sum, Finset.sum_product]
    apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
    rw [ex, pow_add]
  have hSS := hprod (Up u N) (Up u N)
  have hMM := hprod (Dn u N) (Dn u N)
  have hPM := hprod (Up u N) (Dn u N)
  have hsq0 : Acode u N ^ 2 + 2 * ((∑ n ∈ Up u N, 2 ^ (N - n)) * (∑ n ∈ Dn u N, 2 ^ (N - n))) =
      (∑ n ∈ Up u N, 2 ^ (N - n)) * (∑ n ∈ Up u N, 2 ^ (N - n)) +
        (∑ n ∈ Dn u N, 2 ^ (N - n)) * (∑ n ∈ Dn u N, 2 ^ (N - n)) := by
    rw [← hid]; ring
  rw [hSS, hMM, hPM] at hsq0
  have a := V_add_sum (Dn u N ×ˢ Dn u N) (ex N) (∑ p ∈ Up u N ×ˢ Up u N, 2 ^ ex N p)
  have b := V_sum_le (Up u N ×ˢ Up u N) (ex N)
  have h2 := V_sub_sum (Up u N ×ˢ Dn u N) (ex N)
    ((∑ p ∈ Up u N ×ˢ Up u N, 2 ^ ex N p) + ∑ p ∈ Dn u N ×ˢ Dn u N, 2 ^ ex N p) (by omega)
  have h3 := V_sub_sum (Up u N ×ˢ Dn u N) (ex N)
    ((∑ p ∈ Up u N ×ˢ Up u N, 2 ^ ex N p) + (∑ p ∈ Dn u N ×ˢ Dn u N, 2 ^ ex N p) -
      ∑ p ∈ Up u N ×ˢ Dn u N, 2 ^ ex N p) (by omega)
  have hA : Acode u N ^ 2 = (∑ p ∈ Up u N ×ˢ Up u N, 2 ^ ex N p) +
      (∑ p ∈ Dn u N ×ˢ Dn u N, 2 ^ ex N p) - (∑ p ∈ Up u N ×ˢ Dn u N, 2 ^ ex N p) -
        ∑ p ∈ Up u N ×ˢ Dn u N, 2 ^ ex N p := by omega
  rw [hA]
  have hc := card_up_dn u N
  rw [Finset.card_product] at a b h2 h3
  have e : ((Up u N).card + (Dn u N).card) ^ 2 ≤ (changeCount u N + 2) ^ 2 :=
    Nat.pow_le_pow_left hc 2
  have e2 : ((Up u N).card + (Dn u N).card) ^ 2 = (Up u N).card * (Up u N).card +
      (Dn u N).card * (Dn u N).card + 2 * ((Up u N).card * (Dn u N).card) := by ring
  omega

end signed

/-! ## `u = √2 / 3` -/

/-- `u = √2 / 3`. -/
noncomputable def u3 : ℝ := Real.sqrt 2 / 3

lemma u3_pos : 0 < u3 := by unfold u3; positivity

lemma u3_lt_half : u3 < 1 / 2 := by
  unfold u3
  have : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

lemma u3_sq : u3 ^ 2 = 2 / 9 := by
  unfold u3; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num

lemma Acode_eq (N : ℕ) : (Acode u3 N : ℝ) = ⌊(2 : ℝ) ^ N * u3⌋ := by
  rw [floor_code u3_pos.le (by linarith [u3_lt_half])]
  unfold Acode; push_cast
  apply Finset.sum_congr rfl; intro j _; ring

/-- `A² / 2^N ≤ B N ≤ A² / 2^N + 2`. -/
lemma B_near (N : ℕ) : Acode u3 N ^ 2 / 2 ^ N ≤ Bn N ∧ Bn N ≤ Acode u3 N ^ 2 / 2 ^ N + 2 := by
  set A := Acode u3 N
  have hA := Acode_eq N
  have hlo : (A : ℝ) ≤ 2 ^ N * u3 := by rw [hA]; exact Int.floor_le _
  have hhi : 2 ^ N * u3 < (A : ℝ) + 1 := by rw [hA]; exact Int.lt_floor_add_one _
  have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have hsq : (2 ^ N * u3) ^ 2 * 9 = 2 ^ (2 * N + 1) := by
    rw [mul_pow, u3_sq, ← pow_mul, pow_succ]; ring_nf
  -- Nat facts
  have hu0 : (0 : ℝ) ≤ 2 ^ N * u3 := by have := u3_pos; positivity
  have f1 : 9 * A ^ 2 ≤ 2 ^ (2 * N + 1) := by
    have h := pow_le_pow_left₀ hA0 hlo 2
    have : (9 * A ^ 2 : ℝ) ≤ 2 ^ (2 * N + 1) := by rw [← hsq]; linarith
    exact_mod_cast this
  have f2 : 2 ^ (2 * N + 1) < 9 * (A + 1) ^ 2 := by
    have h := pow_lt_pow_left₀ hhi hu0 (by norm_num : (2 : ℕ) ≠ 0)
    have : (2 : ℝ) ^ (2 * N + 1) < 9 * ((A : ℝ) + 1) ^ 2 := by rw [← hsq]; linarith
    exact_mod_cast this
  have f3 : 2 * A < 2 ^ N := by
    have h := mul_lt_mul_of_pos_left u3_lt_half (by positivity : (0 : ℝ) < 2 ^ N)
    have : (2 * A : ℝ) < 2 ^ N := by linarith
    exact_mod_cast this
  have hpow : 2 ^ (2 * N + 1) = 2 ^ (N + 1) * 2 ^ N := by rw [← pow_add]; congr 1; ring
  rw [hpow] at f1 f2
  have hp : 0 < 2 ^ N := by positivity
  set Bq := A ^ 2 / 2 ^ N
  have q1 : Bq * 2 ^ N ≤ A ^ 2 := Nat.div_mul_le_self _ _
  have q2 : A ^ 2 < (Bq + 1) * 2 ^ N := by
    have := Nat.lt_mul_div_succ (A ^ 2) hp; rw [mul_comm] at this; exact this
  constructor
  · simp only [Bn]
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    have h1 : (Bq * 9) * 2 ^ N ≤ 2 ^ (N + 1) * 2 ^ N := by
      have e : (Bq * 9) * 2 ^ N = 9 * (Bq * 2 ^ N) := by ring
      omega
    exact Nat.le_of_mul_le_mul_right h1 hp
  · simp only [Bn]
    have hlt : 2 ^ (N + 1) < (Bq + 3) * 9 := by
      have h2 : 2 ^ (N + 1) * 2 ^ N < ((Bq + 3) * 9) * 2 ^ N := by
        have e1 : 9 * (A + 1) ^ 2 = 9 * A ^ 2 + 18 * A + 9 := by ring
        have e2 : (Bq + 1) * 2 ^ N = Bq * 2 ^ N + 2 ^ N := by ring
        have e3 : ((Bq + 3) * 9) * 2 ^ N = 9 * (Bq * 2 ^ N) + 27 * 2 ^ N := by ring
        omega
      exact Nat.lt_of_mul_lt_mul_right h2
    have := (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 9)).2 hlt
    omega

/-- **`Ω(√N)` binary digit changes in `√2 / 3`**: `N ≤ 65 (changeCount (√2/3) N + 1)²`. -/
theorem changes_sqrt_two_third (N : ℕ) : N ≤ 65 * (changeCount u3 N + 1) ^ 2 := by
  have hlow := B_lower N
  obtain ⟨h1, h2⟩ := B_near N
  have hV3 := V_sq_le u3 N
  set A := Acode u3 N
  have hV1 : V (Bn N) ≤ V (A ^ 2 / 2 ^ N) + 2 := by
    have e : Bn N = A ^ 2 / 2 ^ N + (Bn N - A ^ 2 / 2 ^ N) := by omega
    rw [e]
    have := V_add_le (A ^ 2 / 2 ^ N) (Bn N - A ^ 2 / 2 ^ N)
    omega
  have hV2 := V_div_pow_le (A ^ 2) N
  set ch := changeCount u3 N
  have e1 : (ch + 2) ^ 2 ≤ 4 * (ch + 1) ^ 2 := by
    have := Nat.pow_le_pow_left (show ch + 2 ≤ 2 * (ch + 1) by omega) 2
    rwa [mul_pow] at this
  have e2 : 1 ≤ (ch + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  omega

/-! ## Every word in one fixed rational multiple of `√2` -/

lemma u3_irrational : Irrational u3 := by
  unfold u3
  exact irrational_sqrt_two.div_natCast (m := 3) (by norm_num)

/-- `κ √T ≤ changeCount (√2/3) T` eventually. -/
theorem changes_sqrt_eventually :
    ∃ κ : ℝ, 0 < κ ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, κ * Real.sqrt N ≤ changeCount u3 N := by
  refine sqrt_of_sq_bound (f := changeCount u3) (K := 65) (by norm_num) fun N => ?_
  have := changes_sqrt_two_third N
  have : ((N : ℕ) : ℝ) ≤ ((65 * (changeCount u3 N + 1) ^ 2 : ℕ) : ℝ) := by exact_mod_cast this
  push_cast at this; linarith

/-- **One fixed rational multiple of `√2` per word.**  For every binary word `W` of length `k`, one
fixed odd `o < 3 · 2^k` has `κ √T ≤ K · occCount (o √2 / (3H)) W (T + C)` at arbitrarily large
`T`, where `H = cH k`, `C = cC k`, `K = (C + 1) · |menu k|`. -/
theorem word_fixed_multiplier (W : List ℕ) (hW : ∀ d ∈ W, d < 2) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ o ∈ menu W.length, ∀ T₀ : ℕ, ∃ T ≥ T₀,
      κ * Real.sqrt T ≤ ((cC W.length + 1) * (menu W.length).card : ℕ) *
        (ChangeTransfer.occCount ((o : ℝ) * (u3 / cH W.length)) W (T + cC W.length) : ℝ) := by
  obtain ⟨κ, hκ, N₀, H⟩ := changes_sqrt_eventually
  have hH : (cH W.length : ℝ) ≠ 0 := by exact_mod_cast (cH_pos W.length).ne'
  have hx : Irrational (u3 / cH W.length) :=
    u3_irrational.div_natCast (cH_pos W.length).ne'
  have hmul : (cH W.length : ℝ) * (u3 / cH W.length) = u3 := by field_simp
  obtain ⟨o, ho, hfreq⟩ := fixed_multiplier W hW hx (g := fun T => κ * Real.sqrt T)
    ⟨N₀, fun T hT => by rw [hmul]; exact H T hT⟩
  exact ⟨κ, hκ, o, ho, hfreq⟩

/-- **The menu sum, every large `T`**: `κ √T ≤ (C + 1) Σ_{o ∈ menu} occCount (o √2/(3H)) W (T + C)`. -/
theorem word_sum (W : List ℕ) (hW : ∀ d ∈ W, d < 2) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ N₀ : ℕ, ∀ T ≥ N₀, κ * Real.sqrt T ≤
      ((cC W.length + 1 : ℕ) : ℝ) * ∑ o ∈ menu W.length,
        (ChangeTransfer.occCount ((o : ℝ) * (u3 / cH W.length)) W (T + cC W.length) : ℝ) := by
  obtain ⟨κ, hκ, N₀, H⟩ := changes_sqrt_eventually
  have hx : Irrational (u3 / cH W.length) :=
    u3_irrational.div_natCast (cH_pos W.length).ne'
  have hmul : (cH W.length : ℝ) * (u3 / cH W.length) = u3 := by
    have : (cH W.length : ℝ) ≠ 0 := by exact_mod_cast (cH_pos W.length).ne'
    field_simp
  refine ⟨κ, hκ, N₀, fun T hT => (H T hT).trans ?_⟩
  have h := changes_le_occ W hW hx T
  rw [hmul] at h
  exact_mod_cast h

end NormalNumbers.SqrtTwoRoutes.ChangeSqrt
