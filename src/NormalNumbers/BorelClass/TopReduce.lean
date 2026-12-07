/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.TopQueue
import NormalNumbers.BorelClass.TopRow

/-!
# From the strata of the real joint tree to `TopJ`

Lane E, lap 8; see `TopQueue.lean` (the stratum `St`).

`topJ_card_le_of_strata`: a bound `#St N s e ≤ C (5/4)^s (8/5)^N` on every stratum (`s ≥ 3`, fuzz
`e ≤ 4`) gives `#TopJ n = O((8/5)^n)`.

* `Core m`: `2^(m-1) ≤ X < 2^m` free with `X·X / 2^m + e` free for some `e ≤ 4`.
* `sq_shift`, `topJ_subset`, `Lift_card_le` (**leading zeros**): a member of `TopJ n` with `j`
  leading zeros, `2j < n`, has `X / 2^j ∈ Core (n - 2j)`: dropping the last `j` bits moves the top
  half of the square by at most `2`, which is why the core carries the fuzz `4`.  The other members
  are below `2^(n/2)`.  Cost `2^j` per member of the core, and `2 · 25/64 < 1`.
* `core_subset` (**strata**): for `m ≥ 8` a member `2^(m-1) + μ` of `Core m` has `μ = 0` or
  `2^N ≤ μ < 2^(N+1)` with `s = m - 1 - N ≥ 3` and `μ ∈ St N s e` (`TopRow.top_split`; `μ ≥ 2^(m-3)`
  would put `11` at the top of the square).
* `geom_sum_le`: the geometric sums, in integers.
-/

namespace NormalNumbers.BorelClass.TopQueue

open NormalNumbers.BorelClass.SquareWindow
open NormalNumbers.BorelClass.TopSquare (TopJ mem_TopJ)

/-! ## Geometric sums -/

theorem geom_sum_le (p r q D M : ℕ) (hq : q = p + r) (f : ℕ → ℕ)
    (hf : ∀ s < M, f s * q ^ s ≤ D * p ^ s) :
    r * q ^ M * ∑ s ∈ Finset.range M, f s + q * D * p ^ M ≤ q * D * q ^ M := by
  induction M with
  | zero => simp
  | succ M ih =>
    have ih' := ih (fun s hs => hf s (by omega))
    have ha := hf M (by omega)
    rw [Finset.sum_range_succ, pow_succ, pow_succ]
    calc r * (q ^ M * q) * (∑ s ∈ Finset.range M, f s + f M) + q * D * (p ^ M * p)
        = q * (r * q ^ M * ∑ s ∈ Finset.range M, f s) + r * q * (f M * q ^ M)
            + q * p * (D * p ^ M) := by ring
      _ ≤ q * (r * q ^ M * ∑ s ∈ Finset.range M, f s) + r * q * (D * p ^ M)
            + q * p * (D * p ^ M) :=
          Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ ha) _) _
      _ = q * (r * q ^ M * ∑ s ∈ Finset.range M, f s + q * D * p ^ M) := by rw [hq]; ring
      _ ≤ q * (q * D * q ^ M) := Nat.mul_le_mul_left _ ih'
      _ = q * D * (q ^ M * q) := by ring

/-- If `f s ≤ D (p/q)^s` with `q = p + r`, then `r ∑ f ≤ q D`. -/
theorem geom_sum_le' (p r q : ℕ) (hq : q = p + r) (hq0 : 0 < q) (D M : ℕ) (f : ℕ → ℕ)
    (hf : ∀ s < M, f s * q ^ s ≤ D * p ^ s) :
    r * ∑ s ∈ Finset.range M, f s ≤ q * D := by
  have h := geom_sum_le p r q D M hq f hf
  have h2 : r * (∑ s ∈ Finset.range M, f s) * q ^ M ≤ q * D * q ^ M := by
    calc r * (∑ s ∈ Finset.range M, f s) * q ^ M
        = r * q ^ M * ∑ s ∈ Finset.range M, f s := by ring
      _ ≤ _ := le_trans (Nat.le_add_right _ _) h
  exact Nat.le_of_mul_le_mul_right h2 (pow_pos hq0 M)

theorem pow_half_le (n : ℕ) : 5 ^ n * 2 ^ (n / 2) ≤ 8 ^ n := by
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r ≤ 1 ∧ n = 2 * k + r := ⟨n / 2, n % 2, by omega, by omega⟩
  have hk : (2 * k + r) / 2 = k := by omega
  rw [hk, pow_add, pow_add, pow_mul, pow_mul]
  calc (5 ^ 2) ^ k * 5 ^ r * 2 ^ k = (5 ^ 2 * 2) ^ k * 5 ^ r := by rw [mul_pow]; ring
    _ ≤ (8 ^ 2) ^ k * 8 ^ r :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (by norm_num) k) (Nat.pow_le_pow_left (by norm_num) r)

/-! ## The core -/

/-- The core at level `m`: `2^(m-1) ≤ X < 2^m` free whose top half `X·X / 2^m` is free after adding
some `e ≤ 4`. -/
def Core (m : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ m)).filter fun X =>
    2 ^ (m - 1) ≤ X ∧ Free X ∧ ∃ e ∈ Finset.range 5, Free (X * X / 2 ^ m + e)

theorem mem_Core {m X : ℕ} : X ∈ Core m ↔ X < 2 ^ m ∧ 2 ^ (m - 1) ≤ X ∧ Free X ∧
    ∃ e ∈ Finset.range 5, Free (X * X / 2 ^ m + e) := by
  unfold Core
  rw [Finset.mem_filter, Finset.mem_range]

theorem Core_card_le_pow (m : ℕ) : (Core m).card ≤ 2 ^ m :=
  (Finset.card_filter_le _ _).trans (le_of_eq (Finset.card_range _))

/-! ## Leading zeros -/

/-- Dropping the last `j` bits of `X` moves the top half of the square by at most `2`. -/
theorem sq_shift (t j X' ρ : ℕ) (hX' : X' < 2 ^ t) (hρ : ρ < 2 ^ j) :
    ∃ d ≤ 2, (2 ^ j * X' + ρ) * (2 ^ j * X' + ρ) / 2 ^ (t + 2 * j) = X' * X' / 2 ^ t + d := by
  obtain ⟨P, hP⟩ : ∃ P, P = 2 ^ j := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = 2 ^ t := ⟨_, rfl⟩
  have hM : 2 ^ (t + 2 * j) = P * P * T := by rw [hP, hT, pow_add, two_mul, pow_add]; ring
  rw [hM, ← hP, ← hT]
  rw [← hP] at hρ
  rw [← hT] at hX'
  have hPpos : 0 < P := by rw [hP]; positivity
  have hTpos : 0 < T := by rw [hT]; positivity
  obtain ⟨q, hq⟩ : ∃ q, q = X' * X' / T := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = X' * X' % T := ⟨_, rfl⟩
  have hqr : T * q + r = X' * X' := by rw [hq, hr]; exact Nat.div_add_mod _ _
  have hrlt : r < T := by rw [hr]; exact Nat.mod_lt _ hTpos
  rw [← hq]
  obtain ⟨c, hc⟩ : ∃ c, c = 2 * P * X' * ρ + ρ * ρ := ⟨_, rfl⟩
  have hsq : (P * X' + ρ) * (P * X' + ρ) = (P * P * r + c) + P * P * T * q := by
    have : (P * X' + ρ) * (P * X' + ρ) = P * P * (X' * X') + c := by rw [hc]; ring
    rw [this, ← hqr]; ring
  have h1 : 2 * P * X' + ρ ≤ 2 * P * T := by
    have h0 : 2 * P * (X' + 1) ≤ 2 * P * T := Nat.mul_le_mul_left _ hX'
    have e0 : 2 * P * (X' + 1) = 2 * P * X' + 2 * P := by ring
    omega
  have h2 : c ≤ ρ * (2 * P * T) := by
    rw [hc]
    calc 2 * P * X' * ρ + ρ * ρ = ρ * (2 * P * X' + ρ) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h1
  have h3 : ρ * (2 * P * T) < P * (2 * P * T) :=
    Nat.mul_lt_mul_of_pos_right hρ (by positivity)
  have h4 : P * P * r < P * P * T := Nat.mul_lt_mul_of_pos_left hrlt (by positivity)
  have hbound : P * P * r + c < 3 * (P * P * T) := by
    have e1 : P * (2 * P * T) = 2 * (P * P * T) := by ring
    omega
  have hMpos : 0 < P * P * T := by positivity
  refine ⟨(P * P * r + c) / (P * P * T), ?_, ?_⟩
  · have : (P * P * r + c) / (P * P * T) < 3 := (Nat.div_lt_iff_lt_mul hMpos).2 hbound
    omega
  · rw [hsq, Nat.add_mul_div_left _ _ hMpos, add_comm]

/-- The `X < 2^n` whose quotient by `2^j` lies in the core at level `n - 2j`. -/
def Lift (n j : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ n)).filter fun X => X / 2 ^ j ∈ Core (n - 2 * j)

theorem Lift_card_le (n j : ℕ) : (Lift n j).card ≤ 2 ^ j * (Core (n - 2 * j)).card := by
  have h : (Lift n j).card ≤ (Core (n - 2 * j) ×ˢ Finset.range (2 ^ j)).card := by
    apply Finset.card_le_card_of_injOn (fun X => (X / 2 ^ j, X % 2 ^ j))
    · intro X hX
      have hX' : X ∈ Lift n j := hX
      unfold Lift at hX'
      rw [Finset.mem_filter] at hX'
      show (X / 2 ^ j, X % 2 ^ j) ∈ Core (n - 2 * j) ×ˢ Finset.range (2 ^ j)
      rw [Finset.mem_product, Finset.mem_range]
      exact ⟨hX'.2, Nat.mod_lt _ (by positivity)⟩
    · intro X _ Y _ h
      simp only [Prod.mk.injEq] at h
      rw [← Nat.div_add_mod X (2 ^ j), ← Nat.div_add_mod Y (2 ^ j), h.1, h.2]
  rw [Finset.card_product, Finset.card_range] at h
  rw [mul_comm]
  exact h

/-- **Leading zeros.**  A member of `TopJ n` is below `2^(n/2)`, or has `j` leading zeros with
`2j < n` and `X / 2^j` in the core at level `n - 2j`. -/
theorem topJ_subset (n : ℕ) :
    TopJ n ⊆ Finset.range (2 ^ (n / 2)) ∪ (Finset.range ((n + 1) / 2)).biUnion (Lift n) := by
  intro X hX
  rw [mem_TopJ] at hX
  obtain ⟨hlt, hfree, hsq⟩ := hX
  rw [Finset.mem_union, Finset.mem_range, Finset.mem_biUnion]
  by_cases h0 : X < 2 ^ (n / 2)
  · exact Or.inl h0
  right
  have hXne : X ≠ 0 := by
    rintro rfl
    exact h0 (by positivity)
  obtain ⟨k, hk⟩ : ∃ k, k = Nat.log 2 X := ⟨_, rfl⟩
  have hk1 : 2 ^ k ≤ X := by rw [hk]; exact Nat.pow_log_le_self 2 hXne
  have hk2 : X < 2 ^ (k + 1) := by rw [hk]; exact Nat.lt_pow_succ_log_self (by norm_num) X
  have hkn : k < n := by
    by_contra hc
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (not_lt.1 hc)
    omega
  have hkn2 : n / 2 ≤ k := by
    by_contra hc
    have : k + 1 ≤ n / 2 := by omega
    exact h0 (lt_of_lt_of_le hk2 (Nat.pow_le_pow_right (by norm_num) this))
  obtain ⟨j, hj⟩ : ∃ j, n = k + 1 + j := ⟨n - (k + 1), by omega⟩
  have hjk : j ≤ k := by omega
  refine ⟨j, Finset.mem_range.2 (by omega), ?_⟩
  obtain ⟨t, ht⟩ : ∃ t, k + 1 = t + j := ⟨k + 1 - j, by omega⟩
  have hn : n = t + 2 * j := by omega
  have hnt : n - 2 * j = t := by omega
  unfold Lift
  rw [Finset.mem_filter, Finset.mem_range, hnt, mem_Core]
  have hj0 : 0 < 2 ^ j := by positivity
  have hX'lt : X / 2 ^ j < 2 ^ t := by
    rw [Nat.div_lt_iff_lt_mul hj0, ← pow_add, ← ht]
    exact hk2
  have hX'ge : 2 ^ (t - 1) ≤ X / 2 ^ j := by
    rw [Nat.le_div_iff_mul_le hj0, ← pow_add]
    have : t - 1 + j = k := by omega
    rw [this]
    exact hk1
  obtain ⟨d, hd, hdeq⟩ := sq_shift t j (X / 2 ^ j) (X % 2 ^ j) hX'lt (Nat.mod_lt _ hj0)
  rw [Nat.div_add_mod, ← hn] at hdeq
  refine ⟨hlt, hX'lt, hX'ge, hfree.div j, ?_⟩
  rw [hdeq] at hsq
  rcases hsq with h | h | h
  · exact ⟨d, Finset.mem_range.2 (by omega), h⟩
  · exact ⟨d + 1, Finset.mem_range.2 (by omega), by rw [← add_assoc]; exact h⟩
  · exact ⟨d + 2, Finset.mem_range.2 (by omega), by rw [← add_assoc]; exact h⟩

/-! ## The core is the strata -/

/-- **Strata.**  For `m = k + 3 ≥ 8` a member of the core is `2^(m-1)` or `2^(m-1) + μ` with
`μ ∈ St (m - 1 - s) s e` for some `3 ≤ s < m` and `e ≤ 4`. -/
theorem core_subset (k : ℕ) (hk : 5 ≤ k) :
    Core (k + 3) ⊆ {2 ^ (k + 2)} ∪ (Finset.range 5).biUnion fun e =>
      ((Finset.range (k + 3)).filter fun s => 3 ≤ s).biUnion fun s =>
        (St (k + 2 - s) s e).image fun μ => 2 ^ (k + 2) + μ := by
  intro X hX
  rw [mem_Core] at hX
  obtain ⟨hlt, hge, hfree, e, he, hsq⟩ := hX
  rw [Finset.mem_range] at he
  have e1 : k + 3 - 1 = k + 2 := by omega
  rw [e1] at hge
  have hP32 : 32 ≤ 2 ^ k :=
    calc 32 = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have p1 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  have p2 : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
  have p3 : 2 ^ (k + 3) = 8 * 2 ^ k := by ring
  have p4 : 2 ^ (k + 3 + 1) = 16 * 2 ^ k := by ring
  obtain ⟨μ, hμ⟩ : ∃ μ, X = 2 ^ (k + 2) + μ := ⟨X - 2 ^ (k + 2), by omega⟩
  have h3X := three_mul_lt_of_free (k + 3) X hfree hlt
  have h3μ : 3 * μ < 4 * 2 ^ k := by omega
  have hμfree : Free μ := by
    have := hfree.mod (k + 2)
    rwa [hμ, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at this
  have hts := TopRow.top_split (k + 3) μ (by omega)
  rw [e1, show k + 3 - 2 = k + 1 by omega, ← hμ] at hts
  rw [hts] at hsq
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = μ * μ / 2 ^ (k + 3) := ⟨_, rfl⟩
  rw [← hQ] at hsq
  have h9Q : 9 * Q < 2 * 2 ^ k := by
    have hQle : Q * (8 * 2 ^ k) ≤ μ * μ := by
      rw [hQ, p3]
      exact Nat.div_mul_le_self _ _
    have hμμ : (3 * μ) * (3 * μ) < (4 * 2 ^ k) * (4 * 2 ^ k) := Nat.mul_self_lt_mul_self h3μ
    have : 9 * Q * (8 * 2 ^ k) < 2 * 2 ^ k * (8 * 2 ^ k) := by nlinarith [hQle, hμμ]
    exact Nat.lt_of_mul_lt_mul_right this
  have hV : μ + Q + e < 2 ^ (k + 1) := by omega
  have hμ8 : μ < 2 ^ k := by
    by_contra hc
    have hb := hsq.not_bits k
    have d1 : (2 ^ (k + 1) + μ + Q + e) / 2 ^ k = 3 := Nat.div_eq_of_lt_le (by omega) (by omega)
    have d2 : (2 ^ (k + 1) + μ + Q + e) / 2 ^ (k + 1) = 1 :=
      Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [d1, d2] at hb
    exact hb ⟨by norm_num, by norm_num⟩
  rw [Finset.mem_union, Finset.mem_singleton]
  by_cases hμ0 : μ = 0
  · left
    rw [hμ, hμ0, add_zero]
  right
  obtain ⟨N, hN⟩ : ∃ N, N = Nat.log 2 μ := ⟨_, rfl⟩
  have hN1 : 2 ^ N ≤ μ := by rw [hN]; exact Nat.pow_log_le_self 2 hμ0
  have hN2 : μ < 2 ^ (N + 1) := by rw [hN]; exact Nat.lt_pow_succ_log_self (by norm_num) μ
  have hNk : N < k := by
    by_contra hc
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (not_lt.1 hc)
    omega
  rw [Finset.mem_biUnion]
  refine ⟨e, Finset.mem_range.2 he, ?_⟩
  rw [Finset.mem_biUnion]
  refine ⟨k + 2 - N, ?_, ?_⟩
  · rw [Finset.mem_filter, Finset.mem_range]
    omega
  · rw [Finset.mem_image]
    refine ⟨μ, ?_, hμ.symm⟩
    have hs : k + 2 - (k + 2 - N) = N := by omega
    rw [hs, mem_St]
    refine ⟨⟨hN1, hN2⟩, hμfree, ?_⟩
    have hn : N + 1 + (k + 2 - N) = k + 3 := by omega
    rw [hn]
    unfold Wout
    rw [← hQ]
    have hmod := hsq.mod (k + 1)
    have hEq : (2 ^ (k + 1) + μ + Q + e) % 2 ^ (k + 1) = μ + Q + e := by
      rw [show 2 ^ (k + 1) + μ + Q + e = 2 ^ (k + 1) + (μ + Q + e) by ring, Nat.add_mod_left,
        Nat.mod_eq_of_lt hV]
    rwa [hEq] at hmod

/-- The core count from the stratum counts. -/
theorem core_card_le (C : ℕ)
    (h : ∀ N s e, 3 ≤ s → e ≤ 4 → 4 ^ s * 5 ^ N * (St N s e).card ≤ C * 5 ^ s * 8 ^ N) (m : ℕ) :
    5 ^ m * (Core m).card ≤ (10 ^ 8 + 23 * C + 1) * 8 ^ m := by
  rcases Nat.lt_or_ge m 8 with hm | hm
  · have h8 : 1 ≤ 8 ^ m := Nat.one_le_pow _ _ (by norm_num)
    calc 5 ^ m * (Core m).card ≤ 5 ^ m * 2 ^ m := Nat.mul_le_mul_left _ (Core_card_le_pow m)
      _ = 10 ^ m := by rw [← mul_pow]; norm_num
      _ ≤ 10 ^ 8 := Nat.pow_le_pow_right (by norm_num) hm.le
      _ ≤ (10 ^ 8 + 23 * C + 1) * 1 := by omega
      _ ≤ (10 ^ 8 + 23 * C + 1) * 8 ^ m := Nat.mul_le_mul_left _ h8
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
    have hsub := core_subset k (by omega)
    have hE : ∀ e ∈ Finset.range 5,
        7 * (5 ^ (k + 2) * ∑ s ∈ (Finset.range (k + 3)).filter (fun s => 3 ≤ s),
          (St (k + 2 - s) s e).card) ≤ 32 * (C * 8 ^ (k + 2)) := by
      intro e he
      rw [Finset.mem_range] at he
      rw [Finset.sum_filter, Finset.mul_sum]
      refine geom_sum_le' 25 7 32 (by norm_num) (by norm_num) (C * 8 ^ (k + 2)) (k + 3)
        (fun s => 5 ^ (k + 2) * if 3 ≤ s then (St (k + 2 - s) s e).card else 0) ?_
      intro s hs
      split_ifs with h3
      · obtain ⟨N, hN⟩ : ∃ N, k + 2 = N + s := ⟨k + 2 - s, by omega⟩
        rw [hN, Nat.add_sub_cancel, pow_add, pow_add]
        have := h N s e h3 (by omega)
        calc 5 ^ N * 5 ^ s * (St N s e).card * 32 ^ s
            = (4 ^ s * 5 ^ N * (St N s e).card) * (5 ^ s * 8 ^ s) := by
              rw [show (32 : ℕ) = 4 * 8 by norm_num, mul_pow]; ring
          _ ≤ (C * 5 ^ s * 8 ^ N) * (5 ^ s * 8 ^ s) := Nat.mul_le_mul_right _ this
          _ = C * (8 ^ N * 8 ^ s) * 25 ^ s := by
              rw [show (25 : ℕ) = 5 * 5 by norm_num, mul_pow]; ring
      · simp
    have hcard : (Core (k + 3)).card ≤ 1 + ∑ e ∈ Finset.range 5,
        ∑ s ∈ (Finset.range (k + 3)).filter (fun s => 3 ≤ s), (St (k + 2 - s) s e).card := by
      refine (Finset.card_le_card hsub).trans ?_
      refine (Finset.card_union_le _ _).trans ?_
      rw [Finset.card_singleton]
      refine Nat.add_le_add_left ?_ 1
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun e _ => ?_)
      exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun s _ => Finset.card_image_le)
    have hsum : 7 * (5 ^ (k + 2) * ∑ e ∈ Finset.range 5,
        ∑ s ∈ (Finset.range (k + 3)).filter (fun s => 3 ≤ s), (St (k + 2 - s) s e).card)
        ≤ 5 * (32 * (C * 8 ^ (k + 2))) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      calc _ ≤ ∑ _e ∈ Finset.range 5, 32 * (C * 8 ^ (k + 2)) := Finset.sum_le_sum hE
        _ = 5 * (32 * (C * 8 ^ (k + 2))) := by
            rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    obtain ⟨S, hS⟩ : ∃ S, S = ∑ e ∈ Finset.range 5,
        ∑ s ∈ (Finset.range (k + 3)).filter (fun s => 3 ≤ s), (St (k + 2 - s) s e).card :=
      ⟨_, rfl⟩
    rw [← hS] at hcard hsum
    obtain ⟨A, hA⟩ : ∃ A, A = 5 ^ (k + 2) := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B, B = 8 ^ (k + 2) := ⟨_, rfl⟩
    have hAB : A ≤ B := by rw [hA, hB]; exact Nat.pow_le_pow_left (by norm_num) _
    rw [← hA, ← hB] at hsum
    have hc := Nat.mul_le_mul_left A hcard
    rw [show (5 : ℕ) ^ (k + 3) = 5 ^ (k + 2) * 5 from pow_succ _ _,
      show (8 : ℕ) ^ (k + 3) = 8 ^ (k + 2) * 8 from pow_succ _ _, ← hA, ← hB]
    nlinarith [hc, hsum, hAB, Nat.zero_le (C * B)]

/-! ## Assembly -/

/-- **From the strata to `TopJ`.**  If every stratum `St N s e` (`s ≥ 3`, `e ≤ 4`) has at most
`C (5/4)^s (8/5)^N` members, then `#TopJ n = O((8/5)^n)`. -/
@[blueprint (title := "Stratum bounds C (5/4)^s (8/5)^N give the top-half joint rate 8/5")]
theorem topJ_card_le_of_strata
    (h : ∃ C : ℕ, ∀ N s e, 3 ≤ s → e ≤ 4 →
      4 ^ s * 5 ^ N * (St N s e).card ≤ C * 5 ^ s * 8 ^ N) :
    ∃ C : ℕ, ∀ n, 5 ^ n * (TopJ n).card ≤ C * 8 ^ n := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨C₁, hC₁⟩ : ∃ C₁, C₁ = 10 ^ 8 + 23 * C + 1 := ⟨_, rfl⟩
  have hcore : ∀ m, 5 ^ m * (Core m).card ≤ C₁ * 8 ^ m := by
    intro m
    rw [hC₁]
    exact core_card_le C hC m
  refine ⟨1 + 5 * C₁, fun n => ?_⟩
  have hcard : (TopJ n).card ≤ 2 ^ (n / 2) +
      ∑ j ∈ Finset.range ((n + 1) / 2), 2 ^ j * (Core (n - 2 * j)).card := by
    refine (Finset.card_le_card (topJ_subset n)).trans ?_
    refine (Finset.card_union_le _ _).trans ?_
    rw [Finset.card_range]
    refine Nat.add_le_add_left ?_ _
    exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => Lift_card_le n j)
  have hgeo : 14 * ∑ j ∈ Finset.range ((n + 1) / 2),
      5 ^ n * (2 ^ j * (Core (n - 2 * j)).card) ≤ 64 * (C₁ * 8 ^ n) := by
    refine geom_sum_le' 50 14 64 (by norm_num) (by norm_num) (C₁ * 8 ^ n) ((n + 1) / 2)
      (fun j => 5 ^ n * (2 ^ j * (Core (n - 2 * j)).card)) ?_
    intro j hj
    obtain ⟨t, ht⟩ : ∃ t, n = t + 2 * j := ⟨n - 2 * j, by omega⟩
    have htj : n - 2 * j = t := by omega
    rw [htj, ht, pow_add, pow_add, pow_mul, pow_mul]
    have := hcore t
    calc 5 ^ t * (5 ^ 2) ^ j * (2 ^ j * (Core t).card) * 64 ^ j
        = (5 ^ t * (Core t).card) * (50 ^ j * 64 ^ j) := by
          rw [show (50 : ℕ) = 5 ^ 2 * 2 by norm_num, mul_pow]; ring
      _ ≤ (C₁ * 8 ^ t) * (50 ^ j * 64 ^ j) := Nat.mul_le_mul_right _ this
      _ = C₁ * (8 ^ t * (8 ^ 2) ^ j) * 50 ^ j := by
          rw [show (64 : ℕ) = 8 ^ 2 by norm_num]; ring
  have hsmall := pow_half_le n
  calc 5 ^ n * (TopJ n).card
      ≤ 5 ^ n * (2 ^ (n / 2) +
          ∑ j ∈ Finset.range ((n + 1) / 2), 2 ^ j * (Core (n - 2 * j)).card) :=
        Nat.mul_le_mul_left _ hcard
    _ = 5 ^ n * 2 ^ (n / 2) + ∑ j ∈ Finset.range ((n + 1) / 2),
          5 ^ n * (2 ^ j * (Core (n - 2 * j)).card) := by rw [mul_add, Finset.mul_sum]
    _ ≤ 8 ^ n + 5 * (C₁ * 8 ^ n) := Nat.add_le_add hsmall (by omega)
    _ = (1 + 5 * C₁) * 8 ^ n := by ring

end NormalNumbers.BorelClass.TopQueue
