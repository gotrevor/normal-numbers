/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.ExpPrefix
import NormalNumbers.SqrtTwoRoutes.ExpCRT
import NormalNumbers.PadicValNatBridge

/-!
# Dyadic roots of `e`: prefix frequencies for **every** large `L`

Read `../../../MAZE.md` (row "Dyadic roots of e: prefix frequencies").

The CRT route.  `ExpPrefix` needs `L` even because only then is every Taylor
numerator a `3`-adic unit.  For any `L`, read block `j` at whichever prime `q` of a fixed set `S`
of odd primes does not divide `numer (2^L) j` (`block_freq_q`, through the `q`-adic grid
`ExpPrime.grid_q`); by `ExpCRT.bad_count_le` the blocks with no such prime are at most a
`2^-|S|` fraction, uniformly in `L`.
-/

namespace NormalNumbers.SqrtTwoRoutes.ExpPrefixAll

open Finset NormalNumbers.SqrtTwoRoutes.ExpGridFreq NormalNumbers.SqrtTwoRoutes.ExpCutoff
open NormalNumbers.SqrtTwoRoutes.ExpPrime NormalNumbers.SqrtTwoRoutes.ExpPrefix

/-- The odd part of `j!` seen from an odd prime `q`: `F j = q^(v_q j!) m_q`. -/
theorem F_eq_q (q j : ℕ) (hq2 : q ≠ 2) : F j = q ^ aq q j * mq q j := by
  have h1 := fact_eq_F j
  have h2 : j.factorial = 2 ^ (Qq q j).factorization 2 * (q ^ aq q j * mq q j) := by
    have := Qq_eq q j
    rw [fact_eq_q q j]; nth_rewrite 1 [this]; ring
  have hs : (Qq q j).factorization 2 = s j := by
    rw [s, Q, Qq, Nat.factorization_ordCompl, Nat.factorization_ordCompl,
      Finsupp.erase_ne (show (2 : ℕ) ≠ q from Ne.symm hq2),
      Finsupp.erase_ne (show (2 : ℕ) ≠ 3 by norm_num)]
  rw [hs] at h2
  exact Nat.eq_of_mul_eq_mul_left (by positivity) (h1.symm.trans h2)

open Classical in
/-- `grid_block` at cutoff `j`, read at the odd prime `q`. -/
theorem cutoff_block_q (w : List ℕ) (hw : ∀ d ∈ w, d < 2) (q j h L K : ℕ) (hq : q.Prime)
    (hq2 : q ≠ 2) (hqj : q ≤ j + 1) (hjq : j ≤ q ^ h) (hb : c0 q + h ≤ aq q j)
    (hP : Nat.Coprime (numer (2 ^ L) j) q)
    (hK : 2 * q ^ (aq q j - (c0 q + h)) * 2 ^ (s j + K * (nq q j h * q ^ (aq q j - (c0 q + h))))
      ≤ 2 ^ L) :
    K * (nq q j h * q ^ (aq q j - (c0 q + h))) ≤ 2 ^ w.length *
        (((range (K * (nq q j h * q ^ (aq q j - (c0 q + h))))).filter fun v =>
          OccursAt 2 (Real.exp (1 / 2 ^ L)) w (j * L + s j + v)).card + 3 * (K * nq q j h))
      ∧
    2 ^ w.length * ((range (K * (nq q j h * q ^ (aq q j - (c0 q + h))))).filter fun v =>
          OccursAt 2 (Real.exp (1 / 2 ^ L)) w (j * L + s j + v)).card
      ≤ K * nq q j h * (q ^ (aq q j - (c0 q + h)) + 4 * 2 ^ w.length) := by
  set G := q ^ (aq q j - (c0 q + h))
  set E := nq q j h
  set d := q ^ (c0 q + h) * mq q j
  set P := numer (2 ^ L) j
  have hG : 0 < G := pow_pos hq.pos _
  have hd : 0 < d := Nat.pos_of_ne_zero (mul_ne_zero (pow_ne_zero _ hq.ne_zero) (mq_ne q j))
  have hFGd : F j = G * d := by
    rw [F_eq_q q j hq2, show d = q ^ (c0 q + h) * mq q j from rfl, ← mul_assoc, ← pow_add,
      Nat.sub_add_cancel hb]
  refine grid_block (Real.exp (1 / 2 ^ L)) (j * L + s j) E G d P (K * (E * G)) hG hd ?_ ?_ w hw
    K le_rfl
  · intro u i hi
    have hPu : Nat.Coprime (2 ^ u * P) q :=
      Nat.Coprime.mul_left (Nat.Coprime.pow_left _
        ((Nat.coprime_primes Nat.prime_two hq).2 (Ne.symm hq2))) hP
    obtain ⟨t, ht, hres⟩ := grid_q q j h hq hq2 hqj hjq hb (2 ^ u * P) hPu i hi
    refine ⟨t, ht, ?_⟩
    have e : 2 ^ (u + E * t) * P = (2 ^ nq q j h) ^ t * (2 ^ u * P) := by
      rw [← pow_mul, pow_add]; ring
    have hFq : q ^ aq q j * mq q j = G * d := by rw [← F_eq_q q j hq2, hFGd]
    rw [e, ← hFq, hres]
  · intro v hv
    obtain ⟨err, he0, he1, hsh⟩ := shadow j L v
    refine ⟨err, he0, ?_, ?_⟩
    · have hGR : (0 : ℝ) < G := by exact_mod_cast hG
      have h1 : (2 : ℝ) * G * 2 ^ (s j + v) ≤ 2 ^ L := by
        have : 2 * G * 2 ^ (s j + v) ≤ 2 ^ L :=
          le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))) hK
        exact_mod_cast this
      calc err ≤ 2 * 2 ^ (s j + v) / 2 ^ L := he1
        _ ≤ 1 / G := by rw [div_le_div_iff₀ (by positivity) hGR]; linarith
    · have hFR : ((F j : ℕ) : ℝ) = (G : ℝ) * d := by exact_mod_cast hFGd
      rw [hsh, hFR]

/-- The boundary loss in block `j` read at `q`. -/
def blockCq (q j h : ℕ) : ℕ :=
  s j + q * (aq q j - (c0 q + h)) + 1 + nq q j h * q ^ (aq q j - (c0 q + h))

open Classical in
theorem block_freq_q (w : List ℕ) (hw : ∀ d ∈ w, d < 2) (q j h L n₀ : ℕ) (hq : q.Prime)
    (hq2 : q ≠ 2) (hqj : q ≤ j + 1) (hjq : j ≤ q ^ h) (hgood : c0 q + h + n₀ ≤ aq q j)
    (hP : Nat.Coprime (numer (2 ^ L) j) q) :
    (L : ℝ) / 2 ^ w.length - blockCq q j h - L * (4 / 3 ^ n₀)
        ≤ (((range L).filter fun v => OccursAt 2 (Real.exp (1 / 2 ^ L)) w (j * L + v)).card : ℝ)
      ∧ (((range L).filter fun v => OccursAt 2 (Real.exp (1 / 2 ^ L)) w (j * L + v)).card : ℝ)
        ≤ L / 2 ^ w.length + L * (4 / 3 ^ n₀) + blockCq q j h := by
  have hb : c0 q + h ≤ aq q j := by omega
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  set n := aq q j - (c0 q + h)
  set G := q ^ n
  set E := nq q j h
  set M := E * G
  set c := s j + q * n + 1
  have hC : blockCq q j h = c + M := rfl
  set p := 2 ^ w.length
  have hp : 0 < p := by positivity
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hG : 0 < G := by positivity
  have hGn : 3 ^ n₀ ≤ G :=
    (Nat.pow_le_pow_left hq3 n₀).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hGnR : (3 : ℝ) ^ n₀ ≤ G := by exact_mod_cast hGn
  have h3pos : (0 : ℝ) < 3 ^ n₀ := by positivity
  set occ := fun v => OccursAt 2 (Real.exp (1 / 2 ^ L)) w (j * L + v)
  set k := ((range L).filter occ).card
  have hkL : k ≤ L := by
    have := card_filter_le (range L) occ; rwa [card_range] at this
  have hε0 : (0 : ℝ) ≤ L * (4 / 3 ^ n₀) := by positivity
  have hp' : (2 : ℝ) ^ w.length = p := by simp [p]
  rw [hC, hp']; push_cast
  by_cases hLc : L < c
  · have hLC : (L : ℝ) < c + M := by
      have : L < c + M := by omega
      exact_mod_cast this
    have hkR : (k : ℝ) ≤ L := by exact_mod_cast hkL
    have hLp : (L : ℝ) / p ≤ L := div_le_self (by positivity) hp1
    have hk0 : (0 : ℝ) ≤ k := by positivity
    have hLp0 : (0 : ℝ) ≤ L / p := by positivity
    constructor <;> linarith
  push Not at hLc
  set K := (L - c) / M
  have hM : 0 < M := Nat.mul_pos (Nat.pos_of_ne_zero (nq_ne q j h hq.pos)) hG
  have hKM : K * M ≤ L - c := Nat.div_mul_le_self _ _
  have hKM' : L - c < (K + 1) * M := by
    have := Nat.lt_div_mul_add (a := L - c) hM
    change L - c < K * M + M at this
    rw [add_mul, one_mul]; exact this
  have hLlt : L < K * M + c + M := by
    have e : (K + 1) * M = K * M + M := by ring
    omega
  have hKs : 2 * G * 2 ^ (s j + K * M) ≤ 2 ^ L := by
    have hG4 : G ≤ 2 ^ (q * n) := by
      rw [pow_mul]; exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le n
    calc 2 * G * 2 ^ (s j + K * M) ≤ 2 * 2 ^ (q * n) * 2 ^ (s j + K * M) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hG4)
      _ = 2 ^ (c + K * M) := by rw [← pow_succ', ← pow_add]; congr 1; simp only [c]; ring
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨hlo, hhi⟩ := cutoff_block_q w hw q j h L K hq hq2 hqj hjq hb hP hKs
  set kw := ((range (K * M)).filter fun v =>
    OccursAt 2 (Real.exp (1 / 2 ^ L)) w (j * L + s j + v)).card
  -- split the block into shift, window and remainder
  set R := L - (s j + K * M)
  have hrange : range L = range (s j + K * M + R) := by congr 1; omega
  set A := ((range (s j)).filter occ).card
  set B := ((range R).filter fun v => occ (s j + K * M + v)).card
  have hdec : k = A + kw + B := by
    simp only [k, A, B, kw, card_filter]
    rw [hrange, sum_range_add, sum_range_add]
    congr 2
    refine sum_congr rfl fun v _ => ?_
    simp only [occ, add_assoc]
  have hA : A ≤ s j := by
    have := card_filter_le (range (s j)) occ; rwa [card_range] at this
  have hB : B ≤ R := by
    have := card_filter_le (range R) (fun v => occ (s j + K * M + v)); rwa [card_range] at this
  -- real arithmetic
  have hMR : (M : ℝ) = E * G := by push_cast [M]; ring
  have hloR : ((K : ℝ) * M) ≤ p * (kw + 3 * (K * E)) := by
    rw [hMR]; exact_mod_cast hlo
  have hhiR : (p : ℝ) * kw ≤ K * E * (G + 4 * p) := by exact_mod_cast hhi
  have hdecR : (k : ℝ) = A + kw + B := by exact_mod_cast hdec
  have hAB : (A : ℝ) + B ≤ L - K * M := by
    have : A + B ≤ L - K * M := by omega
    have h2 : K * M ≤ L := by omega
    have : ((A + B : ℕ) : ℝ) ≤ ((L - K * M : ℕ) : ℝ) := by exact_mod_cast this
    push_cast [Nat.cast_sub h2] at this; exact this
  have hA0 : (0 : ℝ) ≤ A := by positivity
  have hB0 : (0 : ℝ) ≤ B := by positivity
  have hKML : (K : ℝ) * M ≤ L := by
    have : K * M ≤ L := by omega
    exact_mod_cast this
  have hLlt' : (L : ℝ) < K * M + c + M := by exact_mod_cast hLlt
  have hKE0 : (0 : ℝ) ≤ K * E := by positivity
  have hGq : (1 : ℝ) ≤ G / 3 ^ n₀ := by rw [le_div_iff₀ h3pos]; linarith
  have hε : (K : ℝ) * M * (4 / 3 ^ n₀) = 4 * (K * E) * (G / 3 ^ n₀) := by rw [hMR]; ring
  have h4KE : 4 * ((K : ℝ) * E) ≤ K * M * (4 / 3 ^ n₀) := by
    rw [hε]
    have := mul_le_mul_of_nonneg_left hGq (show (0 : ℝ) ≤ 4 * (K * E) by positivity)
    linarith
  have hεL : (K : ℝ) * M * (4 / 3 ^ n₀) ≤ L * (4 / 3 ^ n₀) :=
    mul_le_mul_of_nonneg_right hKML (by positivity)
  have hwlo : (K : ℝ) * M / p ≤ kw + 3 * (K * E) := by rw [div_le_iff₀ hpR]; linarith
  have hwhi : (kw : ℝ) ≤ K * M / p + 4 * (K * E) := by
    have h1 : ((kw : ℝ) - 4 * (K * E)) * p ≤ K * M := by rw [hMR]; linarith [hhiR]
    have := (le_div_iff₀ hpR).2 h1; linarith
  have hX : (L : ℝ) / p - (c + M) ≤ K * M / p := by
    have h1 : ((L : ℝ) - (c + M)) / p ≤ K * M / p :=
      div_le_div_of_nonneg_right (by linarith) hpR.le
    have h2 : ((c : ℝ) + M) / p ≤ c + M := div_le_self (by positivity) hp1
    rw [sub_div] at h1; linarith
  have hY : (K : ℝ) * M / p ≤ L / p := div_le_div_of_nonneg_right hKML hpR.le
  rw [hdecR]
  constructor <;> linarith


/-! ## Averaging over the blocks, every `L` -/

/-- Legendre's first term at `q`: `v_q (j!) ≥ ⌊j/q⌋`. -/
theorem aq_ge (q j : ℕ) (hq : q.Prime) : j / q ≤ aq q j := by
  have : Fact q.Prime := ⟨hq⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  rw [aq, factorization_def_padic _ hq,
    padicValNat_factorial (b := j + 1) (by have := Nat.log_le_self q j; omega)]
  calc j / q = j / q ^ 1 := by rw [pow_one]
    _ ≤ ∑ i ∈ Ico 1 (j + 1), j / q ^ i :=
        single_le_sum (f := fun i => j / q ^ i) (fun _ _ => Nat.zero_le _)
          (mem_Ico.2 ⟨le_rfl, by omega⟩)

/-- Finitely many odd primes, as many as wanted. -/
theorem exists_odd_primes (r : ℕ) : ∃ S : Finset ℕ, S.card = r ∧ ∀ q ∈ S, q.Prime ∧ q ≠ 2 := by
  have hinf : {q : ℕ | q.Prime ∧ q ≠ 2}.Infinite := by
    have : {q : ℕ | q.Prime ∧ q ≠ 2} = {q : ℕ | q.Prime} \ {2} := by
      ext q; simp
    rw [this]; exact Nat.infinite_setOfPred_prime.sdiff (Set.finite_singleton 2)
  obtain ⟨S, hS, hc⟩ := hinf.exists_subset_card_eq r
  exact ⟨S, hc, fun q hq => hS hq⟩

open Classical in
/-- **POSITIVE (prefix frequencies in the dyadic roots of `e`, EVERY large `L`, family statement,
uniform in the word).**  For every `ε > 0` there are `J ≥ 1` and `L₀`, depending only on `ε`, such
that for every binary word `w` and **every** `L ≥ L₀`, the number of starts `n < J L` at which `w`
occurs in `exp (2^-L)` is within `ε J L` of `J L / 2^|w|`.  The prefix length `J L` is tied to
`L`: not normality of any fixed number, and nothing for `e` itself. -/
theorem exp_prefix_freq_all (ε : ℝ) (hε : 0 < ε) :
    ∃ J : ℕ, 0 < J ∧ ∃ L₀ : ℕ, ∀ w : List ℕ, (∀ d ∈ w, d < 2) → ∀ L : ℕ, L₀ ≤ L →
      (1 / 2 ^ w.length - ε) * (J * L : ℕ) ≤ (((range (J * L)).filter fun n =>
          OccursAt 2 (Real.exp (1 / 2 ^ L)) w n).card : ℝ) ∧
      (((range (J * L)).filter fun n => OccursAt 2 (Real.exp (1 / 2 ^ L)) w n).card : ℝ)
        ≤ (1 / 2 ^ w.length + ε) * (J * L : ℕ) := by
  -- accuracy of a good block, and the number of primes
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (16 / ε)
  have h3n : (n₀ : ℝ) < 3 ^ n₀ := by exact_mod_cast Nat.lt_pow_self (by norm_num : 1 < 3)
  have h2n : (n₀ : ℝ) < 2 ^ n₀ := by exact_mod_cast Nat.lt_pow_self (by norm_num : 1 < 2)
  have hε' : (4 : ℝ) / 3 ^ n₀ ≤ ε / 4 := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hε] at hn₀
    nlinarith
  obtain ⟨S, hScard, hS⟩ := exists_odd_primes n₀
  have hSp : ∀ q ∈ S, q.Prime := fun q h => (hS q h).1
  set M := ∏ q ∈ S, q
  -- the number of blocks `J = 4^k`, common exponent `h = 2k + 1`
  set A := ∑ q ∈ S, q * (c0 q + 2 + n₀)
  set B := 2 * ∑ q ∈ S, q
  obtain ⟨N, hN⟩ := exists_nat_gt (8 * (A + B + 1 : ℝ) / ε)
  set k := max (max N M) 1
  set h := 2 * k + 1
  set J := 4 ^ k
  have hJ : 0 < J := by positivity
  have hJ2 : J = 2 ^ (2 * k) := by simp only [J, pow_mul]; norm_num
  have hk1 : 1 ≤ k := le_max_right _ _
  have hkN : N ≤ k := le_trans (le_max_left _ _) (le_max_left _ _)
  have hkM : M ≤ k := le_trans (le_max_right _ _) (le_max_left _ _)
  have h4k : k * 2 ^ k ≤ J := by
    have h1 : k < 2 ^ k := Nat.lt_pow_self (by norm_num)
    have : J = 2 ^ k * 2 ^ k := by rw [hJ2, two_mul, pow_add]
    rw [this]; exact Nat.mul_le_mul_right _ h1.le
  have hMJ : M ≤ J := by
    have : k < J := lt_of_lt_of_le (Nat.lt_pow_self (by norm_num : 1 < 2))
      (Nat.pow_le_pow_left (by norm_num : 2 ≤ 4) k)
    omega
  set j₁ := ∑ q ∈ S, q * (c0 q + h + n₀ + 1)
  have hj₁ : j₁ = A + B * k := by
    simp only [j₁, A, B, h]
    rw [mul_sum, sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun q _ => by ring
  have hj₁R : (j₁ : ℝ) ≤ J * (ε / 8) := by
    have hk : (A : ℝ) + B * k ≤ (A + B + 1) * k := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      nlinarith
    have h2k : (N : ℝ) < 2 ^ k := by
      exact_mod_cast lt_of_le_of_lt hkN (Nat.lt_pow_self (by norm_num))
    rw [div_lt_iff₀ hε] at hN
    have hJR : (k : ℝ) * 2 ^ k ≤ J := by exact_mod_cast h4k
    have hk0 : (0 : ℝ) ≤ k := by positivity
    have : (8 * (A + B + 1 : ℝ)) * k ≤ ε * 2 ^ k * k := by
      have : 8 * (A + B + 1 : ℝ) ≤ ε * 2 ^ k := by nlinarith
      exact mul_le_mul_of_nonneg_right this hk0
    have hj : (j₁ : ℝ) = A + B * k := by exact_mod_cast hj₁
    nlinarith
  -- the boundary losses
  set Ctot := ∑ j ∈ range J, ∑ q ∈ S, blockCq q j h
  obtain ⟨L₀, hL₀⟩ := exists_nat_gt (4 * Ctot / ε)
  refine ⟨J, hJ, L₀, fun w hw L hL => ?_⟩
  have hCtot : (Ctot : ℝ) ≤ L * (ε / 4) := by
    have : (4 * Ctot : ℝ) / ε < L := lt_of_lt_of_le hL₀ (by exact_mod_cast hL)
    rw [div_lt_iff₀ hε] at this; linarith
  set p := 2 ^ w.length
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (show 0 < p by positivity)
  have hp' : (2 : ℝ) ^ w.length = p := by simp [p]
  set cnt := fun j => ((range L).filter fun v =>
    OccursAt 2 (Real.exp (1 / 2 ^ L)) w (j * L + v)).card
  have htot : ((range (J * L)).filter fun n => OccursAt 2 (Real.exp (1 / 2 ^ L)) w n).card
      = ∑ j ∈ range J, cnt j := by
    rw [card_filter, ExpDyadic.sum_range_mul_blocks]
    refine sum_congr rfl fun j _ => ?_
    simp only [cnt, card_filter]
  set gd := fun j => j₁ ≤ j ∧ ∃ q ∈ S, numer (2 ^ L) j % q ≠ 0
  set good := (range J).filter gd
  set bad := (range J).filter fun j => ¬ gd j
  -- few bad blocks
  have hbad : (bad.card : ℝ) ≤ J * (ε / 4) := by
    set crt := (range J).filter fun j => ∀ q ∈ S, numer (2 ^ L) j % q = 0
    have hsub : bad ⊆ range j₁ ∪ crt := by
      intro j hj
      obtain ⟨hjJ, hng⟩ := mem_filter.1 hj
      simp only [gd, not_and, not_exists, not_not] at hng
      by_cases h1 : j₁ ≤ j
      · exact mem_union_right _ (mem_filter.2 ⟨hjJ, fun q hq => hng h1 q hq⟩)
      · exact mem_union_left _ (mem_range.2 (by omega))
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_range] at h1
    have h2 := ExpCRT.bad_count_le S hSp (2 ^ L) J
    rw [hScard] at h2
    have h1R : (bad.card : ℝ) ≤ j₁ + crt.card := by exact_mod_cast h1
    have h2R : (2 : ℝ) ^ n₀ * crt.card ≤ J + M := by exact_mod_cast h2
    have hMJR : (M : ℝ) ≤ J := by exact_mod_cast hMJ
    have hcrt : (crt.card : ℝ) ≤ J * (ε / 8) := by
      rw [div_lt_iff₀ hε] at hn₀
      have h0 : (0 : ℝ) ≤ crt.card := by positivity
      have h16 : (16 : ℝ) ≤ ε * 2 ^ n₀ := by
        have := mul_lt_mul_of_pos_right h2n hε; linarith
      have h3 : (16 : ℝ) * crt.card ≤ ε * 2 ^ n₀ * crt.card := mul_le_mul_of_nonneg_right h16 h0
      have h4 : ε * (2 ^ n₀ * crt.card) ≤ ε * (J + M) := mul_le_mul_of_nonneg_left h2R hε.le
      have h5 : ε * ((J : ℝ) + M) ≤ ε * (2 * J) := mul_le_mul_of_nonneg_left (by linarith) hε.le
      have e : ε * 2 ^ n₀ * (crt.card : ℝ) = ε * (2 ^ n₀ * crt.card) := by ring
      nlinarith
    linarith
  have hgb : good.card + bad.card = J := by
    have := card_filter_add_card_filter_not (s := range J) gd
    rw [card_range] at this; exact this
  have hsplit : (∑ j ∈ range J, (cnt j : ℝ)) = ∑ j ∈ good, (cnt j : ℝ) + ∑ j ∈ bad, (cnt j : ℝ) :=
    (sum_filter_add_sum_filter_not _ _ _).symm
  -- per-block bounds, each good block read at some prime of `S`
  set C := fun j => ∑ q ∈ S, blockCq q j h
  have hblk : ∀ j ∈ good, (L : ℝ) / p - C j - L * (4 / 3 ^ n₀) ≤ cnt j ∧
      (cnt j : ℝ) ≤ L / p + L * (4 / 3 ^ n₀) + C j := by
    intro j hj
    obtain ⟨hjr, hj1, q, hqS, hqn⟩ := mem_filter.1 hj
    have hjJ := mem_range.1 hjr
    obtain ⟨hq, hq2⟩ := hS q hqS
    have hqj1 : q * (c0 q + h + n₀ + 1) ≤ j :=
      le_trans (single_le_sum (f := fun q => q * (c0 q + h + n₀ + 1))
        (fun _ _ => Nat.zero_le _) hqS) hj1
    have hqj : q ≤ j + 1 := by
      have : q ≤ q * (c0 q + h + n₀ + 1) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    have hjq : j ≤ q ^ h := by
      have : J ≤ q ^ h := by
        rw [hJ2]
        exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega))
          (Nat.pow_le_pow_left hq.two_le h)
      omega
    have hgood : c0 q + h + n₀ ≤ aq q j := by
      have h1 := aq_ge q j hq
      have h2 : c0 q + h + n₀ + 1 ≤ j / q :=
        (Nat.le_div_iff_mul_le hq.pos).2 (by rw [mul_comm]; exact hqj1)
      omega
    have hP : Nat.Coprime (numer (2 ^ L) j) q :=
      (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hq).2 fun hd =>
        hqn (Nat.mod_eq_zero_of_dvd hd)))
    have hCq : (blockCq q j h : ℝ) ≤ C j := by
      have : blockCq q j h ≤ C j :=
        single_le_sum (f := fun q => blockCq q j h) (fun _ _ => Nat.zero_le _) hqS
      exact_mod_cast this
    have := block_freq_q w hw q j h L n₀ hq hq2 hqj hjq hgood hP
    rw [hp'] at this
    obtain ⟨b1, b2⟩ := this
    exact ⟨by linarith, by linarith⟩
  have hbad1 : ∀ j ∈ bad, (0 : ℝ) ≤ cnt j ∧ (cnt j : ℝ) ≤ L := by
    intro j _
    refine ⟨by positivity, ?_⟩
    have : cnt j ≤ L := by
      have := card_filter_le (range L) (fun v => OccursAt 2 (Real.exp (1 / 2 ^ L)) w (j * L + v))
      rwa [card_range] at this
    exact_mod_cast this
  have hCgood : (∑ j ∈ good, (C j : ℝ)) ≤ Ctot := by
    have : ∑ j ∈ good, C j ≤ Ctot :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    exact_mod_cast this
  have hgbR : (good.card : ℝ) + bad.card = J := by exact_mod_cast hgb
  have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  obtain ⟨r1, r2⟩ := avg_arith good bad (fun j => (cnt j : ℝ)) (fun j => (C j : ℝ))
    J L p (J * (ε / 4)) Ctot (4 / 3 ^ n₀) ε (fun j hj => (hblk j hj).1)
    (fun j hj => (hblk j hj).2) hbad1 hCgood hCtot hgbR hbad le_rfl hε' (by positivity)
    (by positivity) hp1 hJ1 hε
  rw [htot, hp']
  push_cast
  rw [hsplit]
  have e1 : (1 / (p : ℝ) - ε) * (J * L) = J * (L / p) - J * L * ε := by ring
  have e2 : (1 / (p : ℝ) + ε) * (J * L) = J * (L / p) + J * L * ε := by ring
  rw [e1, e2]
  exact ⟨r1, r2⟩

end NormalNumbers.SqrtTwoRoutes.ExpPrefixAll
