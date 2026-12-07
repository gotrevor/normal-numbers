/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.ExpPrefixAll
import NormalNumbers.PadicValNatBridge

/-!
# Dyadic roots of `e`: the factorial corridor for growing prefixes

Read `../../../MAZE.md` (row "Dyadic roots of e: the factorial corridor").

`exp_prefix_freq_all` fixes the number `J` of blocks from `ε`.  Here
`J` may grow with `L` along the **factorial corridor** `K_ε J! ≤ L`.

* `cycle_le` (cycle cancellation): for a good cutoff, one full cycle `E G = nq · q^(a - c₀ - h)`
  is `Q_q q^(a - c₀) ≤ j!`.  Only good cutoffs pay it, with no `q^h` penalty.
* `blockCq_le`: the boundary loss of a good block is at most `(q + 2) j + 1 + j!`.
* `exp_prefix_corridor`: for every `ε > 0` there are `J₀` and `K` such that for **every**
  `J ≥ J₀`, every `L ≥ K J!` and every binary word `w`, the count of `w` among the first `J L`
  starts of `exp (2^-L)` is within `ε J L` of `J L / 2^|w|`.
* `exp_prefix_corridor_N`: the same for every prefix length `N` with `J₀ L ≤ N` and
  `K (N / L)! ≤ L`; the incomplete last block costs at most `L ≤ N / J₀`.

Scope: family discrepancy `→ 0` as `J → ∞` inside the corridor, so `N` up to about
`L log L / log log L` digits.  Not normality of a fixed number, and nothing for `e` itself.  The
factorial budget is the cost of the full-cycle argument, not an obstruction for other methods.
-/

namespace NormalNumbers.SqrtTwoRoutes.ExpCorridor

open Finset NormalNumbers.SqrtTwoRoutes.ExpGridFreq NormalNumbers.SqrtTwoRoutes.ExpCutoff
open NormalNumbers.SqrtTwoRoutes.ExpPrime NormalNumbers.SqrtTwoRoutes.ExpPrefix
open NormalNumbers.SqrtTwoRoutes.ExpPrefixAll

theorem fact_le (p n : ℕ) (hp : p.Prime) : n.factorial.factorization p ≤ n := by
  have : Fact p.Prime := ⟨hp⟩
  rw [factorization_def_padic _ hp]; exact padicValNat_factorial_le p n

theorem s_le (j : ℕ) : s j ≤ j := by
  have : s j = j.factorial.factorization 2 := by
    rw [s, Q, Nat.factorization_ordCompl, Finsupp.erase_ne (by norm_num)]
  rw [this]; exact fact_le 2 j Nat.prime_two

/-- **Cycle cancellation.**  On a good cutoff one full cycle is at most `j!`:
`nq · q^(a - c₀ - h) = Q_q q^(a - c₀)`. -/
theorem cycle_le (q j h : ℕ) (hq : 0 < q) (hb : c0 q + h ≤ aq q j) :
    nq q j h * q ^ (aq q j - (c0 q + h)) ≤ j.factorial := by
  rw [nq, mul_assoc, ← pow_add, fact_eq_q q j, mul_comm (q ^ aq q j)]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq (by omega))

theorem blockCq_le (q j h : ℕ) (hq : q.Prime) (hb : c0 q + h ≤ aq q j) :
    blockCq q j h ≤ (q + 2) * j + 1 + j.factorial := by
  have h1 := s_le j
  have h2 : aq q j ≤ j := fact_le q j hq
  have h3 := cycle_le q j h hq.pos hb
  have h4 : q * (aq q j - (c0 q + h)) ≤ q * j := Nat.mul_le_mul_left _ (by omega)
  have e : (q + 2) * j = q * j + 2 * j := by ring
  unfold blockCq; omega

theorem sq_le_two_pow (l : ℕ) (hl : 4 ≤ l) : l ^ 2 ≤ 2 ^ l := by
  induction l, hl using Nat.le_induction with
  | base => norm_num
  | succ l hl ih =>
    calc (l + 1) ^ 2 = l ^ 2 + 2 * l + 1 := by ring
      _ ≤ 2 * l ^ 2 := by nlinarith
      _ ≤ 2 * 2 ^ l := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (l + 1) := by ring

theorem fact_big (M J : ℕ) (hJ : M + 4 ≤ J) : (M + 2) * J + 1 ≤ J.factorial := by
  obtain ⟨i, rfl⟩ : ∃ i, J = i + 1 := ⟨J - 1, by omega⟩
  rw [Nat.factorial_succ]
  have := Nat.self_le_factorial i
  nlinarith

/-- `avg_arith` with the boundary budget `Ctot ≤ J L ε / 4` (proportional to the prefix). -/
theorem avg_arith' {ι : Type*} (good bad : Finset ι) (cnt C : ι → ℝ) (J L p B₀ Ctot e ε : ℝ)
    (hlo : ∀ j ∈ good, L / p - C j - L * e ≤ cnt j)
    (hhi : ∀ j ∈ good, cnt j ≤ L / p + L * e + C j)
    (hb : ∀ j ∈ bad, 0 ≤ cnt j ∧ cnt j ≤ L)
    (hCg : ∑ j ∈ good, C j ≤ Ctot) (hCtot : Ctot ≤ J * L * (ε / 4))
    (hgb : (good.card : ℝ) + bad.card = J) (hbad : (bad.card : ℝ) ≤ B₀) (hB₀ : B₀ ≤ J * (ε / 4))
    (he : e ≤ ε / 4) (he0 : 0 ≤ e) (hL : 0 ≤ L) (hp : 1 ≤ p) :
    J * (L / p) - J * L * ε ≤ ∑ j ∈ good, cnt j + ∑ j ∈ bad, cnt j ∧
      ∑ j ∈ good, cnt j + ∑ j ∈ bad, cnt j ≤ J * (L / p) + J * L * ε := by
  have s1 := sum_le_sum hlo
  have s2 := sum_le_sum hhi
  have s3 := sum_le_sum fun j hj => (hb j hj).2
  have s4 := sum_nonneg fun j hj => (hb j hj).1
  rw [sum_sub_distrib, sum_sub_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at s1
  rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at s2
  rw [sum_const, nsmul_eq_mul] at s3
  have hg0 : (0 : ℝ) ≤ good.card := by positivity
  have hb0 : (0 : ℝ) ≤ bad.card := by positivity
  have hLp : L / p ≤ L := div_le_self hL hp
  have hLp0 : 0 ≤ L / p := div_nonneg hL (by linarith)
  have hgJ : (good.card : ℝ) ≤ J := by linarith
  have m1 : (good.card : ℝ) * (L / p) ≥ J * (L / p) - B₀ * L := by
    have h : (good.card : ℝ) ≥ J - B₀ := by linarith
    have := mul_le_mul_of_nonneg_right h hLp0
    have h2 : B₀ * (L / p) ≤ B₀ * L := by
      have hB0 : 0 ≤ B₀ := le_trans hb0 hbad
      exact mul_le_mul_of_nonneg_left hLp hB0
    nlinarith
  have m2 : (good.card : ℝ) * (L * e) ≤ J * (L * (ε / 4)) :=
    mul_le_mul hgJ (mul_le_mul_of_nonneg_left he hL) (by positivity) (by linarith)
  have m3 : (good.card : ℝ) * (L / p) ≤ J * (L / p) := mul_le_mul_of_nonneg_right hgJ hLp0
  have m4 : (bad.card : ℝ) * L ≤ J * (ε / 4) * L :=
    mul_le_mul_of_nonneg_right (le_trans hbad hB₀) hL
  have m5 : B₀ * L ≤ J * (ε / 4) * L := mul_le_mul_of_nonneg_right hB₀ hL
  constructor <;> nlinarith

open Classical in
/-- **POSITIVE (the factorial corridor for prefix frequencies in the dyadic roots of `e`, family
statement, uniform in the word).**  For every `ε > 0` there are `J₀ ≥ 1` and `K` such that for
every `J ≥ J₀`, every `L ≥ K J!` and every binary word `w`, the number of starts `n < J L` at which
`w` occurs in `exp (2^-L)` is within `ε J L` of `J L / 2^|w|`.  Not normality of a fixed number,
and nothing for `e` itself. -/
theorem exp_prefix_corridor (ε : ℝ) (hε : 0 < ε) :
    ∃ J₀ K : ℕ, 0 < J₀ ∧ ∀ J : ℕ, J₀ ≤ J → ∀ L : ℕ, K * J.factorial ≤ L →
      ∀ w : List ℕ, (∀ d ∈ w, d < 2) →
      (1 / 2 ^ w.length - ε) * (J * L : ℕ) ≤ (((range (J * L)).filter fun n =>
          OccursAt 2 (Real.exp (1 / 2 ^ L)) w n).card : ℝ) ∧
      (((range (J * L)).filter fun n => OccursAt 2 (Real.exp (1 / 2 ^ L)) w n).card : ℝ)
        ≤ (1 / 2 ^ w.length + ε) * (J * L : ℕ) := by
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
  have hM : 0 < M := prod_pos fun q h => (hSp q h).pos
  have hqM : ∀ q ∈ S, q ≤ M := fun q h => Nat.le_of_dvd hM (dvd_prod_of_mem _ h)
  set A := ∑ q ∈ S, q * (c0 q + n₀ + 1)
  set B := ∑ q ∈ S, q
  obtain ⟨N, hN⟩ := exists_nat_gt (8 * (A + B + 1 : ℝ) / ε)
  obtain ⟨K, hK⟩ := exists_nat_gt (8 / ε)
  set l₀ := max (N + 1) (M + 4)
  refine ⟨2 ^ l₀, K, by positivity, fun J hJ L hL w hw => ?_⟩
  -- the scale of `J`
  set l := Nat.log 2 J
  set h := l + 1
  have hl₀ : l₀ ≤ l := Nat.le_log_of_pow_le (by norm_num) hJ
  have hJpos : 0 < J := lt_of_lt_of_le (by positivity) hJ
  have hJl : 2 ^ l ≤ J := Nat.pow_log_le_self 2 hJpos.ne'
  have hJh : J < 2 ^ h := Nat.lt_pow_succ_log_self (by norm_num) J
  have hl4 : 4 ≤ l := le_trans (le_trans (by omega) (le_max_right _ _)) hl₀
  have hJM : M + 4 ≤ J := by
    have : l₀ < 2 ^ l₀ := Nat.lt_pow_self (by norm_num)
    have : M + 4 ≤ l₀ := le_max_right _ _
    omega
  set j₁ := ∑ q ∈ S, q * (c0 q + h + n₀ + 1)
  have hj₁ : j₁ = A + B * h := by
    simp only [j₁, A, B]
    rw [sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun q _ => by ring
  have hj₁R : (j₁ : ℝ) ≤ J * (ε / 8) := by
    have hNl : (N : ℝ) + 1 ≤ l := by
      have : N + 1 ≤ l := le_trans (le_max_left _ _) hl₀
      exact_mod_cast this
    have hsq : ((l : ℝ)) ^ 2 ≤ 2 ^ l := by exact_mod_cast sq_le_two_pow l hl4
    have hJR : (2 : ℝ) ^ l ≤ J := by exact_mod_cast hJl
    rw [div_lt_iff₀ hε] at hN
    have hj : (j₁ : ℝ) = A + B * (l + 1) := by
      rw [hj₁]; push_cast [h]; ring
    have hA0 : (0 : ℝ) ≤ A := by positivity
    have hB0 : (0 : ℝ) ≤ B := by positivity
    have hl1 : (1 : ℝ) ≤ l := by linarith
    -- `(A + B + 1)(l + 1) ≤ ε (l - 1)(l + 1) / 8 ≤ ε l^2 / 8`
    have h1 : (A : ℝ) + B * (l + 1) ≤ (A + B + 1) * (l + 1) := by nlinarith
    have h2 : 8 * ((A : ℝ) + B + 1) ≤ ε * (l - 1) := by nlinarith
    have h3 : 8 * (((A : ℝ) + B + 1) * (l + 1)) ≤ ε * (l - 1) * (l + 1) := by
      have := mul_le_mul_of_nonneg_right h2 (show (0 : ℝ) ≤ l + 1 by positivity)
      linarith
    have h4 : ε * ((l : ℝ) - 1) * (l + 1) ≤ ε * J := by
      have : ((l : ℝ) - 1) * (l + 1) ≤ J := by nlinarith
      have := mul_le_mul_of_nonneg_left this hε.le
      linarith
    rw [hj]; nlinarith
  -- block budget
  set Cmax := 2 * J.factorial
  have hCmax : (Cmax : ℝ) ≤ L * (ε / 4) := by
    have h1 : (2 : ℝ) * J.factorial * 4 ≤ K * J.factorial * ε := by
      rw [div_lt_iff₀ hε] at hK
      have hf : (0 : ℝ) < J.factorial := by exact_mod_cast Nat.factorial_pos J
      nlinarith
    have h2 : (K : ℝ) * J.factorial ≤ L := by exact_mod_cast hL
    have h3 : (K : ℝ) * J.factorial * ε ≤ L * ε := mul_le_mul_of_nonneg_right h2 hε.le
    simp only [Cmax]; push_cast; nlinarith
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
    have hMJR : (M : ℝ) ≤ J := by exact_mod_cast (show M ≤ J by omega)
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
  have hblk : ∀ j ∈ good, (L : ℝ) / p - Cmax - L * (4 / 3 ^ n₀) ≤ cnt j ∧
      (cnt j : ℝ) ≤ L / p + L * (4 / 3 ^ n₀) + Cmax := by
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
    have hjq : j ≤ q ^ h :=
      le_trans (le_trans hjJ.le hJh.le) (Nat.pow_le_pow_left hq.two_le h)
    have hgood : c0 q + h + n₀ ≤ aq q j := by
      have h1 := aq_ge q j hq
      have h2 : c0 q + h + n₀ + 1 ≤ j / q :=
        (Nat.le_div_iff_mul_le hq.pos).2 (by rw [mul_comm]; exact hqj1)
      omega
    have hP : Nat.Coprime (numer (2 ^ L) j) q :=
      (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hq).2 fun hd =>
        hqn (Nat.mod_eq_zero_of_dvd hd)))
    -- cycle cancellation: the boundary loss of a good block
    have hCq : (blockCq q j h : ℝ) ≤ Cmax := by
      have h1 := blockCq_le q j h hq (by omega)
      have h2 : (q + 2) * j + 1 ≤ (M + 2) * J + 1 := by
        have := Nat.mul_le_mul (show q + 2 ≤ M + 2 by have := hqM q hqS; omega) hjJ.le
        omega
      have h3 := fact_big M J hJM
      have h4 : j.factorial ≤ J.factorial := Nat.factorial_le hjJ.le
      have : blockCq q j h ≤ Cmax := by simp only [Cmax]; omega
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
  have hgbR : (good.card : ℝ) + bad.card = J := by exact_mod_cast hgb
  have hCg : (∑ j ∈ good, (Cmax : ℝ)) ≤ J * Cmax := by
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by linarith [show (0 : ℝ) ≤ bad.card by positivity])
      (by positivity)
  have hCtot : (J : ℝ) * Cmax ≤ J * L * (ε / 4) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hCmax (by positivity)
  obtain ⟨r1, r2⟩ := avg_arith' good bad (fun j => (cnt j : ℝ)) (fun _ => (Cmax : ℝ))
    J L p (J * (ε / 4)) (J * Cmax) (4 / 3 ^ n₀) ε (fun j hj => (hblk j hj).1)
    (fun j hj => (hblk j hj).2) hbad1 hCg hCtot hgbR hbad le_rfl hε' (by positivity)
    (by positivity) hp1
  rw [htot, hp']
  push_cast
  rw [hsplit]
  have e1 : (1 / (p : ℝ) - ε) * (J * L) = J * (L / p) - J * L * ε := by ring
  have e2 : (1 / (p : ℝ) + ε) * (J * L) = J * (L / p) + J * L * ε := by ring
  rw [e1, e2]
  exact ⟨r1, r2⟩

open Classical in
/-- **POSITIVE (every prefix length in the corridor).**  For every `ε > 0` there are `J₀ ≥ 1` and
`K ≥ 1` such that for all `L`, `N` with `J₀ L ≤ N` and `K (N / L)! ≤ L`, and every binary word
`w`, the number of starts `n < N` at which `w` occurs in `exp (2^-L)` is within `ε N` of
`N / 2^|w|`.  The incomplete last block costs at most `L ≤ N / J₀`. -/
theorem exp_prefix_corridor_N (ε : ℝ) (hε : 0 < ε) :
    ∃ J₀ K : ℕ, 0 < J₀ ∧ 0 < K ∧ ∀ L N : ℕ, J₀ * L ≤ N → K * (N / L).factorial ≤ L →
      ∀ w : List ℕ, (∀ d ∈ w, d < 2) →
      (1 / 2 ^ w.length - ε) * N ≤ (((range N).filter fun n =>
          OccursAt 2 (Real.exp (1 / 2 ^ L)) w n).card : ℝ) ∧
      (((range N).filter fun n => OccursAt 2 (Real.exp (1 / 2 ^ L)) w n).card : ℝ)
        ≤ (1 / 2 ^ w.length + ε) * N := by
  obtain ⟨J₁, K₁, hJ₁, H⟩ := exp_prefix_corridor (ε / 2) (by positivity)
  obtain ⟨T, hT⟩ := exists_nat_gt (2 / ε)
  refine ⟨max J₁ T, max K₁ 1, lt_of_lt_of_le hJ₁ (le_max_left _ _), by positivity,
    fun L N hN hK w hw => ?_⟩
  have hL : 0 < L := by
    have := Nat.factorial_pos (N / L)
    have : 1 ≤ max K₁ 1 * (N / L).factorial :=
      Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  set J := N / L
  have hJ : max J₁ T ≤ J := (Nat.le_div_iff_mul_le hL).2 hN
  have hKJ : K₁ * J.factorial ≤ L :=
    le_trans (Nat.mul_le_mul_right _ (le_max_left _ _)) hK
  obtain ⟨b1, b2⟩ := H J (le_trans (le_max_left _ _) hJ) L hKJ w hw
  -- the incomplete last block
  set R := N - J * L
  have hJL : J * L ≤ N := Nat.div_mul_le_self N L
  have hR : R < L := by
    have := Nat.lt_div_mul_add (a := N) hL
    simp only [R, J]; omega
  set occ := fun n => OccursAt 2 (Real.exp (1 / 2 ^ L)) w n
  have hsplit : ((range N).filter occ).card
      = ((range (J * L)).filter occ).card + ((range R).filter fun v => occ (J * L + v)).card := by
    have : range N = range (J * L + R) := by congr 1; omega
    rw [this, card_filter, card_filter, card_filter, sum_range_add]
  have hrest : ((range R).filter fun v => occ (J * L + v)).card ≤ R := by
    have := card_filter_le (range R) (fun v => occ (J * L + v)); rwa [card_range] at this
  set p := 2 ^ w.length
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (show 0 < p by positivity)
  have hp' : (2 : ℝ) ^ w.length = p := by simp [p]
  rw [hp'] at b1 b2
  rw [hp']
  set k := ((range (J * L)).filter occ).card
  set kr := ((range R).filter fun v => occ (J * L + v)).card
  have hsplitR : (((range N).filter occ).card : ℝ) = k + kr := by exact_mod_cast hsplit
  have hkr : (kr : ℝ) ≤ L := by exact_mod_cast (le_trans hrest hR.le)
  have hkr0 : (0 : ℝ) ≤ kr := by positivity
  have hJLR : ((J * L : ℕ) : ℝ) ≤ N := by exact_mod_cast hJL
  have hNJL : (N : ℝ) ≤ (J * L : ℕ) + L := by
    have : N ≤ J * L + L := by omega
    exact_mod_cast this
  -- `L ≤ ε N / 2`
  have hLN : (L : ℝ) ≤ ε / 2 * N := by
    have h1 : (T : ℝ) * L ≤ N := by
      have : T * L ≤ N := le_trans (Nat.mul_le_mul_right _ (le_trans (le_max_right _ _) hJ))
        (by simpa [J] using Nat.div_mul_le_self N L)
      exact_mod_cast this
    rw [div_lt_iff₀ hε] at hT
    have hL0 : (0 : ℝ) ≤ L := by positivity
    nlinarith
  have hpos : (0 : ℝ) ≤ ((J * L : ℕ) : ℝ) := by positivity
  have hN0 : (0 : ℝ) ≤ N := by positivity
  have hinv : 1 / (p : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hp1
  have hinv0 : 0 ≤ 1 / (p : ℝ) := by positivity
  have m1 : 1 / (p : ℝ) * ((J * L : ℕ) : ℝ) ≥ 1 / p * N - 1 / p * L := by nlinarith
  have m2 : ε / 2 * ((J * L : ℕ) : ℝ) ≤ ε / 2 * N := by nlinarith
  have m3 : 1 / (p : ℝ) * L ≤ L := by nlinarith
  have m4 : 1 / (p : ℝ) * ((J * L : ℕ) : ℝ) ≤ 1 / p * N := by nlinarith
  rw [hsplitR]
  constructor <;> nlinarith

end NormalNumbers.SqrtTwoRoutes.ExpCorridor
