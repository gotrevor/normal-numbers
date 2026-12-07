/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.ExpCutoff
import NormalNumbers.SqrtTwoRoutes.ExpGridFreq
import NormalNumbers.PadicValNatBridge

/-!
# Dyadic roots of `e`: prefix frequencies for even `L`

Read `../../../MAZE.md` (row "Dyadic roots of e: prefix frequencies").

For even `L` every Taylor numerator `numer (2^L) j` is a `3`-adic
unit (`ExpCutoff.numer_even_coprime`), so **every** cutoff `j` gives a grid.  The block
`[jL, (j+1)L)` of the binary expansion of `exp (2^-L)` is read by cutoff `j` and, once
`v₃ (j!)` is large, has every word at frequency near `2^-|w|` (`block_freq`).  Averaging over
`j < J` with `J` large, the few small-`j` blocks are a vanishing fraction.

**POSITIVE (prefix frequency, family statement)** (`exp_prefix_freq`): for every `ε > 0` there
are `J` and `L₀`, depending only on `ε`, such that for every binary word `w` and every **even**
`L ≥ L₀`, the frequency of `w` among the first `J L` starting positions of `exp (2^-L)` is within
`ε` of `2^-|w|`.  Not
normality of any fixed number (the prefix length `J L` is tied to `L`), nothing for odd `L`, and
nothing for `e` itself.
-/

namespace NormalNumbers.SqrtTwoRoutes.ExpPrefix

open Finset NormalNumbers.SqrtTwoRoutes.ExpGridFreq
open NormalNumbers.SqrtTwoRoutes.ExpCutoff

/-! ## The cutoff-`j` instance of the grid layer -/

open Classical in
/-- `grid_block` at cutoff `j`, even `L`. -/
theorem cutoff_block (w : List ℕ) (hw : ∀ d ∈ w, d < 2) (j H L K : ℕ) (hjH : j ≤ 3 ^ H)
    (hb : H + 1 ≤ a j) (he : Even L)
    (hK : 2 * 3 ^ (a j - (H + 1)) * 2 ^ (s j + K * (2 * nE j H * 3 ^ (a j - (H + 1))))
      ≤ 2 ^ L) :
    K * (2 * nE j H * 3 ^ (a j - (H + 1))) ≤ 2 ^ w.length *
        (((range (K * (2 * nE j H * 3 ^ (a j - (H + 1))))).filter fun v =>
          OccursAt 2 (Real.exp (1 / 2 ^ L)) w (j * L + s j + v)).card + 3 * (K * (2 * nE j H)))
      ∧
    2 ^ w.length * ((range (K * (2 * nE j H * 3 ^ (a j - (H + 1))))).filter fun v =>
          OccursAt 2 (Real.exp (1 / 2 ^ L)) w (j * L + s j + v)).card
      ≤ K * (2 * nE j H) * (3 ^ (a j - (H + 1)) + 4 * 2 ^ w.length) := by
  set G := 3 ^ (a j - (H + 1))
  set E := 2 * nE j H
  set d := 3 ^ (H + 1) * m j
  set P := numer (2 ^ L) j
  have hG : 0 < G := by positivity
  have hd : 0 < d := Nat.pos_of_ne_zero (mul_ne_zero (by positivity) (m_ne j))
  have hFGd : F j = G * d := by
    rw [F, show d = 3 ^ (H + 1) * m j from rfl, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hb]
  have hP3 := numer_even_coprime j L he
  refine grid_block (Real.exp (1 / 2 ^ L)) (j * L + s j) E G d P (K * (E * G)) hG hd ?_ ?_ w hw
    K le_rfl
  · intro u i hi
    have hPu : Nat.Coprime (2 ^ u * P) 3 :=
      Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (by norm_num)) hP3
    obtain ⟨t, ht, hres⟩ := grid j H hjH hb (2 ^ u * P) hPu i hi
    refine ⟨t, ht, ?_⟩
    have e : 2 ^ (u + E * t) * P = (4 ^ nE j H) ^ t * (2 ^ u * P) := by
      rw [← pow_mul, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, pow_add]; ring
    rw [e, ← hFGd, hres]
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

/-! ## One block `[jL, (j+1)L)` -/

/-- The boundary loss in block `j`: the shift `s`, the error margin, and one cycle `E G`. -/
def blockC (j H : ℕ) : ℕ :=
  s j + 2 * (a j - (H + 1)) + 1 + 2 * nE j H * 3 ^ (a j - (H + 1))

open Classical in
/-- **One block.**  If `v₃ (j!) ≥ H + 1 + n₀` and `j ≤ 3^H`, then for every even `L` the number
`k` of starts `v < L` at which `w` occurs at `jL + v` satisfies
`L/2^|w| - C - 4L/3^n₀ ≤ k ≤ L/2^|w| + 4L/3^n₀ + C`, `C = blockC j H` independent of `L`. -/
theorem block_freq (w : List ℕ) (hw : ∀ d ∈ w, d < 2) (j H L n₀ : ℕ) (hjH : j ≤ 3 ^ H)
    (hgood : H + 1 + n₀ ≤ a j) (he : Even L) :
    (L : ℝ) / 2 ^ w.length - blockC j H - L * (4 / 3 ^ n₀)
        ≤ (((range L).filter fun v => OccursAt 2 (Real.exp (1 / 2 ^ L)) w (j * L + v)).card : ℝ)
      ∧ (((range L).filter fun v => OccursAt 2 (Real.exp (1 / 2 ^ L)) w (j * L + v)).card : ℝ)
        ≤ L / 2 ^ w.length + L * (4 / 3 ^ n₀) + blockC j H := by
  have hb : H + 1 ≤ a j := by omega
  set n := a j - (H + 1)
  set G := 3 ^ n
  set E := 2 * nE j H
  set M := E * G
  set c := s j + 2 * n + 1
  have hC : blockC j H = c + M := rfl
  set p := 2 ^ w.length
  have hp : 0 < p := by positivity
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hG : 0 < G := by positivity
  have hGn : 3 ^ n₀ ≤ G := Nat.pow_le_pow_right (by norm_num) (by omega)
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
  have hM : 0 < M := Nat.mul_pos (by have := nE_ne j H; omega) hG
  have hKM : K * M ≤ L - c := Nat.div_mul_le_self _ _
  have hKM' : L - c < (K + 1) * M := by
    have := Nat.lt_div_mul_add (a := L - c) hM
    change L - c < K * M + M at this
    rw [add_mul, one_mul]; exact this
  have hLlt : L < K * M + c + M := by
    have e : (K + 1) * M = K * M + M := by ring
    omega
  have hKs : 2 * G * 2 ^ (s j + K * M) ≤ 2 ^ L := by
    have hG4 : G ≤ 2 ^ (2 * n) := by rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) n
    calc 2 * G * 2 ^ (s j + K * M) ≤ 2 * 2 ^ (2 * n) * 2 ^ (s j + K * M) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hG4)
      _ = 2 ^ (c + K * M) := by rw [← pow_succ', ← pow_add]; congr 1; simp only [c]; ring
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨hlo, hhi⟩ := cutoff_block w hw j H L K hjH hb he hKs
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

/-! ## Averaging over the blocks -/

/-- Legendre's first term: `v₃ (j!) ≥ ⌊j/3⌋`. -/
theorem a_ge (j : ℕ) : j / 3 ≤ a j := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  rw [a, factorization_def_padic _ Nat.prime_three,
    padicValNat_factorial (b := j + 1) (by have := Nat.log_le_self 3 j; omega)]
  calc j / 3 = j / 3 ^ 1 := by norm_num
    _ ≤ ∑ i ∈ Ico 1 (j + 1), j / 3 ^ i :=
        single_le_sum (f := fun i => j / 3 ^ i) (fun _ _ => Nat.zero_le _)
          (mem_Ico.2 ⟨le_rfl, by omega⟩)

/-- `k < 3^k`, squared: `k · 3^k ≤ 9^k`. -/
theorem nine_pow_ge (k : ℕ) : k * 3 ^ k ≤ 9 ^ k := by
  have h1 : k < 3 ^ k := Nat.lt_pow_self (by norm_num)
  have h2 : 9 ^ k = 3 ^ k * 3 ^ k := by rw [← mul_pow]; norm_num
  rw [h2]; exact Nat.mul_le_mul_right _ h1.le

/-- The averaging step over good and bad blocks, as pure real arithmetic. -/
theorem avg_arith {ι : Type*} (good bad : Finset ι) (cnt C : ι → ℝ) (J L p B₀ Ctot e ε : ℝ)
    (hlo : ∀ j ∈ good, L / p - C j - L * e ≤ cnt j)
    (hhi : ∀ j ∈ good, cnt j ≤ L / p + L * e + C j)
    (hb : ∀ j ∈ bad, 0 ≤ cnt j ∧ cnt j ≤ L)
    (hCg : ∑ j ∈ good, C j ≤ Ctot) (hCtot : Ctot ≤ L * (ε / 4))
    (hgb : (good.card : ℝ) + bad.card = J) (hbad : (bad.card : ℝ) ≤ B₀) (hB₀ : B₀ ≤ J * (ε / 4))
    (he : e ≤ ε / 4) (he0 : 0 ≤ e) (hL : 0 ≤ L) (hp : 1 ≤ p) (hJ : 1 ≤ J) (hε : 0 < ε) :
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
  have m6 : L * (ε / 4) ≤ J * L * (ε / 4) := by
    have := mul_le_mul_of_nonneg_left hJ (show 0 ≤ L * (ε / 4) by positivity)
    linarith
  constructor <;> nlinarith

open Classical in
/-- **POSITIVE (prefix frequencies in the dyadic roots of `e`, even `L`, family statement,
uniform in the word).**  For every `ε > 0` there are `J ≥ 1` and `L₀`, depending only on `ε`, such
that for **every** binary word `w` and every even `L ≥ L₀`, the number of starts `n < J L` at which
`w` occurs in `exp (2^-L)` is within `ε J L` of `J L / 2^|w|`.  The prefix length `J L` is tied to
`L`: not normality of any fixed number, nothing for odd `L`, nothing for `e` itself. -/
theorem exp_prefix_freq (ε : ℝ) (hε : 0 < ε) :
    ∃ J : ℕ, 0 < J ∧ ∃ L₀ : ℕ, ∀ w : List ℕ, (∀ d ∈ w, d < 2) → ∀ L : ℕ, L₀ ≤ L → Even L →
      (1 / 2 ^ w.length - ε) * (J * L : ℕ) ≤ (((range (J * L)).filter fun n =>
          OccursAt 2 (Real.exp (1 / 2 ^ L)) w n).card : ℝ) ∧
      (((range (J * L)).filter fun n => OccursAt 2 (Real.exp (1 / 2 ^ L)) w n).card : ℝ)
        ≤ (1 / 2 ^ w.length + ε) * (J * L : ℕ) := by
  -- accuracy of a good block
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (16 / ε)
  have h3n : (n₀ : ℝ) < 3 ^ n₀ := by exact_mod_cast Nat.lt_pow_self (by norm_num : 1 < 3)
  have hε' : (4 : ℝ) / 3 ^ n₀ ≤ ε / 4 := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hε] at hn₀
    nlinarith
  -- the number of blocks
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (108 / ε)
  set k := max (n₀ + 1) N₁
  set H := 2 * k
  set J := 3 ^ H
  set B₀ := 3 * (H + 1 + n₀)
  have hJ9 : J = 9 ^ k := by simp only [J, H, pow_mul]; norm_num
  have hB₀ : (B₀ : ℝ) ≤ J * (ε / 4) := by
    have h1 : B₀ ≤ 9 * k := by simp only [B₀, H]; omega
    have h2 : (k : ℝ) * 3 ^ k ≤ J := by rw [hJ9]; exact_mod_cast nine_pow_ge k
    have h3 : (N₁ : ℝ) ≤ k := by exact_mod_cast le_max_right _ _
    have h4 : (k : ℝ) < 3 ^ k := by exact_mod_cast Nat.lt_pow_self (by norm_num : 1 < 3)
    have h1R : (B₀ : ℝ) ≤ 9 * k := by exact_mod_cast h1
    rw [div_lt_iff₀ hε] at hN₁
    have hk0 : (0 : ℝ) ≤ k := by positivity
    have h5 : (N₁ : ℝ) ≤ 3 ^ k := by linarith
    have h6 : (k : ℝ) * N₁ * ε ≤ k * 3 ^ k * ε :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 hk0) hε.le
    have h7 : (108 : ℝ) * k ≤ k * (N₁ * ε) := by nlinarith
    have h8 : (k : ℝ) * 3 ^ k * ε ≤ J * ε := mul_le_mul_of_nonneg_right h2 hε.le
    nlinarith
  have hJ : 0 < J := by positivity
  -- the boundary losses
  set Ctot := ∑ j ∈ range J, blockC j H
  obtain ⟨L₀, hL₀⟩ := exists_nat_gt (4 * Ctot / ε)
  refine ⟨J, hJ, L₀, fun w hw L hL he => ?_⟩
  have hCtot : (Ctot : ℝ) ≤ L * (ε / 4) := by
    have : (4 * Ctot : ℝ) / ε < L := lt_of_lt_of_le hL₀ (by exact_mod_cast hL)
    rw [div_lt_iff₀ hε] at this; linarith
  set p := 2 ^ w.length
  have hpR : (0 : ℝ) < p := by positivity
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (show 0 < p by positivity)
  have hp' : (2 : ℝ) ^ w.length = p := by simp [p]
  set cnt := fun j => ((range L).filter fun v =>
    OccursAt 2 (Real.exp (1 / 2 ^ L)) w (j * L + v)).card
  have htot : ((range (J * L)).filter fun n => OccursAt 2 (Real.exp (1 / 2 ^ L)) w n).card
      = ∑ j ∈ range J, cnt j := by
    rw [card_filter, ExpDyadic.sum_range_mul_blocks]
    refine sum_congr rfl fun j _ => ?_
    simp only [cnt, card_filter]
  set good := (range J).filter fun j => H + 1 + n₀ ≤ a j
  set bad := (range J).filter fun j => ¬ H + 1 + n₀ ≤ a j
  have hbad : bad.card ≤ B₀ := by
    have : bad ⊆ range B₀ := fun j hj => by
      obtain ⟨-, hj⟩ := mem_filter.1 hj
      have := a_ge j
      exact mem_range.2 (by simp only [B₀]; omega)
    simpa using card_le_card this
  have hgb : good.card + bad.card = J := by
    have := card_filter_add_card_filter_not (s := range J) (fun j => H + 1 + n₀ ≤ a j)
    rw [card_range] at this; exact this
  have hsplit : (∑ j ∈ range J, (cnt j : ℝ)) = ∑ j ∈ good, (cnt j : ℝ) + ∑ j ∈ bad, (cnt j : ℝ) :=
    (sum_filter_add_sum_filter_not _ _ _).symm
  have hblk : ∀ j ∈ good, (L : ℝ) / p - blockC j H - L * (4 / 3 ^ n₀) ≤ cnt j ∧
      (cnt j : ℝ) ≤ L / p + L * (4 / 3 ^ n₀) + blockC j H := by
    intro j hj
    obtain ⟨hjr, hg⟩ := mem_filter.1 hj
    have hjH : j ≤ 3 ^ H := (mem_range.1 hjr).le
    have := block_freq w hw j H L n₀ hjH hg he
    rw [hp'] at this
    exact this
  have hbad1 : ∀ j ∈ bad, (0 : ℝ) ≤ cnt j ∧ (cnt j : ℝ) ≤ L := by
    intro j _
    refine ⟨by positivity, ?_⟩
    have : cnt j ≤ L := by
      have := card_filter_le (range L) (fun v => OccursAt 2 (Real.exp (1 / 2 ^ L)) w (j * L + v))
      rwa [card_range] at this
    exact_mod_cast this
  have hCgood : (∑ j ∈ good, (blockC j H : ℝ)) ≤ Ctot := by
    have : ∑ j ∈ good, blockC j H ≤ Ctot :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    exact_mod_cast this
  have hgbR : (good.card : ℝ) + bad.card = J := by exact_mod_cast hgb
  have hbadR : (bad.card : ℝ) ≤ B₀ := by exact_mod_cast hbad
  have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  obtain ⟨r1, r2⟩ := avg_arith good bad (fun j => (cnt j : ℝ)) (fun j => (blockC j H : ℝ))
    J L p B₀ Ctot (4 / 3 ^ n₀) ε (fun j hj => (hblk j hj).1) (fun j hj => (hblk j hj).2) hbad1
    hCgood hCtot hgbR hbadR hB₀ hε' (by positivity) (by positivity) hp1 hJ1 hε
  rw [htot, hp']
  push_cast
  rw [hsplit]
  have e1 : (1 / (p : ℝ) - ε) * (J * L) = J * (L / p) - J * L * ε := by ring
  have e2 : (1 / (p : ℝ) + ε) * (J * L) = J * (L / p) + J * L * ε := by ring
  rw [e1, e2]
  exact ⟨r1, r2⟩

end NormalNumbers.SqrtTwoRoutes.ExpPrefix
