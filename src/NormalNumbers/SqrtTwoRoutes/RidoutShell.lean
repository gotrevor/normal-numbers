/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RidoutLines
import NormalNumbers.SqrtTwoRoutes.LongShell

/-!
# `LongShell` with an explicit shell threshold, conditional on `BugeaudEvertseLines`

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts").  The
target ("bound `U` by `const_ε (m + log P + 1)(2^m P)^(O(ε))`"), via `RidoutLines`.

* `extend_low`: a coefficient bound on the window `[B, U)` gives the same bound on `[0, U)`
  (each low factor is at most `2`).
* `shell_mass_lines` (any fixed line count `LinesAt ε N`): for every `P ≥ 1` and `m`, with
  `L = log₂ P + 1`, `C = m + 3 + L`, `s = 11 (8 + m + L)`, `B = m + L + 7 + ⌈2/ε⌉`, there is
  `U ≤ 2^N (1 + ε)^s (B + C + 1 + 1/ε) + 1` such that in every top-bit shell of length `≥ U + 1`
  at least a `φ(P)/(256·2^m P)` fraction of `RoughHeads.fam` is Good at `m` with numerator prime
  to `P` (`LongShell.shell_mass_gen`).
* `shell_density_lines`: the instance `P = oddPrimorial t` (`RoughHeads.RGood m t`) with the
  published count `N = beCount ε` in the statement.

**Conditional on `BugeaudEvertseLines`; scope.**  The threshold is
`2^N(ε) (2^m P)^(O(ε)) O(m + log P + 1/ε)`.  For `P = oddPrimorial t`, `log P ~ 4^t`, so this is
`exp(O(ε 4^t))` in `t` and NOT polynomial in `m` uniformly in `t`; and `2^N(ε)` with
`N ≥ 2^32` dominates every practical size (see `RidoutLines`).  Like `LongShell`, it does not imply
`RoughHeads.RoughCount` (which needs shells of length `2Rm + 2`).
-/

namespace NormalNumbers.SqrtTwoRoutes.RidoutShell

open Finset EscapeBlocks RidoutCount RidoutLines LongShell

/-- A window bound on `[B, U)` extends to `[0, U)`. -/
theorem extend_low (P h B U t : ℕ) (hBU : B ≤ U)
    (hb : ‖∑ S ∈ (Ico B U).powerset, ee (h * ∑ j ∈ S, ((4 ^ j : ℕ) : ℝ) / (P * √2))‖ ≤
      2 ^ (Ico B U).card * (15 / 16) ^ t) :
    ‖∑ S ∈ (Ico 0 U).powerset, ee ((h : ℝ) * ∑ j ∈ S, ((4 ^ j : ℕ) : ℝ) / (P * √2))‖ ≤
      2 ^ U * (15 / 16) ^ t := by
  have e0 : ∀ S : Finset ℕ, (h : ℝ) * ∑ j ∈ S, ((4 ^ j : ℕ) : ℝ) / (P * √2) =
      ∑ j ∈ S, ((h * 4 ^ j : ℕ) : ℝ) / (P * √2) := fun S => by
    rw [mul_sum]; refine sum_congr rfl fun j _ => ?_; push_cast; ring
  simp only [e0] at hb ⊢
  rw [prod_formula, norm_prod, Nat.card_Ico] at hb
  rw [prod_formula, norm_prod, ← prod_Ico_consecutive _ (Nat.zero_le B) hBU]
  have hlow := block_trivial P h 0 B
  calc (∏ j ∈ Ico 0 B, ‖1 + ee ((h * 4 ^ j : ℕ) / (P * √2))‖) *
        ∏ j ∈ Ico B U, ‖1 + ee ((h * 4 ^ j : ℕ) / (P * √2))‖
      ≤ 2 ^ (B - 0) * (2 ^ (U - B) * (15 / 16) ^ t) :=
        mul_le_mul hlow hb (prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
    _ = 2 ^ U * (15 / 16) ^ t := by
        rw [Nat.sub_zero, ← mul_assoc, ← pow_add, show B + (U - B) = U by omega]

theorem aux_C (m L : ℕ) : 64 * 2 ^ m * 4 ^ L ≤ 2 * 4 ^ (m + 3 + L) := by
  have h : 2 ^ m ≤ 4 ^ m := Nat.pow_le_pow_left (by norm_num) m
  have e : 4 ^ (m + 3 + L) = 64 * 4 ^ m * 4 ^ L := by rw [pow_add, pow_add]; ring
  rw [e]
  calc 64 * 2 ^ m * 4 ^ L ≤ 64 * 4 ^ m * 4 ^ L := by gcongr
    _ ≤ 2 * (64 * 4 ^ m * 4 ^ L) := by omega

theorem aux_T1 (d P m L : ℕ) (hPL : P < 2 ^ L) (hdP : d + P ≤ 33 * 2 ^ m * P) :
    4 * (d + P) < 4 ^ (m + L + 4) := by
  have h1 : 33 * 2 ^ m * P ≤ 33 * 2 ^ m * 2 ^ L := Nat.mul_le_mul_left _ hPL.le
  have h0 : 1 ≤ 2 ^ m * 2 ^ L := Nat.one_le_iff_ne_zero.2 (by positivity)
  have e4m : 4 ^ m = 2 ^ m * 2 ^ m := by rw [← mul_pow]; norm_num
  have e4L : 4 ^ L = 2 ^ L * 2 ^ L := by rw [← mul_pow]; norm_num
  have h2 : 33 * 2 ^ m * 2 ^ L = 33 * (2 ^ m * 2 ^ L) := by ring
  calc 4 * (d + P) ≤ 4 * (33 * (2 ^ m * 2 ^ L)) := by rw [← h2]; omega
    _ < 256 * (2 ^ m * 2 ^ L) := by omega
    _ ≤ 4 ^ (m + L + 4) := by
        rw [pow_add, pow_add, e4m, e4L]
        nlinarith [Nat.zero_le (2 ^ m * 2 ^ L)]

theorem aux_ht (P m L : ℕ) (hPL : P < 2 ^ L) :
    (2 * (16 * 2 ^ m * P) : ℝ) * (15 / 16) ^ (11 * (8 + m + L)) ≤ 1 / 4 := by
  have h11 : (15 / 16 : ℝ) ^ 11 ≤ 1 / 2 := by norm_num
  have hts : (15 / 16 : ℝ) ^ (11 * (8 + m + L)) ≤ (1 / 2) ^ (8 + m + L) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) h11 _
  have hPL' : (P : ℝ) ≤ 2 ^ L := by exact_mod_cast hPL.le
  have e2 : (2 : ℝ) ^ (8 + m + L) = 256 * (2 ^ m * 2 ^ L) := by rw [pow_add, pow_add]; ring
  have hq : (1 / 2 : ℝ) ^ (8 + m + L) = 1 / (256 * (2 ^ m * 2 ^ L)) := by
    rw [one_div_pow, e2]
  have hA : (0 : ℝ) < 2 ^ m * 2 ^ L := by positivity
  have hpos : (0 : ℝ) ≤ 2 * (16 * 2 ^ m * P) := by positivity
  calc (2 * (16 * 2 ^ m * P) : ℝ) * (15 / 16) ^ (11 * (8 + m + L))
      ≤ (2 * (16 * 2 ^ m * P)) * (1 / 2) ^ (8 + m + L) := mul_le_mul_of_nonneg_left hts hpos
    _ ≤ (32 * (2 ^ m * 2 ^ L)) * (1 / (256 * (2 ^ m * 2 ^ L))) := by
        rw [hq]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have : (0 : ℝ) ≤ 2 ^ m := by positivity
        nlinarith
    _ ≤ 1 / 4 := by
        rw [mul_one_div, div_le_iff₀ (by positivity)]; nlinarith

open scoped Classical in
/-- **Explicit shell threshold, conditional on `BugeaudEvertseLines`.** -/
theorem shell_mass_lines {ε : ℝ} (hε : 0 < ε) {N : ℕ} (hLN : LinesAt ε N) :
    ∀ P m : ℕ, 0 < P → ∃ U : ℕ,
      (U : ℝ) ≤ 2 ^ N * (1 + ε) ^ (11 * (8 + m + (Nat.log 2 P + 1))) *
        ((m + (Nat.log 2 P + 1) + 7 + ⌈2 / ε⌉₊ : ℕ) +
          ((m + 3 + (Nat.log 2 P + 1) : ℕ) + 1 + 1 / ε)) + 1 ∧
      ∀ Lsh, U + 1 ≤ Lsh →
        (((Icc 1 P).filter (Nat.Coprime · P)).card : ℝ) * (RoughHeads.fam Lsh).card ≤
          16 * (16 * 2 ^ m * P : ℕ) * ((RoughHeads.fam Lsh).filter (GoodCop m P)).card := by
  have hN := coef_lines hε hLN
  intro P m hP
  set L := Nat.log 2 P + 1 with hL
  set C := m + 3 + L with hCdef
  set s := 11 * (8 + m + L) with hs
  set B := m + L + 7 + ⌈2 / ε⌉₊ with hBdef
  set K : ℝ := (C : ℝ) + 1 + 1 / ε with hK
  set X : ℝ := 2 ^ N * (1 + ε) ^ s * (B + K) with hX
  have hX0 : 0 ≤ X := by positivity
  set U := ⌈X⌉₊ with hU
  have hUX : X ≤ U := Nat.le_ceil X
  have hUle : (U : ℝ) ≤ X + 1 := (Nat.ceil_lt_add_one hX0).le
  have hK0 : 0 ≤ K := by positivity
  have hPL : P < 2 ^ L := EffectiveWitness.lt_two_pow_logL P
  have hP2 : P ^ 2 ≤ 4 ^ L := by
    have := EffectiveWitness.sq_le_four_pow P
    rwa [pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num] at this
  have hB1 : 0 < B := by omega
  have h2m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  -- `2^4/ε < 4^B`
  have hT2 : (2 : ℝ) ^ (4 / ε) < 4 ^ B := by
    have e1 : (2 : ℝ) ^ (4 / ε) = (4 : ℝ) ^ (2 / ε) := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; ring_nf
    rw [e1, ← Real.rpow_natCast]
    apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
    have := Nat.le_ceil (2 / ε)
    rw [hBdef]; push_cast; linarith
  -- the window ends inside `[0, U)`
  have hBU : B ≤ U := by
    have h1 : (B : ℝ) ≤ X := by
      have hpow : (1 : ℝ) ≤ 2 ^ N * (1 + ε) ^ s :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
          (one_le_pow₀ (by linarith))
      have hB0 : (0 : ℝ) ≤ B + K := by positivity
      nlinarith
    exact_mod_cast h1.trans hUX
  -- the frequency bound for every `1 ≤ d < 32·2^m P`
  have hcoef : ∀ d : ℕ, 1 ≤ d → d < 2 * (16 * 2 ^ m * P) →
      ‖∑ S ∈ (Ico 0 U).powerset, ee ((d : ℝ) * ∑ j ∈ S, ((4 ^ j : ℕ) : ℝ) / (P * √2))‖ ≤
        2 ^ U * (15 / 16) ^ s := by
    intro d hd1 hd2
    have hdP : d + P ≤ 33 * 2 ^ m * P := by nlinarith
    have hC : P * (d + P) ≤ 2 * 4 ^ C := by
      calc P * (d + P) ≤ P * (33 * 2 ^ m * P) := Nat.mul_le_mul_left _ hdP
        _ = 33 * 2 ^ m * P ^ 2 := by ring
        _ ≤ 64 * 2 ^ m * 4 ^ L := by
            have := Nat.mul_le_mul_left (33 * 2 ^ m) hP2
            nlinarith [Nat.zero_le (2 ^ m * 4 ^ L)]
        _ ≤ 2 * 4 ^ C := aux_C m L
    have hT1 : 4 * ((d : ℝ) + P) < 4 ^ B := by
      have hn : 4 * (d + P) < 4 ^ B :=
        (aux_T1 d P m L hPL hdP).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
      exact_mod_cast hn
    have hb := hN P d C B s U hP (by omega) hC hB1 hT1 hT2 (by linarith)
    exact extend_low P d B U s hBU hb
  have ht := aux_ht P m L hPL
  refine ⟨U, by linarith, fun Lsh hLsh => shell_mass_gen P m U s Lsh hP hcoef ht hLsh⟩

open scoped Classical in
/-- **Rough density with an explicit threshold** (`P = oddPrimorial t`), conditional on
`BugeaudEvertseLines`. -/
theorem shell_density_lines (hBE : BugeaudEvertseLines) {ε : ℝ} (hε : 0 < ε) :
    ∀ m t : ℕ, ∃ U : ℕ,
      (U : ℝ) ≤ 2 ^ beCount ε * (1 + ε) ^ (11 * (8 + m + (Nat.log 2 (oddPrimorial t) + 1))) *
        ((m + (Nat.log 2 (oddPrimorial t) + 1) + 7 + ⌈2 / ε⌉₊ : ℕ) +
          ((m + 3 + (Nat.log 2 (oddPrimorial t) + 1) : ℕ) + 1 + 1 / ε)) + 1 ∧
      ∀ Lsh, U + 1 ≤ Lsh →
        (((Icc 1 (oddPrimorial t)).filter (Nat.Coprime · (oddPrimorial t))).card : ℝ) *
            (RoughHeads.fam Lsh).card ≤
          16 * (16 * 2 ^ m * oddPrimorial t : ℕ) *
            ((RoughHeads.fam Lsh).filter (RoughHeads.RGood m t)).card := by
  have hN := shell_mass_lines hε (hBE ε hε)
  intro m t
  obtain ⟨U, hU, hmass⟩ := hN (oddPrimorial t) m (oddPrimorial_pos t)
  refine ⟨U, hU, fun Lsh hLsh => (hmass Lsh hLsh).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  have hsub : (RoughHeads.fam Lsh).filter (GoodCop m (oddPrimorial t)) ⊆
      (RoughHeads.fam Lsh).filter (RoughHeads.RGood m t) := by
    intro S hS
    rw [mem_filter] at hS ⊢
    exact ⟨hS.1, rgood_of_goodCop m t S hS.2⟩
  exact_mod_cast card_le_card hsub

end NormalNumbers.SqrtTwoRoutes.RidoutShell
