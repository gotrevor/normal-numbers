/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.SplitShell
import NormalNumbers.SqrtTwoRoutes.CantorJackson

/-!
# An explicit per-divisor discrepancy for the Cantor tent mass

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", off-resonance sieve).

On the `2^L` subset sums `F_S = Σ_(j ∈ S) 4^j`, `S ⊆ range L`, with the tent weight
`w_S = wT (2^-(m+3)) (F_S/√2)` (`CantorTent`) put `A_d = Σ_S [d ∣ yOf F_S] w_S`.
`CantorJackson.per_divisor` bounds `|A_d - A_1/d|` by the Jackson error plus the non-resonant
exponential sums; here those sums are bounded UNCONDITIONALLY and EXPLICITLY:

* `eC_eq_ee`, `cantor_coef`: `‖Σ_S e(k F_S/(d√2))‖ = Π_(j<L) ‖1 + e(|k| 4^j/(d√2))‖`, any
  integer `k` (negative `k` by conjugation);
* `cantor_nonres`: `SplitShell.nonres_prod` (that is `SquareEscape.escapes_ge`) gives
  `2^L (15/16)^t` for odd `d`, `d ∤ k`, `|k| ≤ 4^e`, `d < 2^b`, once
  `L ≥ e + 2 + (b + 1)(8 (t (e + 3) + t²) + 1)`;
* `shell_discrepancy`: with `e = b + m + s + 6`, `D = 4^e`, `t = 11 (2e + s + 3)`, every odd
  `d < 2^b` has `|A_d - A_1/d| ≤ 2^L 2^-s` as soon as
  `L ≥ e + 2 + (b + 1)(8 (t (e + 3) + t²) + 1)`, a threshold CUBIC in `b + m + s`.

**POSITIVE (kernel), unconditional, explicit.**  The same decay is in
`CantorOffResonant.mean_uniform` (via `ChangeRecip.changes_of_sq`; both are Kaneko-type
squaring arguments), stated there as an `∃ L₀` asymptotic at `d, |k| ≤ 2^(C ℓ²)`.  New here only
the explicit threshold and the assembly with `per_divisor`.  Scope: a discrepancy
RELATIVE to `A_1`; the `P = 1` tent mass `A_1` itself is not bounded below, and nothing about
sieving or `RoughCount` is claimed.
-/

namespace NormalNumbers.SqrtTwoRoutes.ShellDiscrepancy

open Finset EscapeBlocks SplitShell

theorem eC_eq_ee (x : ℝ) : CantorSmoothing.eC x = ee x := by
  unfold CantorSmoothing.eC ee; ring_nf

/-- The Cantor exponential sum at an integer frequency is the product of factor norms. -/
theorem cantor_coef (L d : ℕ) (k : ℤ) :
    ‖∑ S ∈ (range L).powerset,
        CantorSmoothing.eC (k * (((∑ i ∈ S, (4 : ℕ) ^ i : ℕ) : ℝ) / (d * √2)))‖ =
      ∏ j ∈ Ico 0 L, ‖1 + ee (((k.natAbs * 4 ^ j : ℕ) : ℝ) / (d * √2))‖ := by
  have hx : ∀ S : Finset ℕ, (((∑ i ∈ S, (4 : ℕ) ^ i : ℕ) : ℝ) / (d * √2)) =
      ∑ j ∈ S, ((4 ^ j : ℕ) : ℝ) / (d * √2) := fun S => by push_cast; rw [sum_div]
  simp only [eC_eq_ee, hx]
  rw [← coef_eq_prod d k.natAbs L, range_eq_Ico]
  rcases Int.natAbs_eq k with hk | hk
  · rw [hk]; simp
  · rw [hk]
    have := FejerGeneral.coef_norm_neg_gen (Ico 0 L).powerset
      (fun S => ∑ j ∈ S, ((4 ^ j : ℕ) : ℝ) / (d * √2)) (k.natAbs : ℝ)
    simp only [Int.cast_neg, Int.cast_natCast, Int.natAbs_neg, Int.natAbs_natCast] at this ⊢
    exact this

/-- **Unconditional non-resonant Cantor decay**, explicit window. -/
theorem cantor_nonres (L d e b t : ℕ) (hd : Odd d) (hdb : d < 2 ^ b) (k : ℤ)
    (hk : k.natAbs ≤ 4 ^ e) (hdk : ¬ (d : ℤ) ∣ k)
    (hL : e + 2 + (b + 1) * (8 * (t * (e + 3) + t ^ 2) + 1) ≤ L) :
    ‖∑ S ∈ (range L).powerset,
        CantorSmoothing.eC (k * (((∑ i ∈ S, (4 : ℕ) ^ i : ℕ) : ℝ) / (d * √2)))‖ ≤
      2 ^ L * (15 / 16) ^ t := by
  rw [cantor_coef]
  have hnd : ¬ d ∣ k.natAbs := fun h => hdk (Int.natCast_dvd.2 h)
  exact nonres_prod d k.natAbs e b t L hd.pos hd hnd hk hdb hL

/-- The parameters: `e = b + m + s + 6`, `t = 11 (2e + s + 3)`. -/
def eOf (b m s : ℕ) : ℕ := b + m + s + 6

def tOf (b m s : ℕ) : ℕ := 11 * (2 * eOf b m s + s + 3)

/-- The explicit shell threshold, cubic in `b + m + s`. -/
def Lof (b m s : ℕ) : ℕ :=
  eOf b m s + 2 + (b + 1) * (8 * (tOf b m s * (eOf b m s + 3) + tOf b m s ^ 2) + 1)

/-- The Jackson error at degree `4^e` is at most `2^-(s+1)` (per point). -/
theorem kappa_explicit (b m s d : ℕ) (hd : 0 < d) (hdb : d < 2 ^ b) :
    2 * (1 / ((1 / 2 : ℝ) ^ (m + 3) / (2 * d) * Real.sqrt ((4 ^ eOf b m s : ℕ) + 1))) ≤
      (1 / 2 : ℝ) ^ (s + 1) := by
  set E := eOf b m s with hE
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hD : (((4 ^ E : ℕ) : ℕ) : ℝ) = ((2 : ℝ) ^ E) ^ 2 := by
    push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hs : (2 : ℝ) ^ E ≤ Real.sqrt ((4 ^ E : ℕ) + 1) := by
    calc (2 : ℝ) ^ E = Real.sqrt (((2 : ℝ) ^ E) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt ((4 ^ E : ℕ) + 1) := Real.sqrt_le_sqrt (by rw [hD]; linarith)
  have hs0 : (0 : ℝ) < Real.sqrt ((4 ^ E : ℕ) + 1) := lt_of_lt_of_le (by positivity) hs
  have hdl : (d : ℝ) ≤ 2 ^ b := by exact_mod_cast hdb.le
  have e1 : 2 * (1 / ((1 / 2 : ℝ) ^ (m + 3) / (2 * d) * Real.sqrt ((4 ^ E : ℕ) + 1))) =
      4 * d * 2 ^ (m + 3) / Real.sqrt ((4 ^ E : ℕ) + 1) := by
    have h12 : (1 / 2 : ℝ) ^ (m + 3) * 2 ^ (m + 3) = 1 := by rw [← mul_pow]; norm_num
    field_simp
    linear_combination (-4 : ℝ) * h12
  rw [e1, div_le_iff₀ hs0]
  have e2 : (1 / 2 : ℝ) ^ (s + 1) * 2 ^ E = 2 ^ (b + m + 5) := by
    rw [hE, eOf, show b + m + s + 6 = (s + 1) + (b + m + 5) by ring, pow_add (2 : ℝ),
      ← mul_assoc, ← mul_pow]
    norm_num
  calc 4 * (d : ℝ) * 2 ^ (m + 3) ≤ 4 * 2 ^ b * 2 ^ (m + 3) := by gcongr
    _ = 2 ^ (b + m + 5) := by ring
    _ = (1 / 2 : ℝ) ^ (s + 1) * 2 ^ E := e2.symm
    _ ≤ (1 / 2 : ℝ) ^ (s + 1) * Real.sqrt ((4 ^ E : ℕ) + 1) := by gcongr

/-- `(2·4^e + 1)(15/16)^t ≤ 2^-(s+1)`. -/
theorem decay_explicit (b m s : ℕ) :
    (2 * ((4 ^ eOf b m s : ℕ) : ℝ) + 1) * (15 / 16) ^ tOf b m s ≤ (1 / 2 : ℝ) ^ (s + 1) := by
  set E := eOf b m s
  have h1 : (2 * ((4 ^ E : ℕ) : ℝ) + 1) ≤ 2 ^ (2 * E + 2) := by
    have : 2 * 4 ^ E + 1 ≤ 2 ^ (2 * E + 2) := by
      rw [pow_add, pow_mul]; norm_num; have := Nat.one_le_pow E 4 (by norm_num); omega
    exact_mod_cast this
  have h2 : (15 / 16 : ℝ) ^ tOf b m s ≤ (1 / 2) ^ (2 * E + s + 3) := pow_eleven _
  have e : (2 : ℝ) ^ (2 * E + 2) * (1 / 2) ^ (2 * E + s + 3) = (1 / 2) ^ (s + 1) := by
    rw [show 2 * E + s + 3 = (2 * E + 2) + (s + 1) by ring, pow_add (1 / 2 : ℝ) (2 * E + 2),
      ← mul_assoc, ← mul_pow]
    norm_num
  calc (2 * ((4 ^ E : ℕ) : ℝ) + 1) * (15 / 16) ^ tOf b m s
      ≤ 2 ^ (2 * E + 2) * (1 / 2) ^ (2 * E + s + 3) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = (1 / 2) ^ (s + 1) := e

/-- **Explicit unconditional shell discrepancy.**  For every odd `d < 2^b` and every
`L ≥ Lof b m s`, the tent mass of the subset sums with `d ∣ y` is within `2^L 2^-s` of
`A_1/d`. -/
theorem shell_discrepancy (b m s d L : ℕ) (hd : Odd d) (hdb : d < 2 ^ b) (hL : Lof b m s ≤ L) :
    |∑ S ∈ (range L).powerset,
        (if d ∣ CantorTent.yOf (∑ i ∈ S, (4 : ℕ) ^ i) then
          CantorTent.wT ((1 / 2) ^ (m + 3)) (((∑ i ∈ S, (4 : ℕ) ^ i : ℕ) : ℝ) / √2) else 0) -
      (∑ S ∈ (range L).powerset,
        CantorTent.wT ((1 / 2) ^ (m + 3)) (((∑ i ∈ S, (4 : ℕ) ^ i : ℕ) : ℝ) / √2)) / d| ≤
      2 ^ L * (1 / 2 : ℝ) ^ s := by
  have hd0 := hd.pos
  have hη : (0 : ℝ) < (1 / 2) ^ (m + 3) := by positivity
  have hη1 : ((1 : ℝ) / 2) ^ (m + 3) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  set D := 4 ^ eOf b m s with hDdef
  have hdec : ∀ k ∈ Icc (-(D : ℤ)) D, ¬ (d : ℤ) ∣ k →
      ‖∑ S ∈ (range L).powerset,
        CantorSmoothing.eC (k * (((∑ i ∈ S, (4 : ℕ) ^ i : ℕ) : ℝ) / (d * √2)))‖ ≤
        2 ^ L * (15 / 16) ^ tOf b m s := by
    intro k hk hdk
    have hk' : k.natAbs ≤ 4 ^ eOf b m s := by
      have h1 : (k.natAbs : ℤ) ≤ D := by
        rw [Int.natCast_natAbs]; exact abs_le.2 (mem_Icc.1 hk)
      exact_mod_cast h1
    exact cantor_nonres L d (eOf b m s) b (tOf b m s) hd hdb k hk' hdk hL
  have hpd := CantorJackson.per_divisor (range L).powerset (fun S => ∑ i ∈ S, (4 : ℕ) ^ i) d hd0
    _ hη hη1 D (2 ^ L * (15 / 16) ^ tOf b m s) (by positivity) hdec
  refine hpd.trans ?_
  rw [card_powerset, card_range]
  have hk := kappa_explicit b m s d hd0 hdb
  have hdc := decay_explicit b m s
  have h2L : (0 : ℝ) ≤ 2 ^ L := by positivity
  have a1 := mul_le_mul_of_nonneg_left hk h2L
  have a2 := mul_le_mul_of_nonneg_left hdc h2L
  have e : (2 : ℝ) ^ L * (1 / 2) ^ s = 2 ^ L * (1 / 2) ^ (s + 1) + 2 ^ L * (1 / 2) ^ (s + 1) := by
    rw [pow_succ]; ring
  push_cast at a1 ⊢
  rw [e]
  nlinarith [a1, a2]

end NormalNumbers.SqrtTwoRoutes.ShellDiscrepancy
