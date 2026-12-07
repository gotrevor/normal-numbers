/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FourRun
import NormalNumbers.SqrtTwoRoutes.ExponentCover
import NormalNumbers.EConvergents.AllDenominators

/-!
# The four-run cover under a general norm exponent, and the `e` interface

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", fibbinary cover).

`FourRun` now takes the norm exponents from the design: `BadEvent.NormLowerAB σ a b`
(`|X/σ - J| < 1/2` forces `|X/σ - J| ≥ 2^-a X^-b`) moves a bad event's predetermined endpoint
to `T = (b+1) u' + W + 8 b L + a + 1` (`BadEvent.run_end_ab`), so the restart recursion is
`Ub (k+1) = (b+1) (Ub k + AA) + BB` with four restarts (`FourRun.Ub_four`).

* `dPkAB a b`: the thirteen-packet design `FourRun.dPk` with exponents `(a, b)`.
* `budget_ab`: its four-run budget is at most `(b+2)^4 ((b+1) B₁ + a)`, `B₁` the `dPk` budget.
* `phaseCoverAt_nearlin_ab`: `NormLowerAB σ a b` gives
  `PhaseCoverAt σ ((b+2)^5 K_m + (b+2)^4 a) m`, `K_m = 4096 (m+8) (log₂(2(m+8)) + 1)^2`,
  i.e. `O_(a,b)(m log^2 m)` bits.
* `EApprox`: `|q e - p| ≥ 1/(256 q^2)` for all `q ≥ 1`; `eApprox` discharges it by
  `EConvergents.all_lower_le` (modules `EConvergents.Leaping`, `DyadicLower`,
  `AllDenominators`).  `normLowerAB_e`: it gives
  `NormLowerAB (exp (-1)) 8 2`, since `X / exp (-1) = X e`.
* `mulCoverAt_nearlin_e`: under `EApprox`, fibbinary `F` with `F e mod 1` in every window of
  width `2^-(m+5)`, at budget `1024 K_m + 2048`; `fibCover_e` is the unconditional form.
* `cover_e`: for comparison, UNRESTRICTED natural labels cover `e` at `3m + 25` bits
  (`ExponentCover.cover_of_exponent`, `a = 8`, `s = 2`).

**POSITIVE (kernel, unconditional).**  `phaseCoverAt_nearlin_ab` is stated under its norm
hypothesis; `fibCover_e` and `cover_e` are unconditional.  Scope: covering
only, the fibbinary label set chosen for the `1/√2` text, no digit or recurrence claim about
`e`.  Extends the mechanism beyond bounded-type algebraic phases.
-/

namespace NormalNumbers.SqrtTwoRoutes.ExponentFourRun

open FourRun

/-- `dPk` with norm exponents `(a, b)`. -/
noncomputable def dPkAB (a b : ℕ) : Design :=
  ⟨dPk.w, dPk.np, dPk.ρn, dPk.ρn_nonneg, fun N => a + b * N,
    fun _ _ h => Nat.add_le_add_left (Nat.mul_le_mul_left b h) a⟩

theorem gridW_pkAB (a b : ℕ) : GridW (dPkAB a b) := fun L h p hh hp hb r =>
  gridW_pk L h p hh hp hb r

theorem goodNet_pkAB {σ : ℝ} (a b : ℕ) : GoodNet σ (dPkAB a b) := goodNet_pk

theorem ρpkAB_le (a b : ℕ) : ∀ L, (dPkAB a b).ρn L ≤ 2 * (1 / 2) ^ L := ρpk_le

theorem geom_le (c : ℕ) : 1 + c + c ^ 2 + c ^ 3 + c ^ 4 ≤ (c + 1) ^ 4 := by
  ring_nf; nlinarith [Nat.zero_le c, Nat.zero_le (c ^ 2), Nat.zero_le (c ^ 3)]

theorem four_le (b A B : ℕ) :
    (b + 1) ^ 4 + (1 + (b + 1) + (b + 1) ^ 2 + (b + 1) ^ 3 + (b + 1) ^ 4) * A +
      (1 + (b + 1) + (b + 1) ^ 2 + (b + 1) ^ 3) * B ≤ (b + 2) ^ 4 * (1 + A + B) := by
  have hc4 : (b + 1) ^ 4 ≤ (b + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have hs4 := geom_le (b + 1)
  rw [show b + 1 + 1 = b + 2 by ring] at hs4
  have hs3 : 1 + (b + 1) + (b + 1) ^ 2 + (b + 1) ^ 3 ≤ (b + 2) ^ 4 := by omega
  rw [mul_add, mul_add, mul_one]
  exact Nat.add_le_add (Nat.add_le_add hc4 (Nat.mul_le_mul_right _ hs4))
    (Nat.mul_le_mul_right _ hs3)

/-- **The `(a, b)` budget against the `dPk` budget.** -/
theorem budget_ab (a b L : ℕ) : Ub (dPkAB a b) L 4 + AA (dPkAB a b) L ≤
    (b + 2) ^ 4 * ((b + 1) * (Ub dPk L 4 + AA dPk L) + a) := by
  rw [Ub_four (dPkAB a b) L (a := a) (b := b) (fun _ => rfl), Ub_four_one dPk L fun _ => rfl]
  have hA : (dPkAB a b).np L * GG (dPkAB a b) L = dPk.np L * GG dPk L := rfl
  have hW : WW (dPkAB a b) L = WW dPk L := rfl
  rw [hA, hW]
  generalize dPk.np L * GG dPk L = A
  generalize WW dPk L = W
  have step2 : 1 + A + (W + 8 * b * L + 4 * L + a + 6) ≤
      (b + 1) * (16 + 31 * A + 15 * (W + 12 * L + 8)) + a := by
    ring_nf; omega
  exact (four_le b A _).trans (Nat.mul_le_mul_left _ step2)

/-- **Near-linear cover under `NormLowerAB σ a b`.** -/
theorem phaseCoverAt_nearlin_ab {σ : ℝ} {a b : ℕ} (hσ : 0 < σ)
    (hnorm : BadEvent.NormLowerAB σ a b) (m : ℕ) :
    PhaseCoverAt σ ((b + 2) ^ 5 * (4096 * (m + 8) * (Nat.log 2 (2 * (m + 8)) + 1) ^ 2) +
      (b + 2) ^ 4 * a) m := by
  intro x
  obtain ⟨F, hF, hFf, hk⟩ := phaseCoverAt_four_run (dPkAB a b) hσ
    (BadEvent.normLowerG_of_AB hnorm) (gridW_pkAB a b)
    (goodNet_pkAB a b) (ρpkAB_le a b) m x
  refine ⟨F, lt_of_lt_of_le hF (Nat.pow_le_pow_right (by norm_num) ?_), hFf, hk⟩
  refine (budget_ab a b (m + 8)).trans ?_
  have hK := budget_nearlin m
  generalize 4096 * (m + 8) * (Nat.log 2 (2 * (m + 8)) + 1) ^ 2 = K at hK ⊢
  generalize Ub dPk (m + 8) 4 + AA dPk (m + 8) = U at hK ⊢
  have h1 : (b + 1) * U ≤ (b + 2) * K := Nat.mul_le_mul (by omega) hK
  calc (b + 2) ^ 4 * ((b + 1) * U + a) ≤ (b + 2) ^ 4 * ((b + 2) * K + a) :=
        Nat.mul_le_mul_left _ (by omega)
    _ = (b + 2) ^ 5 * K + (b + 2) ^ 4 * a := by ring

/-- **The `e` input, named.** -/
def EApprox : Prop :=
  ∀ q : ℕ, 0 < q → ∀ p : ℤ, 1 / (256 * (q : ℝ) ^ 2) ≤ |q * Real.exp 1 - p|

theorem div_exp_neg_one (X : ℝ) : X / Real.exp (-1) = X * Real.exp 1 := by
  rw [Real.exp_neg, div_inv_eq_mul]

theorem normLowerAB_e (hE : EApprox) : BadEvent.NormLowerAB (Real.exp (-1)) 8 2 := by
  intro X hX J _
  rw [div_exp_neg_one]
  have := hE X hX J
  norm_num at this ⊢
  exact this

/-- **Near-linear fibbinary cover of `F e mod 1`**, conditional on `EApprox`. -/
theorem mulCoverAt_nearlin_e (hE : EApprox) (m : ℕ) (x : ℝ) :
    ∃ F : ℕ, F < 2 ^ (1024 * (4096 * (m + 8) * (Nat.log 2 (2 * (m + 8)) + 1) ^ 2) + 2048) ∧
      FibWitness.Fib F ∧ ∃ k : ℤ,
        x ≤ (F : ℝ) * Real.exp 1 + k ∧ (F : ℝ) * Real.exp 1 + k ≤ x + 1 / 2 ^ (m + 5) := by
  obtain ⟨F, hF, hFf, k, h1, h2⟩ :=
    phaseCoverAt_nearlin_ab (Real.exp_pos (-1)) (normLowerAB_e hE) m x
  rw [div_exp_neg_one] at h1 h2
  exact ⟨F, by norm_num at hF; exact hF, hFf, k, h1, h2⟩

theorem eApprox : EApprox := fun q hq p => EConvergents.all_lower_le q hq p

/-- **Near-linear fibbinary cover of `F e mod 1`**, unconditionally. -/
theorem fibCover_e (m : ℕ) (x : ℝ) :
    ∃ F : ℕ, F < 2 ^ (1024 * (4096 * (m + 8) * (Nat.log 2 (2 * (m + 8)) + 1) ^ 2) + 2048) ∧
      FibWitness.Fib F ∧ ∃ k : ℤ,
        x ≤ (F : ℝ) * Real.exp 1 + k ∧ (F : ℝ) * Real.exp 1 + k ≤ x + 1 / 2 ^ (m + 5) :=
  mulCoverAt_nearlin_e eApprox m x

/-- **Unrestricted labels at `e`**: `3m + 25` bits. -/
theorem cover_e (m : ℕ) : CoverNecessary.Cover (Real.exp 1) (2 ^ (3 * m + 25)) m := by
  have h := ExponentCover.cover_of_exponent (a := 8) (s := 2) (α := Real.exp 1)
    (fun q hq p => by
      have := eApprox q hq p; norm_num at this ⊢; exact this) m
  rwa [show (2 + 1) * (m + 5) + 8 + 2 = 3 * m + 25 by ring] at h

end NormalNumbers.SqrtTwoRoutes.ExponentFourRun
