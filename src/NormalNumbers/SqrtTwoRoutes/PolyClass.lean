/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.ExponentFourRun

/-!
# The polynomial class: a polynomial fibbinary budget iff polynomial-log separation

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", fibbinary cover).

The fixed family `g(N) = A (N+1)^d`, explicit compositions first (2026-11-25).

* `dPkG A d`: the thirteen-packet design with norm function `g N = A (N+1)^d`.
* `budget_poly`: its four-run budget is at most `(A+2)^(e 4) K_m^((d+1)^4)`,
  `e 4 = 1 + D + D^2 + D^3`, `D = d + 1`, `K_m = 4096 (m+8) (log₂(2(m+8)) + 1)^2`
  (`y_(k+1) ≤ (A+2) y_k^D` for `y_k = Ub k + AA + 8L + BB + 2`, iterated four times).
* `phaseCoverAt_polyG`: `NormLowerG σ (A (N+1)^d)` gives that fibbinary cover.
* `normLowerG_of_sep`: `|q/σ - p| ≥ 2^-(A (log₂ q + 1)^d)` for all `q ≥ 1` gives it.
* `sep_of_poly`: conversely a cover at budget `C (m+1)^d` at every scale gives that separation
  with `A = C + 2` (`CoverNecessary.separation`; any labels).
* **`poly_iff`**: for `σ > 0`, fibbinary labels cover `1/σ` with a polynomial bit budget at every
  scale iff `1/σ` has polynomial-log separation `‖q/σ‖ ≥ 2^-(A (log₂ q + 1)^d)`.

**POSITIVE (kernel), a two-sided classification of polynomial covering.**  Scope: covering only;
polynomial is not linear (`ExponentCover.linear_iff` is the unrestricted linear class, and the
fibbinary linear rate stays OPEN even at `1/√2`).  The fibbinary condition costs only a
polynomial change of degree here: necessity holds for any labels.
-/

namespace NormalNumbers.SqrtTwoRoutes.PolyClass

open FourRun

/-- `g N = A (N+1)^d`. -/
def gp (A d N : ℕ) : ℕ := A * (N + 1) ^ d

theorem gp_mono (A d : ℕ) : Monotone (gp A d) := fun _ _ h =>
  Nat.mul_le_mul_left A (Nat.pow_le_pow_left (by omega) d)

/-- `dPk` with norm function `A (N+1)^d`. -/
noncomputable def dPkG (A d : ℕ) : Design :=
  ⟨dPk.w, dPk.np, dPk.ρn, dPk.ρn_nonneg, gp A d, gp_mono A d⟩

/-- Exponent of the four-fold composition: `e 0 = 0`, `e (k+1) = 1 + D e k`. -/
def ex (D : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => 1 + D * ex D k

theorem iterate_bound {M D : ℕ} {y : ℕ → ℕ} (h : ∀ k, y (k + 1) ≤ M * y k ^ D) :
    ∀ k, y k ≤ M ^ ex D k * y 0 ^ (D ^ k)
  | 0 => by simp [ex]
  | k + 1 => by
    have ih := iterate_bound h k
    calc y (k + 1) ≤ M * y k ^ D := h k
      _ ≤ M * (M ^ ex D k * y 0 ^ (D ^ k)) ^ D := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ih D)
      _ = M ^ ex D (k + 1) * y 0 ^ (D ^ (k + 1)) := by
        simp only [ex]; rw [mul_pow, ← pow_mul, ← pow_mul, pow_add, pow_one, pow_succ]; ring

/-- One restart under `gp A d`: `y_(k+1) ≤ (A+2) y_k^(d+1)`. -/
theorem restart_le (A d L k : ℕ) :
    Ub (dPkG A d) L (k + 1) + AA dPk L + 8 * L + BB dPk L + 2 ≤
      (A + 2) * (Ub (dPkG A d) L k + AA dPk L + 8 * L + BB dPk L + 2) ^ (d + 1) := by
  have hAA : AA (dPkG A d) L = AA dPk L := rfl
  have hBB : BB (dPkG A d) L = BB dPk L := rfl
  have e : Ub (dPkG A d) L (k + 1) = (Ub (dPkG A d) L k + AA dPk L) +
      A * (8 * L + (Ub (dPkG A d) L k + AA dPk L) + 1) ^ d + BB dPk L := by
    show (Ub (dPkG A d) L k + AA (dPkG A d) L) + gp A d (8 * L + (Ub (dPkG A d) L k +
      AA (dPkG A d) L)) + BB (dPkG A d) L = _
    rw [hAA, hBB]; rfl
  rw [e]
  generalize Ub (dPkG A d) L k = U
  set y := U + AA dPk L + 8 * L + BB dPk L + 2
  have hy1 : 1 ≤ y := by omega
  have hz : 8 * L + (U + AA dPk L) + 1 ≤ y := by omega
  have hp : (8 * L + (U + AA dPk L) + 1) ^ d ≤ y ^ d := Nat.pow_le_pow_left hz d
  have hyd : y ^ d ≤ y ^ (d + 1) := Nat.pow_le_pow_right hy1 (by omega)
  have hy : y ≤ y ^ (d + 1) := by
    calc y = y ^ 1 := (pow_one y).symm
      _ ≤ y ^ (d + 1) := Nat.pow_le_pow_right hy1 (by omega)
  have h1 : A * (8 * L + (U + AA dPk L) + 1) ^ d ≤ A * y ^ (d + 1) :=
    Nat.mul_le_mul_left A (hp.trans hyd)
  have : (A + 2) * y ^ (d + 1) = A * y ^ (d + 1) + 2 * y ^ (d + 1) := by ring
  rw [this]
  omega

/-- **The polynomial budget.** -/
theorem budget_poly (A d m : ℕ) :
    Ub (dPkG A d) (m + 8) 4 + AA (dPkG A d) (m + 8) ≤
      (A + 2) ^ ex (d + 1) 4 * (4096 * (m + 8) * (Nat.log 2 (2 * (m + 8)) + 1) ^ 2) ^
        ((d + 1) ^ 4) := by
  set L := m + 8
  set y : ℕ → ℕ := fun k => Ub (dPkG A d) L k + AA dPk L + 8 * L + BB dPk L + 2
  have hit := iterate_bound (M := A + 2) (D := d + 1) (y := y) (fun k => restart_le A d L k) 4
  have hK := budget_nearlin m
  rw [Ub_four_one dPk L fun _ => rfl] at hK
  have hy0 : y 0 ≤ 4096 * (m + 8) * (Nat.log 2 (2 * (m + 8)) + 1) ^ 2 := by
    show 1 + AA dPk L + 8 * L + (WW dPk L + 4 * L + 6) + 2 ≤ _
    have : AA dPk L = dPk.np L * GG dPk L := rfl
    omega
  have hAA : AA (dPkG A d) L = AA dPk L := rfl
  calc Ub (dPkG A d) L 4 + AA (dPkG A d) L ≤ y 4 := by simp only [y, hAA]; omega
    _ ≤ (A + 2) ^ ex (d + 1) 4 * y 0 ^ ((d + 1) ^ 4) := hit
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hy0 _)

/-- **Polynomial fibbinary cover** under `NormLowerG σ (A (N+1)^d)`. -/
theorem phaseCoverAt_polyG {σ : ℝ} {A d : ℕ} (hσ : 0 < σ)
    (hnorm : BadEvent.NormLowerG σ (gp A d)) (m : ℕ) :
    PhaseCoverAt σ ((A + 2) ^ ex (d + 1) 4 *
      (4096 * (m + 8) * (Nat.log 2 (2 * (m + 8)) + 1) ^ 2) ^ ((d + 1) ^ 4)) m := by
  intro x
  obtain ⟨F, hF, hFf, hk⟩ := phaseCoverAt_four_run (dPkG A d) hσ hnorm
    (fun L h p hh hp hb r => gridW_pk L h p hh hp hb r) goodNet_pk ρpk_le m x
  exact ⟨F, lt_of_lt_of_le hF (Nat.pow_le_pow_right (by norm_num) (budget_poly A d m)), hFf, hk⟩

/-- Polynomial-log separation of `1/σ`. -/
def PolySep (σ : ℝ) (A d : ℕ) : Prop :=
  ∀ q : ℕ, 0 < q → ∀ p : ℤ, 1 / 2 ^ (A * (Nat.log 2 q + 1) ^ d) ≤ |(q : ℝ) / σ - p|

theorem normLowerG_of_sep {σ : ℝ} {A d : ℕ} (h : PolySep σ A d) :
    BadEvent.NormLowerG σ (gp A d) := by
  intro N X hX hXN J _
  refine le_trans ?_ (h X hX J)
  apply one_div_le_one_div_of_le (by positivity)
  apply pow_le_pow_right₀ (by norm_num)
  have : Nat.log 2 X ≤ N := by
    have h1 : X < 2 ^ (N + 1) := lt_of_le_of_lt hXN (Nat.pow_lt_pow_right (by norm_num) (by omega))
    have := Nat.log_lt_of_lt_pow (by omega) h1
    omega
  exact Nat.mul_le_mul_left A (Nat.pow_le_pow_left (by omega) d)

theorem phaseCoverAt_mono {σ : ℝ} {n n' m : ℕ} (h : PhaseCoverAt σ n m) (hn : n ≤ n') :
    PhaseCoverAt σ n' m := fun x => by
  obtain ⟨F, hF, hFf, k, h1, h2⟩ := h x
  exact ⟨F, lt_of_lt_of_le hF (Nat.pow_le_pow_right (by norm_num) hn), hFf, k, h1, h2⟩

theorem cover_of_phaseCover {σ : ℝ} {n m : ℕ} (h : PhaseCoverAt σ n m) :
    CoverNecessary.Cover (1 / σ) (2 ^ n) m := fun y => by
  obtain ⟨F, hF, -, k, h1, h2⟩ := h y
  refine ⟨F, hF, k, ?_, ?_⟩ <;> rw [mul_one_div] <;> assumption

/-- **Necessity**: a polynomial budget at every scale gives polynomial-log separation. -/
theorem sep_of_poly {σ : ℝ} {C d : ℕ} (h : ∀ m, PhaseCoverAt σ (C * (m + 1) ^ d) m) :
    PolySep σ (C + 2) d := by
  intro q hq p
  set m := Nat.log 2 q
  have hq1 : 2 ^ m ≤ q := Nat.pow_log_le_self 2 (by omega)
  have hq2 : q < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) q
  have hs := CoverNecessary.separation (cover_of_phaseCover (h m)) q hq1 hq2 p
  rw [mul_one_div] at hs
  refine le_trans ?_ hs
  apply one_div_le_one_div_of_le (by positivity)
  push_cast
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  have h1 : 1 ≤ (m + 1) ^ d := Nat.one_le_pow _ _ (by omega)
  nlinarith

theorem K_le (m : ℕ) : 4096 * (m + 8) * (Nat.log 2 (2 * (m + 8)) + 1) ^ 2 ≤
    4096 * 2601 * (m + 1) ^ 3 := by
  have hl : Nat.log 2 (2 * (m + 8)) ≤ 2 * (m + 8) := (Nat.log_lt_self 2 (by omega)).le
  have h1 : (Nat.log 2 (2 * (m + 8)) + 1) ^ 2 ≤ (2 * (m + 8) + 1) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have h2 : (2 * (m + 8) + 1) ^ 2 ≤ 289 * (m + 1) ^ 2 := by nlinarith
  have h3 : m + 8 ≤ 9 * (m + 1) := by omega
  calc 4096 * (m + 8) * (Nat.log 2 (2 * (m + 8)) + 1) ^ 2
      ≤ 4096 * (9 * (m + 1)) * (289 * (m + 1) ^ 2) := by gcongr; exact h1.trans h2
    _ = 4096 * 2601 * (m + 1) ^ 3 := by ring

/-- **The polynomial class.** -/
theorem poly_iff {σ : ℝ} (hσ : 0 < σ) :
    (∃ C d : ℕ, ∀ m, PhaseCoverAt σ (C * (m + 1) ^ d) m) ↔ ∃ A d : ℕ, PolySep σ A d := by
  constructor
  · rintro ⟨C, d, h⟩; exact ⟨C + 2, d, sep_of_poly h⟩
  · rintro ⟨A, d, h⟩
    refine ⟨(A + 2) ^ ex (d + 1) 4 * (4096 * 2601) ^ ((d + 1) ^ 4), 3 * (d + 1) ^ 4, fun m => ?_⟩
    refine phaseCoverAt_mono (phaseCoverAt_polyG hσ (normLowerG_of_sep h) m) ?_
    calc (A + 2) ^ ex (d + 1) 4 * (4096 * (m + 8) * (Nat.log 2 (2 * (m + 8)) + 1) ^ 2) ^
          ((d + 1) ^ 4)
        ≤ (A + 2) ^ ex (d + 1) 4 * (4096 * 2601 * (m + 1) ^ 3) ^ ((d + 1) ^ 4) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (K_le m) _)
      _ = (A + 2) ^ ex (d + 1) 4 * (4096 * 2601) ^ ((d + 1) ^ 4) * (m + 1) ^ (3 * (d + 1) ^ 4) := by
          rw [mul_pow, ← pow_mul]; ring

end NormalNumbers.SqrtTwoRoutes.PolyClass
