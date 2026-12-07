/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib.NumberTheory.Pell
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic

/-!
# Return times of the Pell unit `3 + 2√2` modulo powers of two

Read `../../../MAZE.md` (row "Sqrt2 window: ... 14 specified multiples").
Two-adic half of the gap principle for
rate-two near-misses of `√2` (`PellGap`).

* **`fundamental`**: `unit = 3 + 2√2` is fundamental in `Pell.Solution₁ 2`.
* **`divisibility`**: `2^(s+1) ∣ (unit^n).y ↔ 2^s ∣ n`.
* **`return_index`**: if `X` is odd, `2^(s+1)` divides `Y` and `Y'`, and
  `Y' = (unit^n).y X + (unit^n).x Y`, then `2^s ∣ n`.
* **`exponent_gap`**: with moreover `n > 0`, `X ≥ 0`, `Y > 0` and `2^gap Y = (unit^n).y X +
  (unit^n).x Y`, one has `2^s ≤ gap`.
-/

namespace NormalNumbers.SqrtTwoRoutes.PellReturnGap
open Pell

def unit : Solution₁ 2 := Solution₁.mk 3 2 (by decide)

theorem fundamental : IsFundamental unit := by
  refine ⟨by decide, by decide, ?_⟩
  intro b hb
  change 3 ≤ b.x
  by_contra! h
  have hx : b.x = 2 := by omega
  have he := b.prop
  rw [hx] at he
  omega

private theorem residues (n : ℕ) :
    (unit^n).x % 2 = 1 ∧ (unit^n).y % 4 = 2 * ((n:ℤ)%2) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ,Pell.Solution₁.x_mul,Pell.Solution₁.y_mul]
    change ((unit^n).x * 3 + 2*((unit^n).y*2))%2 = 1 ∧
      ((unit^n).x*2+(unit^n).y*3)%4 = 2*((↑(n+1):ℤ)%2)
    push_cast
    omega

/-- The off-diagonal coefficient of (3+2√2)^n has exactly one more factor
of two than n, in a threshold form valid also when n is zero. -/
theorem divisibility (s n : ℕ) :
    (2:ℤ)^(s+1) ∣ (unit^n).y ↔ 2^s ∣ n := by
  induction s generalizing n with
  | zero =>
    have h := (residues n).2
    simp only [zero_add,pow_one,pow_zero,one_dvd,iff_true]
    omega
  | succ s ih =>
    by_cases he : 2 ∣ n
    · obtain ⟨j,rfl⟩ := he
      have hr : (unit^(2*j)).y = 2*((unit^j).x*(unit^j).y) := by
        rw [two_mul,pow_add,Pell.Solution₁.y_mul]
        ring
      have ho : Odd (unit^j).x := by
        have := (residues j).1
        exact ⟨(unit^j).x / 2,by omega⟩
      have cp : IsCoprime ((2:ℤ)^(s+1)) (unit^j).x :=
        (Int.isCoprime_two_left.mpr ho).pow_left
      rw [hr,pow_succ' (2:ℤ) (s+1),pow_succ' (2:ℕ) s]
      simpa only [Int.mul_dvd_mul_iff_left (by decide : (2:ℤ) ≠ 0),
        Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)] using
        (show (2:ℤ)^(s+1) ∣ (unit^j).x*(unit^j).y ↔ 2^s ∣ j from
          ⟨fun h => (ih j).mp (cp.dvd_of_dvd_mul_left h),
           fun h => dvd_mul_of_dvd_right ((ih j).mpr h) _⟩)
    · have hr := (residues n).2
      have h4 : ¬ (4:ℤ) ∣ (unit^n).y := by omega
      have hz : (2:ℤ)^2 ∣ 2^(s+1+1) := pow_dvd_pow _ (by omega)
      have hn : (2:ℕ)^1 ∣ 2^(s+1) := pow_dvd_pow _ (by omega)
      exact ⟨fun h => False.elim (h4 (hz.trans h)),fun h => False.elim (he (hn.trans h))⟩

/-- An orbit segment whose two vertical coordinates are multiples of 2^(s+1),
starting at an odd horizontal coordinate, spans a multiple of 2^s unit steps. -/
theorem return_index {s n : ℕ} {X Y Y' : ℤ} (oddX : Odd X)
    (start : (2:ℤ)^(s+1) ∣ Y) (finish : (2:ℤ)^(s+1) ∣ Y')
    (step : Y' = (unit^n).y * X + (unit^n).x * Y) : 2^s ∣ n := by
  apply (divisibility s n).mp
  have cp : IsCoprime ((2:ℤ)^(s+1)) X := (Int.isCoprime_two_left.mpr oddX).pow_left
  apply cp.dvd_of_dvd_mul_right
  rw [step] at finish
  exact (dvd_add_left (dvd_mul_of_dvd_right start _)).mp finish

private theorem growth (n : ℕ) : (2:ℤ)^n ≤ (unit^n).x ∧ 0 ≤ (unit^n).y := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ unit,Pell.Solution₁.x_mul,Pell.Solution₁.y_mul,pow_succ (2:ℤ)]
    change (2:ℤ)^n*2 ≤ (unit^n).x*3+2*((unit^n).y*2) ∧ 0 ≤ (unit^n).x*2+(unit^n).y*3
    have hp : (0:ℤ) ≤ 2^n := by positivity
    omega

/-- Same multiplier and reduced odd horizontal coordinate: the jump in dyadic
exponents between distinct norm-orbit points is at least 2^s if the first
vertical coordinate is divisible by 2^(s+1). -/
theorem exponent_gap {s n gap : ℕ} {X Y : ℤ} (hn : 0<n)
    (oddX : Odd X) (hX : 0 ≤ X) (hY : 0 < Y) (start : (2:ℤ)^(s+1) ∣ Y)
    (step : (2:ℤ)^gap * Y = (unit^n).y*X + (unit^n).x*Y) :
    2^s ≤ gap := by
  have hd := return_index oddX start (dvd_mul_of_dvd_right start ((2:ℤ)^gap)) step
  have h₁ : 2^s ≤ n := Nat.le_of_dvd hn hd
  have gr := growth n
  have hp : (2:ℤ)^n * Y ≤ 2^gap * Y := by
    rw [step]
    exact (mul_le_mul_of_nonneg_right gr.1 hY.le).trans (le_add_of_nonneg_left (mul_nonneg gr.2 hX))
  have h₂ : (2:ℤ)^n ≤ 2^gap := le_of_mul_le_mul_right hp hY
  exact h₁.trans ((pow_le_pow_iff_right₀ (by decide : (1:ℤ)<2)).mp h₂)

end NormalNumbers.SqrtTwoRoutes.PellReturnGap
