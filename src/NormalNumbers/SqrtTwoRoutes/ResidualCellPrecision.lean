/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib

/-!
# Residual cell precision: when a local residue sieve is blind

Read `docs/sqrt-two-routes/windowed-blocks.md` ("Diophantine controls").

Fix a prefix `A` and a refinement `D` (a 3360-cell times `2^L` edge choices).  If `M D ≤ 2 A`,
every residue class modulo `M` has an integer representative `R` placing `√(A² + R)` in EACH
refined cell `h` (`every_cell_has_residue`, stated without square roots).  So a sieve testing a
congruence of the residual `R_n = 2·4^n − A²` against the cell has no discriminating power below
that scale.  At `M ≥ 2A + 1` the residue determines `R` completely, which is evaluating the root.
Structured sieves in between (for example odd moduli updated recursively along prefixes) are left
open.  Scope: surrogate integers subject to local tests; the exact `R` is unique.
-/

namespace NormalNumbers.SqrtTwoRoutes.ResidualCellPrecision

/-- For a coarse residue test every refined cell is feasible: an integer with residue r modulo M
can be inserted as the remainder of the radicand. The inequalities also avoid square roots. -/
theorem every_cell_has_residue (A D M h r : ℤ) (hD : 0 < D) (hM : 0 < M)
    (hh : 0 ≤ h) (hscale : M*D ≤ 2*A) :
    ∃ z : ℤ,
      (A*D+h)^2 ≤ D^2*(A^2+(r+M*z)) ∧
      D^2*(A^2+(r+M*z)) < (A*D+h+1)^2 := by
  let S := D^2*M
  let T := (A*D+h)^2 - D^2*(A^2+r)
  have hS : 0 < S := by dsimp [S]; positivity
  have h₀ := Int.emod_nonneg T hS.ne'
  have h₁ := Int.emod_lt_of_pos T hS
  have hid := Int.emod_add_mul_ediv T S
  have hgap : D^2*M < 2*(A*D+h)+1 := by
    nlinarith [mul_le_mul_of_nonneg_right hscale hD.le]
  have hpoint : D^2*(A^2+(r+M*(T/S+1))) = (A*D+h)^2 + S - T%S := by
    calc D^2*(A^2+(r+M*(T/S+1))) = D^2*(A^2+r) + S*(T/S) + S := by
           dsimp only [S]; ring
         _ = D^2*(A^2+r) + T + S - T%S := by omega
         _ = _ := by unfold T; ring
  have hright : (A*D+h+1)^2 = (A*D+h)^2+2*(A*D+h)+1 := by ring
  change S < 2*(A*D+h)+1 at hgap
  exact ⟨T/S+1, by rw [hpoint]; omega, by rw [hpoint,hright]; omega⟩

/-- **The finite menu `M ≤ 255`, `D = 3360·2^L` with `L ≤ 4` is blind from position 23 on**
(the cutoff): `M D ≤ 2 ⌊2^n √2⌋`, with the floor in its integer
form `Nat.sqrt (2·4^n)`.  So `every_cell_has_residue` applies to every listed `(M, L)` for all `n ≥ 23`. -/
theorem menu_blind {n M L : ℕ} (hn : 23 ≤ n) (hM : M ≤ 255) (hL : L ≤ 4) :
    M * (3360 * 2 ^ L) ≤ 2 * Nat.sqrt (2 * 4 ^ n) := by
  have hL' : 2 ^ L ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) hL
  have hmenu : M * (3360 * 2 ^ L) ≤ 13708800 := by
    calc M * (3360 * 2 ^ L) ≤ 255 * (3360 * 2 ^ 4) := by gcongr
      _ = 13708800 := by norm_num
  have h23 : 2 ^ 23 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have h4 : 4 ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
  set t := 2 ^ n
  set m := 7 * t / 5
  have hm5 : 5 * m ≤ 7 * t := Nat.mul_div_le (7 * t) 5 |>.trans_eq' (by ring)
  have hm5' : 7 * t < 5 * m + 5 := by
    have := Nat.lt_div_mul_add (a := 7 * t) (show 0 < 5 by norm_num); simp only [m]; linarith
  have hsq : m * m ≤ 2 * 4 ^ n := by rw [h4]; nlinarith
  have hle : m ≤ Nat.sqrt (2 * 4 ^ n) := Nat.le_sqrt.2 hsq
  omega

/-- The blind range for the finite menu, in cell form. -/
theorem menu_every_cell {n M L : ℕ} (hn : 23 ≤ n) (hM0 : 0 < M) (hM : M ≤ 255) (hL : L ≤ 4)
    (h r : ℤ) (hh : 0 ≤ h) :
    ∃ z : ℤ, ((Nat.sqrt (2 * 4 ^ n) : ℤ) * (3360 * 2 ^ L) + h) ^ 2 ≤
        (3360 * 2 ^ L) ^ 2 * ((Nat.sqrt (2 * 4 ^ n) : ℤ) ^ 2 + (r + M * z)) ∧
      (3360 * 2 ^ L) ^ 2 * ((Nat.sqrt (2 * 4 ^ n) : ℤ) ^ 2 + (r + M * z)) <
        ((Nat.sqrt (2 * 4 ^ n) : ℤ) * (3360 * 2 ^ L) + h + 1) ^ 2 :=
  every_cell_has_residue _ _ _ h r (by positivity) (by exact_mod_cast hM0) hh
    (by have := menu_blind hn hM hL; linarith)

/-- Teeth: the cutoff is sharp for the top of the menu; at `n = 22` the inequality fails. -/
theorem menu_blind_fails_22 : ¬ (255 * (3360 * 2 ^ 4) ≤ 2 * Nat.sqrt (2 * 4 ^ 22)) := by
  decide +kernel

end NormalNumbers.SqrtTwoRoutes.ResidualCellPrecision
