/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.EscapeBlocks

/-!
# The arithmetic fact separating the random control's variance spike from `1/√2`

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", off-resonance sieve).

* `control`: the stored dyadic random control angle (200 bits).
* `quadratic_floor`: `h ‖h/√2‖ ≥ 1/8` for EVERY `h ≥ 1` (`EscapeBlocks.dn_lower`).
* `measured_separation`: `479 ‖479 θ_control‖ < 1/30` while `479 ‖479/√2‖ > 1/5`.

**POSITIVE (kernel), exact.**  It stakes down the distinguishing arithmetic fact behind the h = 479
spike (`experiments`, `mode479_certificate.py`: 94.56% of the r = 20 variance); its effect
on the other Fourier coefficients stays open.
-/

namespace NormalNumbers.SqrtTwoRoutes.Mode479
open EscapeBlocks

/-- The control is exactly the dyadic angle in the saved random seed. -/
def control : ℚ :=
  328767900095338826834856315861407289993355085250137196208361 / 2^200

theorem control_near :
    0 < (98:ℝ) - 479*(control:ℝ) ∧ (98:ℝ) - 479*(control:ℝ) < 1/15000 := by
  norm_num [control]

/-- The exceptionally small normalized distance of the control is impossible at any
positive frequency for the quadratic angle. -/
theorem quadratic_floor (h : ℕ) (hh : 1 ≤ h) :
    (1:ℝ)/8 ≤ h * dn ((h:ℝ)/Real.sqrt 2) := by
  have h' : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hl := dn_lower h 1 hh (by decide)
  simp only [Nat.cast_one,one_mul,mul_one] at hl
  calc (1:ℝ)/8 ≤ h * (1 / (4*((h:ℝ)+1))) := by
          field_simp; linarith
       _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)

theorem measured_separation :
    479 * dn (479*(control:ℝ)) < 1/30 ∧
    (1:ℝ)/5 < 479 * dn (479/Real.sqrt 2) := by
  have ⟨h1,h2⟩ := control_near
  have hround : round (479*(control:ℝ)) = 98 := by
    rw [round_eq_iff]; norm_num; constructor <;> linarith
  constructor
  · rw [dn,hround]; norm_num
    rw [abs_of_nonpos (by linarith : 479*(control:ℝ)-98 ≤ 0)]; linarith
  · have h := dn_lower 479 1 (by decide) (by decide)
    norm_num at h
    linarith

end NormalNumbers.SqrtTwoRoutes.Mode479
