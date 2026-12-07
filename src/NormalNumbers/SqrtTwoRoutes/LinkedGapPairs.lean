/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.PairWindow
import NormalNumbers.SqrtTwoRoutes.EscapeBlocks

/-!
# Linked bad gap pairs force a dyadic approximation

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", off-resonance sieve).

Bad pairs of the support recurrence carry labels `N_j = 2^j - F_i + F_k`; under the swap rule
`A_(j+1) = 2^j + B_j`, `B_(j+1) = A_j` two linked labels sum to `2^(j+1)`.
* `swap_sum`, `linked_error` (unconditional): linked labels give
  `dn (2^u θ) ≤ dn (A θ) + dn (B θ)` when `A + B = 2^u`.
* `floor`, `eventually_separated` (CONDITIONAL on the literature Prop `PairWindow.RidoutDyadic`):
  for algebraic irrational `θ`, `ε > 0` and `C`, at all large `u`, `A + B = 2^u` forces
  `max (dn (A θ)) (dn (B θ)) > C 2^(-2 ε u)`, with no bound on odd cofactors.

**POSITIVE (kernel), conditional.**  It disposes of the linked (dyadic) failure mode only.  The
universal linkage claim is FALSE (fib_bad_links; exact control for `1/√2`, `λ = 4/5`, `j = 10, 11`:
labels 1154 and 1970, sum 3124).  OPEN: the unlinked residue and the frequency of bad steps.
-/

namespace NormalNumbers.SqrtTwoRoutes.LinkedGapPairs
open EscapeBlocks

/-- Signed label of a pair of gap endpoints in the two parent supports. -/
def label (j : ℕ) (a b : ℤ) : ℤ := 2^j-a+b

theorem swap_sum (j : ℕ) (a b : ℤ) :
    label j a b + label (j+1) (2^j+b) a = 2^(j+1) := by
  unfold label; ring

/-- Two linked endpoint discrepancies give one approximation with a pure dyadic denominator. -/
theorem linked_error (θ : ℝ) (u : ℕ) (A B : ℤ) (link : A+B = 2^u) :
    ∃ P : ℤ, |(2:ℝ)^u*θ-P| ≤ dn (A*θ)+dn (B*θ) := by
  refine ⟨round ((A:ℝ)*θ)+round ((B:ℝ)*θ),?_⟩
  have eq : (A:ℝ)+B=2^u := by exact_mod_cast link
  rw [←eq,Int.cast_add]
  unfold dn
  calc _ = |((A:ℝ)*θ-round ((A:ℝ)*θ)) + ((B:ℝ)*θ-round ((B:ℝ)*θ))| := by congr 1; ring
       _ ≤ _ := abs_add_le _ _

/-- The project's ordinary dyadic Ridout input suffices, with no condition on the odd
parts of the individual labels. -/
theorem floor (hR : PairWindow.RidoutDyadic) {θ : ℝ} (ha : IsAlgebraic ℚ θ)
    (hi : Irrational θ) {ε : ℝ} (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ u (A B : ℤ), A+B=(2:ℤ)^u →
      c ≤ ((2:ℝ)^ε)^u * (dn (A*θ)+dn (B*θ)) := by
  obtain ⟨c,hc,hr⟩ := hR θ ha hi ε he
  refine ⟨c,hc,fun (u : ℕ) A B link => ?_⟩
  obtain ⟨P,hP⟩ := linked_error θ u A B link
  have hd := hr P u
  have exp_eq : (2:ℝ)^((1+ε)*(u:ℝ)) = 2^u * ((2:ℝ)^ε)^u := by
    rw [add_mul,one_mul,Real.rpow_add (by norm_num),Real.rpow_natCast,
      Real.rpow_mul (by norm_num),Real.rpow_natCast]
  rw [exp_eq] at hd
  have qpos : (0:ℝ)<2^u := by positivity
  have dev : |θ-(P:ℝ)/2^u| = |(2:ℝ)^u*θ-P| / 2^u := by
    rw [←abs_of_pos qpos,←abs_div,abs_of_pos qpos]
    congr 1; field_simp
  rw [dev] at hd
  have h := (div_le_div_iff₀ (by positivity) qpos).mp hd
  apply le_trans _ (mul_le_mul_of_nonneg_left hP (by positivity : 0 ≤ ((2:ℝ)^ε)^u))
  apply (mul_le_mul_iff_right₀ qpos).mp
  linarith

/-- At every sufficiently large level one of the two linked errors exceeds a prescribed
exponentially shrinking tolerance. -/
theorem eventually_separated (hR : PairWindow.RidoutDyadic) {θ : ℝ}
    (ha : IsAlgebraic ℚ θ) (hi : Irrational θ) {ε C : ℝ} (he : 0 < ε) :
    ∃ U : ℕ, ∀ u ≥ U, ∀ A B : ℤ, A+B=(2:ℤ)^u →
      C / ((2:ℝ)^ε)^(2*u) < max (dn (A*θ)) (dn (B*θ)) := by
  obtain ⟨c,hp,h⟩ := floor hR ha hi he
  let r := (2:ℝ)^ε
  have hr : 1<r := Real.one_lt_rpow (by norm_num) he
  obtain ⟨U,hU⟩ := pow_unbounded_of_one_lt (2*C/c) hr
  refine ⟨U,fun u hu A B link => ?_⟩
  have hb := h u A B link
  change c ≤ r^u * _ at hb
  have hru : 0 < r^u := pow_pos (by linarith) _
  have hu' := lt_of_lt_of_le hU (pow_le_pow_right₀ hr.le hu)
  rw [div_lt_iff₀ hp] at hu'
  change C/r^(2*u) < _
  rw [show 2*u = u+u by omega,pow_add,div_lt_iff₀ (by positivity)]
  have h₂ := mul_le_mul_of_nonneg_left (add_le_add (le_max_left (dn ((A:ℝ)*θ)) (dn ((B:ℝ)*θ)))
    (le_max_right (dn ((A:ℝ)*θ)) (dn ((B:ℝ)*θ)))) hru.le
  nlinarith [mul_le_mul_of_nonneg_right (hb.trans h₂) hru.le]

end NormalNumbers.SqrtTwoRoutes.LinkedGapPairs
