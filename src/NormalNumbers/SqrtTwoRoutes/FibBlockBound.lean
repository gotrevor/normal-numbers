/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.EscapeBlocks

/-!
# Four-bit cancellation for the full fibbinary family

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", off-resonance sieve).

The fibbinary character sum is a product of transfer matrices `step u = [[1, e(u)], [1, 0]]`
(row = previous bit, column = chosen bit; the `1 → 1` transition has weight zero), dominated
entrywise by the path-count matrix `count = [[1, 1], [1, 0]]`.
* `four`: a four-bit block whose second phase is at distance `≥ 1/8` from an integer contracts every
  entry relative to `count^4` by `39/40`.
* `product_bound`, `row_bound`: `k` disjoint such blocks give the factor `(39/40)^k`.

**POSITIVE (kernel), exact.**  It transfers escape counts to full fibbinary density at a constant
cost.  OPEN: the bridge from the digit automaton to the integer-indexed character sum, and the
supply of escape blocks at the relevant scales (none at a positive density at `P = 1`).
-/

namespace NormalNumbers.SqrtTwoRoutes.FibBlockBound
open EscapeBlocks Matrix Finset

abbrev CM := Matrix (Fin 2) (Fin 2) ℂ
abbrev RM := Matrix (Fin 2) (Fin 2) ℝ

/-- Row = previous bit, column = chosen bit. The forbidden 1-to-1 transition has weight zero. -/
noncomputable def step (u : ℝ) : CM := !![1, ee u; 1, 0]
def count : RM := !![1,1;1,0]

private def major (A : CM) (B : RM) := ∀ i j, ‖A i j‖ ≤ B i j

private theorem major_mul {A C : CM} {B D : RM} (h : major A B) (h' : major C D) :
    major (A*C) (B*D) := by
  intro i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
  rw [norm_mul]
  exact mul_le_mul (h i k) (h' k j) (norm_nonneg _) ((norm_nonneg _).trans (h i k))

private theorem step_major (u : ℝ) : major (step u) count := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [step,count,norm_ee]

/-- Four bits, with the second an escape. Fixing both outside states preserves the two
choices 000 and 010 for the first three positions, even when the fourth bit is fixed to one. -/
theorem four (u v w t : ℝ) (hv : 1/8 ≤ dn v) :
    major (step u * step v * step w * step t) ((39/40:ℝ) • (count^4)) := by
  have hv' := one_add_bound v hv
  have h3 (x : ℝ) : ‖(1+ee v)+ee x‖ ≤ 23/8 := by
    have b := norm_add_le (1+ee v) (ee x)
    rw [norm_ee] at b; linarith
  have h5 : ‖(((1+ee v)+ee u)+ee w)+ee u*ee w‖ ≤ 39/8 := by
    have b := norm_add_le ((1+ee v)+ee u) (ee w)
    have c := norm_add_le (((1+ee v)+ee u)+ee w) (ee u*ee w)
    rw [norm_ee] at b; rw [norm_mul,norm_ee,norm_ee] at c; linarith [h3 u]
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [step,count, pow_succ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply]
  · convert h5 using 1; congr 1; ring
  · rw [norm_ee,mul_one,show 1+ee u+ee v=1+ee v+ee u by ring]; linarith [h3 u]
  · calc _ = ‖(1+ee v)+ee w‖ := by congr 1
         _ ≤ _ := by linarith [h3 w]
  · rw [norm_ee,mul_one]; linarith

/-- A partition of the actual digit positions into arbitrary single bits and disjoint
four-bit blocks with an escape at their second bit. -/
inductive Blocks : List ℝ → ℕ → Prop
  | nil : Blocks [] 0
  | skip (u : ℝ) {l k} : Blocks l k → Blocks (u::l) k
  | takeFour (u v w t : ℝ) {l k} : 1/8 ≤ dn v → Blocks l k → Blocks (u::v::w::t::l) (k+1)

theorem product_bound {l k} (h : Blocks l k) :
    ∀ i j, ‖((l.map step).prod) i j‖ ≤ (39/40:ℝ)^k * (count^l.length) i j := by
  have h' : major (l.map step).prod ((39/40:ℝ)^k • (count^l.length)) := by
    induction h with
    | nil =>
      intro i j
      by_cases h : i=j <;> simp [h]
    | skip u h ih =>
      have hb := major_mul (step_major u) ih
      simpa only [List.map_cons,List.prod_cons,List.length_cons, pow_succ', Matrix.mul_smul]
        using hb
    | @takeFour u v w t l k hv h ih =>
      have hb := major_mul (four u v w t hv) ih
      simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul] at hb
      simp only [List.map_cons,List.prod_cons,List.length_cons]
      rw [show l.length + 1 + 1 + 1 + 1 = 4 + l.length by omega, pow_add count, pow_succ (39/40:ℝ)]
      simpa only [mul_assoc] using hb
  exact h'

/-- Summing over the two possible last bits counts all admissible paths. -/
theorem row_bound {l k} (h : Blocks l k) (i : Fin 2) :
    ‖((l.map step).prod) i 0 + ((l.map step).prod) i 1‖ ≤
      (39/40:ℝ)^k * ((count^l.length) i 0 + (count^l.length) i 1) := by
  rw [mul_add]
  exact (norm_add_le _ _).trans (add_le_add (product_bound h i 0) (product_bound h i 1))

end NormalNumbers.SqrtTwoRoutes.FibBlockBound
