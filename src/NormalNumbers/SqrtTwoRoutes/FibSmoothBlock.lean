/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FibIntegerSum

/-!
# Smooth four-bit contraction for the fibbinary sum

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", off-resonance sieve).

`FibBlockBound.four` contracts a four-bit block by `39/40` once its second phase escapes
(`dn v ≥ 1/8`).  The same triangle inequality, keeping `‖1 + e(v)‖` instead of bounding it,
gives a factor that depends continuously on the second phase:
* `four_smooth`: every entry of `step u * step v * step w * step t` is at most
  `(3 + ‖1 + e(v)‖)/5` times the matching entry of `count^4` (factor `3/5` at `v = 1/2`).
* `SBlocks`, `product_bound_smooth`: disjoint blocks multiply their factors; single bits cost 1.
* `integer_bound_smooth`: the bound for the actual sum over the no-11 integers below `2^n`.

**POSITIVE (kernel), exact.**  It sharpens the constant: every block contributes, with no
threshold.  Numerically (exact DP packing, n = 16..28, `h ≤ 2^(n/2)`) it explains about 22% of
the true log-cancellation against 1.7% for `39/40`; it does not reach the worst `h`
(n = 28: bound -1.24 bits, truth -5.49).  OPEN: the escape supply at the worst `h`.
-/

namespace NormalNumbers.SqrtTwoRoutes.FibSmoothBlock
open FibBlockBound FibIntegerSum EscapeBlocks Finset Matrix

/-- The contraction factor of a four-bit block with second phase `v`. -/
noncomputable def fac (v : ℝ) : ℝ := (3 + ‖1 + ee v‖) / 5

theorem norm_one_add_le (v : ℝ) : ‖1 + ee v‖ ≤ 2 := by
  have b := norm_add_le (1 : ℂ) (ee v)
  rw [norm_ee, norm_one] at b; linarith

theorem fac_le_one (v : ℝ) : fac v ≤ 1 := by
  unfold fac; linarith [norm_one_add_le v]

theorem fac_nonneg (v : ℝ) : 0 ≤ fac v := by
  unfold fac; positivity

/-- Smooth version of `FibBlockBound.four`: no escape threshold. -/
theorem four_smooth (u v w t : ℝ) (i j : Fin 2) :
    ‖(step u * step v * step w * step t) i j‖ ≤ fac v * (count^4) i j := by
  have hc := norm_one_add_le v
  have h3 (x : ℝ) : ‖(1+ee v)+ee x‖ ≤ ‖1 + ee v‖ + 1 := by
    have b := norm_add_le (1+ee v) (ee x)
    rw [norm_ee] at b; linarith
  have h5 : ‖(((1+ee v)+ee u)+ee w)+ee u*ee w‖ ≤ ‖1 + ee v‖ + 3 := by
    have b := norm_add_le ((1+ee v)+ee u) (ee w)
    have c := norm_add_le (((1+ee v)+ee u)+ee w) (ee u*ee w)
    rw [norm_ee] at b; rw [norm_mul,norm_ee,norm_ee] at c; linarith [h3 u]
  unfold fac
  fin_cases i <;> fin_cases j <;>
    norm_num [step,count, pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
  · have e : ‖1 + ee u + ee v + (1 + ee u) * ee w‖ =
        ‖(((1+ee v)+ee u)+ee w)+ee u*ee w‖ := by congr 1; ring
    rw [e]; linarith
  · rw [norm_ee,mul_one,show 1+ee u+ee v=1+ee v+ee u by ring]; linarith [h3 u]
  · calc _ = ‖(1+ee v)+ee w‖ := by congr 1
         _ ≤ _ := by linarith [h3 w]
  · rw [norm_ee,mul_one]; linarith

/-- Disjoint four-bit blocks with accumulated smooth factor `c`. -/
inductive SBlocks : List ℝ → ℝ → Prop
  | nil : SBlocks [] 1
  | skip (u : ℝ) {l c} : SBlocks l c → SBlocks (u::l) c
  | takeFour (u v w t : ℝ) {l c} : SBlocks l c → SBlocks (u::v::w::t::l) (fac v * c)

theorem SBlocks.nonneg {l c} (h : SBlocks l c) : 0 ≤ c := by
  induction h with
  | nil => norm_num
  | skip _ _ ih => exact ih
  | takeFour _ v _ _ _ ih => exact mul_nonneg (fac_nonneg v) ih

private theorem major_mul' {A C : CM} {B D : RM}
    (h : ∀ i j, ‖A i j‖ ≤ B i j) (h' : ∀ i j, ‖C i j‖ ≤ D i j) :
    ∀ i j, ‖(A*C) i j‖ ≤ (B*D) i j := by
  intro i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
  rw [norm_mul]
  exact mul_le_mul (h i k) (h' k j) (norm_nonneg _) ((norm_nonneg _).trans (h i k))

private theorem step_le (u : ℝ) (i j : Fin 2) : ‖step u i j‖ ≤ count i j := by
  fin_cases i <;> fin_cases j <;> simp [step,count,norm_ee]

private theorem four_major (u v w t : ℝ) (i j : Fin 2) :
    ‖(step u * step v * step w * step t) i j‖ ≤ (fac v • count^4) i j := by
  rw [Matrix.smul_apply, smul_eq_mul]; exact four_smooth u v w t i j

theorem product_bound_smooth {l c} (h : SBlocks l c) (i j : Fin 2) :
    ‖((l.map step).prod) i j‖ ≤ c * (count^l.length) i j := by
  have h' : ∀ i j, ‖((l.map step).prod) i j‖ ≤ (c • count^l.length) i j := by
    induction h with
    | nil =>
      intro i j
      by_cases h : i=j <;> simp [h]
    | skip u h ih =>
      have hb := major_mul' (step_le u) ih
      simpa only [List.map_cons,List.prod_cons,List.length_cons, pow_succ', Matrix.mul_smul]
        using hb
    | @takeFour u v w t l c h ih =>
      have hb := major_mul' (four_major u v w t) ih
      simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul] at hb
      simp only [List.map_cons,List.prod_cons,List.length_cons]
      rw [show l.length + 1 + 1 + 1 + 1 = 4 + l.length by omega, pow_add count]
      rw [mul_comm (fac v) c]
      simpa only [mul_assoc] using hb
  simpa [Matrix.smul_apply] using h' i j

private theorem length_phases' (n : ℕ) (x : ℝ) : (phases n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [phases,ih]

private theorem zero_matrix' (n : ℕ) :
    ((phases n 0).map step).prod = Complex.ofRealHom.mapMatrix (count^n) := by
  induction n with
  | zero => simp [phases]
  | succ n ih =>
    have hz : step 0 = Complex.ofRealHom.mapMatrix count := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [step,count,ee,RingHom.mapMatrix_apply]
    simp [phases,pow_succ',hz,ih]

/-- The smooth block bound for the actual sum over the no-11 integers below `2^n`. -/
theorem integer_bound_smooth {n : ℕ} {x c : ℝ} (h : SBlocks (phases n x) c) :
    ‖∑ a ∈ (range (2^n)).filter (fun a => a &&& (a >>> 1) = 0), ee (a*x)‖ ≤
      c * ((range (2^n)).filter (fun a => a &&& (a >>> 1) = 0)).card := by
  have hd : digits n 0 = (range (2^n)).filter (fun a => a &&& (a >>> 1) = 0) := by
    simp [digits]
  rw [← hd]
  change ‖coeff n 0 x‖ ≤ _
  have hc := coeff_eq n 0 0
  rw [zero_matrix'] at hc
  have hr := congrArg Complex.re hc
  simp [coeff,ee,RingHom.mapMatrix_apply] at hr
  rw [coeff_eq,hr]
  have b0 := product_bound_smooth h 0 0
  have b1 := product_bound_smooth h 0 1
  rw [length_phases'] at b0 b1
  rw [mul_add]
  exact (norm_add_le _ _).trans (add_le_add b0 b1)

end NormalNumbers.SqrtTwoRoutes.FibSmoothBlock
