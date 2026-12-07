/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FibBlockBound
import NormalNumbers.SqrtTwoRoutes.FibCover

/-!
# The integer-indexed fibbinary sum is the transfer-matrix row sum

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", off-resonance sieve).

* `coeff_eq`: `∑_{a ∈ digits n i} e(a x)` equals the row-`i` sum of the product of
  `FibBlockBound.step` over the phases `x, 2x, …, 2^(n-1) x` (low bit first).
* `integer_bound`: a `Blocks` certificate with `k` escape blocks on those phases bounds the sum over
  exactly `range (2^n)` filtered to no-11 integers by `(39/40)^k` times that finset's card.

**POSITIVE (kernel), exact.**  It closes the bridge left open in `FibBlockBound`: the block bound
is a bound on the actual integer-indexed sum (take `x = h θ`).  OPEN: enough escape blocks, at the
scales coverage needs, to make `(39/40)^k` small.  Numerically (fib_block_explained) the fixed
scalar explains about 1.7% of the true log-cancellation at n = 16..28.
-/

namespace NormalNumbers.SqrtTwoRoutes.FibIntegerSum
open FibBlockBound FibCover EscapeBlocks Finset Matrix

/-- With preceding bit one, the new low bit must be zero. -/
def digits (n : ℕ) (i : Fin 2) : Finset ℕ := (range (2^n)).filter fun a =>
  a &&& (a >>> 1) = 0 ∧ (i = 0 ∨ a%2 = 0)

private def ev (a : ℕ) := 2*a
private def od (a : ℕ) := 2*a+1

private theorem peel (n : ℕ) (i : Fin 2) :
    digits (n+1) i = (digits n 0).image ev ∪ (if i=0 then (digits n 1).image od else ∅) := by
  ext a
  simp only [digits,mem_filter,mem_range,mem_union,mem_image, true_or, and_true,
    show (1 : Fin 2) ≠ 0 by decide, false_or]
  rw [pow_succ]
  constructor
  · rintro ⟨ha,hf,hi⟩
    have hh := fib_div_two a hf
    rcases Nat.mod_two_eq_zero_or_one a with he | ho
    · left; exact ⟨a/2, ⟨by omega,hh⟩, by unfold ev; omega⟩
    · have h0 : i=0 := hi.resolve_right (by omega)
      right; rw [if_pos h0,mem_image]
      exact ⟨a/2, by
        simp only [mem_filter,mem_range]; exact ⟨by omega, hh,fib_odd_half_even a hf ho⟩,
        by unfold od; omega⟩
  · rintro (⟨b,⟨hb,hf⟩,rfl⟩ | hn)
    · exact ⟨by unfold ev; omega, fib_two_mul b hf, Or.inr (by simp [ev])⟩
    · split at hn
      · rename_i hi
        obtain ⟨b,hb,rfl⟩ := mem_image.mp hn
        obtain ⟨hl,hf,he⟩ := mem_filter.mp hb
        have hl' := mem_range.mp hl
        have h4 := fib_four_mul_add_one _ (fib_div_two b hf)
        have eq : od b = 4*(b/2)+1 := by unfold od; omega
        exact ⟨by unfold od; omega, eq ▸ h4, Or.inl hi⟩
      · simp at hn

private theorem disj (n : ℕ) : Disjoint ((digits n 0).image ev) ((digits n 1).image od) := by
  apply disjoint_left.mpr
  intro x h1 h2
  obtain ⟨a,_,rfl⟩ := mem_image.mp h1
  obtain ⟨b,_,he⟩ := mem_image.mp h2
  unfold ev od at he; omega

def phases : ℕ → ℝ → List ℝ
  | 0, _ => []
  | n+1, x => x :: phases n (2*x)

noncomputable def coeff (n : ℕ) (i : Fin 2) (x : ℝ) : ℂ := ∑ a ∈ digits n i, ee (a*x)

private theorem evenSum (A : Finset ℕ) (x : ℝ) :
    ∑ a ∈ A.image ev, ee (a*x) = ∑ b ∈ A, ee (b*(2*x)) := by
  rw [sum_image (by intro a _ b _ h; unfold ev at h; omega : Set.InjOn ev A)]
  apply sum_congr rfl
  intro b _; congr 1; unfold ev; push_cast; ring

private theorem oddSum (A : Finset ℕ) (x : ℝ) :
    ∑ a ∈ A.image od, ee (a*x) = ee x * ∑ b ∈ A, ee (b*(2*x)) := by
  rw [sum_image (by intro a _ b _ h; unfold od at h; omega : Set.InjOn od A),mul_sum]
  apply sum_congr rfl
  intro b _; rw [← ee_add]; congr 1; unfold od; push_cast; ring

/-- The actual integer-indexed exponential sum is the row sum of the weighted path matrix. -/
theorem coeff_eq (n : ℕ) (i : Fin 2) (x : ℝ) :
    coeff n i x = (((phases n x).map step).prod) i 0 + (((phases n x).map step).prod) i 1 := by
  induction n generalizing i x with
  | zero =>
    have d : digits 0 i = {0} := by fin_cases i <;> decide
    rw [coeff,d]
    fin_cases i <;> simp [phases,ee]
  | succ n ih =>
    unfold coeff
    rw [peel]
    by_cases hi : i=0
    · subst i
      rw [if_pos (rfl : (0:Fin 2) = 0),sum_union (disj _),evenSum,oddSum]
      change coeff n 0 (2*x) + ee x * coeff n 1 (2*x) = _
      rw [ih,ih]
      simp [phases,Matrix.mul_apply, Fin.sum_univ_two,step]; ring
    · rw [if_neg hi,union_empty,evenSum]
      have h1 : i=1 := by omega
      subst i
      change coeff n 0 (2*x) = _
      rw [ih]
      simp [phases,Matrix.mul_apply, Fin.sum_univ_two,step]

private theorem length_phases (n : ℕ) (x : ℝ) : (phases n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [phases,ih]

private theorem zero_matrix (n : ℕ) :
    ((phases n 0).map step).prod = Complex.ofRealHom.mapMatrix (count^n) := by
  induction n with
  | zero => simp [phases]
  | succ n ih =>
    have hz : step 0 = Complex.ofRealHom.mapMatrix count := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [step,count,ee,RingHom.mapMatrix_apply]
    simp [phases,pow_succ',hz,ih]

/-- Each selected escape block yields a factor 39/40 for the actual sum over no-11 integers. -/
theorem integer_bound {n k : ℕ} {x : ℝ} (h : Blocks (phases n x) k) :
    ‖∑ a ∈ (range (2^n)).filter (fun a => a &&& (a >>> 1) = 0), ee (a*x)‖ ≤
      (39/40:ℝ)^k * ((range (2^n)).filter (fun a => a &&& (a >>> 1) = 0)).card := by
  have hd : digits n 0 = (range (2^n)).filter (fun a => a &&& (a >>> 1) = 0) := by simp [digits]
  rw [← hd]
  change ‖coeff n 0 x‖ ≤ _
  have hc := coeff_eq n 0 0
  rw [zero_matrix] at hc
  have hr := congrArg Complex.re hc
  simp [coeff,ee,RingHom.mapMatrix_apply] at hr
  rw [coeff_eq,hr]
  simpa only [length_phases] using row_bound h 0

end NormalNumbers.SqrtTwoRoutes.FibIntegerSum
