/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.TentGrid
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Reflection symmetry of the subset-phase cloud and the integrated quartic

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", off-resonance sieve).

`cloud r f x = Σ_(S ⊆ range r) f(x - F_S/√2)` for any test function `f`.
* `add_digit`: `cloud (r+1) f x = cloud r f x + cloud r f (x - 4^r/√2)`; the test-function form of
  `SlidingDouble.slide_double`.
* `symmetric`: for even `f`, `cloud r f (C - x) = cloud r f x` with `C = Σ_(j<r) 4^j/√2`
  (complement of subsets); `periodic` for `1`-periodic `f`.
* `cubic_swap`, `cloud_cubic_swap`: for a periodic reflected profile `g`,
  `∫ g³ g(· - a) = ∫ g g(· - a)³` over a period.
* `quartic`: with the five mixed monomials interval-integrable,
  `∫ (g + g(· - a))⁴ = 2∫g⁴ + 8∫g³g(· - a) + 6∫g²g(· - a)²`.

**POSITIVE (kernel), exact.**  The reflection is what justifies the coefficient `8` here; it is
FALSE for general cyclic bin vectors (`BinRefine`'s grid caveat).  A closed centered interval
indicator is even; the half-open `SlidingDouble.slide` agrees almost everywhere, a specialization
that is not ported.
-/

namespace NormalNumbers.SqrtTwoRoutes.SlidingReflection
open PrimeAvgDecay Finset MeasureTheory

/-- Sum of any test function over the actual subset phases, with sliding origin x. -/
noncomputable def cloud (r : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ S ∈ (range r).powerset, f (x - (Fv S : ℝ)/Real.sqrt 2)

noncomputable def step (r : ℕ) : ℝ := (4:ℝ)^r/Real.sqrt 2
noncomputable def axis (r : ℕ) : ℝ := ∑ i ∈ range r, step i

theorem add_digit (r : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    cloud (r+1) f x = cloud r f x + cloud r f (x-step r) := by
  simp only [cloud,range_add_one,sum_powerset_insert (notMem_range_self)]
  congr 1
  apply sum_congr rfl
  intro S hS
  have hn : r ∉ S := fun h => notMem_range_self (mem_powerset.mp hS h)
  rw [Fv,sum_insert hn]
  dsimp [Fv,step]
  push_cast
  congr 1
  ring

theorem symmetric (r : ℕ) (f : ℝ → ℝ) (he : ∀ x, f (-x) = f x) (x : ℝ) :
    cloud r f (axis r-x) = cloud r f x := by
  induction r generalizing x with
  | zero => simp [cloud,axis,Fv,he]
  | succ r ih =>
    rw [add_digit,add_digit,show axis (r+1) = axis r+step r from sum_range_succ _ _]
    rw [show axis r+step r-x = axis r-(x-step r) by ring, ih]
    rw [show axis r-(x-step r)-step r = axis r-x by ring, ih, add_comm]

theorem periodic (r : ℕ) (f : ℝ → ℝ) (hf : Function.Periodic f 1) :
    Function.Periodic (cloud r f) 1 := by
  intro x
  apply sum_congr rfl
  intro S _
  rw [add_sub_right_comm]
  apply hf

/-- Reflection exchanges the two cubic correlations in the true translated quartic expansion. -/
theorem cubic_swap (g : ℝ → ℝ) (C a : ℝ) (hp : Function.Periodic g 1)
    (hs : ∀ x, g (C-x) = g x) :
    (∫ t in (0:ℝ)..1, g t^3 * g (t-a)) = ∫ t in (0:ℝ)..1, g t * g (t-a)^3 := by
  let H := fun t : ℝ => g t^3 * g (t-a)
  have per : Function.Periodic H 1 := by
    intro x
    simp only [H,add_sub_right_comm x 1 a,hp x,hp (x-a)]
  have swap : ∀ t, H (C+a-t) = g t * g (t-a)^3 := by
    intro t
    dsimp [H]
    rw [show C+a-t-a = C-t by ring, hs, show C+a-t = C-(t-a) by ring, hs, mul_comm]
  change (∫ t in (0:ℝ)..1, H t) = _
  simp_rw [←swap]
  rw [intervalIntegral.integral_comp_sub_left H]
  simpa only [zero_add,sub_zero,sub_add_cancel] using
    (per.intervalIntegral_add_eq (C+a-1) 0).symm

theorem cloud_cubic_swap (r : ℕ) (f : ℝ → ℝ) (μ a : ℝ)
    (hf : Function.Periodic f 1) (he : ∀ x, f (-x) = f x) :
    let g := fun x => cloud r f x-μ
    (∫ t in (0:ℝ)..1, g t^3 * g (t-a)) = ∫ t in (0:ℝ)..1, g t * g (t-a)^3 := by
  apply cubic_swap _ (axis r)
  · intro t
    exact congrArg (fun u : ℝ => u-μ) (periodic r f hf t)
  · intro t
    exact congrArg (fun u : ℝ => u-μ) (symmetric r f he t)

/-- A periodic reflected profile has only two mixed correlations in the integrated fourth power.
All five mixed monomials are assumed integrable on the period. -/
theorem quartic (g : ℝ → ℝ) (C a : ℝ) (hp : Function.Periodic g 1)
    (hs : ∀ x, g (C-x)=g x)
    (hi : ∀ j < 5, IntervalIntegrable (fun t => g t^j * g (t-a)^(4-j)) volume 0 1) :
    (∫ t in (0:ℝ)..1, (g t+g (t-a))^4) =
      2*(∫ t in (0:ℝ)..1, g t^4) +
      8*(∫ t in (0:ℝ)..1, g t^3*g (t-a)) +
      6*(∫ t in (0:ℝ)..1, g t^2*g (t-a)^2) := by
  have h0 := hi 0 (by decide)
  have h1 := hi 1 (by decide)
  have h2 := hi 2 (by decide)
  have h3 := hi 3 (by decide)
  have h4 := hi 4 (by decide)
  norm_num at h0 h1 h2 h3 h4
  have per : Function.Periodic (fun t => g t^4) 1 :=
    fun t => congrArg (fun u : ℝ => u^4) (hp t)
  have heq : (∫ t in (0:ℝ)..1, g (t-a)^4) = ∫ t in (0:ℝ)..1, g t^4 := by
    rw [intervalIntegral.integral_comp_sub_right (fun t => g t^4)]
    convert per.intervalIntegral_add_eq (0-a) 0 using 2 <;> ring
  have bin : ∀ t, (g t+g (t-a))^4 =
      g (t-a)^4 + 4*(g t*g (t-a)^3) + 6*(g t^2*g (t-a)^2) +
      4*(g t^3*g (t-a)) + g t^4 := by intro t; ring
  simp_rw [bin]
  rw [intervalIntegral.integral_add
      (((h0.add (h1.const_mul 4)).add (h2.const_mul 6)).add (h3.const_mul 4)) h4,
    intervalIntegral.integral_add ((h0.add (h1.const_mul 4)).add (h2.const_mul 6))
      (h3.const_mul 4),
    intervalIntegral.integral_add (h0.add (h1.const_mul 4)) (h2.const_mul 6),
    intervalIntegral.integral_add h0 (h1.const_mul 4)]
  simp only [intervalIntegral.integral_const_mul,heq,←cubic_swap g C a hp hs]
  ring

end NormalNumbers.SqrtTwoRoutes.SlidingReflection
