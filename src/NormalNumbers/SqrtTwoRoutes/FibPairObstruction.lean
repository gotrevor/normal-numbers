/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FibCover
import NormalNumbers.SqrtTwoRoutes.EscapeBlocks
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-!
# No linear pair bound for the full fibbinary family

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", off-resonance sieve).

* `simultaneous`: for any finite `A ⊆ [0, D)` and any real `θ`, Dirichlet at `Q = 16 D` gives
  `0 < h ≤ 16 D` with both character sums at `h` and `2h` aligned, `|S(h)| |S(2h)| ≥ (#A)^2 / 4`.
* `many`: the no-adjacent-ones integers below `8^k` number at least `3^k` (blocks `000, 010, 100`).
* `no_linear_pair_bound`: for every `θ` and `C ≥ 0` there are `k` and `1 ≤ h ≤ 16 8^k` with
  `|S(h)| |S(2h)| > C h`, `S` summed over ALL no-11 integers below `8^k`.

**NEGATIVE (kernel), for unrestricted `h`.**  No constant (hence no `C (h + 1)`) controls the
unnormalized fibbinary pair product at all frequencies.  OPEN: the restricted range
`h ≤ 2^(n/2)`, where the Dirichlet alignment is not available.
-/

namespace NormalNumbers.SqrtTwoRoutes.FibPairObstruction
open Finset EscapeBlocks FibCover

noncomputable def coeff (A : Finset ℕ) (θ : ℝ) (h : ℕ) : ℂ :=
  ∑ a ∈ A, ee (a * (h * θ))

private theorem aligned {x : ℝ} (j : ℤ) (hx : |x-j| ≤ 1/8) : 1/2 ≤ (ee x).re := by
  rw [re_ee, show 2*Real.pi*x = 2*Real.pi*(x-j) + j*(2*Real.pi) by ring,
    Real.cos_add_int_mul_two_pi, ← Real.cos_abs, abs_mul,
    abs_of_pos (by positivity : 0 < 2*Real.pi)]
  rw [← Real.cos_pi_div_three]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
    (by nlinarith [mul_le_mul_of_nonneg_left hx Real.pi_pos.le,Real.pi_pos])

/-- All the first and doubled characters align simultaneously at a Dirichlet denominator. -/
theorem simultaneous (A : Finset ℕ) (θ : ℝ) {D : ℕ} (hD : 0 < D)
    (hs : ∀ a ∈ A, a < D) :
    ∃ h : ℕ, 0 < h ∧ h ≤ 16*D ∧
      (A.card:ℝ)^2 / 4 ≤ ‖coeff A θ h‖ * ‖coeff A θ (2*h)‖ := by
  obtain ⟨h,hp,hb,he⟩ := Real.exists_nat_abs_mul_sub_round_le θ (n:=16*D) (by positivity)
  push_cast at he
  set j := round ((h:ℝ)*θ) with hj
  have hd : (0:ℝ) < D := by exact_mod_cast hD
  have he' : |(h:ℝ)*θ-j| * (16*D+1) ≤ 1 := (le_div_iff₀ (by positivity)).mp he
  have lower (c : ℕ) (hc : c ≤ 2) : (A.card:ℝ)/2 ≤ ‖coeff A θ (c*h)‖ := by
    have ht (a : ℕ) (ha : a ∈ A) : 1/2 ≤ (ee ((a:ℝ)*((c*h:ℕ)*θ))).re := by
      apply aligned ((a:ℤ)*c*j)
      push_cast
      rw [show (a:ℝ)*(c*h*θ)-(a*c*j) = (a*c)*((h:ℝ)*θ-j) by ring,abs_mul,
        abs_of_nonneg (by positivity : (0:ℝ) ≤ a*c)]
      have hac : (a:ℝ)*c ≤ 2*D := by
        have ha' : (a:ℝ) ≤ D := by exact_mod_cast (hs a ha).le
        have hc' : (c:ℝ) ≤ 2 := by exact_mod_cast hc
        nlinarith [mul_le_mul ha' hc' (Nat.cast_nonneg c) hd.le]
      nlinarith [mul_le_mul_of_nonneg_right hac (abs_nonneg ((h:ℝ)*θ-j)), abs_nonneg ((h:ℝ)*θ-j)]
    calc (A.card:ℝ)/2 = ∑ _a ∈ A, (1/2:ℝ) := by simp; ring
         _ ≤ (coeff A θ (c*h)).re := by rw [coeff,Complex.re_sum]; exact sum_le_sum ht
         _ ≤ _ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
  refine ⟨h,hp,hb,?_⟩
  have h1 := lower 1 (by decide)
  rw [one_mul] at h1
  nlinarith [mul_le_mul h1 (lower 2 (by decide)) (by positivity) (norm_nonneg _)]

def family (k : ℕ) : Finset ℕ :=
  (range (8^k)).filter fun a => a &&& (a >>> 1) = 0

theorem many (k : ℕ) : 3^k ≤ (family k).card := by
  induction k with
  | zero => decide
  | succ k ih =>
    let B := (family k) ×ˢ (range 3)
    let f (p : ℕ × ℕ) := 8*p.1 + p.2
    have inj : Set.InjOn f B := by
      intro ⟨a,b⟩ hx ⟨a',b'⟩ hy he
      have hb := mem_range.mp (mem_product.mp hx).2
      have hb' := mem_range.mp (mem_product.mp hy).2
      change 8*a+b=8*a'+b' at he
      exact Prod.ext (by omega) (by omega)
    have sub : B.image f ⊆ family (k+1) := by
      intro x hx
      obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hx
      obtain ⟨ha,hb⟩ := mem_product.mp hab
      obtain ⟨hl,hf⟩ := mem_filter.mp ha
      have hl' := mem_range.mp hl
      have hb' := mem_range.mp hb
      apply mem_filter.mpr
      refine ⟨mem_range.mpr (by change 8*a+b < 8^(k+1); rw [pow_succ]; omega),?_⟩
      change (8*a+b) &&& ((8*a+b) >>> 1) = 0
      change a &&& (a >>> 1) = 0 at hf
      interval_cases b
      · convert fib_two_mul _ (fib_two_mul _ (fib_two_mul a hf)) using 1; ring_nf
      · convert fib_four_mul_add_one _ (fib_two_mul a hf) using 1; ring_nf
      · convert fib_two_mul _ (fib_four_mul_add_one a hf) using 1; ring_nf
    have bound := card_le_card sub
    rw [card_image_of_injOn inj] at bound
    simpa [B,pow_succ] using (Nat.mul_le_mul_right 3 ih).trans (by simpa [B] using bound)

/-- No constant linear in the frequency controls the unnormalized pair product at all
frequencies for the full no-adjacent-ones family, for any choice of base angle. -/
theorem no_linear_pair_bound (θ C : ℝ) (hC : 0 ≤ C) :
    ∃ k h : ℕ, 0 < h ∧ h ≤ 16*8^k ∧
      C*h < ‖coeff (family k) θ h‖ * ‖coeff (family k) θ (2*h)‖ := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (64*C) (by norm_num : (1:ℝ) < 9/8)
  rw [div_pow, lt_div_iff₀ (by positivity)] at hk
  have hm : (3:ℝ)^k ≤ ((family k).card:ℝ) := by exact_mod_cast many k
  have hs : (9:ℝ)^k ≤ ((family k).card:ℝ)^2 := by
    rw [show (9:ℝ) = 3^2 by norm_num, ← pow_mul, mul_comm 2 k, pow_mul]
    exact pow_le_pow_left₀ (by positivity) hm 2
  obtain ⟨h,hp,hb,hw⟩ := simultaneous (family k) θ (D:=8^k) (by positivity)
    (fun a ha => mem_range.mp (mem_filter.mp ha).1)
  refine ⟨k,h,hp,hb,?_⟩
  have hb' : (h:ℝ) ≤ 16*(8:ℝ)^k := by exact_mod_cast hb
  nlinarith [mul_le_mul_of_nonneg_left hb' hC]

end NormalNumbers.SqrtTwoRoutes.FibPairObstruction
