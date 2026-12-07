/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.LegalPrefixDifferences

/-!
# Label digits alone cannot separate the shifted differences

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", fibbinary cover).

* `bounded_norm`: for every `k > 0` there are legal (no-11) `b < a < 4^k` with
  `N = 2 4^k - a + b ≥ 4^k` and an integer `j` with `1 ≤ |N^2 - 2 j^2| ≤ 121`
  (a Pell numerator `p` near `4^k/2`, `N = t p` with `t < 12`, and `LegalPrefixDifferences`).
* `close_shift`: `|N/√2 - j| ≤ 121/4^k`.

**NEGATIVE (kernel).**  Scope: at every even level some legal pair has its shifted difference
within `O(4^-k)` of an integer, far below `G_n ≥ 3^-k` (a separate counting bound, not here).  So
any separation of `2^(n+1) - D` must use that the endpoints start LONG gaps, not the digit form
of the labels.  OPEN: the long-gap-conditioned statement.
-/

namespace NormalNumbers.SqrtTwoRoutes.LegalPellResonance

open LegalPrefixDifferences

private def Near (p s : ℕ) : Prop := p^2+1 = 2*s^2 ∨ p^2 = 2*s^2+1

private theorem next_near {p s : ℕ} (h : Near p s) : Near (p+2*s) (p+s) := by
  rcases h with h|h
  · right; nlinarith
  · left; nlinarith

private theorem pick (T : ℕ) (hT : 1 ≤ T) :
    ∃ p s, 1 ≤ s ∧ s ≤ p ∧ p ≤ T ∧ T < 3*p ∧ Near p s := by
  induction T, hT using Nat.le_induction with
  | base => exact ⟨1,1,by decide,by decide,by decide,by decide,Or.inl rfl⟩
  | succ T hT ih =>
    obtain ⟨p,s,hs,hsp,hp,hT',hn⟩ := ih
    by_cases h : p+2*s ≤ T+1
    · exact ⟨p+2*s,p+s,by omega,by omega,h,by omega,next_near hn⟩
    · exact ⟨p,s,hs,hsp,by omega,by omega,hn⟩

private theorem mask_size (k : ℕ) : 3 * mask k + 1 = 4^k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [mask,pow_succ,←ih]; omega

/-- At every even bit width, two legal labels yield a nonzero quadratic norm at most 121.
The numerator of the nearly integral rotation is the *prescribed shift minus their difference*. -/
theorem bounded_norm (k : ℕ) (hk : 0 < k) :
    ∃ a b N j : ℕ, a < 4^k ∧ b < 4^k ∧ a &&& (a >>> 1) = 0 ∧ b &&& (b >>> 1) = 0 ∧
      b < a ∧ N+a = 2*4^k+b ∧ 4^k ≤ N ∧
      0 < |(N:ℤ)^2-2*(j:ℤ)^2| ∧ |(N:ℤ)^2-2*(j:ℤ)^2| ≤ 121 := by
  let X := 4^k
  have hX : 4 ≤ X := by
    simpa [X] using (Nat.pow_le_pow_right (n := 4) (by decide) (show 1 ≤ k from hk))
  obtain ⟨p,s,hs,hsp,hp,hlarge,hn⟩ := pick (X/2) (by omega)
  let t := (2*X-1)/p
  have hprod := Nat.div_add_mod (2*X-1) p
  have hrem := Nat.mod_lt (2*X-1) (by omega : 0 < p)
  have hprod' : p*t + (2*X-1)%p = 2*X-1 := hprod
  have ht : t < 12 := by
    by_contra! ht
    have := Nat.mul_le_mul_left p ht
    omega
  have ht0 : 0 < t := Nat.div_pos (by omega) (by omega)
  let D := 2*X-p*t
  have hD : 1 ≤ D ∧ D ≤ p := by dsimp [D]; omega
  have hm := mask_size k
  change 3*mask k+1=X at hm
  have habs : |(D:ℤ)| ≤ 2*(mask k:ℤ) := by rw [abs_of_nonneg (by positivity)]; omega
  obtain ⟨a,b,ha,hb,hfa,hfb,eq⟩ := (difference_iff k (D:ℤ)).mpr habs
  have hN : p*t + D = 2*X := by dsimp [D]; omega
  refine ⟨a,b,p*t,s*t,ha,hb,hfa,hfb,by omega,by omega,by omega,?_⟩
  have small : (t:ℤ)^2 ≤ 121 := by
    have : (t:ℤ) ≤ 11 := by omega
    nlinarith [sq_nonneg ((t:ℤ)-11), mul_nonneg (show 0 ≤ 11-(t:ℤ) by omega)
      (show 0 ≤ 11+(t:ℤ) by positivity)]
  push_cast
  rw [show ((p:ℤ)*t)^2-2*((s:ℤ)*t)^2 = ((p:ℤ)^2-2*(s:ℤ)^2)*(t:ℤ)^2 by ring,
    abs_mul, abs_of_nonneg (sq_nonneg (t:ℤ))]
  have he : |(p:ℤ)^2-2*(s:ℤ)^2|=1 := by
    rcases hn with h|h
    · have ez : (p:ℤ)^2+1=2*(s:ℤ)^2 := by exact_mod_cast h
      rw [show (p:ℤ)^2-2*(s:ℤ)^2 = -1 by omega]; decide
    · have ez : (p:ℤ)^2=2*(s:ℤ)^2+1 := by exact_mod_cast h
      rw [show (p:ℤ)^2-2*(s:ℤ)^2 = 1 by omega]; decide
  rw [he,one_mul]
  exact ⟨by positivity,small⟩


/-- The distance of the prescribed shifted difference to the integer j is at most 121 / 4^k. -/
theorem close_shift (k : ℕ) (hk : 0 < k) :
    ∃ a b j : ℕ, a < 4^k ∧ b < 4^k ∧ a &&& (a >>> 1) = 0 ∧ b &&& (b >>> 1) = 0 ∧
      b < a ∧ |((2*(4:ℝ)^k-a+b)/Real.sqrt 2)-(j:ℝ)| ≤ 121 / (4:ℝ)^k := by
  obtain ⟨a,b,N,j,ha,hb,hfa,hfb,hab,eq,large,_,small⟩ := bounded_norm k hk
  have eqR : (N:ℝ)+a = 2*(4:ℝ)^k+b := by exact_mod_cast eq
  have hN : (4:ℝ)^k ≤ N := by exact_mod_cast large
  have hsmall : |(N:ℝ)^2-2*(j:ℝ)^2| ≤ 121 := by exact_mod_cast small
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hs1 : 1 ≤ Real.sqrt 2 := by norm_num
  have hspos : 0 < Real.sqrt 2 := by positivity
  have f : ((N:ℝ)-Real.sqrt 2*j)*(N+Real.sqrt 2*j) = (N:ℝ)^2-2*(j:ℝ)^2 := by
    linear_combination -(j:ℝ)^2 * hs
  rw [← f,abs_mul,abs_of_nonneg (show 0 ≤ (N:ℝ)+Real.sqrt 2*j by positivity)] at hsmall
  have bound : |(N:ℝ)-Real.sqrt 2*j| * (4:ℝ)^k ≤ 121 :=
    (mul_le_mul_of_nonneg_left (by linarith [show (0:ℝ) ≤ Real.sqrt 2*j by positivity])
      (abs_nonneg _)).trans hsmall
  refine ⟨a,b,j,ha,hb,hfa,hfb,hab,?_⟩
  rw [show 2*(4:ℝ)^k-a+b=(N:ℝ) by linarith,
    show (N:ℝ)/Real.sqrt 2-j=(N-Real.sqrt 2*j)/Real.sqrt 2 by field_simp,
    abs_div,abs_of_pos hspos]
  apply le_trans (div_le_self (abs_nonneg _) hs1)
  exact (le_div_iff₀ (by positivity)).mpr bound


end NormalNumbers.SqrtTwoRoutes.LegalPellResonance
