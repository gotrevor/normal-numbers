/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.WindowedBlockApprox

namespace NormalNumbers.SqrtTwoRoutes.WindowedBlock

/-- Numerical instance for a uniform lower bound on dyadic approximations to 21x. -/
theorem covers_four_explicit {x : ℝ} (H : TwoPieceExtraction 7)
    (lower : ∀ (P : ℤ) (a : ℕ), 1/(168*((2:ℝ)^a)^2) ≤ |21*x - P/2^a|) (N : ℕ) :
    CoversTwoBits x N (3*N+65) := by
  have cap (a b p : ℕ) (h₁ : 1 ≤ p) (h₃ : p ≤ 3) (hp : PeriodicOn x p a b) :
      b ≤ 2*a+12 := by
    by_cases hlen : a+p ≤ b
    · obtain ⟨P,hP⟩ := periodicOn_approx_twentyone h₁ h₃ hlen hp
      have h := (lower P a).trans_lt hP
      rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h
      have h' : (2:ℝ)^b < 2^(2*a+13) := by
        rw [pow_add, mul_comm 2 a, pow_mul]
        nlinarith [sq_pos_of_pos (show 0 < (2:ℝ)^a by positivity)]
      have := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp h'
      omega
    · omega
  by_contra hbad
  obtain ⟨a,b,u,v,p,q,ha,hb,hu,hv,hend,hgap,hp,hp',hq,hq',h₁,h₂⟩ := H x N (3*N+65) hbad
  have := cap a b p hp hp' h₁
  have := cap u v q hq hq' h₂
  omega

end NormalNumbers.SqrtTwoRoutes.WindowedBlock

namespace NormalNumbers.SqrtTwoRoutes.WindowedBlock

/-- The quadratic norm gives the numerical constant needed by the same finite graph. -/
theorem sqrtTwo_explicit_dyadic (P : ℤ) (a : ℕ) :
    1/(168*((2:ℝ)^a)^2) ≤ |21*Real.sqrt 2-P/2^a| := by
  let q : ℤ := 2^a
  have hq : (q:ℝ) = (2:ℝ)^a := by simp [q]
  have hq₁ : (1:ℝ) ≤ q := by rw [hq]; exact one_le_pow₀ (by norm_num)
  have hq₀ : (0:ℝ) < q := by linarith
  let y : ℝ := 21 * Real.sqrt 2
  have hy₂ : y^2 = 882 := by norm_num [y,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hi : Irrational y := by simpa [y] using irrational_sqrt_two.natCast_mul (m := 21) (by norm_num)
  have hne (A : ℤ) : y ≠ (A:ℝ)/q := by
    intro hh
    apply hi
    exact ⟨(A:ℚ)/q, by push_cast; exact hh.symm⟩
  let r : ℝ := P/q
  have hn : 882*q^2-P^2 ≠ 0 := by
    intro hh
    have hhr : 882*(q:ℝ)^2-(P:ℝ)^2=0 := by exact_mod_cast hh
    have hmul : (y*q-P)*(y*q+P) = 0 := by nlinarith [congrArg (fun z:ℝ => z*q^2) hy₂]
    rcases mul_eq_zero.mp hmul with h | h
    · exact hne P ((eq_div_iff hq₀.ne').2 (by linarith))
    · exact hne (-P) ((eq_div_iff hq₀.ne').2 (by push_cast; linarith))
  have hnorm : (1:ℝ) ≤ |882*(q:ℝ)^2-(P:ℝ)^2| := by
    exact_mod_cast (show (1:ℤ) ≤ |882*q^2-P^2| by
      have := abs_pos.mpr hn; omega)
  rw [← hq]
  change 1/(168*(q:ℝ)^2) ≤ |y-r|
  by_cases h : 1 ≤ |y-r|
  · apply le_trans _ h
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg ((q:ℝ)-1)]
  · have hsmall := abs_lt.mp (lt_of_not_ge h)
    have hr : |y+r| ≤ 168 := by
      apply abs_le.mpr
      constructor <;> nlinarith [sq_nonneg (y-30)]
    have he : 882*(q:ℝ)^2-(P:ℝ)^2 = (y-r)*(y+r)*q^2 := by
      dsimp [r]
      field_simp
      nlinarith [congrArg (fun z:ℝ => z*q^2) hy₂]
    rw [he,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (q:ℝ))] at hnorm
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr (abs_nonneg (y-r))) (sq_nonneg (q:ℝ))]

end NormalNumbers.SqrtTwoRoutes.WindowedBlock

namespace NormalNumbers.SqrtTwoRoutes.WindowedBlock

theorem sqrtTwo_covers_four_explicit (H : TwoPieceExtraction 7) (N : ℕ) :
    CoversTwoBits (Real.sqrt 2) N (3*N+65) :=
  covers_four_explicit H sqrtTwo_explicit_dyadic N

end NormalNumbers.SqrtTwoRoutes.WindowedBlock
