/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib.Tactic

/-!
# Even norms in the Pell gap reduce to odd ones

Read `../../../MAZE.md` (row "Sqrt2 window: ... 14 specified multiples").
**`normalize`**: a solution of
`X² - 2 (q 2^s)² = D` with `s` large removes one bounded power `2^h` of two (`X = 2^h A`), leaving
an odd residual norm; **`approx`**: the closeness to the line `X = Y √2` survives the division.
-/

namespace NormalNumbers.SqrtTwoRoutes.PellGapNormalize

private theorem strip (s : ℕ) (X : ℤ) :
    ∃ h ≤ s, ∃ A : ℤ, X = 2^h*A ∧ (Odd A ∨ h=s) := by
  induction s generalizing X with
  | zero => exact ⟨0,le_rfl,X,by simp,Or.inr rfl⟩
  | succ s ih =>
    by_cases ho : Odd X
    · exact ⟨0,by omega,X,by simp,Or.inl ho⟩
    · have he : X = 2*(X/2) := by
        have hx : X%2 ≠ 1 := fun h => ho ⟨X/2,by omega⟩
        omega
      obtain ⟨h,hs,A,hA,ha⟩ := ih (X/2)
      refine ⟨h+1,by omega,A,?_,ha.imp_right (by omega)⟩
      calc X = 2*(X/2) := he
           _ = 2^(h+1)*A := by rw [hA,pow_succ]; ring

/-- Every nonzero bounded norm, even or odd, reduces at sufficiently large s to
an odd norm by dividing both coordinates by a bounded dyadic factor. -/
theorem normalize {s L : ℕ} {q X D : ℤ} (hs : L ≤ s)
    (hd : X^2-2*(q*2^s)^2=D) (hn : D≠0) (bound : |D| < 4^L) :
    ∃ h < L, ∃ A d : ℤ, X = 2^h*A ∧ D = 4^h*d ∧ Odd A ∧ Odd d ∧
      A^2-2*(q*2^(s-h))^2=d ∧ |d| ≤ |D| := by
  obtain ⟨h,hle,A,hA,ha⟩ := strip s X
  let d : ℤ := A^2-2*(q*2^(s-h))^2
  have hy : (2:ℤ)^s = 2^h * 2^(s-h) := by rw [← pow_add]; congr 1; omega
  have hf : (4:ℤ)^h = ((2:ℤ)^h)^2 := by rw [← pow_mul, mul_comm h, pow_mul]; norm_num
  have hD : D = 4^h*d := by
    rw [← hd,hA,hy,hf]
    dsimp [d]
    ring
  have hpos : 0 < (4:ℤ)^h := by positivity
  have hdne : d≠0 := by intro hz; simp [hz, hD] at hn
  have hone : 1 ≤ |d| := by have := abs_pos.mpr hdne; omega
  have habs : |D| = 4^h*|d| := by rw [hD,abs_mul,abs_of_pos hpos]
  have hsmall : h<L := by
    by_contra! hge
    have hh := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 4) hge
    nlinarith
  have hodd : Odd A := ha.resolve_right (by omega)
  have dodd : Odd d := by
    obtain ⟨z,hz⟩ := hodd
    refine ⟨2*z^2+2*z-(q*2^(s-h))^2,?_⟩
    dsimp [d]; rw [hz]; ring
  exact ⟨h,hsmall,A,d,hA,hD,hodd,dodd,rfl,by nlinarith⟩

/-- Scaling the approximation by the same positive power preserves the coarse
distance-to-line hypothesis of PellGap.gap_principle. -/
theorem approx {X A q : ℤ} {s h : ℕ} (hs : h ≤ s) (hX : X=2^h*A) {z : ℝ}
    (hc : |(X:ℝ)-(q:ℝ)*2^s*z|<1) : |(A:ℝ)-(q:ℝ)*2^(s-h)*z|<1 := by
  have hy : (2:ℝ)^s = 2^h*2^(s-h) := by rw [← pow_add]; congr 1; omega
  rw [hX,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,hy] at hc
  rw [show (2:ℝ)^h * A - q*(2^h*2^(s-h))*z = 2^h*(A-q*2^(s-h)*z) by ring,
    abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^h)] at hc
  have hone : (1:ℝ) ≤ 2^h := one_le_pow₀ (by norm_num)
  nlinarith [abs_nonneg ((A:ℝ)-(q:ℝ)*2^(s-h)*z)]

end NormalNumbers.SqrtTwoRoutes.PellGapNormalize
