/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.DirichletForcing

/-!
# A modular walk into an interval of width `1/L` within `1/σ + h` steps

* `linear_walk`: if `h θ = J + σ` with `h > 0`, `J` coprime to `h`, and `0 < σ < 1/L`, then for
  every `u ≥ 0` with `u + 1/L ≤ 1` some `0 < m < 1/σ + h` has `frac(m θ) ∈ (u, u + 1/L)`.

Proof.  Put `p = ⌊h u⌋` and `T = (h u − p)/σ < 1/σ`.  Choose `M ≡ a p (mod h)`, where
`a J + b h = 1`, with `M ∈ (T, T + h]`.  Then `M J = p + h r` for an integer `r`, so
`M θ − r = (p + M σ)/h ∈ (u, u + σ] ⊂ (u, u + 1/L)`.

**Weight.**  An elementary lemma about one rational rotation plus a small drift.  It is the step
that makes the Dirichlet multiplier cap linear in `L` (`LinearCapWindow`, about `3L` in place of
`DirichletForcing`'s `L (2L + 1)`).  Nothing here concerns `√2` or any particular real.
-/

namespace NormalNumbers.SqrtTwoRoutes.DirichletLinearWalk

/-- A positive multiple enters any open interval of width 1/L once the reduced
rational approximation moves by a positive step smaller than that width. -/
theorem linear_walk (h : ℕ) (J : ℤ) (theta sigma u L : ℝ)
    (hh : 0 < h) (hcop : IsCoprime J (h : ℤ))
    (hphase : (h : ℝ)*theta = J+sigma) (hs : 0 < sigma)
    (hshi : sigma < 1/L) (hu : 0 ≤ u) (hend : u+1/L ≤ 1) :
    ∃ m : ℕ, 0 < m ∧ (m:ℝ) < 1/sigma+h ∧
      u < Int.fract ((m:ℝ)*theta) ∧ Int.fract ((m:ℝ)*theta) < u+1/L := by
  have hh' : (0:ℝ) < h := by exact_mod_cast hh
  obtain ⟨a,b,hab⟩ := hcop
  let p : ℤ := ⌊(h:ℝ)*u⌋
  have hp : (p:ℝ) ≤ h*u := Int.floor_le _
  have hp' : (h:ℝ)*u < p+1 := Int.lt_floor_add_one _
  let T : ℝ := ((h:ℝ)*u-p)/sigma
  have hT : 0 ≤ T := div_nonneg (by linarith) hs.le
  have hT' : T < 1/sigma := (div_lt_div_iff_of_pos_right hs).mpr (by linarith)
  let z : ℤ := ⌊(T-(a*p:ℤ))/(h:ℝ)⌋+1
  let M : ℤ := a*p+(h:ℤ)*z
  have hzlo : (T-(a*p:ℤ))/(h:ℝ) < z := by
    dsimp only [z]; push_cast; exact Int.lt_floor_add_one _
  have hzhi : (z:ℝ) ≤ (T-(a*p:ℤ))/(h:ℝ)+1 := by
    dsimp only [z]; rw [Int.cast_add, Int.cast_one]; linarith only [Int.floor_le ((T-((a*p:ℤ):ℝ))/(h:ℝ))]
  have hMlo : T < M := by
    have hz := (div_lt_iff₀ hh').mp hzlo
    dsimp only [M]; push_cast at *; linarith
  have hMhi : (M:ℝ) ≤ T+h := by
    have hz := (le_div_iff₀ hh').mp (show (z:ℝ)-1 ≤ (T-(a*p:ℤ))/h by linarith)
    dsimp only [M]; push_cast at *; linarith
  have hM0 : (0:ℤ) < M := by exact_mod_cast (lt_of_le_of_lt hT hMlo)
  let r : ℤ := z*J-b*p
  have hidentity : M*J = p+(h:ℤ)*r := by
    dsimp only [M,r]
    linear_combination p*hab
  have hphase' : (h:ℝ)*((M:ℝ)*theta-r) = p+(M:ℝ)*sigma := by
    have he : (M:ℝ)*J = p+(h:ℝ)*r := by exact_mod_cast hidentity
    linear_combination (M:ℝ)*hphase + he
  have hTspec : T*sigma = (h:ℝ)*u-p := div_mul_cancel₀ _ hs.ne'
  have hlo := mul_lt_mul_of_pos_right hMlo hs
  have hhi := mul_le_mul_of_nonneg_right hMhi hs.le
  have hgap := mul_lt_mul_of_pos_left hshi hh'
  have hlow : u < (M:ℝ)*theta-r := (mul_lt_mul_iff_right₀ hh').mp (by linarith only [hphase',hTspec,hlo])
  have hhigh : (M:ℝ)*theta-r < u+1/L := (mul_lt_mul_iff_right₀ hh').mp (by
    rw [add_mul] at hhi
    rw [mul_add]
    linarith only [hphase',hTspec,hhi,hgap])
  have hcast : (M.toNat : ℝ) = M := by exact_mod_cast Int.toNat_of_nonneg hM0.le
  have hfr : Int.fract ((M:ℝ)*theta) = (M:ℝ)*theta-r := by
    rw [Int.fract_eq_iff]
    exact ⟨hu.trans hlow.le, hhigh.trans_le hend, r, by ring⟩
  exact ⟨M.toNat,by omega,by rw [hcast]; linarith,by rw [hcast,hfr]; exact hlow,
    by rw [hcast,hfr]; exact hhigh⟩

end NormalNumbers.SqrtTwoRoutes.DirichletLinearWalk
