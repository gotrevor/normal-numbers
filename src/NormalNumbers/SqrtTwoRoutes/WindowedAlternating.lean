/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.WindowedBlockApprox

namespace NormalNumbers.SqrtTwoRoutes.WindowedBlock

open NormalNumbers

/-- A single member contains both alternating three-bit words, at starts inside the window. -/
def CoversAlternatingThree (x : ℝ) (N L : ℕ) : Prop :=
  ∃ m ∈ ({1,3,5,7} : Finset ℕ),
    (∃ i, N ≤ i ∧ i < N+L ∧ OccursAt 2 ((m:ℝ)*x) [0,1,0] i) ∧
    (∃ i, N ≤ i ∧ i < N+L ∧ OccursAt 2 ((m:ℝ)*x) [1,0,1] i)

/-- T bounds all uncovered positions and P bounds the period of either piece. -/
def OrderedPeriodicPieces (P T : ℕ) (x : ℝ) (N L : ℕ) : Prop :=
  ∃ a b u v p q : ℕ, N ≤ a ∧ a ≤ b ∧ b ≤ u ∧ u ≤ v ∧ v ≤ N+L ∧
    L ≤ (b-a)+(v-u)+T ∧ 1 ≤ p ∧ p ≤ P ∧ 1 ≤ q ∧ q ≤ P ∧
    PeriodicOn x p a b ∧ PeriodicOn x q u v

def AlternatingExtraction (T : ℕ) : Prop :=
  ∀ x N L, ¬ CoversAlternatingThree x N L → OrderedPeriodicPieces 4 T x N L

end NormalNumbers.SqrtTwoRoutes.WindowedBlock

namespace NormalNumbers.SqrtTwoRoutes.WindowedBlock

open NormalNumbers

/-- A period up to four gives a dyadic approximation to 105x. The per-period error
multipliers are 210, 140, 120, and 112. -/
theorem periodicOn_approx_105 {x : ℝ} {p a b : ℕ} (hp₁ : 1 ≤ p) (hp₄ : p ≤ 4)
    (hlen : a+p ≤ b) (hp : PeriodicOn x p a b) :
    ∃ A : ℤ, |105*x-A/2^a| < 210/2^b := by
  obtain ⟨A,hA⟩ := periodicOn_approx hlen hp
  obtain ⟨t,ht,htpos,htle⟩ : ∃ t : ℕ, (t:ℝ)*(2^p-1) = 105 ∧ 0 < t ∧ t*2^p ≤ 210 := by
    interval_cases p
    · exact ⟨105,by norm_num,by decide,by decide⟩
    · exact ⟨35,by norm_num,by decide,by decide⟩
    · exact ⟨15,by norm_num,by decide,by decide⟩
    · exact ⟨7,by norm_num,by decide,by decide⟩
  refine ⟨t*A, ?_⟩
  have hx : 105*x - ((↑t*A:ℤ):ℝ)/2^a = (t:ℝ)*((2^p-1)*x-A/2^a) := by
    push_cast; rw [← ht]; ring
  rw [hx, abs_mul, abs_of_pos (by exact_mod_cast htpos : (0:ℝ) < t)]
  have hb : (2:ℝ)^b = 2^(b-p)*2^p := by rw [← pow_add]; congr 1; omega
  calc (t:ℝ)*|((2:ℝ)^p-1)*x-A/2^a| < t*(1/2^(b-p)) :=
         mul_lt_mul_of_pos_left hA (by exact_mod_cast htpos)
       _ ≤ 210/2^b := by
         rw [hb]
         have ht' : (t:ℝ)*2^p ≤ 210 := by exact_mod_cast htle
         field_simp
         nlinarith [mul_nonneg (sub_nonneg.mpr ht') (show 0 ≤ (2:ℝ)^(b-p) by positivity)]

/-- An integer quadratic norm controls all rational approximations by an explicit constant. -/
theorem lower_of_integral_square {y B : ℝ} {s : ℤ} (hi : Irrational y) (hy : 0 ≤ y)
    (hs : y^2 = s) (hB : 2*y+1 ≤ B) (A q : ℤ) (hq : 1 ≤ q) :
    1/(B*(q:ℝ)^2) ≤ |y-A/q| := by
  have hq₁ : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hq₀ : (0:ℝ) < q := by linarith
  have hB₁ : 1 ≤ B := by linarith
  have hB₀ : 0 < B := by linarith
  have hne (P : ℤ) : y ≠ (P:ℝ)/q := by
    intro h
    exact hi ⟨(P:ℚ)/q, by push_cast; exact h.symm⟩
  have hn : s*q^2-A^2 ≠ 0 := by
    intro h
    have hr : (s:ℝ)*(q:ℝ)^2-(A:ℝ)^2=0 := by exact_mod_cast h
    have hmul : (y*q-A)*(y*q+A) = 0 := by nlinarith [congrArg (fun z:ℝ => z*q^2) hs]
    rcases mul_eq_zero.mp hmul with h | h
    · exact hne A ((eq_div_iff hq₀.ne').2 (by linarith))
    · exact hne (-A) ((eq_div_iff hq₀.ne').2 (by push_cast; linarith))
  have hnorm : (1:ℝ) ≤ |(s:ℝ)*(q:ℝ)^2-(A:ℝ)^2| := by
    exact_mod_cast (show (1:ℤ) ≤ |s*q^2-A^2| by have := abs_pos.mpr hn; omega)
  let r : ℝ := A/q
  change 1/(B*(q:ℝ)^2) ≤ |y-r|
  by_cases h : 1 ≤ |y-r|
  · apply le_trans _ h
    rw [div_le_iff₀ (by positivity)]
    simpa using one_le_mul_of_one_le_of_one_le hB₁ (one_le_pow₀ hq₁ : (1:ℝ) ≤ (q:ℝ)^2)
  · have hsmall := abs_lt.mp (lt_of_not_ge h)
    have hr : |y+r| ≤ B := abs_le.mpr ⟨by linarith, by linarith⟩
    have he : (s:ℝ)*(q:ℝ)^2-(A:ℝ)^2 = (y-r)*(y+r)*q^2 := by
      dsimp [r]; field_simp; nlinarith [congrArg (fun z:ℝ => z*q^2) hs]
    rw [he,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (q:ℝ))] at hnorm
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr (abs_nonneg (y-r))) (sq_nonneg (q:ℝ))]

theorem sqrtTwo_dyadic_105 (A : ℤ) (a : ℕ) :
    1/(300*((2:ℝ)^a)^2) ≤ |105*Real.sqrt 2 - A/2^a| := by
  have hi : Irrational (105 * Real.sqrt 2) := by
    simpa using irrational_sqrt_two.natCast_mul (m := 105) (by norm_num)
  have hs : (105*Real.sqrt 2)^2 = ((22050:ℤ):ℝ) := by
    norm_num [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hB : 2*(105*Real.sqrt 2)+1 ≤ 300 := by
    norm_num at hs
    nlinarith [sq_nonneg (105*Real.sqrt 2-149)]
  simpa using lower_of_integral_square hi (by positivity) hs hB A (2^a) (one_le_pow₀ (by norm_num))

/-- Two ordered pieces of bounded period, omitting at most T positions,
give the precise end bound once each piece ends at or before twice its start plus C. -/
theorem orderedPieces_end {x : ℝ} {P T C N L : ℕ} (hp : OrderedPeriodicPieces P T x N L)
    (bound : ∀ p a b, 1 ≤ p → p ≤ P → PeriodicOn x p a b → b ≤ 2*a+C) :
    N+L ≤ 4*N+4*T+3*C := by
  obtain ⟨a,b,u,v,p,q,ha,hb,hu,hv,hend,hlen,hp,hp',hq,hq',h₁,h₂⟩ := hp
  have := bound p a b hp hp' h₁
  have := bound q u v hq hq' h₂
  omega

/-- Starts are in [N,4N+110). The same multiplier supplies both words. -/
theorem sqrtTwo_covers_alternating_three_explicit (H : AlternatingExtraction 16) (N : ℕ) :
    CoversAlternatingThree (Real.sqrt 2) N (3*N+110) := by
  by_contra hbad
  apply Nat.not_succ_le_self (4*N+109)
  have hend := orderedPieces_end (C := 15) (H _ _ _ hbad) (by
    intro p a b h₁ h₄ hp
    by_cases hlen : a+p ≤ b
    · obtain ⟨A,hA⟩ := periodicOn_approx_105 h₁ h₄ hlen hp
      have h := (sqrtTwo_dyadic_105 A a).trans_lt hA
      rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h
      have h' : (2:ℝ)^b < 2^(2*a+16) := by
        rw [pow_add, mul_comm 2 a, pow_mul]
        nlinarith [sq_pos_of_pos (show 0 < (2:ℝ)^a by positivity)]
      have := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp h'
      omega
    · omega)
  omega

end NormalNumbers.SqrtTwoRoutes.WindowedBlock
