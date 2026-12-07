/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.GapSieve

/-!
# An explicit, exponential covering rate at every precision

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", off-resonance sieve).

`explicit_cover m : CoverAt ((2(m+6)+1) 2^(11(2(m+6)+3))) m`: `EscapeBlocks.witness_effective`
(`P = 1`, `H = 4^(m+6)`, `t = 11(2(m+6)+3)` escape blocks) aimed at the midpoint of each requested
interval of width `2^-(m+5)`.

**POSITIVE (kernel), unconditional, every `m`.**  This is the BASELINE rate, `ρ(m) = 2^O(m)`, for
`GapSieve.rough_good_of_rate`.  The open target is a rate near linear in `m` (one `γ > 1/2`).
-/

namespace NormalNumbers.SqrtTwoRoutes.GapExplicit
open EscapeBlocks GapSieve Finset Real

-- v4.36 port: the `constructorNameAsVariable` linter recurses through the `Real` powers.
set_option linter.constructorNameAsVariable false in
/-- The existing effective circle witness supplies an exponential covering bound at every
precision. A bound approaching linear in m would be substantially stronger. -/
theorem explicit_cover (m : ℕ) :
    CoverAt ((2*(m+6)+1)*2^(11*(2*(m+6)+3))) m := by
  set k := m+6 with hk
  let H : ℕ := 2^(2*k)
  have hp : 0 < H := Nat.two_pow_pos _
  have hfour : (2:ℕ)^(2*k) ≤ 4^(2*k) := Nat.pow_le_pow_left (by decide) _
  have hC : 1*(H+1) ≤ 2*4^(2*k) := by dsimp [H]; omega
  let δ : ℝ := 1/(2:ℝ)^k
  have hd : 0 < δ := by dsimp [δ]; positivity
  have hH : (H:ℝ) = (2:ℝ)^(2*k) := by simp [H]
  have hbal : 2*(H:ℝ)*(15/16:ℝ)^(11*(2*k+3)) + 1/(4*(H:ℝ)*δ^2) < 1 := by
    have h := mul_le_mul_of_nonneg_left (SplitShell.pow_eleven (2*k+3))
      (show 0 ≤ 2*(H:ℝ) by positivity)
    have h1 : 2*(H:ℝ)*(1/2:ℝ)^(2*k+3) = 1/4 := by
      rw [hH,one_div_pow,pow_add]; field_simp; ring
    have h2 : 1/(4*(H:ℝ)*δ^2) = 1/4 := by
      rw [hH, Nat.mul_comm 2 k, pow_mul]; dsimp [δ]; field_simp
    rw [h1] at h
    -- v4.36 port: `linarith` recursed here (`Real` arithmetic is no longer irreducible); the
    -- one-step inequality is checked at reducible transparency instead.
    rw [h2]; with_reducible_and_instances refine (add_le_add h le_rfl).trans_lt ?_
    norm_num
  intro x
  set z := x+δ with hz
  obtain ⟨S,hS,hnear⟩ := witness_effective 1 H 0 (2*k) (11*(2*k+3)) δ z
    (by decide) hp hd hC (by with_reducible_and_instances exact hbal)
  have hbound := EffectiveWitness.blk_add_lt 0 (2*k) (11*(2*k+3))
  have hsub : S ⊆ range ((2*k+1)*2^(11*(2*k+3))) := by
    intro j hj
    have hu := (mem_Ico.mp (mem_powerset.mp hS hj)).2
    simp only [zero_add] at hbound
    exact mem_range.mpr (by omega)
  have hh : (∑ j ∈ S, ((4^j:ℕ):ℝ)/((1:ℕ)*√2)) = (PrimeAvgDecay.Fv S:ℝ)/√2 := by
    rw [← sum_div]; simp [PrimeAvgDecay.Fv]
  rw [hh] at hnear
  obtain ⟨hl,hu⟩ := abs_lt.mp hnear
  refine ⟨S,mem_powerset.mpr hsub,-round ((PrimeAvgDecay.Fv S:ℝ)/√2-z),?_,?_⟩
  · push_cast; rw [hz] at hl ⊢; linarith
  · have he : 1/(2:ℝ)^(m+5) = 2*δ := by
      change 1/(2:ℝ)^(m+5) = 2*(1/(2:ℝ)^(m+6))
      rw [show (2:ℝ)^(m+6) = 2^(m+5)*2 from pow_succ _ _]
      generalize (2:ℝ)^(m+5) = A
      simp [div_eq_mul_inv]
    push_cast; rw [he,hz] at *; linarith

end NormalNumbers.SqrtTwoRoutes.GapExplicit
