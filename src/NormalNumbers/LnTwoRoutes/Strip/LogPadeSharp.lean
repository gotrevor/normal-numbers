/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.LnTwoRoutes.Strip.LogPadeBoundary
import NormalNumbers.LnTwoRoutes.PadeIntegral

/-!
# Sharp prime width: at an odd prime p, widths ≤ p fail at start p and width p+1 succeeds.
-/
namespace NormalNumbers.LnTwoRoutes.Strip
open NormalNumbers.LnTwoRoutes

/-- Unconditional obstruction for every window inside an odd-prime strip. -/
theorem no_dyadic_in_prime_strip {p n w : ℕ} (hp : p.Prime) (ho : 2<p)
    (hl : p≤n) (hh : n+w≤2*p) : ¬ DyadicSynthesis n w := by
  let _ : Fact p.Prime := ⟨hp⟩
  have integral (k : ℕ) : padicNorm p (A k)≤1 := by
    obtain ⟨z,h⟩ := PadeIntegral.padePair_fst_integral k
    rw [show A k=(z:ℚ) from h]
    exact padicNorm.of_int _
  exact prime_strip hp ho hl hh (integral _) (integral _)

/-- The very next column after the forbidden prime strip restores every
integer target, including every dyadic logarithm coefficient. -/
theorem sharp_prime_width (p : ℕ) (hp : p.Prime) (ho : 2<p) :
    (∀ w≤p, ¬DyadicSynthesis p w) ∧
    ∀ a b : ℤ, ∃ u : ℕ→ℤ,
      (∑ j ∈ Finset.range (p+1), (u j:ℚ)*(padePair (p+j)).1)=a ∧
      (∑ j ∈ Finset.range (p+1), (u j:ℚ)*(padePair (p+j)).2)=b := by
  exact ⟨fun w hw => no_dyadic_in_prime_strip hp ho le_rfl (by omega),
    fun a b => all_integer_targets PadeIntegral.padePair_fst_integral p hp.pos a b⟩

end NormalNumbers.LnTwoRoutes.Strip
