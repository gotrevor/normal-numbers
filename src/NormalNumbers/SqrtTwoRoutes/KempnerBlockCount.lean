/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.SlopeTwoBarrier

/-!
# The Kempner number has unboundedly many near-miss blocks per window

Read `../../../MAZE.md` (row "Sqrt2 window: ... 14 specified multiples").
**`unbounded_count`**: for every `L`, `M`
and cutoff, some `S` beyond the cutoff has `M` distinct starts `s ∈ [S, S + 2^(S-L))` with
`PerBlock K 1 s (s + 1 + k)` and `k + 2 ≥ s` (period one, `C = 2`).  This is the contrast to
`PellBlockClass.block_count_all`, which bounds the same count for `√2` by a constant.
-/

namespace NormalNumbers.SqrtTwoRoutes.KempnerBlockCount
open DyadicLevels PeriodicBlocks SlopeTwoBarrier

/-- At every power-of-two start s ≥ 2, the interval [s,2s-1) is all zeros.
In the periodic-block convention this has period one and repeated tail s-2. -/
theorem power_block (a : ℕ) (ha : 1 ≤ a) :
    PerBlock K 1 (2^a) (2^a+1+(2^a-2)) := by
  intro j lo hi
  have hs : 2 ≤ 2^a := by simpa using (Nat.pow_le_pow_right (n:=2) (by decide) ha)
  have e₁ := digit_between a (j+1) ha (by omega) (by rw [pow_succ]; omega)
  have e₂ := digit_between a (j+1+1) ha (by omega) (by rw [pow_succ]; omega)
  have h₁ := digitOf_fract K j
  have h₂ := digitOf_fract K (j+1)
  omega

/-- In precisely the windows used for the normalized Pell count, the same K
has arbitrarily many qualifying starts, already at p=1 and C=2. -/
theorem unbounded_count (L M cutoff : ℕ) : ∃ S ≥ max L cutoff, ∃ T : Finset ℕ,
    T.card = M ∧ (∀ s ∈ T, S ≤ s ∧ s < S+2^(S-L)) ∧
    ∀ s ∈ T, ∃ k, s ≤ k+2 ∧ PerBlock K 1 s (s+1+k) := by
  let a := L+M+cutoff+4
  let S := 2^(a+1)
  let f := fun j : ℕ => 2^(a+1+j)
  let T := (Finset.range M).image f
  have ha : a < 2^a := Nat.lt_two_pow_self
  have hs : S = 2^a*2 := by simp [S,pow_succ]
  have hLM : L+M+cutoff+4 = a := rfl
  have hf : Function.Injective f := by
    intro i j e
    have h := (Nat.pow_right_injective (by decide : 2 ≤ 2)) e
    omega
  refine ⟨S,by omega,T,?_,?_,?_⟩
  · simpa [T] using Finset.card_image_of_injective (Finset.range M) hf
  · intro s hm
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hm
    have hj' := Finset.mem_range.mp hj
    have hwin : a+1+j < S-L := by omega
    exact ⟨Nat.pow_le_pow_right (by decide) (by omega : a+1 ≤ a+1+j),
      (Nat.pow_lt_pow_right (by decide : 1<2) hwin).trans_le (Nat.le_add_left _ _)⟩
  · intro s hm
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hm
    have hj : 1 ≤ a+1+j := by omega
    have he : 2 ≤ f j := by simpa [f] using (Nat.pow_le_pow_right (n:=2) (by decide) hj)
    exact ⟨f j-2,by omega,power_block _ hj⟩

end NormalNumbers.SqrtTwoRoutes.KempnerBlockCount
