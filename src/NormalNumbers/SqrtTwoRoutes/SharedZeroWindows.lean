/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.TrioMaskWords
import NormalNumbers.SqrtTwoRoutes.BadComplexityControl

/-!
# Shared zero windows: no fixed all-triples deadline

Read `../../../MAZE.md` (row "Sqrt2 window: ... 14 specified multiples").

* **`transfer`**: a zero word of length `H + k + b` at `N` in `x` gives `k`-bit word `0` at
  every start `N + r`, `r < H`, in `m x` for every `m < 2^b` (carry loss at the right edge).
* **`common_zeros`**: if every all-zero word recurs in `x`, then for every finite menu, word
  width `k`, length `H` and cutoff `N₀` some `N ≥ N₀` has all members reading `0` on
  `[N, N + H)`.
* **`no_fixed_deadline`**: already the occurrence (somewhere) of every all-zero word, a
  consequence of binary disjunctivity, gives `N ≥ N₀` where every member misses `001` throughout
  `[N, N + H)`.  So no menu has bounded all-triples waits for such `x`: the window theorems'
  true deadline is unbounded (possibly sublinear) for a disjunctive `√2`.
-/

namespace NormalNumbers.SqrtTwoRoutes.SharedZeroWindows
open RecurrentComplexity TwoFrequency

/-- A long zero word survives in all small multiples, with a loss at the right edge
for multiplication and for the width of the words read. -/
theorem transfer {x : ℝ} {N H k b : ℕ} (hz : qk x (H+k+b) N = 0)
    {m : ℕ} (hm : m < 2^b) {r : ℕ} (hr : r < H) :
    qk ((m:ℝ)*x) k (N+r) = 0 := by
  let L := H+k+b
  let c := L-(r+k)
  have hc : b ≤ c := by dsimp [c,L]; omega
  have hL : r+k+c=L := by dsimp [c,L]; omega
  have carry : ⌊(m:ℝ)*orb x (N+L)⌋₊ ≤ m := by
    have h : (m:ℝ)*orb x (N+L) ≤ m := by
      simpa using mul_le_mul_of_nonneg_left (WindowedBlock.orb_lt_one x (N+L)).le
        (Nat.cast_nonneg m : (0:ℝ) ≤ m)
    simpa using Nat.floor_le_floor h
  have hmL := TrioMaskWords.qk_mul m x L N
  rw [show qk x L N=0 from hz, mul_zero, zero_add] at hmL
  have hsmall : qk ((m:ℝ)*x) L N ≤ m := hmL.le.trans ((Nat.mod_le _ _).trans carry)
  rw [BadComplexityControl.qk_mid _ N r k c,hL]
  apply Nat.div_eq_of_lt
  exact lt_of_le_of_lt ((Nat.mod_le _ _).trans hsmall)
    (hm.trans_le (Nat.pow_le_pow_right (by decide) hc))

/-- Recurrence of arbitrarily long zero words gives arbitrarily late common windows of
any prescribed length, for every finite menu and every output word width. -/
theorem common_zeros {x : ℝ} (zero : ∀ L, RecK x L 0)
    (menu : List ℕ) (k H N₀ : ℕ) : ∃ N ≥ N₀, ∀ m ∈ menu, ∀ r < H,
      qk ((m:ℝ)*x) k (N+r) = 0 := by
  obtain ⟨N,hN,hz⟩ := zero (H+k+menu.sum) N₀
  refine ⟨N,hN,fun m hm r hr => transfer hz ?_ hr⟩
  exact (List.le_sum_of_mem hm).trans_lt Nat.lt_two_pow_self

/-- Already the occurrence (somewhere) of every all-zero word, a consequence of
binary disjunctivity, precludes every fixed all-triples waiting bound. -/
theorem no_fixed_deadline {x : ℝ} (zero : ∀ L, ∃ n, qk x L n = 0)
    (menu : List ℕ) (H N₀ : ℕ) : ∃ N ≥ N₀, ∀ m ∈ menu,
      ¬ ∃ i, N ≤ i ∧ i < N+H ∧ qk ((m:ℝ)*x) 3 i = 1 := by
  have recurs (L : ℕ) : RecK x L 0 := by
    intro M
    obtain ⟨n,h⟩ := zero (M+L)
    refine ⟨n+M,by omega,?_⟩
    simpa [h] using BadComplexityControl.qk_mid x n M L 0
  obtain ⟨N,hN,blank⟩ := common_zeros recurs menu 3 H N₀
  refine ⟨N,hN,?_⟩
  intro m hm
  rintro ⟨i,hlo,hhi,hit⟩
  have h := blank m hm (i-N) (by omega)
  rw [show N+(i-N)=i by omega, hit] at h
  contradiction

end NormalNumbers.SqrtTwoRoutes.SharedZeroWindows
