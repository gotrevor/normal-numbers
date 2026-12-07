/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.PellBlockClass

/-!
# An iterated-logarithmic count of near-miss starts for `√2`

Read `../../../MAZE.md` (row "Sqrt2 window: ... 14 specified multiples").
**`prefix_count`**: with the tower
`T 0 = 1`, `T (n+1) = 2^(T n)`, the qualifying near-miss starts below `L + T n` number at most
`L + 1 + n M`, `M` the `PellBlockClass.block_count_all` constant: an explicit iterated-logarithmic
bound, an immediate corollary of the local count.
-/

namespace NormalNumbers.SqrtTwoRoutes.PellTowerCount
open PeriodicBlocks

def tower : ℕ → ℕ
  | 0 => 1
  | n+1 => 2^(tower n)

def limit (L : ℕ) := L * (2*4^L+1) * 4^L * 4^L

/-- Each additional binary exponentiation in the cutoff increases the bound
on the total number of extreme repetition starts by at most a fixed constant. -/
theorem prefix_count {p C : ℕ} (hp : 1 ≤ p) (n : ℕ) (T : Finset ℕ)
    (hT : ∀ s ∈ T, s < p+C+2+tower n)
    (ev : ∀ s ∈ T, ∃ k : ℕ, s ≤ k+C ∧ PerBlock (Real.sqrt 2) p s (s+p+k)) :
    T.card ≤ (p+C+2)+1+n*limit (p+C+2) := by
  classical
  let L := p+C+2
  change T.card ≤ L+1+n*limit L
  induction n generalizing T with
  | zero =>
    have sub : T ⊆ Finset.range (L+1) :=
      fun s hs => Finset.mem_range.mpr (hT s hs)
    simpa using Finset.card_le_card sub
  | succ n ih =>
    let S := L+tower n
    let A := T.filter fun s => s < S
    let B := T.filter fun s => ¬s < S
    have ha : A.card ≤ L+1+n*limit L :=
      ih A (fun s hs => (Finset.mem_filter.mp hs).2)
        (fun s hs => ev s (Finset.mem_filter.mp hs).1)
    have hb : B.card ≤ limit L := by
      apply PellBlockClass.block_count_all (C:=C) (S:=S) hp (by dsimp [S,L]; omega)
      · intro s hs
        obtain ⟨ht,hn⟩ := Finset.mem_filter.mp hs
        have lt := hT s ht
        change s < L + 2^(tower n) at lt
        have he : S-L = tower n := by dsimp [S]; omega
        change S ≤ s ∧ s < S + 2^(S-L)
        rw [he]
        exact ⟨by omega,lt.trans_le (Nat.add_le_add_right (Nat.le_add_right L _) _)⟩
      · exact fun s hs => ev s (Finset.mem_filter.mp hs).1
    have split : A.card + B.card = T.card := Finset.card_filter_add_card_filter_not _
    rw [Nat.succ_mul]
    omega

end NormalNumbers.SqrtTwoRoutes.PellTowerCount
