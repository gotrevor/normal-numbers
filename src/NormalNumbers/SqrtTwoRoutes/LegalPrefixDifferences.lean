/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FibCover

/-!
# Legal prefix differences fill an interval

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", fibbinary cover).

`mask k = (4^k - 1)/3 = 0101...01` (k ones).  `difference_iff`: an integer `d` is a difference
`a - b` of two no-11 labels below `4^k` iff `|d| ≤ 2 mask k`.  Construction: `t + mask k` has
`2k` bits; its odd-position bits give a legal `a`, the complement in `mask k` of its even-position
bits a legal `b`.  The converse is `FibCover.fib_lt`.

**POSITIVE (kernel).**  Scope: after stripping `2k` high bits, the raw residual coefficient of a
stripped pair ranges over one whole interval of `4 mask k + 1` integers before any resonance or
geometry filter.  So the coefficient census carries no state information; and a fixed digit rule
with exponentially many integer outputs is a warning against reading output counts as automaton
lower bounds.  OPEN: which representatives of each difference survive the geometry.
-/

namespace NormalNumbers.SqrtTwoRoutes.LegalPrefixDifferences

open FibCover

/-- `mask k = 0101...01` with `k` ones, i.e. `(4^k - 1)/3`. -/
def mask : ℕ → ℕ
  | 0 => 0
  | k+1 => 4 * mask k + 1

private def Legal (a : ℕ) : Prop := a &&& (a >>> 1) = 0

private theorem geom (k : ℕ) : 3 * mask k + 1 = 4^k := by
  induction k with
  | zero => decide
  | succ k ih => rw [mask, pow_succ, ← ih]; omega

private theorem append_bit {a e : ℕ} (ha : Legal a) (he : e ≤ 1) : Legal (4*a+e) := by
  rcases (by omega : e=0 ∨ e=1) with rfl|rfl
  · simpa [Legal, show 4*a=2*(2*a) by ring] using fib_two_mul _ (fib_two_mul _ ha)
  · exact fib_four_mul_add_one _ ha

private theorem pack (k t : ℕ) (ht : t < 4^k) :
    ∃ a b, Legal a ∧ Legal b ∧ a ≤ mask k ∧ b ≤ mask k ∧ 2*a + mask k = t+b := by
  induction k generalizing t with
  | zero =>
    have : t=0 := by simpa using ht
    subst t; exact ⟨0,0,rfl,rfl,by decide,by decide,by decide⟩
  | succ k ih =>
    rw [pow_succ] at ht
    obtain ⟨a,b,ha,hb,h₁,h₂,eq⟩ := ih (t/4) (by omega)
    let u := t%4/2
    let v := 1-t%2
    have hu : u ≤ 1 := by dsimp [u]; omega
    have hv : v ≤ 1 := by dsimp [v]; omega
    refine ⟨4*a+u,4*b+v,append_bit ha hu,append_bit hb hv,?_,?_,?_⟩
    all_goals rw [mask]
    all_goals dsimp [u,v]; omega

/-- At a boundary after `2k` high bits, legal integer prefix differences fill the entire
interval. -/
theorem difference_iff (k : ℕ) (d : ℤ) :
    (∃ a b : ℕ, a < 4^k ∧ b < 4^k ∧ a &&& (a >>> 1) = 0 ∧ b &&& (b >>> 1) = 0 ∧
      (a:ℤ)-b=d) ↔ |d| ≤ 2 * (mask k : ℤ) := by
  have g := geom k
  have poweq : (4:ℕ)^k = 2^(2*k) := by rw [pow_mul]; norm_num
  constructor
  · rintro ⟨a,b,ha,hb,hfa,hfb,rfl⟩
    have bound (x : ℕ) (h : x < 4^k) (f : Legal x) : x ≤ 2*mask k := by
      have h' := fib_lt (2*k) x f (poweq ▸ h)
      rw [pow_succ, ← poweq] at h'
      omega
    have := bound a ha hfa
    have := bound b hb hfb
    rw [abs_le]; omega
  · intro hd
    have pos (t : ℕ) (ht : t ≤ 2*mask k) :
        ∃ a b : ℕ, a < 4^k ∧ b < 4^k ∧ Legal a ∧ Legal b ∧ a=b+t := by
      obtain ⟨a,b,ha,hb,h₁,h₂,eq⟩ := pack k (t+mask k) (by omega)
      exact ⟨2*a,b,by omega,by omega,fib_two_mul _ ha,hb,by omega⟩
    rw [abs_le] at hd
    by_cases h : 0 ≤ d
    · obtain ⟨a,b,ha,hb,hfa,hfb,eq⟩ := pos d.toNat (by omega)
      exact ⟨a,b,ha,hb,hfa,hfb,by omega⟩
    · obtain ⟨a,b,ha,hb,hfa,hfb,eq⟩ := pos (-d).toNat (by omega)
      exact ⟨b,a,hb,ha,hfb,hfa,by omega⟩

end NormalNumbers.SqrtTwoRoutes.LegalPrefixDifferences
