/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.CoverControl


/-!
# Two covering 33-blocks with certified multiple counts

Kernel-checked; ported with only this header, the docstring, the
namespace, one re-wrapped line and no `#print`.  `V = 2434933282` is a second closed 33-walk
from cell 2 on the 96-grid traversing every edge of the class-1 component (`covered`).  For a
block `W`, the phase at the block start lies in `[a/D, (a+1)/D)`, `a = 2 2^33 + W`,
`D = 96 2^33`; `dbit W m i` is the bit of `m z` at offset `i` when the endpoint test fixes it.

* **`both_counts`** (kernel): for `W` in `{UA, V}`, every `m` in `{1,3,5,7,9,15,17,127}` and every
  lag `1..16`, at least three certified EQUAL pairs and three certified DIFFERENT pairs lie
  wholly inside the block, whatever follows it.

Weight.  Finite certificates; assembled into all-prefix counts in `CoverMultiples`.
-/

namespace NormalNumbers.SqrtTwoRoutes.TwoCoverBlocks
open NormalNumbers.SqrtTwoRoutes CoverControl

def V : ℕ := 2434933282
def mults : List ℕ := [1,3,5,7,9,15,17,127]

/-- A whole block restricts the phase of y to the half-open interval
[(2*2^33+W)/(96*2^33), (2*2^33+W+1)/(96*2^33)). -/
def dbit (W m i : ℕ) : Option ℕ :=
  let f := m * 2^(i+1)
  let a := 2*2^33+W
  let lo := f*a/(96*2^33)
  let hi := (f*(a+1)-1)/(96*2^33)
  if lo = hi then some (lo%2) else none

def tally (W m k : ℕ) (same : Bool) : ℕ := ((List.range (33-k)).filter fun i =>
  match dbit W m i, dbit W m (i+k) with
  | some a, some b => (a == b) == same
  | _, _ => false).length

theorem covered : blockOK V = true ∧ V ≠ UA ∧
    (∀ e ∈ edges, ∃ r < 32, PowThreeCells.walkQ 96 2 33 V r = e.1 ∧
      PowThreeCells.walkQ 96 2 33 V (r+1) = e.2) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in
theorem both_counts : [UA,V].all (fun W => mults.all (fun m =>
    (List.range 16).all (fun j => 3 ≤ tally W m (j+1) true &&
      3 ≤ tally W m (j+1) false))) = true := by
  decide +kernel

end NormalNumbers.SqrtTwoRoutes.TwoCoverBlocks
