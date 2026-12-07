/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.SccData

/-!
# The Boolean checker for `SccWords` (definitions only)

Cells are `c < 120` (`DepthOneKeys.cell`); the triple code of `m x` at cell `c` is
`m c % 120 / 15` (`DepthOneKeys.code`).  For missing codes `(a, b, e)` a cell is `alive` if none
of its three codes is missing.  A packed rank table `rk` (`rkOf`) passes `edgeOK` if every alive edge
`c → 2c, 2c + 1 (mod 120)` between alive cells does not increase the rank, and every equal-rank
edge lies in a class listed in `cyc`.  `wm … len c acc` is
the bit set of the words `acc · 2^len + …` read along `len` further within-class steps from `c`
(digit of a cell `= c / 60`); `classMask k … r` collects the `k`-bit words of all `k`-cell
within-class paths of class `r`; `checkT k B` bounds every listed class by `B` words.
-/

namespace NormalNumbers.SqrtTwoRoutes.SccChecker

/-- Triple code of `m x` at cell `c`. -/
def code (m c : Nat) : Nat := m * c % 120 / 15

/-- No missing code at cell `c`. -/
def alive (a b e c : Nat) : Bool := code 1 c != a && code 3 c != b && code 5 c != e

/-- Rank of a cell in the packed table `R` (7 bits per cell). -/
def rkOf (R c : Nat) : Nat := (R >>> (7 * c)) % 128

/-- The two successor cells. -/
def s0 (c : Nat) : Nat := 2 * c % 120
def s1 (c : Nat) : Nat := (2 * c + 1) % 120

/-- An alive edge into class `r`. -/
def inCls (a b e : Nat) (rk : Nat) (r d : Nat) : Bool := alive a b e d && rkOf rk d == r

/-- One alive edge `c → d`: the rank does not increase, and an equal-rank edge lies in a listed
class. -/
def edge1 (a b e : Nat) (cyc : List Nat) (rk c d : Nat) : Bool :=
  !alive a b e d || (Nat.ble (rkOf rk d) (rkOf rk c) &&
    (rkOf rk d != rkOf rk c || cyc.contains (rkOf rk c)))

/-- Every alive edge passes `edge1`. -/
def edgeOK (a b e : Nat) (cyc : List Nat) (rk : Nat) : Bool :=
  (List.range 120).all fun c => !alive a b e c ||
    (edge1 a b e cyc rk c (s0 c) && edge1 a b e cyc rk c (s1 c))

/-- Words along `len` more within-class steps. -/
def wm (a b e : Nat) (rk : Nat) (r : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => 1 <<< acc
  | len + 1, c, acc =>
    (bif inCls a b e rk r (s0 c) then wm a b e rk r len (s0 c) (2 * acc + s0 c / 60) else 0) |||
    (bif inCls a b e rk r (s1 c) then wm a b e rk r len (s1 c) (2 * acc + s1 c / 60) else 0)

/-- One start cell's contribution. -/
def startMask (k a b e : Nat) (rk : Nat) (r s : Nat) : Nat :=
  bif inCls a b e rk r s then wm a b e rk r (k - 1) s (s / 60) else 0

/-- All `k`-words of class `r`. -/
def classMask (k a b e : Nat) (rk : Nat) (r : Nat) : Nat :=
  (List.range 120).foldl (fun m s => m ||| startMask k a b e rk r s) 0

/-- Number of `k`-bit words in a mask. -/
def popc (k m : Nat) : Nat := ((List.range (2 ^ k)).filter fun v => m.testBit v).length

/-- One triple of missing codes. -/
def checkT (k B a b e : Nat) (cyc : List Nat) (rk : Nat) : Bool :=
  edgeOK a b e cyc rk && cyc.all fun r => Nat.ble (popc k (classMask k a b e rk r)) B

/-- All `(b, e)` for one `a`, with its tables. -/
def checkA (k B a : Nat) (tab : List (List Nat × Nat)) : Bool :=
  (List.range 64).all fun j =>
    checkT k B a (j / 8) (j % 8) (tab.getD j ([], 0)).1 (tab.getD j ([], 0)).2

open NormalNumbers.SqrtTwoRoutes.SccData in
/-- The table for missing `x`-code `a`. -/
def tabOf (a : Nat) : List (List Nat × Nat) := [tab0, tab1, tab2, tab3, tab4, tab5, tab6, tab7].getD a []

/-- **The certificate**: all `512` triples of missing codes. -/
def checkAll (k B : Nat) : Bool :=
  checkA k B 0 (tabOf 0) && checkA k B 1 (tabOf 1) && checkA k B 2 (tabOf 2) &&
  checkA k B 3 (tabOf 3) && checkA k B 4 (tabOf 4) && checkA k B 5 (tabOf 5) &&
  checkA k B 6 (tabOf 6) && checkA k B 7 (tabOf 7)

end NormalNumbers.SqrtTwoRoutes.SccChecker
