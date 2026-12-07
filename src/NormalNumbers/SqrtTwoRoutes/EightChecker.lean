/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.PowThreeChecker

/-!
# The Boolean checker for the single-graph all-eight cover (definitions only)

Read `EightCeiling.lean` for the use.  Cells `i < Q` (`Q = 2^18`), doubling edges
`i → (2i + e) mod Q`.  A packed chunked array `Wd` gives each cell a witness: `0` for a kept cell,
or an odd multiplier `m ≤ cap` whose image of the cell's interior meets only good `w`-bit cylinders
(`coverOK`, good = bit set in the mask `G`).  Kept cells carry ranks `Rd`: along kept-to-kept edges
the rank does not increase, and a kept cell has at most one kept successor of its own rank.
Arrays are lists of chunks of `1024` entries (`getC`).
-/

namespace NormalNumbers.SqrtTwoRoutes.EightChecker

open NormalNumbers.SqrtTwoRoutes.PowThreeChecker

/-- Entry `i` of a chunked packed array (chunks of `1024` entries of `w` bits). -/
def getC (D : List Nat) (w i : Nat) : Nat := getP (D.getD (i / 1024) 0) w (i % 1024)

/-- The multiplier `m` maps the interior of cell `i` into good `w`-bit cylinders only:
every cylinder index from `⌊u 2^w / Q⌋` to `⌊((u + m) 2^w − 1) / Q⌋` (mod `2^w`) is good,
where `u = m i mod Q`. -/
def coverOK (Q w G m i : Nat) : Bool :=
  (List.range ((((m * i % Q) + m) * 2 ^ w - 1) / Q + 1 - (m * i % Q) * 2 ^ w / Q)).all fun k =>
    G.testBit (((m * i % Q) * 2 ^ w / Q + k) % 2 ^ w)

/-- A kept cell's successor `u` respects the rank `r`. -/
def succOK (Wd : List Nat) (wW : Nat) (Rd : List Nat) (wR r u : Nat) : Bool :=
  getC Wd wW u != 0 || decide (getC Rd wR u ≤ r)

/-- The successor `u` is kept with the same rank `r`. -/
def sameK (Wd : List Nat) (wW : Nat) (Rd : List Nat) (wR r u : Nat) : Bool :=
  getC Wd wW u == 0 && getC Rd wR u == r

/-- All checks at cell `i`. -/
def cellOK (Q w G cap : Nat) (Wd : List Nat) (wW : Nat) (Rd : List Nat) (wR i : Nat) : Bool :=
  if getC Wd wW i == 0 then
    succOK Wd wW Rd wR (getC Rd wR i) (2 * i % Q) &&
    succOK Wd wW Rd wR (getC Rd wR i) ((2 * i + 1) % Q) &&
    !(sameK Wd wW Rd wR (getC Rd wR i) (2 * i % Q) &&
      sameK Wd wW Rd wR (getC Rd wR i) ((2 * i + 1) % Q))
  else
    getC Wd wW i % 2 == 1 && decide (getC Wd wW i ≤ cap) && coverOK Q w G (getC Wd wW i) i

/-- One chunk of `1024` cells. -/
def chunkOK (Q w G cap : Nat) (Wd : List Nat) (wW : Nat) (Rd : List Nat) (wR c : Nat) : Bool :=
  (List.range 1024).all fun k => cellOK Q w G cap Wd wW Rd wR (1024 * c + k)

end NormalNumbers.SqrtTwoRoutes.EightChecker
