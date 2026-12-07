/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.LocalWindow

/-!
# Definitions for the five-count (`P3`-free) window certificates

A key `i < 512` carries a list of certificates, one per mask (a set of allowed cells), and for keys
with several masks a covering automaton.  Each certificate scores a cell by the centered single
digits of `x, 3x, 5x` and the centered `11` indicators of `x` and `5x` only (no `3x` pair), and
carries integer potentials on its mask.  The automaton's states are `16 v + S` with `S` the set of
mask indices whose mask contains every cell read so far; its closure check shows every path of
allowed cells stays inside one mask.  See `FiveWindow` for the theorem.
-/

namespace NormalNumbers.SqrtTwoRoutes.FiveWindow

open NormalNumbers
open BalanceDrift (centered nx)
open LocalWindow (pairM allowed)

/-- A five-count certificate on one mask. -/
structure FCert where
  mask : ℕ
  w1 : ℤ
  w3 : ℤ
  w5 : ℤ
  p1 : ℤ
  p5 : ℤ
  slope : ℕ
  span : ℕ
  packed : List ℕ
deriving Inhabited

/-- Membership of cell `v` in the mask. -/
def FCert.inM (c : FCert) (v : ℕ) : Bool := c.mask.testBit v

/-- The score at cell `v` (no pair statistic of `3x`). -/
def FCert.score (c : FCert) (v : ℕ) : ℤ :=
  c.w1 * centered 1 v + c.w3 * centered 3 v + c.w5 * centered 5 v + c.p1 * pairM 1 v +
    c.p5 * pairM 5 v

/-- The weighted cost of a unit tolerance. -/
def FCert.cost (c : FCert) : ℤ := 2 * (|c.w1| + |c.w3| + |c.w5|) + 4 * (|c.p1| + |c.p5|)

/-- The potential (24 bits per cell, 10 cells per chunk). -/
def FCert.pot (c : FCert) (v : ℕ) : ℤ :=
  ((c.packed.getD (v / 10) 0 >>> (24 * (v % 10))) % 2 ^ 24 : ℕ)

/-- The finite check of one certificate for key `i`. -/
def FCert.check (i : ℕ) (c : FCert) : Bool :=
  decide (0 < c.slope) && decide (200 * (c.span : ℤ) < 43 * (200 * c.slope - c.cost)) &&
    decide (100 * (c.span : ℤ) < 75 * (100 * c.slope - c.cost)) && (List.range 120).all fun v =>
      !(allowed i v && c.inM v) || (decide (c.pot v ≤ c.span) && (List.range 2).all fun b =>
        !(allowed i (nx v b) && c.inM (nx v b)) ||
          decide (c.pot (nx v b) - c.pot v ≤ c.score v - c.slope))

/-- The set of mask indices containing `v`, as a bit set. -/
def memMask : List FCert → ℕ → ℕ
  | [], _ => 0
  | c :: cs, v => (if c.inM v then 1 else 0) + 2 * memMask cs v

/-- The certificates and (for several masks) the covering automaton of one key. -/
structure KeyData where
  certs : List FCert
  states : List ℕ
deriving Inhabited

/-- Membership of a state in the automaton. -/
def KeyData.has (d : KeyData) (s : ℕ) : Bool := (d.states.getD (s / 240) 0).testBit (s % 240)

/-- The covering check: a single mask containing every allowed cell, or a closed automaton whose
states are never empty. -/
def KeyData.coverOK (i : ℕ) (d : KeyData) : Bool :=
  if d.states.isEmpty then
    d.certs.length == 1 &&
      (List.range 120).all fun v => !(allowed i v) || (d.certs.getD 0 default).inM v
  else
    decide (d.certs.length ≤ 4) &&
      ((List.range 120).all fun v => !(allowed i v) || d.has (16 * v + memMask d.certs v)) &&
      (List.range 1920).all fun s => !(d.has s) || (s % 16 != 0 && (List.range 2).all fun b =>
        !(allowed i (nx (s / 16) b)) ||
          d.has (16 * nx (s / 16) b + (s % 16 &&& memMask d.certs (nx (s / 16) b))))

/-- The full check of one key. -/
def KeyData.ok (i : ℕ) (d : KeyData) : Bool := d.certs.all (FCert.check i) && d.coverOK i

/-- A block of 16 keys starting at `16 b` checks. -/
def blockOK (blk : List KeyData) (b : ℕ) : Bool :=
  blk.length == 16 && (List.range 16).all fun j => (blk.getD j default).ok (16 * b + j)

end NormalNumbers.SqrtTwoRoutes.FiveWindow
