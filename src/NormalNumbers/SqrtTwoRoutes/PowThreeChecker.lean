/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib.Data.Nat.Basic

/-!
# The Boolean checker for layered rank certificates (definitions only)

Read `PowThreeCert.lean` for the soundness theorem and `PowThreeCeiling.lean` for the use.

Level `m` works on cells `v < q` (`q = 32 · 3^m`).  The previous level's retained cells are a
strictly increasing packed array `Lp` (`nP` entries of `wP` bits).  The candidate cells are
`v = 3 Lp[i] + b`, `b < 3`, with `v mod 32 ≠ wd`, indexed by `k = 3 i + b`.  Each candidate has a
rank `R[k]`; odd ranks are retained, and a retained cell must appear in the next packed array
`Lc` (at index `C[k]`).  For each successor `u = (2v + e) mod q`, `E[2k + e]` is either the
index of `u` among the candidates (and then `R[E] ≤ R[k]`), or `3 nP + s` with `s` a gap of `Lp`
proving `u / 3 ∉ Lp`; successors with `u mod 32 = wd` are ignored.  An even-rank cell has at
most one successor of the same rank.
-/

namespace NormalNumbers.SqrtTwoRoutes.PowThreeChecker

/-- Entry `i` of a packed array of `w`-bit entries. -/
def getP (A w i : Nat) : Nat := (A >>> (w * i)) % 2 ^ w

/-- One successor `u` of a candidate of rank `rk`, with certificate entry `j`. -/
def edgeOK (_q wd nP Lp wP R wR rk u j : Nat) : Bool :=
  u % 32 == wd ||
  (if j < 3 * nP then getP Lp wP (j / 3) == u / 3 && j % 3 == u % 3 && decide (getP R wR j ≤ rk)
   else decide (j - 3 * nP ≤ nP) && (j - 3 * nP == 0 || decide (getP Lp wP (j - 3 * nP - 1) < u / 3)) &&
     (j - 3 * nP == nP || decide (u / 3 < getP Lp wP (j - 3 * nP))))

/-- The successor is a candidate of the same rank. -/
def sameRk (wd nP R wR rk u j : Nat) : Bool := u % 32 != wd && decide (j < 3 * nP) && getP R wR j == rk

/-- All checks at candidate index `k`, cell `v`. -/
def vertexAt (q wd nP Lp wP R wR E wE C wC Lc wLc nC k v : Nat) : Bool :=
  v % 32 == wd || (
    edgeOK q wd nP Lp wP R wR (getP R wR k) ((2 * v) % q) (getP E wE (2 * k)) &&
    edgeOK q wd nP Lp wP R wR (getP R wR k) ((2 * v + 1) % q) (getP E wE (2 * k + 1)) &&
    (if getP R wR k % 2 == 0 then
      !(sameRk wd nP R wR (getP R wR k) ((2 * v) % q) (getP E wE (2 * k)) &&
        sameRk wd nP R wR (getP R wR k) ((2 * v + 1) % q) (getP E wE (2 * k + 1)))
     else decide (getP C wC k < nC) && getP Lc wLc (getP C wC k) == v))

/-- The whole level: `Lp` strictly increasing, and every candidate passes. -/
def levelOK (q wd nP Lp wP R wR E wE C wC Lc wLc nC : Nat) : Bool :=
  (List.range (nP - 1)).all (fun i => decide (getP Lp wP i < getP Lp wP (i + 1))) &&
  (List.range (3 * nP)).all fun k =>
    vertexAt q wd nP Lp wP R wR E wE C wC Lc wLc nC k (3 * getP Lp wP (k / 3) + k % 3)

end NormalNumbers.SqrtTwoRoutes.PowThreeChecker
