/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib.Data.Nat.Notation

/-!
# A finite certificate format: some menu member has all eight triples recurring

Definitions only (checked by `decide +kernel` on generated data; soundness in `MenuCertSound`).

**Partition.**  `Data.P i = Pt[i]` (blocked packed arrays, `PB` bits) are integer breakpoints of `[0, D]`;
cell `i < K` stands for the open interval `(P i / D, P (i+1) / D)`.  `globalOK` checks:
`P 0 = 0`, `P K = D`, strictly increasing; for each menu member `m` no point `j / (8m)` lies inside
a cell (`(8m P(i+1) - 1) / D ≤ 8m P i / D`) and the cell's `m`-label is `lab k i = ⌊8m P i / D⌋ % 8`;
no cell straddles `1/2`; the doubled image of cell `i` is the cell range `[A i, B i)`.

**Tree.**  Node `j` (`node j`, `j < T`) is a set of cells: `n` local cells with packed rows
(`W = 103` bits: global id, local successor range `[lo, hi)`, and for each missing word `w < 8` a
rank (6 bits) and a route (2 bits)), the multiplier index `k` it branches on, and for each `w` its
child node ids `ch[w]`.  A local cell is `w`-alive if its `k`-label is not `w`.  `vOK` checks, at
each alive cell: ranks never increase along alive successors; equal-rank alive successors share the
route; two of them force a nonzero route; routes name existing children.  `childOK` checks that the
cells routed to child `c` are exactly the child's cells (by global id), and that child ids increase.
`rootOK`: node `0` is all `K` cells.
-/

namespace NormalNumbers.SqrtTwoRoutes.MenuCert

/-- Entry `i` of a packed array of `b`-bit fields. -/
def rd (b A i : ℕ) : ℕ := (A >>> (b * i)) % 2 ^ b

/-- Entry `i` of a blocked packed array: block `i / 64` holds entries `64 (i / 64) ..` (small Nats,
so a lookup never shifts a large number). -/
def rdb (b : ℕ) (f : ℕ → ℕ) (i : ℕ) : ℕ := rd b (f (i / 64)) (i % 64)

/-- One tree node. -/
structure Node where
  n : ℕ
  k : ℕ
  rows : ℕ → ℕ
  ch : List (List ℕ)

/-- The whole certificate. -/
structure Data where
  menu : List ℕ
  D : ℕ
  K : ℕ
  PB : ℕ
  Pt : ℕ → ℕ
  Ab : ℕ → ℕ
  Bb : ℕ → ℕ
  Lab : List (ℕ → ℕ)
  T : ℕ
  node : ℕ → Node

/-- Row width. -/
def W : ℕ := 103

def row (nd : Node) (v : ℕ) : ℕ := rdb W nd.rows v
def gid (nd : Node) (v : ℕ) : ℕ := row nd v % 2 ^ 13
def lo (nd : Node) (v : ℕ) : ℕ := row nd v / 2 ^ 13 % 2 ^ 13
def hi (nd : Node) (v : ℕ) : ℕ := row nd v / 2 ^ 26 % 2 ^ 13
def rk (nd : Node) (w v : ℕ) : ℕ := row nd v / 2 ^ (39 + 8 * w) % 2 ^ 6
def rt (nd : Node) (w v : ℕ) : ℕ := row nd v / 2 ^ (45 + 8 * w) % 2 ^ 2

namespace Data

variable (d : Data)

def P (i : ℕ) : ℕ := rdb d.PB d.Pt i
def A (i : ℕ) : ℕ := rdb 13 d.Ab i
def B (i : ℕ) : ℕ := rdb 13 d.Bb i
def lab (k i : ℕ) : ℕ := rdb 3 (d.Lab.getD k fun _ => 0) i
def mul (k : ℕ) : ℕ := d.menu.getD k 0

def cellOK (i : ℕ) : Bool :=
  decide (d.P i < d.P (i + 1)) &&
  (List.range d.menu.length).all (fun k =>
    decide ((8 * d.mul k * d.P (i + 1) - 1) / d.D ≤ 8 * d.mul k * d.P i / d.D) &&
    d.lab k i == 8 * d.mul k * d.P i / d.D % 8) &&
  !(decide (2 * d.P i < d.D) && decide (d.D < 2 * d.P (i + 1))) &&
  (let s := if 2 * d.P (i + 1) ≤ d.D then 0 else d.D
   d.P (d.A i) == 2 * d.P i - s && d.P (d.B i) == 2 * d.P (i + 1) - s &&
     decide (d.A i < d.B i) && decide (d.B i ≤ d.K))

def globalOK : Bool :=
  d.P 0 == 0 && d.P d.K == d.D && decide (0 < d.K) && decide (0 < d.menu.length) &&
    d.menu.all (fun m => decide (0 < m)) && (List.range d.K).all d.cellOK

def alive (nd : Node) (w v : ℕ) : Bool := d.lab nd.k (gid nd v) != w

def vOK (nd : Node) (v : ℕ) : Bool :=
  let g := gid nd v
  let a := lo nd v
  let b := hi nd v
  decide (g < d.K) && (v + 1 == nd.n || decide (g < gid nd (v + 1))) &&
  decide (a ≤ b) && decide (b ≤ nd.n) &&
  (a == 0 || decide (gid nd (a - 1) < d.A g)) && (a == nd.n || decide (d.A g ≤ gid nd a)) &&
  (b == 0 || decide (gid nd (b - 1) < d.B g)) && (b == nd.n || decide (d.B g ≤ gid nd b)) &&
  (List.range 8).all fun w =>
    !d.alive nd w v ||
    (let r := rk nd w v
     let t := rt nd w v
     let same := (List.range' a (b - a)).filter fun u => d.alive nd w u && rk nd w u == r
     ((List.range' a (b - a)).all fun u => !d.alive nd w u || decide (rk nd w u ≤ r)) &&
     (same.all fun u => rt nd w u == t) &&
     (decide (same.length < 2) || t != 0) &&
     decide (t ≤ (nd.ch.getD w []).length))

def childOK (j : ℕ) (nd : Node) (w c : ℕ) : Bool :=
  let j' := (nd.ch.getD w []).getD c 0
  let nd' := d.node j'
  decide (j < j') && decide (j' < d.T) &&
  ((List.range nd.n).filter fun v => d.alive nd w v && rt nd w v == c + 1).map (gid nd) ==
    (List.range nd'.n).map (gid nd')

def nodeHead (j : ℕ) : Bool := decide ((d.node j).k < d.menu.length) && (d.node j).ch.length == 8

def childAll (j w : ℕ) : Bool :=
  (List.range ((d.node j).ch.getD w []).length).all fun c => d.childOK j (d.node j) w c

def nodeOK (j : ℕ) : Bool :=
  d.nodeHead j && (List.range (d.node j).n).all (d.vOK (d.node j)) && (List.range 8).all (d.childAll j)

def rootOK : Bool :=
  let nd := d.node 0
  nd.n == d.K && (List.range d.K).all fun v => gid nd v == v

end Data

end NormalNumbers.SqrtTwoRoutes.MenuCert
