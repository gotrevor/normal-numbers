/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget14Layout
import NormalNumbers.SqrtTwoRoutes.MenuGridWide

/-!
# Packed run-budget certificates with parametric field widths

The `RunBudget14Layout` records (`Nd`, `Tab`, 64-entry blocks) with the
global-id width `GW` and the child-id width `GRW` as parameters: rows are
`gid (GW) | lo (wr) | hi (wr)`, group records `gk (1) | gb (3) | gr (GRW) | gt (wt)`.
(`RunBudget14Layout.mk` is `mkW 13 15`, `RunBudget15Layout.mk16` is `mkW 13 16`.)
**`ofGrid`** reads the graph from a `MenuGridWide.Grid`.
-/

namespace NormalNumbers.SqrtTwoRoutes.RunBudgetW

open RunBudgetCert MenuCert RunBudget14 MenuGridWide

/-- Row `i` of a node, global ids of `GW` bits. -/
def row (GW : ℕ) (x : Nd) (i : ℕ) : ℕ := rdl (GW + 2 * x.wr) x.rows i

/-- Group record `g`, child ids of `GRW` bits. -/
def grp (GRW : ℕ) (t : Tab) (g : ℕ) : ℕ := rdl (4 + GRW + t.wt) t.gs g

/-- The certificate read from a node table. -/
def mkW (GW GRW T : ℕ) (node : ℕ → Nd) : Cert where
  T := T
  size j := (node j).n
  gid j i := row GW (node j) i % 2 ^ GW
  lo j i := row GW (node j) i / 2 ^ GW % 2 ^ (node j).wr
  hi j i := row GW (node j) i / 2 ^ (GW + (node j).wr) % 2 ^ (node j).wr
  mul j := (node j).mul
  V j := (node j).V
  free j := (node j).free
  st j c i := rdl 3 ((node j).tab c).st i
  v1 j c i := rdl ((node j).tab c).w1 ((node j).tab c).v1 i
  v2 j c i := rdl ((node j).tab c).w2 ((node j).tab c).v2 i
  gk j c g := grp GRW ((node j).tab c) g % 2
  gb j c g := grp GRW ((node j).tab c) g / 2 % 8
  gr j c g := grp GRW ((node j).tab c) g / 2 ^ 4 % 2 ^ GRW
  gt j c g := grp GRW ((node j).tab c) g / 2 ^ (4 + GRW) % 2 ^ ((node j).tab c).wt

/-- The cell graph of a wide grid. -/
def ofGrid (d : Grid) : Graph where
  K := d.K
  M := d.menu.length
  A := d.A
  B := d.B
  lab := d.lab

end NormalNumbers.SqrtTwoRoutes.RunBudgetW
