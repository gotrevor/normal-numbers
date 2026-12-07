/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget14Layout
import NormalNumbers.SqrtTwoRoutes.MenuGrid15

/-!
# Packed layout of the fifteen-menu run-budget certificate

The `RunBudget14Layout` records (`Nd`, `Tab`, 64-entry blocks), with 16-bit
child ids in the group records `gk (1) | gb (3) | gr (16) | gt (wt)` (the fifteen-menu tree has
more than `2 ^ 15` nodes).  **The graph is read from a `MenuCert.Data`** (`ofData`), so the
certificate for `D15.data` speaks about `d.K`, `d.A`, `d.B`, `d.lab` literally.
-/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget15

open RunBudgetCert MenuCert RunBudget14

/-- Group record `g` with 16-bit child ids. -/
def grp16 (t : Tab) (g : ℕ) : ℕ := rdl (20 + t.wt) t.gs g

/-- The certificate read from a node table (16-bit child ids). -/
def mk16 (T : ℕ) (node : ℕ → Nd) : Cert where
  T := T
  size j := (node j).n
  gid j i := (node j).row i % 2 ^ 13
  lo j i := (node j).row i / 2 ^ 13 % 2 ^ (node j).wr
  hi j i := (node j).row i / 2 ^ (13 + (node j).wr) % 2 ^ (node j).wr
  mul j := (node j).mul
  V j := (node j).V
  free j := (node j).free
  st j c i := rdl 3 ((node j).tab c).st i
  v1 j c i := rdl ((node j).tab c).w1 ((node j).tab c).v1 i
  v2 j c i := rdl ((node j).tab c).w2 ((node j).tab c).v2 i
  gk j c g := grp16 ((node j).tab c) g % 2
  gb j c g := grp16 ((node j).tab c) g / 2 % 8
  gr j c g := grp16 ((node j).tab c) g / 2 ^ 4 % 2 ^ 16
  gt j c g := grp16 ((node j).tab c) g / 2 ^ 20 % 2 ^ ((node j).tab c).wt

/-- The cell graph of a `MenuCert` grid. -/
def ofData (d : Data) : Graph where
  K := d.K
  M := d.menu.length
  A := d.A
  B := d.B
  lab := d.lab

/-- The fifteen-menu graph. -/
abbrev G15 : Graph := ofData D15.data

end NormalNumbers.SqrtTwoRoutes.RunBudget15
