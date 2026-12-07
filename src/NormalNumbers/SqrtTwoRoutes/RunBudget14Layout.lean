/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudgetSound
import NormalNumbers.SqrtTwoRoutes.MenuData14G

/-!
# Packed layout of the fourteen-menu run-budget certificate

**The graph is D14's own data**: `G14` reads the cell count, the doubling
successor ranges `[A u, B u)` and the fourteen label tables straight from the packed arrays of
`MenuCert.D14` (`MenuData14G`, copied unchanged), through the same `rdb`
accessors as `MenuCert.Data.A`, `Data.B`, `Data.lab`.  So `G14.A u = D14.data.A u`,
`G14.B u = D14.data.B u` and `G14.lab k u = D14.data.lab k u` hold by `rfl`, with the same cell
order and multiplier order (1, 3, 5, 39, 41, 59, 61, 67, 73, 75, 79, 89, 93, 101).

Each certificate node is a record `Nd` (local size `n`, multiplier `mul`, value `V`, `free`,
row width `wr`, rows packed as `gid (13 bits) | lo (wr) | hi (wr)`, and one `Tab` per omitted
label).  A `Tab` packs the status (3 bits), `v1` (`w1` bits), `v2` (`w2` bits) of every local
cell and the group records `gk (1) | gb (3) | gr (15) | gt (wt)`.  Every packed array is a list
of 64-entry blocks (`rdl`), so no lookup shifts a large number.  `mk` turns a node table into
a `RunBudgetCert.Cert`.
-/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget14

open RunBudgetCert MenuCert

/-- One omitted-label table of a node. -/
structure Tab where
  w1 : ℕ
  w2 : ℕ
  wt : ℕ
  st : List ℕ
  v1 : List ℕ
  v2 : List ℕ
  gs : List ℕ

/-- One certificate node. -/
structure Nd where
  n : ℕ
  mul : ℕ
  V : ℕ
  free : Bool
  wr : ℕ
  rows : List ℕ
  tabs : List Tab

/-- Entry `i` of a list of 64-entry blocks of `b`-bit fields (a lookup shifts one block only). -/
def rdl (b : ℕ) (L : List ℕ) (i : ℕ) : ℕ := rd b (L.getD (i / 64) 0) (i % 64)

def tab0 : Tab := ⟨0, 0, 0, [], [], [], []⟩

/-- Table `c` of a node. -/
def Nd.tab (x : Nd) (c : ℕ) : Tab := x.tabs.getD c tab0

/-- Row `i` of a node. -/
def Nd.row (x : Nd) (i : ℕ) : ℕ := rdl (13 + 2 * x.wr) x.rows i

/-- Group record `g` of a table. -/
def Tab.grp (t : Tab) (g : ℕ) : ℕ := rdl (19 + t.wt) t.gs g

/-- The certificate read from a node table. -/
def mk (T : ℕ) (node : ℕ → Nd) : Cert where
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
  gk j c g := ((node j).tab c).grp g % 2
  gb j c g := ((node j).tab c).grp g / 2 % 8
  gr j c g := ((node j).tab c).grp g / 2 ^ 4 % 2 ^ 15
  gt j c g := ((node j).tab c).grp g / 2 ^ 19 % 2 ^ ((node j).tab c).wt

/-- Two consecutive range checks combine (index arithmetic passed as equations, so no
elaboration step unfolds a range). -/
theorem all_comb {p : ℕ → Bool} {a n b m c : ℕ} (h1 : (List.range' a n).all p = true)
    (h2 : (List.range' b m).all p = true) (hb : a + n = b) (hc : n + m = c) :
    (List.range' a c).all p = true := by
  subst hb hc
  simp only [List.all_eq_true, List.mem_range'_1] at *
  intro j hj
  by_cases h : j < a + n
  · exact h1 j ⟨hj.1, h⟩
  · exact h2 j ⟨by omega, by omega⟩

/-- D14's cell graph. -/
def G14 : Graph where
  K := D14.K
  M := D14.menu.length
  A i := rdb 13 D14.Ab i
  B i := rdb 13 D14.Bb i
  lab k i := rdb 3 (D14.Lab.getD k fun _ => 0) i

end NormalNumbers.SqrtTwoRoutes.RunBudget14
