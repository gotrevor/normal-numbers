/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib.Basic.Logic.Basic

/-!
# The two Maze predicates a route file may use

Split out of `Maze.lean` so that a route file can state a vacuity or restatement verdict without
importing the register: every edit to the register's text would otherwise rebuild every route
that imports it (for the `√2` pair certificates, parts of 25 GB each).  Same namespace, same names.
-/

namespace NormalNumbers.Maze

/-- A criterion is a **restatement** of its target when the two are logically equivalent.
The register's `restatement` rows assert this shape; most are `Tier.cited` because their
objects are not formalized. -/
def IsRestatement (criterion target : Prop) : Prop := criterion ↔ target

/-- A criterion is **vacuous for** a family when every member satisfies it, so that it
separates nothing within the family. -/
def VacuousFor {α : Type*} (criterion : α → Prop) (family : α → Prop) : Prop :=
  ∀ a, family a → criterion a

end NormalNumbers.Maze
