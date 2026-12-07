/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget14D00
import NormalNumbers.SqrtTwoRoutes.RunBudget14D01
import NormalNumbers.SqrtTwoRoutes.RunBudget14D02
import NormalNumbers.SqrtTwoRoutes.RunBudget14D03
import NormalNumbers.SqrtTwoRoutes.RunBudget14D04
import NormalNumbers.SqrtTwoRoutes.RunBudget14D05
import NormalNumbers.SqrtTwoRoutes.RunBudget14D06
import NormalNumbers.SqrtTwoRoutes.RunBudget14D07
import NormalNumbers.SqrtTwoRoutes.RunBudget14D08
import NormalNumbers.SqrtTwoRoutes.RunBudget14D09
import NormalNumbers.SqrtTwoRoutes.RunBudget14D10
import NormalNumbers.SqrtTwoRoutes.RunBudget14D11
import NormalNumbers.SqrtTwoRoutes.RunBudget14D12
import NormalNumbers.SqrtTwoRoutes.RunBudget14D13
import NormalNumbers.SqrtTwoRoutes.RunBudget14D14
import NormalNumbers.SqrtTwoRoutes.RunBudget14D15

/-! The assembled run-budget certificate for the 14-menu. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget14

def node (j : ℕ) : Nd := (cond (Nat.blt j 8122) (cond (Nat.blt j 3815) (cond (Nat.blt j 1691) (cond (Nat.blt j 770) (nodes00 j) (nodes01 j)) (cond (Nat.blt j 2747) (nodes02 j) (nodes03 j))) (cond (Nat.blt j 5929) (cond (Nat.blt j 4782) (nodes04 j) (nodes05 j)) (cond (Nat.blt j 6913) (nodes06 j) (nodes07 j)))) (cond (Nat.blt j 12643) (cond (Nat.blt j 10360) (cond (Nat.blt j 9143) (nodes08 j) (nodes09 j)) (cond (Nat.blt j 11507) (nodes10 j) (nodes11 j))) (cond (Nat.blt j 14839) (cond (Nat.blt j 13850) (nodes12 j) (nodes13 j)) (cond (Nat.blt j 15949) (nodes14 j) (nodes15 j)))))

def T : ℕ := 17305

/-- The certificate. -/
def C14 : RunBudgetCert.Cert := mk T node

end NormalNumbers.SqrtTwoRoutes.RunBudget14
