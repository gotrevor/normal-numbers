/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget15D00
import NormalNumbers.SqrtTwoRoutes.RunBudget15D01
import NormalNumbers.SqrtTwoRoutes.RunBudget15D02
import NormalNumbers.SqrtTwoRoutes.RunBudget15D03
import NormalNumbers.SqrtTwoRoutes.RunBudget15D04
import NormalNumbers.SqrtTwoRoutes.RunBudget15D05
import NormalNumbers.SqrtTwoRoutes.RunBudget15D06
import NormalNumbers.SqrtTwoRoutes.RunBudget15D07
import NormalNumbers.SqrtTwoRoutes.RunBudget15D08
import NormalNumbers.SqrtTwoRoutes.RunBudget15D09
import NormalNumbers.SqrtTwoRoutes.RunBudget15D10
import NormalNumbers.SqrtTwoRoutes.RunBudget15D11
import NormalNumbers.SqrtTwoRoutes.RunBudget15D12
import NormalNumbers.SqrtTwoRoutes.RunBudget15D13
import NormalNumbers.SqrtTwoRoutes.RunBudget15D14
import NormalNumbers.SqrtTwoRoutes.RunBudget15D15
import NormalNumbers.SqrtTwoRoutes.RunBudget15D16
import NormalNumbers.SqrtTwoRoutes.RunBudget15D17
import NormalNumbers.SqrtTwoRoutes.RunBudget15D18
import NormalNumbers.SqrtTwoRoutes.RunBudget15D19
import NormalNumbers.SqrtTwoRoutes.RunBudget15D20
import NormalNumbers.SqrtTwoRoutes.RunBudget15D21

/-! The assembled run-budget certificate for the 14-menu. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget15

open NormalNumbers.SqrtTwoRoutes.RunBudget14

def node (j : ℕ) : Nd := (cond (Nat.blt j 16452) (cond (Nat.blt j 6782) (cond (Nat.blt j 2318) (cond (Nat.blt j 901) (nodes00 j) (nodes01 j)) (cond (Nat.blt j 3693) (nodes02 j) (cond (Nat.blt j 5266) (nodes03 j) (nodes04 j)))) (cond (Nat.blt j 11394) (cond (Nat.blt j 8465) (nodes05 j) (cond (Nat.blt j 9646) (nodes06 j) (nodes07 j))) (cond (Nat.blt j 12815) (nodes08 j) (cond (Nat.blt j 14354) (nodes09 j) (nodes10 j))))) (cond (Nat.blt j 24538) (cond (Nat.blt j 19565) (cond (Nat.blt j 17807) (nodes11 j) (nodes12 j)) (cond (Nat.blt j 21074) (nodes13 j) (cond (Nat.blt j 22790) (nodes14 j) (nodes15 j)))) (cond (Nat.blt j 29683) (cond (Nat.blt j 26435) (nodes16 j) (cond (Nat.blt j 28141) (nodes17 j) (nodes18 j))) (cond (Nat.blt j 31491) (nodes19 j) (cond (Nat.blt j 33119) (nodes20 j) (nodes21 j))))))

def T : ℕ := 35189

/-- The certificate. -/
def C15 : RunBudgetCert.Cert := mk16 T node

end NormalNumbers.SqrtTwoRoutes.RunBudget15
