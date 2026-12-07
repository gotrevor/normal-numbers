/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18D00
import NormalNumbers.SqrtTwoRoutes.RunBudget18D01
import NormalNumbers.SqrtTwoRoutes.RunBudget18D02
import NormalNumbers.SqrtTwoRoutes.RunBudget18D03
import NormalNumbers.SqrtTwoRoutes.RunBudget18D04
import NormalNumbers.SqrtTwoRoutes.RunBudget18D05
import NormalNumbers.SqrtTwoRoutes.RunBudget18D06
import NormalNumbers.SqrtTwoRoutes.RunBudget18D07
import NormalNumbers.SqrtTwoRoutes.RunBudget18D08
import NormalNumbers.SqrtTwoRoutes.RunBudget18D09
import NormalNumbers.SqrtTwoRoutes.RunBudget18D10
import NormalNumbers.SqrtTwoRoutes.RunBudget18D11
import NormalNumbers.SqrtTwoRoutes.RunBudget18D12
import NormalNumbers.SqrtTwoRoutes.RunBudget18D13
import NormalNumbers.SqrtTwoRoutes.RunBudget18D14
import NormalNumbers.SqrtTwoRoutes.RunBudget18D15
import NormalNumbers.SqrtTwoRoutes.RunBudget18D16
import NormalNumbers.SqrtTwoRoutes.RunBudget18D17
import NormalNumbers.SqrtTwoRoutes.RunBudget18D18
import NormalNumbers.SqrtTwoRoutes.RunBudget18D19
import NormalNumbers.SqrtTwoRoutes.RunBudget18D20
import NormalNumbers.SqrtTwoRoutes.RunBudget18D21
import NormalNumbers.SqrtTwoRoutes.RunBudget18D22
import NormalNumbers.SqrtTwoRoutes.RunBudget18D23
import NormalNumbers.SqrtTwoRoutes.RunBudget18D24
import NormalNumbers.SqrtTwoRoutes.RunBudget18D25
import NormalNumbers.SqrtTwoRoutes.RunBudget18D26
import NormalNumbers.SqrtTwoRoutes.RunBudget18D27
import NormalNumbers.SqrtTwoRoutes.RunBudget18D28
import NormalNumbers.SqrtTwoRoutes.RunBudget18D29
import NormalNumbers.SqrtTwoRoutes.RunBudget18D30
import NormalNumbers.SqrtTwoRoutes.RunBudget18D31
import NormalNumbers.SqrtTwoRoutes.RunBudget18D32
import NormalNumbers.SqrtTwoRoutes.RunBudget18D33
import NormalNumbers.SqrtTwoRoutes.RunBudget18D34
import NormalNumbers.SqrtTwoRoutes.RunBudget18D35
import NormalNumbers.SqrtTwoRoutes.RunBudget18D36
import NormalNumbers.SqrtTwoRoutes.RunBudget18D37
import NormalNumbers.SqrtTwoRoutes.RunBudget18D38
import NormalNumbers.SqrtTwoRoutes.RunBudget18D39
import NormalNumbers.SqrtTwoRoutes.RunBudget18D40
import NormalNumbers.SqrtTwoRoutes.RunBudget18D41
import NormalNumbers.SqrtTwoRoutes.RunBudget18D42
import NormalNumbers.SqrtTwoRoutes.RunBudget18D43
import NormalNumbers.SqrtTwoRoutes.RunBudget18D44
import NormalNumbers.SqrtTwoRoutes.RunBudget18D45
import NormalNumbers.SqrtTwoRoutes.RunBudget18D46
import NormalNumbers.SqrtTwoRoutes.RunBudget18D47
import NormalNumbers.SqrtTwoRoutes.RunBudget18D48
import NormalNumbers.SqrtTwoRoutes.RunBudget18D49
import NormalNumbers.SqrtTwoRoutes.RunBudget18D50
import NormalNumbers.SqrtTwoRoutes.RunBudget18D51
import NormalNumbers.SqrtTwoRoutes.RunBudget18D52
import NormalNumbers.SqrtTwoRoutes.RunBudget18D53
import NormalNumbers.SqrtTwoRoutes.RunBudget18D54
import NormalNumbers.SqrtTwoRoutes.RunBudget18D55
import NormalNumbers.SqrtTwoRoutes.RunBudget18D56
import NormalNumbers.SqrtTwoRoutes.RunBudget18D57
import NormalNumbers.SqrtTwoRoutes.RunBudget18D58
import NormalNumbers.SqrtTwoRoutes.RunBudget18D59
import NormalNumbers.SqrtTwoRoutes.RunBudget18D60
import NormalNumbers.SqrtTwoRoutes.RunBudget18D61
import NormalNumbers.SqrtTwoRoutes.RunBudget18D62
import NormalNumbers.SqrtTwoRoutes.RunBudget18D63
import NormalNumbers.SqrtTwoRoutes.RunBudget18D64
import NormalNumbers.SqrtTwoRoutes.RunBudget18D65
import NormalNumbers.SqrtTwoRoutes.RunBudget18D66
import NormalNumbers.SqrtTwoRoutes.RunBudget18D67
import NormalNumbers.SqrtTwoRoutes.RunBudget18D68
import NormalNumbers.SqrtTwoRoutes.RunBudget18D69
import NormalNumbers.SqrtTwoRoutes.RunBudget18D70
import NormalNumbers.SqrtTwoRoutes.RunBudget18D71
import NormalNumbers.SqrtTwoRoutes.RunBudget18D72
import NormalNumbers.SqrtTwoRoutes.RunBudget18D73
import NormalNumbers.SqrtTwoRoutes.RunBudget18D74
import NormalNumbers.SqrtTwoRoutes.RunBudget18D75
import NormalNumbers.SqrtTwoRoutes.MenuData18G

/-! The assembled run-budget certificate for the 14-menu. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

def node (j : ℕ) : Nd := (cond (Nat.blt j 27018) (cond (Nat.blt j 2027) (cond (Nat.blt j 903) (cond (Nat.blt j 346) (cond (Nat.blt j 153) (cond (Nat.blt j 37) (nodes00 j) (nodes01 j)) (cond (Nat.blt j 260) (nodes02 j) (nodes03 j))) (cond (Nat.blt j 549) (cond (Nat.blt j 443) (nodes04 j) (nodes05 j)) (cond (Nat.blt j 657) (nodes06 j) (cond (Nat.blt j 777) (nodes07 j) (nodes08 j))))) (cond (Nat.blt j 1448) (cond (Nat.blt j 1102) (cond (Nat.blt j 978) (nodes09 j) (nodes10 j)) (cond (Nat.blt j 1241) (nodes11 j) (cond (Nat.blt j 1347) (nodes12 j) (nodes13 j)))) (cond (Nat.blt j 1694) (cond (Nat.blt j 1553) (nodes14 j) (nodes15 j)) (cond (Nat.blt j 1776) (nodes16 j) (cond (Nat.blt j 1897) (nodes17 j) (nodes18 j)))))) (cond (Nat.blt j 3026) (cond (Nat.blt j 2501) (cond (Nat.blt j 2280) (cond (Nat.blt j 2161) (nodes19 j) (nodes20 j)) (cond (Nat.blt j 2390) (nodes21 j) (nodes22 j))) (cond (Nat.blt j 2736) (cond (Nat.blt j 2626) (nodes23 j) (nodes24 j)) (cond (Nat.blt j 2839) (nodes25 j) (cond (Nat.blt j 2928) (nodes26 j) (nodes27 j))))) (cond (Nat.blt j 11641) (cond (Nat.blt j 3251) (cond (Nat.blt j 3136) (nodes28 j) (nodes29 j)) (cond (Nat.blt j 4993) (nodes30 j) (cond (Nat.blt j 8337) (nodes31 j) (nodes32 j)))) (cond (Nat.blt j 18333) (cond (Nat.blt j 15214) (nodes33 j) (nodes34 j)) (cond (Nat.blt j 21233) (nodes35 j) (cond (Nat.blt j 24113) (nodes36 j) (nodes37 j))))))) (cond (Nat.blt j 89597) (cond (Nat.blt j 57142) (cond (Nat.blt j 40811) (cond (Nat.blt j 33546) (cond (Nat.blt j 30322) (nodes38 j) (nodes39 j)) (cond (Nat.blt j 37205) (nodes40 j) (nodes41 j))) (cond (Nat.blt j 47418) (cond (Nat.blt j 44044) (nodes42 j) (nodes43 j)) (cond (Nat.blt j 50447) (nodes44 j) (cond (Nat.blt j 53778) (nodes45 j) (nodes46 j))))) (cond (Nat.blt j 73388) (cond (Nat.blt j 63536) (cond (Nat.blt j 60670) (nodes47 j) (nodes48 j)) (cond (Nat.blt j 66740) (nodes49 j) (cond (Nat.blt j 70112) (nodes50 j) (nodes51 j)))) (cond (Nat.blt j 80107) (cond (Nat.blt j 76761) (nodes52 j) (nodes53 j)) (cond (Nat.blt j 83188) (nodes54 j) (cond (Nat.blt j 86109) (nodes55 j) (nodes56 j)))))) (cond (Nat.blt j 119740) (cond (Nat.blt j 102841) (cond (Nat.blt j 96370) (cond (Nat.blt j 92996) (nodes57 j) (nodes58 j)) (cond (Nat.blt j 99325) (nodes59 j) (nodes60 j))) (cond (Nat.blt j 109306) (cond (Nat.blt j 106033) (nodes61 j) (nodes62 j)) (cond (Nat.blt j 112492) (nodes63 j) (cond (Nat.blt j 116089) (nodes64 j) (nodes65 j))))) (cond (Nat.blt j 135204) (cond (Nat.blt j 126447) (cond (Nat.blt j 122942) (nodes66 j) (nodes67 j)) (cond (Nat.blt j 129364) (nodes68 j) (cond (Nat.blt j 132132) (nodes69 j) (nodes70 j)))) (cond (Nat.blt j 141857) (cond (Nat.blt j 138353) (nodes71 j) (nodes72 j)) (cond (Nat.blt j 145073) (nodes73 j) (cond (Nat.blt j 148378) (nodes74 j) (nodes75 j))))))))

def T : ℕ := 152114

/-- The certificate. -/
def C18 : RunBudgetCert.Cert := mkW 14 18 T node

/-- The eighteen-menu graph. -/
abbrev G18 : RunBudgetCert.Graph := ofGrid MenuGridWide.D18.grid

end NormalNumbers.SqrtTwoRoutes.RunBudget18
