/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.PairSixteenthPart3A
import NormalNumbers.SqrtTwoRoutes.PairSixteenthPart3B
import NormalNumbers.SqrtTwoRoutes.PairSixteenthPart3C_Join

/-!
# `δ = 1/16` pair window, part 3 of 8: pieces 11-15

v4.36 port: the pieces live in `PairSixteenthPart3A` (11-12), `PairSixteenthPart3B` (13, 15) and
`PairSixteenthPart3C*` (14); the single module needed more than 13 GB at v4.36.0.  Piece 14's
`cover14` alone needs more than 11.8 GB, so its floor goes through `dyadicFloor_of_split`
(`experiments/pair_split_piece.py`, 8 chunks), as piece 39 already does.
-/
