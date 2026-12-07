/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FiveSheets

/-!
# Opposite sending codes: the sheet hit-fraction score is not a progress metric

For the sheet designs
`(M, k) = (3,9), (5,11), (11,11), (13,11)` of `y = sqrt 2 / 3` with multiplier `A = 3M`, safe
codes are a choice: every offset `d <= 2^(k-5) - A` gives `v = A^(-1) (2^(k-5) W + d) mod 2^k`.

* `all_words` (kernel): for every design and every five-bit word `W` there are TWO sending codes
  (`SendsG (3M) v k 5 W`) of opposite top signs.
* `balanced_cost`: an opposite-sign pair has summed baseline cost exactly `2M` on every state.
* `paired_penalties`: the summed sheet penalties of the pair are the constant baseline minus the
  two hit counts.
* `normalized_gap`: the dilution identity.  Adding weight `R` to such a pair adds `2RM` to the
  minimum mean and the fair cost alike, preserves every critical cycle, and drives the
  normalized shortfall `(S - t)/(S + 2RM)` to zero.

Weight.  A limitation of the H1/H2 ranking score (demanded fraction of the fair hit rate): the
percentage can be made arbitrarily small without changing the arithmetic input.  Nothing about
`sqrt 2`.
-/

namespace NormalNumbers.SqrtTwoRoutes.OppositeSendingCodes
open NormalNumbers CarrySound MultPhase SevenSheets TriplePin TwoFrequency EightBridge TripleParity
open ParityWords SqrtThirdLag SqrtThirdWords ExemptCancel SevenPhase

def designs : List (ℕ × ℕ) := [(3,9),(5,11),(11,11),(13,11)]
def codes : List (List (List ℕ)) := [
  [[0, 171], [116, 400], [288, 345], [347, 176], [178, 64], [464, 351], [68, 352], [240, 468],
    [356, 128], [130, 16], [473, 416], [418, 304], [192, 477], [80, 137], [480, 25], [368, 425],
    [427, 256], [144, 372], [89, 32], [432, 91], [320, 434], [95, 208], [96, 324], [212, 496],
    [384, 100], [272, 386], [160, 217], [48, 162], [221, 448], [393, 336], [281, 224], [169, 112]],
  [[0, 1775], [960, 687], [1920, 1374], [559, 832], [700, 1792], [568, 704], [1391, 1664],
    [576, 1259], [1536, 171], [175, 448], [43, 1408], [320, 47], [1280, 1007], [192, 1967],
    [1152, 333], [1839, 64], [751, 1024], [1711, 1984], [350, 896], [1856, 1583], [768, 1724],
    [1728, 1592], [640, 367], [235, 1600], [1195, 512], [1472, 1199], [384, 1067], [1071, 1344],
    [2031, 256], [943, 1216], [1357, 128], [1088, 815]],
  [[0, 1924], [1988, 64], [1121, 128], [192, 1123], [132, 256], [320, 196], [384, 1377],
    [1379, 448], [1505, 512], [576, 1507], [640, 1633], [1635, 704], [768, 644], [708, 832],
    [1889, 896], [960, 1891], [900, 1024], [1088, 964], [1152, 97], [99, 1216], [1280, 1156],
    [1220, 1344], [353, 1408], [1472, 355], [1536, 481], [483, 1600], [609, 1664], [1728, 611],
    [1668, 1792], [1856, 1732], [1920, 865], [867, 1984]],
  [[0, 1838], [1472, 1367], [791, 896], [320, 110], [1582, 1792], [1111, 1216], [640, 535],
    [1902, 64], [1536, 1431], [960, 855], [384, 279], [1856, 1646], [1280, 1070], [599, 704],
    [23, 128], [1495, 1600], [814, 1024], [343, 448], [1920, 1815], [1134, 1344], [768, 558],
    [192, 87], [1559, 1664], [1088, 878], [407, 512], [1879, 1984], [1303, 1408], [622, 832],
    [46, 256], [1728, 1623], [1152, 1047], [576, 471]]]

def design (i : ℕ) := (designs[i]?).getD (0,0)
def v (i W s : ℕ) := ((((codes[i]?).getD [])[W]?).getD [])[s]?.getD 0

theorem all_words : ∀ i<4, ∀ W<32, ∀ s<2,
    v i W s < 2^(design i).2 ∧
    sgnk (design i).2 (v i W s) = (if s=0 then (1:ℤ) else -1) ∧
    SendsG (3*(design i).1) (v i W s) (design i).2 5 W := by
  unfold SendsG
  decide +kernel

theorem balanced_cost {M k a b : ℕ} (ha : sgnk k a = 1) (hb : sgnk k b = -1) (r : ℕ) :
    ((M:ℤ)+sgnk k a*Tsh M k r) + (M+sgnk k b*Tsh M k r) = 2*M := by
  rw [ha,hb]
  ring

/-- The paired penalties explicitly count the two kinds of hit in the original code path. -/
theorem paired_penalties (x : ℝ) {M k a b : ℕ} (hM : Odd M) (hk : 1 ≤ k)
    (hMk : M ≤ 2^k) (hl : a < 2^k) (hr : b < 2^k) (ha : sgnk k a = 1)
    (hb : sgnk k b = -1) (N : ℕ) :
    (∑ j ∈ Finset.range M, Pen (dg ((x+j)/M)) k (wk k a) N) +
    (∑ j ∈ Finset.range M, Pen (dg ((x+j)/M)) k (wk k b) N) =
    ∑ n ∈ Finset.range N, (2*(M:ℤ) - 2^k *
      (hit M k a (rc x k n) + hit M k b (rc x k n) : ℤ)) := by
  rw [sheet_collapse x hM hk hMk hl N, sheet_collapse x hM hk hMk hr N,
      ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  rw [ha,hb]
  ring

/-- Adding a fixed multiple of both costs preserves all differences between path means. -/
theorem normalized_gap (S t R M : ℚ) (h : S + 2*R*M ≠ 0) :
    1 - (t + 2*R*M)/(S + 2*R*M) = (S-t)/(S + 2*R*M) := by
  field_simp
  ring

end NormalNumbers.SqrtTwoRoutes.OppositeSendingCodes
