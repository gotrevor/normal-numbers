/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.SevenSheets
import NormalNumbers.SqrtTwoRoutes.SqrtTwoMult

/-!
# Five sheets of `sqrt 2 / 3` at width nine: every five-bit word of `sqrt 2`, sharp at `28/9`

Take `y = sqrt 2 / 3` and the five
sheets `z_j = (y + j) / 5`.  Multiplication by `15` sends each sheet back to
`sqrt 2 + 3 j`, so an occurrence of a `x 15` sending code `v` (width `9`, `15 <= 2^4`) on any
sheet is an occurrence of the word in `sqrt 2` itself (`occ_sheets_mul`).  The sheet
denominator `5` and the sending multiplier `15` are separate.

* The 512-state doubling graph with cost `5 + s votes5` (`votes5 = Tsh 5 9`): for BOTH signs
  the sharp slope is `28/9`, attained by one critical simple 9-cycle (`posCycle9`,
  `negCycle9`, `extremal9`).  `path_defects`: along every path,
  `dev + 56 N - 111 <= 18 sum cost`, `dev` = departures from the critical cycle
  (integer potentials, kernel-checked).
* `lag_bound9`, `lag_dev`: lag-9 mismatches of any digit projection are at most
  `9 dev + 81`.
* `five_lower` (every real `y`, `x = 3 y`, every code `v` sending `W` under `x 15`):
  `lagc_9(y) - 18 (9 sum_j Pen - 28 N) - 1080 <= 82944 F_W(x, N)`.
* For `y = sqrt 2 / 3`, `3` does not divide `2^9 - 1`, so `SqrtTwoMult.lag_mult` gives the
  unconditional floor `N <= K (lagc_9 + 1)^2`.  `sqrt_gap`: a one-sided `o(sqrt N)` bound
  on `9 sum_j Pen - 28 N` along an unbounded sequence then makes `lagc_9 - 18 (...)` unbounded.
* **`sqrt_two_five`**: every five-bit word `W` of `sqrt 2` has a width-9 `x 15` code `v` such
  that the OPEN premise `FivePen v` makes `W` recur in `sqrt 2`.

Weight.  The arithmetic legs (sheet identity, graph certificate, lag floor) are unconditional.
The premise is one-sided at the SHARP threshold `28/9` with an `o(sqrt N)` allowance, the same
for both signs.  By `SevenSheets.sheet_collapse` it is a statement about the 9-bit codes of
`sqrt 2 / 3` alone: `4608` times the code hits must keep pace with the cost excess over the
sharp slope, up to `o(sqrt N)`.  It is OPEN.
-/

namespace NormalNumbers.SqrtTwoRoutes.FiveSheets

open NormalNumbers TriplePin TwoFrequency EightBridge TripleParity ParityWords MenuCount
open SqrtThirdLag SqrtThirdWords SevenPhase MultPhase CarrySound ExemptCancel
open SevenSheets SevenSheetGraph PowThreeBridge SqrtTwoMult

/-! ## A sending multiplier different from the sheet denominator -/

theorem code_add_int (y : ℝ) (m n : ℕ) (t : ℤ) :
    code m ((2 : ℝ) ^ n * (y + t)) = code m ((2 : ℝ) ^ n * y) := by
  unfold MenuCount.code
  rw [show (2 : ℝ) ^ n * (y + t) = (2 : ℝ) ^ n * y + ((2 ^ n * t : ℤ) : ℝ) by push_cast; ring,
    Int.fract_add_intCast]

/-- **Disjoint occurrences, separate multiplier**: if `A (y + j) / M = x + t_j` with `t_j`
an integer, occurrences of an `x A` sending code on the `M` sheets are occurrences in `x`. -/
theorem occ_sheets_mul (x y : ℝ) {M A : ℕ} (hM : Odd M) (hA : 1 ≤ A) {k m v W : ℕ}
    (hMk : M ≤ 2 ^ k) (hm : m ≤ k) (hv : v < 2 ^ k) (hs : SendsG A v k m W)
    (hxy : ∀ j : ℕ, ∃ t : ℤ, (A : ℝ) * ((y + j) / M) = x + t) (N : ℕ) :
    ∑ j ∈ Finset.range M, occW (dg ((y + j) / M)) k (wk k v) N ≤ FX x m W N := by
  have hM0 := hM.pos
  unfold occW
  rw [← Finset.card_biUnion]
  · unfold FX
    refine Finset.card_le_card fun n hn => ?_
    obtain ⟨j, _, hn⟩ := Finset.mem_biUnion.mp hn
    simp only [Finset.mem_filter] at hn ⊢
    refine ⟨hn.1, ?_⟩
    obtain ⟨c, hc, hcode⟩ := code_mult_m ((y + j) / M) n (M := A) hA hm
      (window_of_digits _ hn.2 (valk k v hv))
    obtain ⟨t, ht⟩ := hxy j
    rw [ht, code_add_int] at hcode
    rw [hcode, hs c hc]
  · intro j hj j' hj' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro n h1 h2
    simp only [Finset.mem_filter] at h1 h2
    have e1 := window_of_digits _ h1.2 (valk k v hv)
    have e2 := window_of_digits _ h2.2 (valk k v hv)
    rw [code_sheet y hM0] at e1 e2
    have e3 : (2 ^ k * sh M y n j + rc y k n) / M = (2 ^ k * sh M y n j' + rc y k n) / M := by
      exact_mod_cast e1.trans e2.symm
    exact hne (sh_inj hM y n hj hj' (lift_inj hM0 hMk e3))

/-! ## The 512-state graph -/

/-- Sum of the five top Walsh signs over the lifts `floor((512 t + r) / 5)`. -/
def votes5 (r : ℕ) : ℤ := ∑ t ∈ Finset.range 5, sgnk 9 ((512 * t + r) / 5)

/-- A step of the nine-bit sliding window. -/
def Step9 (r u : ℕ) : Prop := u = 2 * r % 512 ∨ u = (2 * r + 1) % 512

/-- The critical cycles, positive and negative sign. -/
def posCycle9 : List ℕ := [107, 214, 428, 345, 179, 358, 205, 410, 309]
def negCycle9 : List ℕ := [83, 166, 332, 153, 306, 101, 202, 404, 297]

/-- Successor on a listed cycle; every other state maps outside the graph. -/
def nxt (cs : List ℕ) (r : ℕ) : ℕ := ((cs.zip (cs.drop 1 ++ cs.take 1)).lookup r).getD 512

private def closed9 (cs : List ℕ) : Bool := (List.range cs.length).all fun i =>
  let r := cs[i]!
  let u := cs[(i + 1) % cs.length]!
  u == 2 * r % 512 || u == (2 * r + 1) % 512

/-- **Sharpness**: both critical cycles are closed 9-walks of total cost `28`. -/
theorem extremal9 : closed9 posCycle9 = true ∧ closed9 negCycle9 = true ∧
    (posCycle9.map (fun r => 5 + votes5 r)).sum = 28 ∧
    (negCycle9.map (fun r => 5 - votes5 r)).sum = 28 ∧
    posCycle9.length = 9 ∧ negCycle9.length = 9 := by decide +kernel

private def posDef : Array ℤ := #[
  87, 87, 102, 102, 111, 111, 81, 81, 111, 111, 90, 90, 60, 60, 96, 96,
  99, 99, 90, 90, 69, 69, 105, 105, 39, 39, 75, 75, 111, 111, 111, 111,
  111, 111, 111, 111, 105, 105, 69, 69, 105, 105, 69, 69, 33, 33, 69, 69,
  84, 84, 48, 48, 84, 84, 111, 111, 48, 48, 84, 84, 111, 111, 111, 111,
  111, 111, 90, 90, 90, 90, 54, 54, 84, 84, 111, 111, 84, 84, 93, 93,
  99, 99, 111, 111, 84, 84, 63, 63, 48, 48, 84, 84, 63, 63, 84, 84,
  63, 63, 99, 99, 63, 63, 99, 99, 89, 89, 54, 55, 21, 21, 57, 57,
  30, 30, 66, 66, 102, 102, 99, 99, 86, 86, 111, 111, 111, 111, 90, 90,
  108, 108, 90, 90, 69, 69, 105, 105, 111, 111, 105, 105, 69, 69, 105, 105,
  99, 99, 99, 99, 99, 99, 63, 63, 90, 90, 63, 63, 72, 72, 108, 108,
  78, 78, 111, 111, 111, 111, 111, 111, 99, 99, 111, 111, 111, 111, 90, 90,
  81, 81, 46, 47, 54, 54, 90, 90, 111, 111, 78, 78, 99, 99, 63, 63,
  42, 42, 78, 78, 111, 111, 78, 78, 76, 76, 40, 40, 78, 79, 41, 41,
  45, 45, 81, 81, 84, 84, 71, 70, 0, 0, 36, 36, 72, 72, 36, 36,
  45, 45, 45, 45, 81, 81, 45, 45, 36, 36, 72, 72, 45, 45, 81, 81,
  81, 81, 101, 101, 111, 111, 90, 90, 93, 93, 90, 90, 69, 69, 105, 105,
  72, 72, 87, 87, 69, 69, 105, 105, 48, 48, 84, 84, 111, 111, 111, 111,
  111, 111, 90, 90, 90, 90, 54, 54, 69, 69, 105, 105, 69, 69, 105, 105,
  78, 78, 111, 111, 105, 105, 78, 78, 84, 84, 48, 48, 84, 84, 48, 48,
  53, 53, 89, 89, 110, 111, 78, 78, 51, 51, 87, 87, 71, 71, 87, 87,
  57, 57, 93, 93, 111, 111, 111, 111, 84, 84, 48, 48, 39, 39, 75, 75,
  63, 63, 99, 99, 111, 111, 111, 111, 102, 103, 111, 111, 105, 105, 69, 69,
  96, 96, 60, 60, 25, 25, 63, 62, 66, 66, 69, 69, 66, 66, 30, 30,
  30, 30, 66, 66, 93, 93, 66, 66, 66, 66, 78, 78, 42, 42, 78, 78,
  21, 21, 57, 57, 93, 93, 111, 111, 111, 111, 111, 111, 90, 90, 54, 54,
  90, 90, 54, 54, 33, 33, 69, 69, 74, 74, 95, 94, 56, 56, 20, 20,
  60, 60, 96, 96, 105, 105, 96, 96, 84, 84, 99, 99, 87, 86, 111, 111,
  51, 51, 15, 15, 51, 51, 15, 15, 15, 15, 51, 51, 15, 15, 51, 51,
  60, 60, 96, 96, 96, 96, 75, 75, 111, 111, 90, 90, 59, 59, 95, 95,
  87, 87, 90, 90, 69, 69, 105, 105, 48, 48, 84, 84, 111, 111, 96, 96,
  111, 111, 96, 96, 111, 111, 80, 80, 111, 111, 90, 90, 69, 69, 105, 105,
  99, 99, 72, 72, 69, 69, 105, 105, 48, 48, 84, 84, 111, 111, 111, 111]

private def negDef : Array ℤ := #[
  111, 111, 111, 111, 84, 84, 48, 48, 105, 105, 69, 69, 72, 72, 99, 99,
  105, 105, 69, 69, 90, 90, 111, 111, 80, 80, 111, 111, 96, 96, 111, 111,
  96, 96, 111, 111, 84, 84, 48, 48, 105, 105, 69, 69, 90, 90, 87, 87,
  95, 95, 59, 59, 90, 90, 111, 111, 75, 75, 96, 96, 96, 96, 60, 60,
  51, 51, 15, 15, 51, 51, 15, 15, 15, 15, 51, 51, 15, 15, 51, 51,
  111, 111, 86, 87, 99, 99, 84, 84, 96, 96, 105, 105, 96, 96, 60, 60,
  20, 20, 56, 56, 94, 95, 74, 74, 69, 69, 33, 33, 54, 54, 90, 90,
  54, 54, 90, 90, 111, 111, 111, 111, 111, 111, 93, 93, 57, 57, 21, 21,
  78, 78, 42, 42, 78, 78, 66, 66, 66, 66, 93, 93, 66, 66, 30, 30,
  30, 30, 66, 66, 69, 69, 66, 66, 62, 63, 25, 25, 60, 60, 96, 96,
  69, 69, 105, 105, 111, 111, 103, 102, 111, 111, 111, 111, 99, 99, 63, 63,
  75, 75, 39, 39, 48, 48, 84, 84, 111, 111, 111, 111, 93, 93, 57, 57,
  87, 87, 71, 71, 87, 87, 51, 51, 78, 78, 111, 110, 89, 89, 53, 53,
  48, 48, 84, 84, 48, 48, 84, 84, 78, 78, 105, 105, 111, 111, 78, 78,
  105, 105, 69, 69, 105, 105, 69, 69, 54, 54, 90, 90, 90, 90, 111, 111,
  111, 111, 111, 111, 84, 84, 48, 48, 105, 105, 69, 69, 87, 87, 72, 72,
  105, 105, 69, 69, 90, 90, 93, 93, 90, 90, 111, 111, 101, 101, 81, 81,
  81, 81, 45, 45, 72, 72, 36, 36, 45, 45, 81, 81, 45, 45, 45, 45,
  36, 36, 72, 72, 36, 36, 0, 0, 70, 71, 84, 84, 81, 81, 45, 45,
  41, 41, 79, 78, 40, 40, 76, 76, 78, 78, 111, 111, 78, 78, 42, 42,
  63, 63, 99, 99, 78, 78, 111, 111, 90, 90, 54, 54, 47, 46, 81, 81,
  90, 90, 111, 111, 111, 111, 99, 99, 111, 111, 111, 111, 111, 111, 78, 78,
  108, 108, 72, 72, 63, 63, 90, 90, 63, 63, 99, 99, 99, 99, 99, 99,
  105, 105, 69, 69, 105, 105, 111, 111, 105, 105, 69, 69, 90, 90, 108, 108,
  90, 90, 111, 111, 111, 111, 86, 86, 99, 99, 102, 102, 66, 66, 30, 30,
  57, 57, 21, 21, 55, 54, 89, 89, 99, 99, 63, 63, 99, 99, 63, 63,
  84, 84, 63, 63, 84, 84, 48, 48, 63, 63, 84, 84, 111, 111, 99, 99,
  93, 93, 84, 84, 111, 111, 84, 84, 54, 54, 90, 90, 90, 90, 111, 111,
  111, 111, 111, 111, 84, 84, 48, 48, 111, 111, 84, 84, 48, 48, 84, 84,
  69, 69, 33, 33, 69, 69, 105, 105, 69, 69, 105, 105, 111, 111, 111, 111,
  111, 111, 111, 111, 75, 75, 39, 39, 105, 105, 69, 69, 90, 90, 99, 99,
  96, 96, 60, 60, 90, 90, 111, 111, 81, 81, 111, 111, 102, 102, 87, 87]

/-- One cell of `defect_edges` (v4.36 port: named so the check runs in chunks; one
`decide +kernel` over all 512 cells needs more than 13 GB at v4.36.0). -/
private abbrev EdgeAt (rv : ℕ) (b : Fin 2) : Prop :=
    let u := (2 * rv + b.val) % 512
    (if u ≠ nxt posCycle9 rv then (1 : ℤ) else 0) + 56 + posDef[u]! ≤
      18 * (5 + votes5 rv) + posDef[rv]! ∧
    (if u ≠ nxt negCycle9 rv then (1 : ℤ) else 0) + 56 + negDef[u]! ≤
      18 * (5 - votes5 rv) + negDef[rv]!

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem edge_chunk0 : ∀ i < 32, ∀ b : Fin 2, EdgeAt (32 * 0 + i) b := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem edge_chunk1 : ∀ i < 32, ∀ b : Fin 2, EdgeAt (32 * 1 + i) b := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem edge_chunk2 : ∀ i < 32, ∀ b : Fin 2, EdgeAt (32 * 2 + i) b := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem edge_chunk3 : ∀ i < 32, ∀ b : Fin 2, EdgeAt (32 * 3 + i) b := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem edge_chunk4 : ∀ i < 32, ∀ b : Fin 2, EdgeAt (32 * 4 + i) b := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem edge_chunk5 : ∀ i < 32, ∀ b : Fin 2, EdgeAt (32 * 5 + i) b := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem edge_chunk6 : ∀ i < 32, ∀ b : Fin 2, EdgeAt (32 * 6 + i) b := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem edge_chunk7 : ∀ i < 32, ∀ b : Fin 2, EdgeAt (32 * 7 + i) b := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem edge_chunk8 : ∀ i < 32, ∀ b : Fin 2, EdgeAt (32 * 8 + i) b := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem edge_chunk9 : ∀ i < 32, ∀ b : Fin 2, EdgeAt (32 * 9 + i) b := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem edge_chunk10 : ∀ i < 32, ∀ b : Fin 2, EdgeAt (32 * 10 + i) b := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem edge_chunk11 : ∀ i < 32, ∀ b : Fin 2, EdgeAt (32 * 11 + i) b := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem edge_chunk12 : ∀ i < 32, ∀ b : Fin 2, EdgeAt (32 * 12 + i) b := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem edge_chunk13 : ∀ i < 32, ∀ b : Fin 2, EdgeAt (32 * 13 + i) b := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem edge_chunk14 : ∀ i < 32, ∀ b : Fin 2, EdgeAt (32 * 14 + i) b := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem edge_chunk15 : ∀ i < 32, ∀ b : Fin 2, EdgeAt (32 * 15 + i) b := by decide +kernel

private theorem defect_edges : ∀ r : Fin 512, ∀ b : Fin 2,
    let u := (2 * r.val + b.val) % 512
    (if u ≠ nxt posCycle9 r then (1 : ℤ) else 0) + 56 + posDef[u]! ≤
      18 * (5 + votes5 r.val) + posDef[r.val]! ∧
    (if u ≠ nxt negCycle9 r then (1 : ℤ) else 0) + 56 + negDef[u]! ≤
      18 * (5 - votes5 r.val) + negDef[r.val]! := by
  -- v4.36 port: checked in sixteen 32-cell chunks (`edge_chunk0` … `edge_chunk15`).
  intro r b
  obtain ⟨q, i, hi, hr⟩ : ∃ q i, i < 32 ∧ r.val = 32 * q + i :=
    ⟨r.val / 32, r.val % 32, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod _ 32).symm⟩
  have hq : q < 16 := by have := r.isLt; omega
  have key : EdgeAt r.val b := by
    rw [hr]
    interval_cases q
    · exact edge_chunk0 i hi b
    · exact edge_chunk1 i hi b
    · exact edge_chunk2 i hi b
    · exact edge_chunk3 i hi b
    · exact edge_chunk4 i hi b
    · exact edge_chunk5 i hi b
    · exact edge_chunk6 i hi b
    · exact edge_chunk7 i hi b
    · exact edge_chunk8 i hi b
    · exact edge_chunk9 i hi b
    · exact edge_chunk10 i hi b
    · exact edge_chunk11 i hi b
    · exact edge_chunk12 i hi b
    · exact edge_chunk13 i hi b
    · exact edge_chunk14 i hi b
    · exact edge_chunk15 i hi b
  exact key

private theorem defect_bounds : ∀ r : Fin 512, 0 ≤ posDef[r.val]! ∧ posDef[r.val]! ≤ 111 ∧
    0 ≤ negDef[r.val]! ∧ negDef[r.val]! ≤ 111 := by decide +kernel

theorem deviations_succ (f r : ℕ → ℕ) (j : ℕ) :
    (deviations f r (j + 1) : ℤ) = deviations f r j + (if r (j + 1) ≠ f (r j) then 1 else 0) := by
  simp only [deviations, Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
    push_cast; rfl
  · simp

/-- **Every departure from the critical cycle costs**: along every path of the graph,
`dev + 56 N - 111 <= 18 sum (5 + s votes5)`, both signs. -/
theorem path_defects (r : ℕ → ℕ) (hr : ∀ n, r n < 512) (hs : ∀ n, Step9 (r n) (r (n + 1)))
    (N : ℕ) :
    (deviations (nxt posCycle9) r N : ℤ) + 56 * N - 111 ≤
      18 * ∑ n ∈ Finset.range N, (5 + votes5 (r n)) ∧
    (deviations (nxt negCycle9) r N : ℤ) + 56 * N - 111 ≤
      18 * ∑ n ∈ Finset.range N, (5 - votes5 (r n)) := by
  have tel (j : ℕ) :
      (deviations (nxt posCycle9) r j : ℤ) + 56 * j + posDef[r j]! ≤
        18 * (∑ n ∈ Finset.range j, (5 + votes5 (r n))) + posDef[r 0]! ∧
      (deviations (nxt negCycle9) r j : ℤ) + 56 * j + negDef[r j]! ≤
        18 * (∑ n ∈ Finset.range j, (5 - votes5 (r n))) + negDef[r 0]! := by
    induction j with
    | zero => simp [deviations]
    | succ j ih =>
      obtain ⟨b, hb, eq⟩ : ∃ b < 2, r (j + 1) = (2 * r j + b) % 512 := by
        rcases hs j with h | h
        · exact ⟨0, by decide, by simpa using h⟩
        · exact ⟨1, by decide, h⟩
      have edge := defect_edges ⟨r j, hr j⟩ ⟨b, hb⟩
      dsimp only at edge
      rw [← eq] at edge
      rw [deviations_succ, deviations_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Nat.cast_succ]
      constructor <;> linarith only [edge.1, edge.2, ih.1, ih.2]
  have v := tel N
  obtain ⟨p0, p1, n0, n1⟩ := defect_bounds ⟨r 0, hr 0⟩
  obtain ⟨p2, p3, n2, n3⟩ := defect_bounds ⟨r N, hr N⟩
  dsimp only at *
  constructor <;> linarith [v.1, v.2]

/-! ## Lags are bounded by departures -/

private theorem periods9 : (∀ r : Fin 512, nxt posCycle9 r < 512 →
      (nxt posCycle9)^[9] r = r.val) ∧
    (∀ r : Fin 512, nxt negCycle9 r < 512 → (nxt negCycle9)^[9] r = r.val) := by
  decide +kernel
theorem lag_bound9 {p : ℕ} (hp : 0 < p) (f r digit : ℕ → ℕ) (hr : ∀ n, r n < 512)
    (hf : ∀ u : Fin 512, f u < 512 → f^[p] u = u.val) (N : ℕ) :
    TripleParity.lagc (digit ∘ r) p N ≤ deviations f r (N+p) * p := by
  let D := (Finset.range (N+p)).filter fun j => r (j+1) ≠ f (r j)
  let back (j : ℕ) := (Finset.range p).image fun i => j-i
  apply le_trans (b:= (D.biUnion back).card)
  · apply Finset.card_le_card
    intro n hn
    obtain ⟨hnN,hd⟩ := Finset.mem_filter.mp hn
    have hnl := Finset.mem_range.mp hnN
    have hit : ∃ i < p, r (n+i+1) ≠ f (r (n+i)) := by
      by_contra! good
      have runs (j : ℕ) (hj : j ≤ p) : r (n+j) = f^[j] (r n) := by
        induction j with
        | zero => simp
        | succ j ih =>
          rw [← Nat.add_assoc,good j (by omega),ih (by omega), Function.iterate_succ_apply']
      have start := good 0 hp
      simp only [Nat.add_zero] at start
      have eq := hf ⟨r n,hr n⟩ (by rw [← start]; exact hr _)
      have eq' : r (n+p) = r n := (runs p le_rfl).trans eq
      exact hd (by simp [Function.comp_apply,eq'])
    obtain ⟨i,hi,hw⟩ := hit
    refine Finset.mem_biUnion.mpr
      ⟨n+i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hw⟩,?_⟩
    exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,by omega⟩
  · exact Finset.card_biUnion_le_card_mul D back p fun j _ =>
      Finset.card_image_le.trans (by simp)

/-- Lag-9 mismatches of any digit projection are bounded by departures from either critical
cycle: `lagc_9 <= 9 dev + 81`. -/
theorem lag_dev (r digit : ℕ → ℕ) (hr : ∀ n, r n < 512) (N : ℕ) :
    lagc (digit ∘ r) 9 N ≤ 9 * deviations (nxt posCycle9) r N + 81 ∧
    lagc (digit ∘ r) 9 N ≤ 9 * deviations (nxt negCycle9) r N + 81 := by
  have grow (f : ℕ → ℕ) (t : ℕ) : deviations f r (N + t) ≤ deviations f r N + t := by
    induction t with
    | zero => simp
    | succ t ih =>
      have := deviations_succ f r (N + t)
      have h1 : (if r (N + t + 1) ≠ f (r (N + t)) then (1 : ℤ) else 0) ≤ 1 := by
        split_ifs <;> norm_num
      rw [← Nat.add_assoc]
      omega
  have a := lag_bound9 (by decide) _ r digit hr periods9.1 N
  have b := lag_bound9 (by decide) _ r digit hr periods9.2 N
  have ga := grow (nxt posCycle9) 9
  have gb := grow (nxt negCycle9) 9
  constructor <;> nlinarith

/-! ## The five sheets of a real `y`, sending to `x = 3 y` -/

theorem rc_cellQ9 (y : ℝ) (n : ℕ) : rc y 9 n = cellQ 512 y n := by
  unfold rc cellQ
  rw [Int.floor_toNat]
  norm_num

theorem Tsh_votes5 (r : ℕ) : Tsh 5 9 r = votes5 r := by
  unfold Tsh votes5
  norm_num

theorem rc_step9 (y : ℝ) (n : ℕ) : Step9 (rc y 9 n) (rc y 9 (n + 1)) := by
  rw [rc_cellQ9, rc_cellQ9]
  exact cellQ_step (by norm_num) y n

/-- The digits of `y` are the top bits of its nine-bit codes. -/
theorem dg_top (y : ℝ) : dg y = (fun r => r / 256) ∘ rc y 9 := by
  funext n
  have h := digits_of_code (rc_cast y 9 n).symm 0 (by norm_num)
  simp only [Nat.add_zero] at h
  rw [Function.comp_apply, h]
  unfold wk
  have := rc_lt y 9 n
  norm_num
  omega

/-- **The five-sheet lower bound** (every real `y`, every `x 15` code `v` sending `W`):
`lagc_9(y) - 18 (9 sum_j Pen - 28 N) - 1080 <= 82944 F_W(3 y, N)`. -/
theorem five_lower (y : ℝ) {v W : ℕ} (hv : v < 512) (hs : SendsG 15 v 9 5 W) (N : ℕ) :
    (lagc (dg y) 9 N : ℤ) -
        18 * (9 * ∑ j ∈ Finset.range 5, Pen (dg ((y + j) / 5)) 9 (wk 9 v) N - 28 * N) - 1080 ≤
      82944 * FX (3 * y) 5 W N := by
  have hps := pen_sum y (M := 5) (by decide) (k := 9) (by norm_num) v N
  have ho := occ_sheets_mul (3 * y) y (M := 5) (A := 15) (by decide) (by norm_num)
    (by norm_num) (by norm_num) hv hs (fun j => ⟨3 * j, by push_cast; ring⟩) N
  have ho' : (∑ j ∈ Finset.range 5, (occW (dg ((y + j) / 5)) 9 (wk 9 v) N : ℤ)) ≤
      FX (3 * y) 5 W N := by exact_mod_cast ho
  have hpd := path_defects (rc y 9) (fun n => rc_lt y 9 n) (rc_step9 y) N
  have hl := lag_dev (rc y 9) (fun r => r / 256) (fun n => rc_lt y 9 n) N
  rw [← dg_top] at hl
  simp only [Tsh_votes5] at hps
  push_cast at hps
  rcases sgnk_pm 9 v with h | h
  · rw [h] at hps
    simp only [one_mul] at hps
    have := hpd.1
    have hl1 : (lagc (dg y) 9 N : ℤ) ≤ 9 * deviations (nxt posCycle9) (rc y 9) N + 81 := by
      exact_mod_cast hl.1
    linarith
  · rw [h] at hps
    simp only [neg_one_mul, ← sub_eq_add_neg] at hps
    have := hpd.2
    have hl1 : (lagc (dg y) 9 N : ℤ) ≤ 9 * deviations (nxt negCycle9) (rc y 9) N + 81 := by
      exact_mod_cast hl.2
    linarith

/-! ## A one-sided `o(sqrt N)` premise against a `sqrt N` lag floor -/

/-- If `N <= K (l + 1)^2` and `P` is one-sidedly `o(sqrt N)` along an unbounded sequence, then
`l - a P` is unbounded above, for every fixed `a`. -/
theorem sqrt_gap {K a : ℕ} (l : ℕ → ℕ) (P : ℕ → ℤ) (hK : ∀ N, N ≤ K * (l N + 1) ^ 2)
    (h : ∀ C : ℕ, ∃ N, ((C : ℤ) * (max (P N) 0 + C)) ^ 2 ≤ N) (B : ℤ) :
    ∃ N, B ≤ (l N : ℤ) - a * P N := by
  set b := B.toNat
  set C : ℕ := (K + 1) * (a + b + 1) + 1
  obtain ⟨N, hN⟩ := h C
  refine ⟨N, ?_⟩
  by_contra hlt
  push Not at hlt
  set A : ℤ := max (P N) 0 + C
  have hC1 : (1 : ℤ) ≤ C := by simp only [C]; push_cast; nlinarith
  have hA : (C : ℤ) ≤ A := by simp only [A]; linarith [le_max_right (P N) 0]
  have hPA : P N ≤ A := by simp only [A]; linarith [le_max_left (P N) 0]
  have hb : B ≤ b := B.self_le_toNat
  have hb0 : (0 : ℤ) ≤ b := by positivity
  have h1 : (l N : ℤ) + 1 ≤ b + a * A := by
    have : (a : ℤ) * P N ≤ a * A := mul_le_mul_of_nonneg_left hPA (by positivity)
    linarith
  have h2 : (l N : ℤ) + 1 ≤ (a + b + 1) * A := by nlinarith
  have hl0 : (0 : ℤ) ≤ l N + 1 := by positivity
  have h3 : ((l N : ℤ) + 1) ^ 2 ≤ ((a + b + 1) * A) ^ 2 := pow_le_pow_left₀ hl0 h2 2
  have hK' : (N : ℤ) ≤ (K + 1) * ((l N : ℤ) + 1) ^ 2 := by
    have : (N : ℤ) ≤ K * ((l N : ℤ) + 1) ^ 2 := by exact_mod_cast hK N
    nlinarith
  have h4 : ((C : ℤ) * A) ^ 2 ≤ (K + 1) * ((a + b + 1) * A) ^ 2 := by
    have : (0 : ℤ) ≤ K + 1 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h3 this]
  have h5 : (K + 1 : ℤ) * (a + b + 1) ^ 2 < (C : ℤ) ^ 2 := by
    simp only [C]; push_cast
    have : (1 : ℤ) ≤ a + b + 1 := by linarith [show (0 : ℤ) ≤ a by positivity]
    have : (1 : ℤ) ≤ K + 1 := by linarith [show (0 : ℤ) ≤ K by positivity]
    nlinarith
  have hA0 : (0 : ℤ) < A ^ 2 := by positivity
  have h6 : (K + 1 : ℤ) * ((a + b + 1) * A) ^ 2 < ((C : ℤ) * A) ^ 2 := by
    rw [mul_pow, mul_pow]; nlinarith
  linarith

/-! ## `sqrt 2` -/

theorem three_zM : 3 * zM 3 = Real.sqrt 2 := by unfold zM; push_cast; ring

/-- **OPEN premise** for the code `v`: one-sidedly, `9 sum_j Pen - 28 N` is `o(sqrt N)` along an
unbounded sequence, for the five sheets `(sqrt 2 / 3 + j) / 5`. -/
def FivePen (v : ℕ) : Prop :=
  ∀ C : ℕ, ∃ N, ((C : ℤ) * (max (9 * ∑ j ∈ Finset.range 5,
    Pen (dg ((zM 3 + j) / 5)) 9 (wk 9 v) N - 28 * N) 0 + C)) ^ 2 ≤ N

/-- **Every five-bit word of `sqrt 2`** has a width-9 `x 15` code `v` such that the OPEN
premise `FivePen v` makes the word recur in `sqrt 2`. -/
theorem sqrt_two_five {W : ℕ} (hW : W < 32) :
    ∃ v < 512, SendsG 15 v 9 5 W ∧
      (FivePen v → ∀ L, ∃ n ≥ L, code 5 ((2 : ℝ) ^ n * Real.sqrt 2) = W) := by
  obtain ⟨v, hv, hs⟩ := LagWord.minimal_code (M := 15) (h := 4) (m := 5) (by decide)
    (by norm_num) (by simpa using hW)
  refine ⟨v, by simpa using hv, by simpa using hs, fun hP => ?_⟩
  have hv' : v < 512 := by simpa using hv
  have hs' : SendsG 15 v 9 5 W := by simpa using hs
  obtain ⟨K, hK⟩ := lag_mult (M := 3) (k := 9) (by decide) (by decide)
  apply recur_of_FX
  intro L
  obtain ⟨N, hN⟩ := sqrt_gap (a := 18) (lagc (dg (zM 3)) 9) _ hK hP (1080 + 82944 * L + 1)
  refine ⟨N, ?_⟩
  have := five_lower (zM 3) hv' hs' N
  rw [three_zM] at this
  push_cast at hN
  have : (L : ℤ) < FX (Real.sqrt 2) 5 W N := by linarith
  exact_mod_cast this

end NormalNumbers.SqrtTwoRoutes.FiveSheets
