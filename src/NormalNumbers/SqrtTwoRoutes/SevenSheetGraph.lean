/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.LagWord
import NormalNumbers.SqrtTwoRoutes.PowThreeBridge
import NormalNumbers.SqrtTwoRoutes.PowThreeCert

/-!
# The seven-sheet doubling graph (kernel-checked)

`votes r` sums the top eight-bit Walsh sign over the seven equally spaced
lifts `floor((256 s + r) / 7)`, `s < 7`.

* `path_bounds`: along EVERY path of the 256-node doubling graph,
  `22 N - 26 <= 5 sum (7 + votes)` and `4 N - 4 <= sum (7 - votes)`, by integer potentials.
* `extremal_cycles`: the slopes `22/5` and `4` are attained by the closed cycles `posCycle`
  (period 10) and `negCycle` (period 2), so both are sharp.
* `path_deviations`: the cost excess over each sharp slope controls the number of departures
  from the unique critical cycle (additive constants 29 and 12).
* `irrational_surplus`: for every IRRATIONAL `x`, along its eight-bit cells the surplus over
  both sharp slopes tends to infinity (an orbit that departs only finitely often is eventually
  periodic, hence rational).
* `cycle_lags`: lag-10 and lag-2 mismatches of any digit projection are bounded by the
  departures from the respective cycles.

The sheet identities that make `votes` the summed top parities of the translates `(x + j) / 7`
are in `SevenSheets`.
-/

namespace NormalNumbers.SqrtTwoRoutes.SevenSheetGraph
open MultPhase

/-- Sum of the seven top Walsh signs over the equally spaced lifts. -/
def votes (r : ℕ) : ℤ := ∑ s ∈ Finset.range 7, sgnk 8 ((256*s+r)/7)

/-- A step of the eight-bit sliding window. -/
def Step (r u : ℕ) : Prop := u = 2*r % 256 ∨ u = (2*r+1) % 256

private def posPot : Array ℤ := #[
  26, 26, 26, 26, 18, 18, 26, 26, 16, 16, 18, 18, 26, 26, 24, 24,
  14, 14, 24, 24, 18, 18, 8, 8, 26, 26, 18, 18, 26, 26, 26, 26,
  12, 12, 22, 22, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 24, 24,
  20, 20, 26, 26, 20, 20, 10, 10, 22, 22, 12, 12, 2, 2, 12, 12,
  22, 22, 20, 20, 26, 26, 26, 26, 26, 26, 24, 24, 24, 24, 26, 26,
  26, 26, 24, 24, 24, 24, 26, 26, 26, 26, 22, 22, 24, 24, 14, 14,
  4, 4, 14, 14, 12, 12, 22, 22, 26, 26, 26, 26, 18, 18, 8, 8,
  20, 20, 10, 10, 0, 0, 10, 10, 10, 10, 0, 0, 10, 10, 20, 20,
  20, 20, 10, 10, 0, 0, 10, 10, 10, 10, 0, 0, 10, 10, 20, 20,
  8, 8, 18, 18, 26, 26, 26, 26, 22, 22, 12, 12, 14, 14, 4, 4,
  14, 14, 24, 24, 22, 22, 26, 26, 26, 26, 24, 24, 24, 24, 26, 26,
  26, 26, 24, 24, 24, 24, 26, 26, 26, 26, 26, 26, 20, 20, 22, 22,
  12, 12, 2, 2, 12, 12, 22, 22, 10, 10, 20, 20, 26, 26, 20, 20,
  24, 24, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 22, 22, 12, 12,
  26, 26, 26, 26, 18, 18, 26, 26, 8, 8, 18, 18, 24, 24, 14, 14,
  24, 24, 26, 26, 18, 18, 16, 16, 26, 26, 18, 18, 26, 26, 26, 26]

private def negPot : Array ℤ := #[
  4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
  4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
  4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
  4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
  4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
  4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 2, 2,
  0, 0, 2, 2, 2, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
  4, 4, 2, 2, 2, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
  4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 2, 2, 2, 2, 4, 4,
  4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 2, 2, 2, 2, 0, 0,
  2, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
  4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
  4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
  4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
  4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
  4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem edge_table : ∀ r : Fin 256, ∀ b : Fin 2,
    let u := (2*r.val+b.val)%256
    22 + posPot[u]! ≤ 5*(7+votes r.val) + posPot[r.val]! ∧
    4 + negPot[u]! ≤ (7-votes r.val) + negPot[r.val]! := by decide +kernel

private theorem bounds : ∀ r : Fin 256, 0 ≤ posPot[r.val]! ∧ posPot[r.val]! ≤ 26 ∧
    0 ≤ negPot[r.val]! ∧ negPot[r.val]! ≤ 4 := by decide +kernel

/-- Uniform lower bounds on the costs of every path of any length. -/
theorem path_bounds (r : ℕ → ℕ) (hr : ∀ n, r n < 256) (hs : ∀ n, Step (r n) (r (n+1)))
    (N : ℕ) :
    22*(N:ℤ)-26 ≤ 5*∑ n ∈ Finset.range N, (7+votes (r n)) ∧
    4*(N:ℤ)-4 ≤ ∑ n ∈ Finset.range N, (7-votes (r n)) := by
  have tel (j : ℕ) :
      22*(j:ℤ) + posPot[r j]! ≤ 5*(∑ n ∈ Finset.range j, (7+votes (r n))) + posPot[r 0]! ∧
      4*(j:ℤ) + negPot[r j]! ≤ (∑ n ∈ Finset.range j, (7-votes (r n))) + negPot[r 0]! := by
    induction j with
    | zero => simp
    | succ j ih =>
      obtain ⟨b,hb,eq⟩ : ∃ b < 2, r (j+1) = (2*r j+b)%256 := by
        rcases hs j with h|h
        · exact ⟨0,by decide,by simpa using h⟩
        · exact ⟨1,by decide,h⟩
      have edge := edge_table ⟨r j,hr j⟩ ⟨b,hb⟩
      dsimp only at edge
      rw [← eq] at edge
      rw [Finset.sum_range_succ,Finset.sum_range_succ,Nat.cast_succ]
      constructor <;> linarith [edge.1,edge.2,ih.1,ih.2]
  have v := tel N
  obtain ⟨p0,p1,n0,n1⟩ := bounds ⟨r 0,hr 0⟩
  obtain ⟨p2,p3,n2,n3⟩ := bounds ⟨r N,hr N⟩
  dsimp only at *
  constructor <;> linarith [v.1,v.2]

/-- Closed graph walks witnessing both slopes, with exact costs. -/
def posCycle : List ℕ := [38,77,155,54,108,217,178,100,201,147]
def negCycle : List ℕ := [85,170]

private def closed (cs : List ℕ) : Bool := (List.range cs.length).all fun i =>
  let r := cs[i]!
  let u := cs[(i+1)%cs.length]!
  u == 2*r%256 || u == (2*r+1)%256

theorem extremal_cycles : closed posCycle = true ∧ closed negCycle = true ∧
    (posCycle.map (fun r => 7+votes r)).sum = 44 ∧
    (negCycle.map (fun r => 7-votes r)).sum = 8 ∧
    posCycle.length = 10 ∧ negCycle.length = 2 := by decide +kernel

/-- Successor on the listed critical cycle.  All other states map outside the graph. -/
def nextOn (cs : List ℕ) (r : ℕ) : ℕ :=
  ((cs.zip (cs.drop 1 ++ cs.take 1)).lookup r).getD 256

def deviations (f r : ℕ → ℕ) (N : ℕ) : ℕ :=
  ((Finset.range N).filter fun n => r (n+1) ≠ f (r n)).card

private def posDefPot : Array ℤ := #[
  29, 29, 27, 27, 17, 17, 27, 27, 14, 14, 17, 17, 27, 27, 24, 24,
  11, 11, 21, 21, 17, 17, 7, 7, 27, 27, 17, 17, 27, 27, 29, 29,
  8, 8, 18, 18, 28, 28, 29, 28, 24, 24, 29, 29, 24, 24, 26, 26,
  20, 20, 29, 29, 21, 21, 13, 12, 23, 23, 13, 13, 3, 3, 13, 13,
  23, 23, 15, 15, 25, 25, 29, 29, 29, 29, 25, 25, 26, 27, 29, 29,
  29, 29, 21, 21, 26, 26, 29, 29, 28, 28, 18, 18, 26, 26, 16, 16,
  6, 6, 16, 16, 15, 14, 23, 23, 29, 29, 28, 28, 21, 20, 9, 9,
  20, 20, 10, 10, 0, 0, 10, 10, 10, 10, 0, 0, 10, 10, 20, 20,
  20, 20, 10, 10, 0, 0, 10, 10, 10, 10, 0, 0, 10, 10, 20, 20,
  9, 9, 20, 21, 28, 28, 29, 29, 23, 23, 14, 15, 16, 16, 6, 6,
  16, 16, 26, 26, 18, 18, 28, 28, 29, 29, 26, 26, 21, 21, 29, 29,
  29, 29, 27, 26, 25, 25, 29, 29, 29, 29, 25, 25, 15, 15, 23, 23,
  13, 13, 3, 3, 13, 13, 23, 23, 12, 13, 21, 21, 29, 29, 20, 20,
  26, 26, 24, 24, 29, 29, 24, 24, 28, 29, 28, 28, 18, 18, 8, 8,
  29, 29, 27, 27, 17, 17, 27, 27, 7, 7, 17, 17, 21, 21, 11, 11,
  24, 24, 27, 27, 17, 17, 14, 14, 27, 27, 17, 17, 27, 27, 29, 29]

private def negDefPot : Array ℤ := #[
  12, 12, 12, 12, 12, 12, 12, 12, 7, 7, 11, 11, 12, 12, 11, 11,
  10, 10, 12, 12, 10, 10, 12, 12, 10, 10, 12, 12, 12, 12, 12, 12,
  10, 10, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 11, 11,
  9, 9, 12, 12, 12, 12, 11, 11, 11, 11, 11, 11, 11, 11, 7, 7,
  12, 12, 9, 9, 12, 12, 12, 12, 12, 12, 10, 10, 11, 11, 12, 12,
  12, 12, 11, 11, 11, 12, 12, 12, 12, 12, 11, 11, 10, 10, 6, 6,
  0, 0, 4, 4, 7, 7, 11, 11, 12, 12, 12, 12, 12, 12, 11, 11,
  11, 11, 7, 7, 7, 7, 11, 11, 12, 12, 8, 8, 11, 11, 12, 12,
  12, 12, 11, 11, 8, 8, 12, 12, 11, 11, 7, 7, 7, 7, 11, 11,
  11, 11, 12, 12, 12, 12, 12, 12, 11, 11, 7, 7, 4, 4, 0, 0,
  6, 6, 10, 10, 11, 11, 12, 12, 12, 12, 12, 11, 11, 11, 12, 12,
  12, 12, 11, 11, 10, 10, 12, 12, 12, 12, 12, 12, 9, 9, 12, 12,
  7, 7, 11, 11, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 9, 9,
  11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 10, 10,
  12, 12, 12, 12, 12, 12, 10, 10, 12, 12, 10, 10, 12, 12, 10, 10,
  11, 11, 12, 12, 11, 11, 7, 7, 12, 12, 12, 12, 12, 12, 12, 12]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem defect_edges : ∀ r : Fin 256, ∀ b : Fin 2,
    let u := (2*r.val+b.val)%256
    (if u ≠ nextOn posCycle r then (1:ℤ) else 0) + 22 + posDefPot[u]! ≤
      5*(7+votes r.val) + posDefPot[r.val]! ∧
    (if u ≠ nextOn negCycle r then (1:ℤ) else 0) + 8 + negDefPot[u]! ≤
      2*(7-votes r.val) + negDefPot[r.val]! := by decide +kernel

private theorem defect_bounds : ∀ r : Fin 256, 0 ≤ posDefPot[r.val]! ∧ posDefPot[r.val]! ≤ 29 ∧
    0 ≤ negDefPot[r.val]! ∧ negDefPot[r.val]! ≤ 12 := by decide +kernel

/-- Each departure from the relevant critical cycle spends part of the accumulated excess. -/
theorem path_deviations (r : ℕ → ℕ) (hr : ∀ n, r n < 256) (hs : ∀ n, Step (r n) (r (n+1)))
    (N : ℕ) :
    (deviations (nextOn posCycle) r N : ℤ) + 22*N - 29 ≤
      5*∑ n ∈ Finset.range N, (7+votes (r n)) ∧
    (deviations (nextOn negCycle) r N : ℤ) + 8*N - 12 ≤
      2*∑ n ∈ Finset.range N, (7-votes (r n)) := by
  have ch (f : ℕ → ℕ) (j : ℕ) :
      (deviations f r (j+1) : ℤ) = deviations f r j + (if r (j+1) ≠ f (r j) then 1 else 0) := by
    simp only [deviations,Finset.range_add_one,Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp)]
      push_cast; rfl
    · simp
  have tel (j : ℕ) :
      (deviations (nextOn posCycle) r j : ℤ) + 22*j + posDefPot[r j]! ≤
        5*(∑ n ∈ Finset.range j, (7+votes (r n))) + posDefPot[r 0]! ∧
      (deviations (nextOn negCycle) r j : ℤ) + 8*j + negDefPot[r j]! ≤
        2*(∑ n ∈ Finset.range j, (7-votes (r n))) + negDefPot[r 0]! := by
    induction j with
    | zero => simp [deviations]
    | succ j ih =>
      obtain ⟨b,hb,eq⟩ : ∃ b < 2, r (j+1) = (2*r j+b)%256 := by
        rcases hs j with h|h
        · exact ⟨0,by decide,by simpa using h⟩
        · exact ⟨1,by decide,h⟩
      have edge := defect_edges ⟨r j,hr j⟩ ⟨b,hb⟩
      dsimp only at edge
      rw [← eq] at edge
      rw [ch,ch,Finset.sum_range_succ,Finset.sum_range_succ,Nat.cast_succ]
      constructor <;> linarith only [edge.1,edge.2,ih.1,ih.2]
  have v := tel N
  obtain ⟨p0,p1,n0,n1⟩ := defect_bounds ⟨r 0,hr 0⟩
  obtain ⟨p2,p3,n2,n3⟩ := defect_bounds ⟨r N,hr N⟩
  dsimp only at *
  constructor <;> linarith [v.1,v.2]

open PowThreeBridge PowThreeCert

private theorem deviations_mono (f r : ℕ → ℕ) : Monotone (deviations f r) := by
  intro i j le
  apply Finset.card_le_card
  exact Finset.filter_subset_filter _ (Finset.range_mono le)

/-- An irrational orbit must depart arbitrarily many times from every deterministic successor. -/
theorem many_deviations (x : ℝ) (hx : Irrational x) (f : ℕ → ℕ) (B : ℕ) :
    ∃ N, ∀ n ≥ N, B ≤ deviations f (cellQ 256 x) n := by
  let r := cellQ 256 x
  have hits (N : ℕ) : ∃ n ≥ N, r (n+1) ≠ f (r n) := by
    by_contra! h
    obtain ⟨a,p,hp,hper⟩ := eventually_periodic_of_det
      (fun n (_ : N ≤ n) => cellQ_lt (by decide : 0 < 256) x n)
      (fun n hn n' hn' he => by rw [show cellQ 256 x (n+1) = f (r n) from h n hn,
        show cellQ 256 x (n'+1) = f (r n') from h n' hn',show r n = r n' from he])
    exact not_irrational_of_cell_periodic (by decide) hp hper hx
  induction B with
  | zero => exact ⟨0,fun _ _ => Nat.zero_le _⟩
  | succ b ih =>
    obtain ⟨N,hN⟩ := ih
    obtain ⟨n,hn,hd⟩ := hits N
    have ince : deviations f r (n+1) = deviations f r n + 1 := by
      simp [deviations,Finset.range_add_one,Finset.filter_insert,hd]
    refine ⟨n+1,fun j hj => ?_⟩
    have := hN n hn
    change b ≤ deviations f r n at this
    exact (show b+1 ≤ deviations f r (n+1) by omega).trans (deviations_mono f r hj)

/-- The surplus over each minimum slope tends to infinity along every irrational orbit. -/
theorem irrational_surplus (x : ℝ) (hx : Irrational x) (B : ℕ) :
    ∃ N, ∀ n ≥ N,
      (B:ℤ) + 22*n ≤ 5*∑ j ∈ Finset.range n, (7+votes (cellQ 256 x j)) ∧
      (B:ℤ) + 8*n ≤ 2*∑ j ∈ Finset.range n, (7-votes (cellQ 256 x j)) := by
  obtain ⟨p,hp⟩ := many_deviations x hx (nextOn posCycle) (B+29)
  obtain ⟨q,hq⟩ := many_deviations x hx (nextOn negCycle) (B+12)
  refine ⟨max p q,fun n hn => ?_⟩
  have h := path_deviations (cellQ 256 x) (cellQ_lt (by decide) x) (cellQ_step (by decide) x) n
  have a := hp n ((le_max_left _ _).trans hn)
  have b := hq n ((le_max_right _ _).trans hn)
  omega

private theorem periods : (∀ r : Fin 256, nextOn posCycle r < 256 →
      (nextOn posCycle)^[10] r = r.val) ∧
    (∀ r : Fin 256, nextOn negCycle r < 256 →
      (nextOn negCycle)^[2] r = r.val) := by decide +kernel

private theorem lag_bound {p : ℕ} (hp : 0 < p) (f r digit : ℕ → ℕ) (hr : ∀ n, r n < 256)
    (hf : ∀ u : Fin 256, f u < 256 → f^[p] u = u.val) (N : ℕ) :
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

theorem cycle_lags (r digit : ℕ → ℕ) (hr : ∀ n, r n < 256) (N : ℕ) :
    TripleParity.lagc (digit ∘ r) 10 N ≤ deviations (nextOn posCycle) r (N+10)*10 ∧
    TripleParity.lagc (digit ∘ r) 2 N ≤ deviations (nextOn negCycle) r (N+2)*2 :=
  ⟨lag_bound (by decide) _ r digit hr periods.1 N, lag_bound (by decide) _ r digit hr periods.2 N⟩

end NormalNumbers.SqrtTwoRoutes.SevenSheetGraph
