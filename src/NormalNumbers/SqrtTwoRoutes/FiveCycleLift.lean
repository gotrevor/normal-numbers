/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FiveCycleBridges
import NormalNumbers.SqrtTwoRoutes.FiveCycleBridgeTransfer
import NormalNumbers.SqrtTwoRoutes.FiveCycleLiftArithmetic

/-!
# Five-cycle rigidity: no fourth multiplier keeps the five-chain of `{43, 55, 67}`

Read `FiveCycleTriple.lean`, `FiveCycleBridges.lean`, `CarryProjection.lean`,
`FiveCycleBridgeTransfer.lean` and `FiveCycleLiftArithmetic.lean`.  This file is the
graph-to-bridge link; the arithmetic half is `necessary` and `safe_of_pumped`.

Add a fourth multiplier `m` to the menu: the extended automaton reads one bit of `x` per step
and keeps the base state together with the carry and last digit of `m x`.

* `WalkT`, `endT`, `XS`, `WalkX`, `endX`, `ReachX`, `OnCycleX`, **`FiveChainX`**: bit walks of the
  base and extended automata; a five-chain is five states on closed walks, each reachable from
  the previous (the first from zero) and none reaching back, i.e. five cyclic components on one
  walk.
* `nb`, `nxt`, `strm`, `cw`, `cyc_kernel`, `orbit_kernel` (kernel), `pot_walk`: the in-cycle bit
  stream; a base walk that keeps its potential follows one cycle.
* `CycAt`, **`cycAt_of_onCycle`**, `cycAt_step`, `cycAt_iter`, **`cycAt_unique`**, `reach_back`:
  a closed extended walk is a lift of its base cycle with a fixed carry (via `lift_period`),
  the lift is unique over each base state (via `fixed_unique`), so two lifted states over one
  base cycle reach each other.
* `bridge_kernel` (kernel), `tail_walk`, **`split_walk`**: every base walk from cycle `k` into
  cycle `k + 1` is laps of cycle `k`, then the bits of `bridge k`, then laps of cycle `k + 1`.
* **`bridge_safe`**, `bridge_field`: the `m`-stream along `bridge k` and then the destination
  cycle, at the fixed carry of the source cycle, is the `Safe` stream
  (`safe_of_pumped`, with `fixed_io` for the carry and the preceding digit).
* `circ_kernel` (kernel), `circle_of_cycAt`, `period_test`: a lifted cycle passes the
  cyclic no-`11` test `circleOK`.
* **`five_chain_tests`**: a five-chain gives `PeriodTests m` and `BridgeTests m`;
  **`five_chain_rigid`**: for odd `m`, then `m ∈ {43, 55, 67}`.
* `lift_walk`, `link_kernel` (kernel), `chain_of_orig`, **`chain_iff`**, `chain_zero`: positive
  control, the converse (each original multiplier, and `0`, does keep the chain), so for odd `m`
  the classification is exact; `chain_zero` shows the oddness hypothesis is needed.

**Weight.**  Exact and unconditional for the triple `{43, 55, 67}`: `r = 5` survives no genuine
fourth odd multiplier.  It concerns this one triple and quadruple menus containing it, not
larger menus in general nor any height coefficient; whether some other `r = 5` menu extends is
OPEN.  Even `m = 2^a m'` is not treated here.
-/

namespace NormalNumbers.SqrtTwoRoutes.FiveCycleLift

open FiveCycleTriple CarryProjection FiveCycleBridgeTransfer FiveCycleMultiplierStreams
  FiveCycleLiftArithmetic

/-! ## Bit walks of the base automaton and of its extension by one multiplier -/

/-- Reading the bit `y` at `t` is a legal edge of the base automaton. -/
def okT (t : TS) (y : ℕ) : Prop := y < 2 ∧ stepT t y ∈ succsT t

instance (t : TS) (y : ℕ) : Decidable (okT t y) :=
  inferInstanceAs (Decidable (y < 2 ∧ stepT t y ∈ succsT t))

instance decLegal : (p : ℕ) → (b : List ℕ) → Decidable (Legal p b)
  | _, [] => isTrue trivial
  | p, y :: ys =>
    haveI := decLegal y ys
    inferInstanceAs (Decidable (p * y = 0 ∧ Legal y ys))

/-- A legal base walk reading the bits `ys`. -/
def WalkT : TS → List ℕ → Prop
  | _, [] => True
  | t, y :: ys => okT t y ∧ WalkT (stepT t y) ys

/-- The end state of reading `ys`. -/
def endT : TS → List ℕ → TS
  | t, [] => t
  | t, y :: ys => endT (stepT t y) ys

theorem walkT_append (t : TS) (a b : List ℕ) :
    WalkT t (a ++ b) ↔ WalkT t a ∧ WalkT (endT t a) b := by
  induction a generalizing t with
  | nil => simp [WalkT, endT]
  | cons y a ih => simp [WalkT, endT, ih, and_assoc]

theorem endT_append (t : TS) (a b : List ℕ) : endT t (a ++ b) = endT (endT t a) b := by
  induction a generalizing t with
  | nil => rfl
  | cons y a ih => exact ih _

theorem walkT_closure {t : TS} (ht : t ∈ closure) {ys : List ℕ} (h : WalkT t ys) :
    endT t ys ∈ closure := by
  induction ys generalizing t with
  | nil => exact ht
  | cons y ys ih => exact ih (succ_closure ht h.1.2) h.2

/-- An extended state: a base state, the carry of `m x` and its last digit. -/
structure XS where
  t : TS
  c : ℕ
  d : ℕ

/-- The last digit of `b`, or `d` if `b` is empty. -/
def lastD : ℕ → List ℕ → ℕ
  | d, [] => d
  | _, b :: bs => lastD b bs

theorem lastD_append (d : ℕ) (a b : List ℕ) : lastD d (a ++ b) = lastD (lastD d a) b := by
  induction a generalizing d with
  | nil => rfl
  | cons x a ih => exact ih x

theorem lastD_indep (d e : ℕ) {b : List ℕ} (hb : b ≠ []) : lastD d b = lastD e b := by
  cases b with
  | nil => exact absurd rfl hb
  | cons x b => rfl

theorem lastD_mem (d : ℕ) {b : List ℕ} (hb : b ≠ []) : lastD d b ∈ b := by
  induction b generalizing d with
  | nil => exact absurd rfl hb
  | cons x b ih =>
    cases b with
    | nil => simp [lastD]
    | cons z b => exact List.mem_cons_of_mem _ (ih x (by simp))

theorem legal_append (p : ℕ) (a b : List ℕ) :
    Legal p (a ++ b) ↔ Legal p a ∧ Legal (lastD p a) b := by
  induction a generalizing p with
  | nil => simp [Legal, lastD]
  | cons x a ih => simp [Legal, lastD, ih, and_assoc]

/-- A legal walk of the extended automaton for the menu `{43, 55, 67, m}`. -/
def WalkX (m : ℕ) (x : XS) (ys : List ℕ) : Prop := WalkT x.t ys ∧ Legal x.d (dList m x.c ys)

def endX (m : ℕ) (x : XS) (ys : List ℕ) : XS :=
  ⟨endT x.t ys, cOut m x.c ys, lastD x.d (dList m x.c ys)⟩

theorem walkX_append (m : ℕ) (x : XS) (a b : List ℕ) :
    WalkX m x (a ++ b) ↔ WalkX m x a ∧ WalkX m (endX m x a) b := by
  simp only [WalkX, endX, walkT_append, dList_append, legal_append]
  tauto

theorem endX_append (m : ℕ) (x : XS) (a b : List ℕ) :
    endX m x (a ++ b) = endX m (endX m x a) b := by
  simp only [endX, endT_append, cOut_append, dList_append, lastD_append]

/-- Reachability in the extended automaton. -/
def ReachX (m : ℕ) (x x' : XS) : Prop := ∃ ys, WalkX m x ys ∧ endX m x ys = x'

/-- `e` lies on a closed walk of positive length. -/
def OnCycleX (m : ℕ) (e : XS) : Prop := ∃ ys, ys ≠ [] ∧ WalkX m e ys ∧ endX m e ys = e

def zeroX : XS := ⟨zeroT, 0, 0⟩

/-- **Five cyclic components on one walk** of the extended automaton: five states on closed
walks, each reachable from the previous one (the first from zero) and none reaching back. -/
def FiveChainX (m : ℕ) : Prop :=
  ∃ e : ℕ → XS, ReachX m zeroX (e 0) ∧
    (∀ i < 4, ReachX m (e i) (e (i + 1)) ∧ ¬ReachX m (e (i + 1)) (e i)) ∧
    ∀ i < 5, OnCycleX m (e i)

/-! ## The in-cycle stream of the base automaton -/

/-- The bit read along the cycle of `t`. -/
def nb (t : TS) : ℕ := if okT t 0 ∧ cycOf (stepT t 0) = cycOf t then 0 else 1

def nxt (t : TS) : TS := stepT t (nb t)

/-- The first `n` bits read around the cycle of `t`. -/
def strm : TS → ℕ → List ℕ
  | _, 0 => []
  | t, n + 1 => nb t :: strm (nxt t) n

/-- Periods of the cycles `1` to `5`. -/
def per (j : ℕ) : ℕ := [0, 1, 13, 2, 13, 4].getD j 0

/-- The cycle word read from `t`. -/
def cw (t : TS) : List ℕ := strm t (per (cycOf t))

/-- The common potential of the states of cycle `j`. -/
def Ptab (j : ℕ) : ℕ := 1000 * j - 500

theorem cyc_kernel : ∀ t ∈ closure, cycOf t ≠ 0 →
    cycOf t ≤ 5 ∧ okT t (nb t) ∧ cycOf (nxt t) = cycOf t ∧ pot t = Ptab (cycOf t) ∧
    nxt^[per (cycOf t)] t = t ∧ (∀ i < per (cycOf t), 0 < i → nxt^[i] t ≠ t) ∧
    ∀ y < 2, okT t y → cycOf (stepT t y) = cycOf t → y = nb t := by
  decide +kernel

theorem orbit_kernel : ∀ u ∈ closure, ∀ v ∈ closure, cycOf u ≠ 0 → cycOf v = cycOf u →
    ∃ n < 13, nxt^[n] u = v := by
  decide +kernel

theorem cyc_le_five : ∀ t ∈ closure, cycOf t ≤ 5 := by decide +kernel

structure CycFacts (t : TS) : Prop where
  le5 : cycOf t ≤ 5
  ok : okT t (nb t)
  same : cycOf (nxt t) = cycOf t
  pot_eq : pot t = Ptab (cycOf t)
  period : nxt^[per (cycOf t)] t = t
  minimal : ∀ i < per (cycOf t), 0 < i → nxt^[i] t ≠ t
  det : ∀ y < 2, okT t y → cycOf (stepT t y) = cycOf t → y = nb t

theorem cyc_facts {t : TS} (ht : t ∈ closure) (h0 : cycOf t ≠ 0) : CycFacts t := by
  obtain ⟨a, b, c, d, e, f, g⟩ := cyc_kernel t ht h0
  exact ⟨a, b, c, d, e, f, g⟩

theorem per_pos {j : ℕ} (h1 : j ≠ 0) (h5 : j ≤ 5) : 0 < per j := by
  have : 1 ≤ j := Nat.pos_of_ne_zero h1
  interval_cases j <;> decide

theorem strm_length (t : TS) (n : ℕ) : (strm t n).length = n := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => simp [strm, ih]

theorem strm_add (t : TS) (a b : ℕ) : strm t (a + b) = strm t a ++ strm (nxt^[a] t) b := by
  induction a generalizing t with
  | zero => simp [strm]
  | succ a ih =>
    rw [Nat.add_right_comm]
    simp only [strm, ih, Function.iterate_succ_apply, List.cons_append]

theorem strm_period {t : TS} {p : ℕ} (hp : nxt^[p] t = t) (q : ℕ) :
    strm t (p * q) = rep (strm t p) q := by
  induction q with
  | zero => simp [strm, rep]
  | succ q ih => rw [Nat.mul_succ, Nat.add_comm, strm_add, hp, ih, rep]

theorem walk_strm {t : TS} (ht : t ∈ closure) (h0 : cycOf t ≠ 0) (n : ℕ) :
    WalkT t (strm t n) ∧ endT t (strm t n) = nxt^[n] t ∧ nxt^[n] t ∈ closure ∧
      cycOf (nxt^[n] t) = cycOf t := by
  induction n generalizing t with
  | zero => exact ⟨trivial, rfl, ht, rfl⟩
  | succ n ih =>
    have F := cyc_facts ht h0
    have hs : nxt t ∈ closure := succ_closure ht F.ok.2
    obtain ⟨w, e, m, c⟩ := ih hs (F.same ▸ h0)
    refine ⟨⟨F.ok, w⟩, ?_, ?_, ?_⟩
    · simp only [strm, endT]; rw [Function.iterate_succ_apply]; exact e
    · rw [Function.iterate_succ_apply]; exact m
    · rw [Function.iterate_succ_apply, c, F.same]

/-- Along a base walk in the closure the potential never drops, and if it ends where it began
the walk follows one cycle. -/
theorem pot_walk : ∀ (ys : List ℕ) (t : TS), t ∈ closure → WalkT t ys →
    pot t ≤ pot (endT t ys) ∧
      (pot t = pot (endT t ys) → ys = strm t ys.length ∧ (ys ≠ [] → cycOf t ≠ 0))
  | [], t, _, _ => ⟨le_rfl, fun _ => ⟨rfl, fun h => absurd rfl h⟩⟩
  | y :: ys, t, ht, h => by
    have hs := succ_closure ht h.1.2
    obtain ⟨le, eq⟩ := pot_walk ys (stepT t y) hs h.2
    simp only [endT] at le eq ⊢
    rcases edge_pot ht h.1.2 with lt | ⟨c0, ceq, peq⟩
    · exact ⟨by omega, fun e => by omega⟩
    · have hy := (cyc_facts ht c0).det y h.1.1 h.1 ceq.symm
      subst hy
      refine ⟨by omega, fun e => ⟨?_, fun _ => c0⟩⟩
      have := (eq (by omega)).1
      show nb t :: ys = nb t :: strm (nxt t) ys.length
      exact congrArg _ this

/-! ## Legal cycles of the extended automaton -/

/-- `x` lies on the lift of its base cycle: its carry is fixed over the cycle word, and the
output word is legal around the cycle, seam included. -/
structure CycAt (m : ℕ) (x : XS) : Prop where
  mem : x.t ∈ closure
  cyc : cycOf x.t ≠ 0
  fix : cOut m x.c (cw x.t) = x.c
  legal : Legal x.d (dList m x.c (cw x.t))
  seam : lastD x.d (dList m x.c (cw x.t)) = x.d

theorem cw_ne {t : TS} (ht : t ∈ closure) (h0 : cycOf t ≠ 0) : cw t ≠ [] := by
  have := per_pos h0 ((cyc_facts ht h0).le5)
  intro e
  have l := strm_length t (per (cycOf t))
  rw [← cw, e] at l
  simp at l; omega

theorem zero_mem {p : ℕ} {b : List ℕ} (hl : Legal p b) (hb : b ≠ []) (bits : ∀ x ∈ b, x < 2)
    (seam : lastD p b = p) : 0 ∈ b := by
  by_contra hz
  have one : ∀ x ∈ b, x = 1 := fun x hx => by
    have := bits x hx
    have : x ≠ 0 := fun e => hz (e ▸ hx)
    omega
  have p1 := one _ (lastD_mem p hb)
  cases b with
  | nil => exact hb rfl
  | cons x b =>
    have x1 := one x (by simp)
    simp only [Legal] at hl
    rw [x1] at hl
    omega

theorem CycAt.zero {m : ℕ} {x : XS} (h : CycAt m x) : 0 ∈ dList m x.c (cw x.t) := by
  refine zero_mem h.legal ?_ (dList_bits _ _ _) h.seam
  intro e
  have := congrArg List.length e
  rw [dList_length] at this
  exact cw_ne h.mem h.cyc (List.length_eq_zero_iff.1 this)

theorem dList_rep {m c : ℕ} {w : List ℕ} (hf : cOut m c w = c) (q : ℕ) :
    dList m c (rep w q) = rep (dList m c w) q := by
  induction q with
  | zero => rfl
  | succ q ih => rw [rep, dList_append, hf, ih, rep]

theorem lastD_rep (d : ℕ) {b : List ℕ} (hb : b ≠ []) (q : ℕ) :
    lastD d (rep b (q + 1)) = lastD d b := by
  induction q generalizing d with
  | zero => simp [rep]
  | succ q ih => rw [rep, lastD_append, ih (lastD d b), lastD_indep _ d hb]

/-- **A closed extended walk is a lifted base cycle.** -/
theorem cycAt_of_onCycle {m : ℕ} {e : XS} (he : e.t ∈ closure) (h : OnCycleX m e) :
    CycAt m e := by
  obtain ⟨ys, ne, ⟨wt, lg⟩, en⟩ := h
  have et : endT e.t ys = e.t := congrArg XS.t en
  have ec : cOut m e.c ys = e.c := congrArg XS.c en
  have ed : lastD e.d (dList m e.c ys) = e.d := congrArg XS.d en
  obtain ⟨ps, c0⟩ := (pot_walk ys e.t he wt).2 (by rw [et])
  have c0 := c0 ne
  have F := cyc_facts he c0
  set p := per (cycOf e.t) with hp
  have pp : 0 < p := per_pos c0 F.le5
  set L := ys.length
  have iter : nxt^[L] e.t = e.t := by
    rw [← (walk_strm he c0 L).2.1, ← ps, et]
  have per_q : nxt^[p * (L / p)] e.t = e.t :=
    (show Function.IsPeriodicPt nxt p e.t from F.period).mul_const (L / p)
  have r0 : L % p = 0 := by
    by_contra r0
    have : nxt^[L % p] e.t = e.t := by
      calc nxt^[L % p] e.t = nxt^[L % p] (nxt^[p * (L / p)] e.t) := by rw [per_q]
        _ = nxt^[L] e.t := by rw [← Function.iterate_add_apply, Nat.mod_add_div]
        _ = e.t := iter
    exact F.minimal _ (Nat.mod_lt _ pp) (Nat.pos_of_ne_zero r0) this
  have Lpos : 0 < L := List.length_pos_iff.2 ne
  obtain ⟨q, hq⟩ : ∃ q, L / p = q + 1 := ⟨L / p - 1, by
    have : 0 < L / p := Nat.div_pos (Nat.le_of_dvd Lpos (Nat.dvd_of_mod_eq_zero r0)) pp
    omega⟩
  have yr : ys = rep (cw e.t) (q + 1) := by
    rw [ps, cw, ← hp, ← hq, ← strm_period F.period]
    congr 1
    exact (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero r0)).symm
  have bne : dList m e.c ys ≠ [] := by
    intro e'; have := congrArg List.length e'
    rw [dList_length, List.length_nil] at this; omega
  have hz := zero_mem lg bne (dList_bits _ _ _) ed
  rw [yr] at ec hz lg ed
  have fix := lift_period (cw e.t) q ec hz
  rw [dList_rep fix] at lg ed
  have bne' : dList m e.c (cw e.t) ≠ [] := by
    intro e'; have := congrArg List.length e'
    rw [dList_length] at this
    exact cw_ne he c0 (List.length_eq_zero_iff.1 this)
  refine ⟨he, c0, fix, ?_, ?_⟩
  · rw [rep, legal_append] at lg; exact lg.1
  · rw [lastD_rep _ bne'] at ed; exact ed

theorem cw_nxt {t : TS} (ht : t ∈ closure) (h0 : cycOf t ≠ 0) :
    ∃ w, cw t = nb t :: w ∧ cw (nxt t) = w ++ [nb t] := by
  have F := cyc_facts ht h0
  obtain ⟨p, hp⟩ : ∃ p, per (cycOf t) = p + 1 :=
    ⟨per (cycOf t) - 1, by have := per_pos h0 F.le5; omega⟩
  refine ⟨strm (nxt t) p, by rw [cw, hp]; rfl, ?_⟩
  have e : nxt^[p] (nxt t) = t := by
    have := F.period; rw [hp, Function.iterate_succ_apply] at this; exact this
  rw [cw, F.same, hp, strm_add, e]
  rfl

/-- One step around a lifted cycle stays on the lifted cycle. -/
theorem cycAt_step {m : ℕ} {x : XS} (h : CycAt m x) :
    WalkX m x [nb x.t] ∧ CycAt m (endX m x [nb x.t]) ∧ (endX m x [nb x.t]).t = nxt x.t := by
  have F := cyc_facts h.mem h.cyc
  obtain ⟨w, hw, hw'⟩ := cw_nxt h.mem h.cyc
  have fix := h.fix
  have lg := h.legal
  have sm := h.seam
  rw [hw] at fix lg sm
  simp only [cOut, dList, Legal, lastD] at fix lg sm
  set c' := (m * nb x.t + x.c) / 2
  set d' := (m * nb x.t + x.c) % 2
  have ex : endX m x [nb x.t] = ⟨nxt x.t, c', d'⟩ := rfl
  refine ⟨⟨⟨F.ok, trivial⟩, ⟨lg.1, trivial⟩⟩, ?_, by rw [ex]⟩
  rw [ex]
  have hn : nxt x.t ∈ closure := succ_closure h.mem F.ok.2
  refine ⟨hn, F.same ▸ h.cyc, ?_, ?_, ?_⟩
  · show cOut m c' (cw (nxt x.t)) = c'
    rw [hw', cOut_append, fix]; rfl
  · show Legal d' (dList m c' (cw (nxt x.t)))
    rw [hw', dList_append, fix, legal_append, sm]
    exact ⟨lg.2, lg.1, trivial⟩
  · show lastD d' (dList m c' (cw (nxt x.t))) = d'
    rw [hw', dList_append, fix, lastD_append]; rfl

/-- Walking `n` steps around a lifted cycle. -/
theorem cycAt_iter {m : ℕ} : ∀ (n : ℕ) {x : XS}, CycAt m x →
    WalkX m x (strm x.t n) ∧ CycAt m (endX m x (strm x.t n)) ∧
      (endX m x (strm x.t n)).t = nxt^[n] x.t
  | 0, x, h => ⟨⟨trivial, trivial⟩, h, rfl⟩
  | n + 1, x, h => by
    obtain ⟨w1, c1, t1⟩ := cycAt_step h
    obtain ⟨w2, c2, t2⟩ := cycAt_iter n c1
    rw [t1] at w2 c2 t2
    have e : strm x.t (n + 1) = [nb x.t] ++ strm (nxt x.t) n := rfl
    rw [e, walkX_append, endX_append, Function.iterate_succ_apply]
    exact ⟨⟨w1, w2⟩, c2, t2⟩

/-- **One lifted cycle per base cycle**: two lifted-cycle states over the same base state are
equal. -/
theorem cycAt_unique {m : ℕ} {x x' : XS} (h : CycAt m x) (h' : CycAt m x') (ht : x.t = x'.t) :
    x = x' := by
  have z := h.zero
  have z' := h'.zero
  have f' := h'.fix
  have s' := h'.seam
  rw [← ht] at z' f' s'
  have hc := fixed_unique (cw x.t) h.fix f' z z'
  rw [← hc] at s'
  have hd : x.d = x'.d := by
    rw [← h.seam, ← s']
    exact lastD_indep _ _ (fun e => by
      have := congrArg List.length e
      rw [dList_length] at this
      exact cw_ne h.mem h.cyc (List.length_eq_zero_iff.1 this))
  cases x; cases x'
  simp_all

/-- Two lifted-cycle states over the same base cycle reach each other. -/
theorem reach_back {m : ℕ} {x x' : XS} (h : CycAt m x) (h' : CycAt m x')
    (same : cycOf x'.t = cycOf x.t) : ReachX m x x' := by
  obtain ⟨n, -, hn⟩ := orbit_kernel x.t h.mem x'.t h'.mem h.cyc same
  obtain ⟨w, c, t⟩ := cycAt_iter n h
  exact ⟨_, w, cycAt_unique c h' (t.trans hn)⟩

/-! ## Every walk from cycle `k` into cycle `k + 1` crosses `bridge k` -/

def bitOf (s s' : TS) : ℕ := if stepT s 0 = s' then 0 else 1

/-- The input bits of `bridge k`. -/
def bB (k : ℕ) : List ℕ := List.zipWith bitOf (bridge k) (bridge k).tail

def bS (k : ℕ) : TS := (bridge k).headD zeroT

def bE (k : ℕ) : TS := (bridge k).getLastD zeroT

def posB (k j : ℕ) : TS := (bridge k).getD j zeroT

/-- An interior (transient) state of `bridge k`. -/
def inB (k : ℕ) (v : TS) : Prop := ∃ j < (bB k).length, 0 < j ∧ posB k j = v

instance (k : ℕ) (v : TS) : Decidable (inB k v) :=
  inferInstanceAs (Decidable (∃ j < (bB k).length, 0 < j ∧ posB k j = v))

def idxB (k : ℕ) (v : TS) : ℕ := (bridge k).idxOf v

/-- On `bridge k` past its start, or in cycle `k + 1`. -/
def okN (k : ℕ) (s : TS) : Prop := inB k s ∨ cycOf s = k + 1

instance (k : ℕ) (s : TS) : Decidable (okN k s) :=
  inferInstanceAs (Decidable (inB k s ∨ cycOf s = k + 1))

theorem bridge_kernel1 : ∀ k ∈ [1, 2, 3, 4],
    (∀ v ∈ closure, cycOf v = 0 → ∀ y < 2, okT v y → okN k (stepT v y) → inB k v) ∧
    (∀ j < (bB k).length, 0 < j → ∀ y < 2, okT (posB k j) y → okN k (stepT (posB k j) y) →
      y = (bB k).getD j 0) := by
  decide +kernel

theorem bridge_kernel2 : ∀ k ∈ [1, 2, 3, 4],
    ∀ t ∈ closure, cycOf t = k → ∀ y < 2, okT t y → cycOf (stepT t y) ≠ k →
      okN k (stepT t y) → t = bS k ∧ y = (bB k).getD 0 0 := by
  decide +kernel

theorem bridge_kernel2' : ∀ k ∈ [1, 2, 3, 4],
    (∀ j < (bB k).length, stepT (posB k j) ((bB k).getD j 0) = posB k (j + 1)) ∧
    (∀ j < (bB k).length, 0 < j → idxB k (posB k j) = j ∧ cycOf (posB k j) = 0) := by
  decide +kernel

theorem bridge_kernel3 : ∀ k ∈ [1, 2, 3, 4],
    posB k 0 = bS k ∧ posB k (bB k).length = bE k ∧ cycOf (bE k) = k + 1 ∧ cycOf (bS k) = k ∧
    0 < (bB k).length ∧ bS k ∈ closure ∧ bE k ∈ closure ∧ endT (bS k) (bB k) = bE k := by
  decide +kernel

theorem bridge_kernel : ∀ k ∈ [1, 2, 3, 4],
    (∀ v ∈ closure, cycOf v = 0 → ∀ y < 2, okT v y → okN k (stepT v y) → inB k v) ∧
    (∀ j < (bB k).length, 0 < j → ∀ y < 2, okT (posB k j) y → okN k (stepT (posB k j) y) →
      y = (bB k).getD j 0) ∧
    (∀ t ∈ closure, cycOf t = k → ∀ y < 2, okT t y → cycOf (stepT t y) ≠ k →
      okN k (stepT t y) → t = bS k ∧ y = (bB k).getD 0 0) ∧
    (∀ j < (bB k).length, stepT (posB k j) ((bB k).getD j 0) = posB k (j + 1)) ∧
    (∀ j < (bB k).length, 0 < j → idxB k (posB k j) = j ∧ cycOf (posB k j) = 0) ∧
    posB k 0 = bS k ∧ posB k (bB k).length = bE k ∧ cycOf (bE k) = k + 1 ∧ cycOf (bS k) = k ∧
    0 < (bB k).length ∧ bS k ∈ closure ∧ bE k ∈ closure ∧ endT (bS k) (bB k) = bE k :=
  fun k hk => ⟨(bridge_kernel1 k hk).1, (bridge_kernel1 k hk).2, bridge_kernel2 k hk,
    (bridge_kernel2' k hk).1, (bridge_kernel2' k hk).2, bridge_kernel3 k hk⟩

theorem cons_drop (l : List ℕ) (h : 0 < l.length) : l = l.getD 0 0 :: l.drop 1 := by
  cases l <;> simp_all

/-- A walk that has left cycle `k` and ends in cycle `k + 1` runs along the rest of `bridge k`
and then around cycle `k + 1`. -/
theorem tail_walk {k : ℕ} (hk : k ∈ [1, 2, 3, 4]) : ∀ (zs : List ℕ) (v : TS), v ∈ closure →
    Ptab k < pot v → WalkT v zs → cycOf (endT v zs) = k + 1 →
    okN k v ∧ (cycOf v = k + 1 → zs = strm v zs.length) ∧
      (cycOf v = 0 → ∃ n, zs = (bB k).drop (idxB k v) ++ strm (bE k) n)
  | [], v, _, _, _, he => by
    simp only [endT] at he
    exact ⟨Or.inr he, fun _ => rfl, fun h0 => by omega⟩
  | y :: zs, v, hv, hp, hw, he => by
    obtain ⟨B1, B2, -, B4, B5, -, B7, B8, -, -, -, -, -⟩ := bridge_kernel k hk
    have k1 : 1 ≤ k ∧ k ≤ 4 := by simp at hk; omega
    have hs := succ_closure hv hw.1.2
    simp only [endT] at he
    have ple : pot v ≤ pot (stepT v y) := by
      rcases edge_pot hv hw.1.2 with h | h
      · exact h.le
      · exact h.2.2.le
    obtain ⟨okS, inS, trS⟩ := tail_walk hk zs (stepT v y) hs (by omega) hw.2 he
    have hend := walkT_closure hs hw.2
    have pend : pot (endT (stepT v y) zs) = Ptab (k + 1) := by
      rw [(cyc_facts hend (by omega)).pot_eq, he]
    have pv : pot v ≤ Ptab (k + 1) := pend ▸ ple.trans (pot_walk zs _ hs hw.2).1
    by_cases c0 : cycOf v = 0
    · have iv := B1 v hv c0 y hw.1.1 hw.1 okS
      obtain ⟨j, jL, jpos, hj⟩ := iv
      subst hj
      have hy := B2 j jL jpos y hw.1.1 hw.1 okS
      subst hy
      have hstep := B4 j jL
      have idx := (B5 j jL jpos).1
      refine ⟨Or.inl ⟨j, jL, jpos, rfl⟩, fun h => by omega, fun _ => ?_⟩
      rw [idx, List.drop_eq_getElem_cons jL, ← List.getD_eq_getElem _ 0 jL]
      by_cases jl : j + 1 = (bB k).length
      · rw [hstep, jl, B7] at inS
        refine ⟨zs.length, ?_⟩
        rw [jl, List.drop_length, List.singleton_append, ← inS B8]
      · have jl' : j + 1 < (bB k).length := by omega
        rw [hstep] at trS
        obtain ⟨n, hn⟩ := trS (B5 (j + 1) jl' (by omega)).2
        rw [(B5 (j + 1) jl' (by omega)).1] at hn
        exact ⟨n, by rw [hn]; rfl⟩
    · have F := cyc_facts hv c0
      have le5 := F.le5
      have ck : cycOf v = k + 1 := by
        have := F.pot_eq
        unfold Ptab at this hp pv
        omega
      have peq : pot v = pot (endT v (y :: zs)) := by
        simp only [endT]; rw [pend, F.pot_eq, ck]
      have := ((pot_walk (y :: zs) v hv hw).2 peq).1
      exact ⟨Or.inr ck, fun _ => this, fun h => absurd h c0⟩

/-- **Split**: a base walk from cycle `k` to cycle `k + 1` is laps of cycle `k`, then
`bridge k`, then laps of cycle `k + 1`. -/
theorem split_walk {k : ℕ} (hk : k ∈ [1, 2, 3, 4]) : ∀ (ys : List ℕ) (t : TS), t ∈ closure →
    cycOf t = k → WalkT t ys → cycOf (endT t ys) = k + 1 →
    ∃ i n, ys = strm t i ++ bB k ++ strm (bE k) n ∧ nxt^[i] t = bS k
  | [], t, _, ht, _, he => by simp only [endT] at he; omega
  | y :: ys, t, hm, ht, hw, he => by
    obtain ⟨-, -, B3, B4, B5, B6, B7, B8, -, B10, -, -, -⟩ := bridge_kernel k hk
    have k1 : 1 ≤ k ∧ k ≤ 4 := by simp at hk; omega
    have hs := succ_closure hm hw.1.2
    simp only [endT] at he
    have c0 : cycOf t ≠ 0 := by omega
    by_cases cs : cycOf (stepT t y) = k
    · have hy := (cyc_facts hm c0).det y hw.1.1 hw.1 (cs.trans ht.symm)
      subst hy
      obtain ⟨i, n, e, hi⟩ := split_walk hk ys (nxt t) hs cs hw.2 he
      exact ⟨i + 1, n, by rw [e]; rfl, by rw [Function.iterate_succ_apply]; exact hi⟩
    · have lt : pot t < pot (stepT t y) := by
        rcases edge_pot hm hw.1.2 with h | h
        · exact h
        · exact absurd (h.2.1.symm.trans ht) cs
      have pt : pot t = Ptab k := by rw [(cyc_facts hm c0).pot_eq, ht]
      obtain ⟨okS, inS, trS⟩ := tail_walk hk ys (stepT t y) hs (by omega) hw.2 he
      obtain ⟨tb, yb⟩ := B3 t hm ht y hw.1.1 hw.1 cs okS
      subst tb yb
      have s1 : stepT (bS k) ((bB k).getD 0 0) = posB k 1 := by rw [← B6]; exact B4 0 B10
      rw [s1] at inS trS
      refine ⟨0, ?_⟩
      have hb := cons_drop (bB k) B10
      by_cases L1 : (bB k).length = 1
      · rw [L1] at B7
        rw [B7] at inS
        refine ⟨ys.length, ?_, rfl⟩
        have d1 : (bB k).drop 1 = [] := List.drop_eq_nil_of_le (by omega)
        rw [d1] at hb
        rw [hb, ← inS B8]; rfl
      · obtain ⟨n, hn⟩ := trS (B5 1 (by omega) (by omega)).2
        rw [(B5 1 (by omega) (by omega)).1] at hn
        refine ⟨n, ?_, rfl⟩
        conv_rhs => rw [hb]
        rw [hn]; rfl

/-- **The bridge stream is safe**: from a lifted state of cycle `k` reaching a lifted state of
cycle `k + 1`, the `m`-stream along `bridge k` followed by the destination cycle is the
`Safe` stream, at the fixed carry of the source cycle. -/
theorem bridge_safe {m k : ℕ} (hk : k ∈ [1, 2, 3, 4]) {x y : XS} (hx : CycAt m x)
    (hy : CycAt m y) (ck : cycOf x.t = k) (ck1 : cycOf y.t = k + 1) (r : ReachX m x y) :
    ∃ c d, cOut m c (cw (bS k)) = c ∧ 0 ∈ dList m c (cw (bS k)) ∧
      d = lastD 0 (dList m c (cw (bS k))) ∧
      Safe ((2:ℤ) ^ (cw (bE k)).length - 1)
        (((2:ℤ) ^ (cw (bE k)).length - 1) * c + (m:ℤ) * (((2:ℤ) ^ (cw (bE k)).length - 1) *
          (val (bB k):ℤ) - 2 ^ (bB k).length * (val (cw (bE k)):ℤ))) d := by
  obtain ⟨-, -, -, -, -, -, -, B8, -, -, -, B12, B13⟩ := bridge_kernel k hk
  have k1 : 1 ≤ k ∧ k ≤ 4 := by simp at hk; omega
  obtain ⟨ys, wx, ex⟩ := r
  have hend : endT x.t ys = y.t := congrArg XS.t ex
  obtain ⟨i, n, hys, hi⟩ := split_walk hk ys x.t hx.mem ck wx.1 (hend ▸ ck1)
  obtain ⟨-, ci, ti⟩ := cycAt_iter i hx
  set xb := endX m x (strm x.t i)
  have tb : xb.t = bS k := ti.trans hi
  rw [hys, List.append_assoc, walkX_append] at wx
  rw [hys, List.append_assoc, endX_append] at ex
  have wb := wx.2
  have FE := cyc_facts B12 (by omega)
  have hyt : y.t = nxt^[n] (bE k) := by
    rw [← ex]
    show endT xb.t (bB k ++ strm (bE k) n) = _
    rw [endT_append, tb, B13]
    exact (walk_strm B12 (by omega) n).2.1
  have pump : ∀ J, Legal xb.d (dList m xb.c (bB k ++ rep (cw (bE k)) J)) := by
    intro J
    obtain ⟨wy, -, -⟩ := cycAt_iter (per (k + 1) * J) hy
    have w2 := (walkX_append m xb (bB k ++ strm (bE k) n) (strm y.t (per (k + 1) * J))).2
      ⟨wb, by rw [ex]; exact wy⟩
    rw [hyt, List.append_assoc, ← strm_add, Nat.add_comm, strm_add, ← B8,
      strm_period FE.period, ← cw, ← List.append_assoc, walkX_append] at w2
    exact w2.1.2
  have bne : dList m xb.c (cw (bS k)) ≠ [] := by
    intro e; have := congrArg List.length e
    rw [dList_length, List.length_nil, ← tb] at this
    exact cw_ne ci.mem ci.cyc (List.length_eq_zero_iff.1 this)
  refine ⟨xb.c, xb.d, tb ▸ ci.fix, tb ▸ ci.zero, ?_, ?_⟩
  · have := ci.seam
    rw [tb] at this
    rw [lastD_indep 0 xb.d bne, this]
  · have dp : 0 < (cw (bE k)).length := by
      rw [cw, strm_length]; exact per_pos (by omega) FE.le5
    exact safe_of_pumped m xb.c xb.d (bB k) (cw (bE k)) dp fun N => ⟨N, le_rfl, pump N⟩

/-! ## The concrete tests -/

theorem lastD_val (d : ℕ) : ∀ (b : List ℕ), b ≠ [] → (∀ x ∈ b, x < 2) →
    lastD d b = val b / 2 ^ (b.length - 1)
  | [], h, _ => absurd rfl h
  | [x], _, _ => by simp [lastD, val]
  | x :: y :: b, _, hb => by
    have ih := lastD_val x (y :: b) (by simp) (fun z hz => hb z (by simp [hz]))
    have hx := hb x (by simp)
    show lastD x (y :: b) = _
    rw [ih]
    simp only [List.length_cons, Nat.add_sub_cancel]
    rw [show val (x :: y :: b) = x + 2 * val (y :: b) from rfl, pow_succ',
      ← Nat.div_div_eq_div_mul, show (x + 2 * val (y :: b)) / 2 = val (y :: b) by omega]

theorem safe_congr {D D' z z' : ℤ} {p p' : ℕ} (h : Safe D z p) (hD : D = D') (hz : z = z')
    (hp : p = p') : Safe D' z' p' := by
  subst hD hz hp; exact h

/-- `bridge_safe` with the fixed carry and the preceding digit made explicit. -/
theorem bridge_field {m k : ℕ} (hk : k ∈ [1, 2, 3, 4]) {x y : XS} (hx : CycAt m x)
    (hy : CycAt m y) (ck : cycOf x.t = k) (ck1 : cycOf y.t = k + 1) (r : ReachX m x y)
    {p v q b l w : ℕ} (h1 : (cw (bS k)).length = p) (h2 : val (cw (bS k)) = v)
    (h3 : (cw (bE k)).length = q) (h4 : val (bB k) = b) (h5 : (bB k).length = l)
    (h6 : val (cw (bE k)) = w) :
    Safe ((2:ℤ) ^ q - 1) (((2:ℤ) ^ q - 1) * ((m * v / (2 ^ p - 1) : ℕ) : ℤ) +
      (m:ℤ) * (((2:ℤ) ^ q - 1) * (b:ℤ) - 2 ^ l * (w:ℤ))) (m * v % (2 ^ p - 1) / 2 ^ (p - 1)) := by
  obtain ⟨c, d, fix, zero, hd, safe⟩ := bridge_safe hk hx hy ck ck1 r
  obtain ⟨hc, hv⟩ := fixed_io (cw (bS k)) fix zero
  have bne : dList m c (cw (bS k)) ≠ [] := fun e => by
    have := congrArg List.length e
    rw [dList_length, List.length_nil] at this
    obtain ⟨-, -, -, -, -, -, -, -, B9, -, B11, -, -⟩ := bridge_kernel k hk
    have k1 : 1 ≤ k := by simp at hk; omega
    exact cw_ne B11 (by omega) (List.length_eq_zero_iff.1 this)
  rw [lastD_val 0 _ bne (dList_bits _ _ _), dList_length, hv] at hd
  rw [h1, h2] at hc hd
  rw [h3, h4, h5, h6] at safe
  rw [hc] at safe
  rw [hd] at safe
  exact safe

theorem bridge_nums1 : (cw (bS 1)).length = 1 ∧ val (cw (bS 1)) = 0 ∧
    (cw (bE 1)).length = 13 ∧ val (bB 1) = 131 ∧ (bB 1).length = 9 ∧ val (cw (bE 1)) = 2109 := by
  decide +kernel

theorem bridge_nums2 : (cw (bS 2)).length = 13 ∧ val (cw (bS 2)) = 5383 ∧
    (cw (bE 2)).length = 2 ∧ val (bB 2) = 0 ∧ (bB 2).length = 1 ∧ val (cw (bE 2)) = 1 := by
  decide +kernel

theorem bridge_nums3 : (cw (bS 3)).length = 2 ∧ val (cw (bS 3)) = 1 ∧
    (cw (bE 3)).length = 13 ∧ val (bB 3) = 0 ∧ (bB 3).length = 1 ∧ val (cw (bE 3)) = 1383 := by
  decide +kernel

theorem bridge_nums4 : (cw (bS 4)).length = 13 ∧ val (cw (bS 4)) = 5532 ∧
    (cw (bE 4)).length = 4 ∧ val (bB 4) = 15241 ∧ (bB 4).length = 15 ∧ val (cw (bE 4)) = 7 := by
  decide +kernel

def bitsOf : ℕ → ℕ → List ℕ
  | 0, _ => []
  | p + 1, z => z % 2 :: bitsOf p (z / 2)

theorem bitsOf_val : ∀ (b : List ℕ), (∀ x ∈ b, x < 2) → bitsOf b.length (val b) = b
  | [], _ => rfl
  | x :: b, hb => by
    have hx := hb x (by simp)
    simp only [List.length_cons, bitsOf, val]
    rw [show (x + 2 * val b) % 2 = x by omega, show (x + 2 * val b) / 2 = val b by omega,
      bitsOf_val b (fun z hz => hb z (by simp [hz]))]

/-- The cyclic no-`11` test of a periodic output value. -/
def circB (p z : ℕ) : Bool := z &&& ((z / 2) ||| ((z % 2) * 2 ^ (p - 1))) == 0

theorem circle_eq (p x m : ℕ) :
    FiveCycleMultiplier.circleOK p x m = circB p (x * m % (2 ^ p - 1)) := rfl

set_option maxRecDepth 32768 in
theorem circ_kernel_b : [4, 13].all (fun p => (List.range (2 ^ p)).all fun z =>
    !(decide (Legal (lastD 0 (bitsOf p z)) (bitsOf p z))) || circB p z) = true := by
  decide +kernel

theorem circ_kernel : ∀ p ∈ [4, 13], ∀ z < 2 ^ p,
    Legal (lastD 0 (bitsOf p z)) (bitsOf p z) → circB p z = true := by
  intro p hp z hz hl
  have h := List.all_eq_true.1 (List.all_eq_true.1 circ_kernel_b p hp) z (List.mem_range.2 hz)
  simpa [hl] using h

theorem circle_of_cycAt {m : ℕ} {x : XS} (h : CycAt m x) (hp : (cw x.t).length ∈ [4, 13]) :
    circB (cw x.t).length (m * val (cw x.t) % (2 ^ (cw x.t).length - 1)) = true := by
  obtain ⟨-, hv⟩ := fixed_io (cw x.t) h.fix h.zero
  have bits := dList_bits m x.c (cw x.t)
  have len := dList_length m x.c (cw x.t)
  have bne : dList m x.c (cw x.t) ≠ [] := fun e => by
    rw [e, List.length_nil] at len
    exact cw_ne h.mem h.cyc (List.length_eq_zero_iff.1 len.symm)
  rw [← hv]
  have lt : val (dList m x.c (cw x.t)) < 2 ^ (cw x.t).length := len ▸ val_lt _ bits
  have key := circ_kernel _ hp _ lt
  have hb : bitsOf (cw x.t).length (val (dList m x.c (cw x.t))) = dList m x.c (cw x.t) :=
    len ▸ bitsOf_val _ bits
  rw [hb] at key
  apply key
  rw [lastD_indep 0 x.d bne, h.seam]
  exact h.legal

/-- The first state of cycle `j` as listed in `cycles`. -/
def cfirst (j : ℕ) : TS := (cycles.getD (j - 1) []).headD zeroT

theorem cfirst_kernel : ∀ j ∈ [2, 4, 5], cfirst j ∈ closure ∧ cycOf (cfirst j) = j ∧
    (cw (cfirst j)).length ∈ [4, 13] := by
  decide +kernel

theorem cfirst_nums : (cw (cfirst 2)).length = 13 ∧ val (cw (cfirst 2)) = 245 ∧
    (cw (cfirst 4)).length = 13 ∧ val (cw (cfirst 4)) = 1383 ∧
    (cw (cfirst 5)).length = 4 ∧ val (cw (cfirst 5)) = 7 := by
  decide +kernel

theorem period_test {m j : ℕ} {x : XS} (h : CycAt m x) (hj : j ∈ [2, 4, 5])
    (hx : cycOf x.t = j) :
    circB (cw (cfirst j)).length (m * val (cw (cfirst j)) % (2 ^ (cw (cfirst j)).length - 1))
      = true := by
  obtain ⟨mem, cj, hl⟩ := cfirst_kernel j hj
  obtain ⟨n, -, hn⟩ := orbit_kernel x.t h.mem (cfirst j) mem h.cyc (cj.trans hx.symm)
  obtain ⟨-, c, tt⟩ := cycAt_iter n h
  have e := tt.trans hn
  have := circle_of_cycAt c (by rw [e]; exact hl)
  rwa [e] at this

/-! ## The link -/

/-- **A five-chain of the extended automaton passes the period and bridge tests.** -/
theorem five_chain_tests {m : ℕ} (h : FiveChainX m) : PeriodTests m ∧ BridgeTests m := by
  obtain ⟨e, h0, hr, hc⟩ := h
  have mem0 : (e 0).t ∈ closure := by
    obtain ⟨ys, w, en⟩ := h0
    rw [← en]; exact walkT_closure (by decide) w.1
  have memS : ∀ i < 4, (e i).t ∈ closure → (e (i + 1)).t ∈ closure := fun i hi hm => by
    obtain ⟨ys, w, en⟩ := (hr i hi).1
    rw [← en]; exact walkT_closure hm w.1
  have mem1 : (e 1).t ∈ closure := memS 0 (by norm_num) mem0
  have mem2 : (e 2).t ∈ closure := memS 1 (by norm_num) mem1
  have mem3 : (e 3).t ∈ closure := memS 2 (by norm_num) mem2
  have mem4 : (e 4).t ∈ closure := memS 3 (by norm_num) mem3
  have C0 := cycAt_of_onCycle mem0 (hc 0 (by norm_num))
  have C1 := cycAt_of_onCycle mem1 (hc 1 (by norm_num))
  have C2 := cycAt_of_onCycle mem2 (hc 2 (by norm_num))
  have C3 := cycAt_of_onCycle mem3 (hc 3 (by norm_num))
  have C4 := cycAt_of_onCycle mem4 (hc 4 (by norm_num))
  have ord : ∀ i < 4, CycAt m (e i) → CycAt m (e (i + 1)) →
      cycOf (e i).t < cycOf (e (i + 1)).t := fun i hi a b => by
    obtain ⟨ys, w, en⟩ := (hr i hi).1
    have le := (pot_walk ys _ a.mem w.1).1
    rw [show endT (e i).t ys = (e (i + 1)).t from congrArg XS.t en,
      (cyc_facts a.mem a.cyc).pot_eq, (cyc_facts b.mem b.cyc).pot_eq] at le
    have ne : cycOf (e (i + 1)).t ≠ cycOf (e i).t := fun eq =>
      (hr i hi).2 (reach_back b a eq.symm)
    have := a.cyc
    unfold Ptab at le
    omega
  have o0 := ord 0 (by norm_num) C0 C1
  have o1 := ord 1 (by norm_num) C1 C2
  have o2 := ord 2 (by norm_num) C2 C3
  have o3 := ord 3 (by norm_num) C3 C4
  have z0 := C0.cyc
  have l4 := (cyc_facts C4.mem C4.cyc).le5
  simp only [Nat.reduceAdd] at o0 o1 o2 o3
  have v0 : cycOf (e 0).t = 1 := by omega
  have v1 : cycOf (e 1).t = 2 := by omega
  have v2 : cycOf (e 2).t = 3 := by omega
  have v3 : cycOf (e 3).t = 4 := by omega
  have v4 : cycOf (e 4).t = 5 := by omega
  have r0 : ReachX m (e 0) (e 1) := (hr 0 (by norm_num)).1
  have r1 : ReachX m (e 1) (e 2) := (hr 1 (by norm_num)).1
  have r2 : ReachX m (e 2) (e 3) := (hr 2 (by norm_num)).1
  have r3 : ReachX m (e 3) (e 4) := (hr 3 (by norm_num)).1
  have n1 := bridge_nums1
  have n2 := bridge_nums2
  have n3 := bridge_nums3
  have n4 := bridge_nums4
  obtain ⟨f2l, f2v, f4l, f4v, f5l, f5v⟩ := cfirst_nums
  have p2 := period_test C1 (by decide) v1
  have p4 := period_test C3 (by decide) v3
  have p5 := period_test C4 (by decide) v4
  rw [f2l, f2v] at p2
  rw [f4l, f4v] at p4
  rw [f5l, f5v] at p5
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [circle_eq, Nat.mul_comm]; exact p2
  · rw [circle_eq, Nat.mul_comm]; exact p4
  · rw [circle_eq, Nat.mul_comm]; exact p5
  · have s := bridge_field (k := 1) (by decide) C0 C1 v0 v1 r0 n1.1 n1.2.1 n1.2.2.1 n1.2.2.2.1
      n1.2.2.2.2.1 n1.2.2.2.2.2
    exact safe_congr s (by norm_num) (by norm_num; ring) (by norm_num)
  · have s := bridge_field (k := 2) (by decide) C1 C2 v1 v2 r1 n2.1 n2.2.1 n2.2.2.1 n2.2.2.2.1
      n2.2.2.2.2.1 n2.2.2.2.2.2
    exact safe_congr s (by norm_num) (by norm_num; ring) (by norm_num)
  · have s := bridge_field (k := 3) (by decide) C2 C3 v2 v3 r2 n3.1 n3.2.1 n3.2.2.1 n3.2.2.2.1
      n3.2.2.2.2.1 n3.2.2.2.2.2
    exact safe_congr s (by norm_num) (by norm_num; ring) (by norm_num)
  · have s := bridge_field (k := 4) (by decide) C3 C4 v3 v4 r3 n4.1 n4.2.1 n4.2.2.1 n4.2.2.2.1
      n4.2.2.2.2.1 n4.2.2.2.2.2
    exact safe_congr s (by norm_num) (by norm_num; ring) (by norm_num)

/-- **Five-cycle rigidity**: no fourth odd multiplier keeps five cyclic components on one walk;
the extended menu `{43, 55, 67, m}` has a five-chain only for `m ∈ {43, 55, 67}`. -/
theorem five_chain_rigid {m : ℕ} (odd : m % 2 = 1) (h : FiveChainX m) :
    m = 43 ∨ m = 55 ∨ m = 67 :=
  let ⟨p, b⟩ := five_chain_tests h
  necessary odd p b

/-! ## Controls: the original multipliers, and `m = 0`, do have a five-chain -/

instance decWalkT : (t : TS) → (ys : List ℕ) → Decidable (WalkT t ys)
  | _, [] => isTrue trivial
  | t, y :: ys =>
    haveI := decWalkT (stepT t y) ys
    inferInstanceAs (Decidable (okT t y ∧ WalkT (stepT t y) ys))

/-- The carry and digit of `m x` when `m` is one of the menu multipliers (or `0`). -/
def proj (m : ℕ) (t : TS) : ℕ × ℕ :=
  if m = 43 then (t.c1, t.d1) else if m = 55 then (t.c2, t.d2) else
    if m = 67 then (t.c3, t.d3) else (0, 0)

theorem proj_kernel : ∀ m ∈ [0, 43, 55, 67], ∀ t ∈ closure, ∀ y < 2, okT t y →
    proj m (stepT t y) = ((m * y + (proj m t).1) / 2, (m * y + (proj m t).1) % 2) ∧
      (proj m t).2 * (proj m (stepT t y)).2 = 0 := by
  decide +kernel

theorem proj_zero : ∀ m ∈ [0, 43, 55, 67], proj m zeroT = (0, 0) := by decide

def liftX (m : ℕ) (t : TS) : XS := ⟨t, (proj m t).1, (proj m t).2⟩

theorem lift_walk {m : ℕ} (hm : m ∈ [0, 43, 55, 67]) : ∀ (ys : List ℕ) (t : TS), t ∈ closure →
    WalkT t ys → WalkX m (liftX m t) ys ∧ endX m (liftX m t) ys = liftX m (endT t ys)
  | [], t, _, _ => ⟨⟨trivial, trivial⟩, rfl⟩
  | y :: ys, t, ht, hw => by
    obtain ⟨hp, hl⟩ := proj_kernel m hm t ht y hw.1.1 hw.1
    obtain ⟨w, e⟩ := lift_walk hm ys (stepT t y) (succ_closure ht hw.1.2) hw.2
    have one : endX m (liftX m t) [y] = liftX m (stepT t y) := by
      simp only [endX, liftX, endT, cOut, dList, lastD, hp]
    rw [show y :: ys = [y] ++ ys from rfl, walkX_append, endX_append, one]
    rw [hp] at hl
    exact ⟨⟨⟨⟨hw.1, trivial⟩, ⟨hl, trivial⟩⟩, w⟩, e⟩

def steps (u v : TS) : ℕ := ((List.range 13).find? fun n => nxt^[n] u == v).getD 0

/-- From the first state of cycle `k` around to `bridge k`, across it, and around cycle `k + 1`
to its first state. -/
def link (k : ℕ) : List ℕ :=
  strm (cfirst k) (steps (cfirst k) (bS k)) ++ bB k ++
    strm (bE k) (steps (bE k) (cfirst (k + 1)))

theorem link_kernel : ∀ k ∈ [1, 2, 3, 4],
    WalkT (cfirst k) (link k) ∧ endT (cfirst k) (link k) = cfirst (k + 1) := by
  decide +kernel

theorem first_kernel : ∀ j ∈ [1, 2, 3, 4, 5], cfirst j ∈ closure ∧ cw (cfirst j) ≠ [] ∧
    WalkT (cfirst j) (cw (cfirst j)) ∧ endT (cfirst j) (cw (cfirst j)) = cfirst j ∧
    pot (cfirst j) = Ptab j := by
  decide +kernel

theorem cfirst_one : cfirst 1 = zeroT := by decide

/-- The lifts of the five base cycles form a five-chain for `m ∈ {0, 43, 55, 67}`. -/
theorem chain_of_orig {m : ℕ} (hm : m ∈ [0, 43, 55, 67]) : FiveChainX m := by
  refine ⟨fun i => liftX m (cfirst (i + 1)), ⟨[], ⟨trivial, trivial⟩, ?_⟩,
    fun i hi => ⟨?_, ?_⟩, fun i hi => ?_⟩
  · show zeroX = liftX m (cfirst 1)
    rw [cfirst_one]
    simp only [liftX, proj_zero m hm]
    rfl
  · have hk : i + 1 ∈ [1, 2, 3, 4] := by simp; omega
    obtain ⟨w, e⟩ := link_kernel (i + 1) hk
    obtain ⟨mem, -⟩ := first_kernel (i + 1) (by simp at hk ⊢; omega)
    obtain ⟨w', e'⟩ := lift_walk hm _ _ mem w
    exact ⟨_, w', e'.trans (by rw [e])⟩
  · rintro ⟨ys, w, e⟩
    have hk : i + 1 + 1 ∈ [1, 2, 3, 4, 5] := by simp; omega
    have hk' : i + 1 ∈ [1, 2, 3, 4, 5] := by simp; omega
    obtain ⟨mem, -, -, -, p2⟩ := first_kernel (i + 1 + 1) hk
    obtain ⟨-, -, -, -, p1⟩ := first_kernel (i + 1) hk'
    have le := (pot_walk ys _ mem w.1).1
    rw [show endT (cfirst (i + 1 + 1)) ys = cfirst (i + 1) from congrArg XS.t e, p1, p2] at le
    unfold Ptab at le
    omega
  · have hk : i + 1 ∈ [1, 2, 3, 4, 5] := by simp; omega
    obtain ⟨mem, ne, w, e, -⟩ := first_kernel (i + 1) hk
    obtain ⟨w', e'⟩ := lift_walk hm _ _ mem w
    exact ⟨_, ne, w', e'.trans (by rw [e])⟩

/-- **Exact classification**: for odd `m`, the menu `{43, 55, 67, m}` has five cyclic
components on one walk if and only if `m` is already in the menu. -/
theorem chain_iff {m : ℕ} (odd : m % 2 = 1) : FiveChainX m ↔ m = 43 ∨ m = 55 ∨ m = 67 :=
  ⟨five_chain_rigid odd, fun h => chain_of_orig (by rcases h with rfl | rfl | rfl <;> decide)⟩

/-- Teeth for the oddness hypothesis: the zero multiplier keeps the five-chain. -/
theorem chain_zero : FiveChainX 0 := chain_of_orig (by decide)

end NormalNumbers.SqrtTwoRoutes.FiveCycleLift
