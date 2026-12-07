/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FiveThirdsHeight
import NormalNumbers.SqrtTwoRoutes.CarryStateAnchors
import NormalNumbers.SqrtTwoRoutes.RunBudgetSegments

/-!
# Window structure for the menu `{43, 55, 67}`: at most five periodic blocks

Read `RunBudgetSegments.lean`, `CarryStateAnchors.lean` and `FiveCycleTriple.lean`.  Census
and certificate: `experiments/menu_upper/scc_menu.py`, `five_cycle_cert.py`,
`gen_five_cycle_tables.py`.

Reading `x` from deep bits toward the point, the `{43, 55, 67}` carry automaton (no `11` in any of
the three multiples) has exactly five cycles, all simple: zero, period `13`, period `2`,
period `13`, period `4`, from deep to shallow (the five stages of the legal walk).  Every
sub-pair has a positive-entropy component, so the triple is essential.

* `TS3`, `stepE3`, `succsE3`, `Legal3`, `realTS3`, `realTS3_step`: the automaton and the actual
  state of a real.
* `starts3`, `real_mem3`: `338` anchors (`CarryStateAnchors.anchor` at scales `8, 86, 110, 134`)
  contain every real state.
* `fwd3`, `live3`, `mem_live3_window`, `live_sub`, `mem_liveL`: a `55`-state live list.
* `phiL`, `betaL`, `nxtL`, `perL`, `cycL`, **`certPot`**, **`certCyc`** (kernel): a potential
  that never increases deeper, equal only on in-cycle steps, and a run budget `≤ 5` that drops on
  leaving a cycle; `cert_teeth`: a flat potential fails.
* **`window_segments`**: no `11` in `43x, 55x, 67x` at starts in `[lo, hi)` gives
  `Segments (dig x) 13 55 5 (lo + 3) (hi − 9)` (`RunBudgetSegments.segments_of_potential`).

**Weight.**  The structural half of a `{43, 55, 67}` height upper bound: every long legal window
is at most five periodic blocks of periods `1, 2, 4, 13` with gaps `≤ 55`.  The height bound is
`FiveCycleUpper`.
-/

namespace NormalNumbers.SqrtTwoRoutes.FiveCycleSegments
open NormalNumbers NormalNumbers.SqrtTwoRoutes TriplePin RigidRatio RigidCert FewCycleWindow
open DictionaryWindow PeriodicBlocks TwoFrequencyDivergence RecurrentComplexity RigidPairWindow
open RigidHeight FiveThirdsHeight RunBudgetSegments

/-! ## The triple automaton -/

/-- Carries of `43x, 55x, 67x` into index `i`, digits `y₀ y₁ y₂` of `x` at `i, i + 1, i + 2`, and
the digits of `43x, 55x, 67x` at `i`. -/
structure TS3 where
  c1 : ℕ
  c2 : ℕ
  c3 : ℕ
  y0 : ℕ
  y1 : ℕ
  y2 : ℕ
  d1 : ℕ
  d2 : ℕ
  d3 : ℕ
deriving DecidableEq, Repr

/-- The deterministic step: the shallower bit `y₀` fixes the three carries and digits. -/
def stepE3 (t : TS3) (y0 : ℕ) : TS3 :=
  ⟨(43 * y0 + t.c1) / 2, (55 * y0 + t.c2) / 2, (67 * y0 + t.c3) / 2, y0, t.y0, t.y1,
    (43 * y0 + t.c1) % 2, (55 * y0 + t.c2) % 2, (67 * y0 + t.c3) % 2⟩

/-- Legal shallower states: no `11` in any of the three streams. -/
def succsE3 (t : TS3) : List TS3 :=
  ([0, 1].map (stepE3 t)).filter fun s => s.d1 * t.d1 == 0 && s.d2 * t.d2 == 0 && s.d3 * t.d3 == 0

/-- The three `11` bans at index `j`. -/
def Legal3 (x : ℝ) (j : ℕ) : Prop :=
  dg ((43 : ℕ) * x) j * dg ((43 : ℕ) * x) (j + 1) = 0 ∧
    dg ((55 : ℕ) * x) j * dg ((55 : ℕ) * x) (j + 1) = 0 ∧
    dg ((67 : ℕ) * x) j * dg ((67 : ℕ) * x) (j + 1) = 0

/-- The actual state of a real `x` at index `i`. -/
noncomputable def realTS3 (x : ℝ) (i : ℕ) : TS3 :=
  ⟨(cm 43 x i).toNat, (cm 55 x i).toNat, (cm 67 x i).toNat, dg x i, dg x (i + 1), dg x (i + 2),
    dg ((43 : ℕ) * x) i, dg ((55 : ℕ) * x) i, dg ((67 : ℕ) * x) i⟩

theorem realTS3_step (x : ℝ) (j : ℕ) (h : Legal3 x j) :
    realTS3 x j ∈ succsE3 (realTS3 x (j + 1)) := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨a0, a1⟩ := cm_bounds 43 (by norm_num) x j
  obtain ⟨b0, b1⟩ := cm_bounds 55 (by norm_num) x j
  obtain ⟨c0, c1⟩ := cm_bounds 67 (by norm_num) x j
  obtain ⟨a0', _⟩ := cm_bounds 43 (by norm_num) x (j + 1)
  obtain ⟨b0', _⟩ := cm_bounds 55 (by norm_num) x (j + 1)
  obtain ⟨c0', _⟩ := cm_bounds 67 (by norm_num) x (j + 1)
  have colA := col_m 43 x j
  have colB := col_m 55 x j
  have colC := col_m 67 x j
  have e1 := Int.toNat_of_nonneg a0; have e2 := Int.toNat_of_nonneg b0
  have e3 := Int.toNat_of_nonneg c0; have e4 := Int.toNat_of_nonneg a0'
  have e5 := Int.toNat_of_nonneg b0'; have e6 := Int.toNat_of_nonneg c0'
  have := dg_le x j; have := dg_le ((43 : ℕ) * x) j; have := dg_le ((55 : ℕ) * x) j
  have := dg_le ((67 : ℕ) * x) j
  have eq : realTS3 x j = stepE3 (realTS3 x (j + 1)) (dg x j) := by
    simp only [realTS3, stepE3, TS3.mk.injEq, true_and]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  unfold succsE3
  rw [List.mem_filter, eq]
  refine ⟨?_, ?_⟩
  · have hd : dg x j = 0 ∨ dg x j = 1 := by omega
    rcases hd with h0 | h0 <;> rw [h0] <;> simp
  · rw [← eq]
    simp only [realTS3, Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨by simpa [mul_comm] using h1, by simpa [mul_comm] using h2⟩,
      by simpa [mul_comm] using h3⟩

/-! ## Anchored starts, layers and the live set -/

def decode3 (n a b c : ℕ) : TS3 :=
  ⟨a / 2, b / 2, c / 2, n / 4, (n / 2) % 2, n % 2, a % 2, b % 2, c % 2⟩

def anchorState3 (d k : ℕ) : TS3 := decode3 (8 * k / d) (86 * k / d) (110 * k / d) (134 * k / d)

/-- The `338` anchors `k / d`, `d ∈ {8, 86, 110, 134}`, `k < d` (`CarryStateAnchors.anchor`). -/
def starts3 : List TS3 := [8, 86, 110, 134].flatMap fun d => (List.range d).map (anchorState3 d)

theorem real_mem3 (x : ℝ) (i : ℕ) : realTS3 x i ∈ starts3 := by
  obtain ⟨d, hd, k, hk, same⟩ := CarryStateAnchors.anchor ({8, 86, 110, 134} : Finset ℕ)
    (by decide) (by simp) (Int.fract_nonneg _) (Int.fract_lt_one (x * 2 ^ i))
  have h8 := same 8 (by decide)
  have h86 := same 86 (by decide)
  have h110 := same 110 (by decide)
  have h134 := same 134 (by decide)
  have b43 := CarryStateAnchors.carryBit 43 x i
  have b55 := CarryStateAnchors.carryBit 55 x i
  have b67 := CarryStateAnchors.carryBit 67 x i
  have tri := CarryStateAnchors.threeBits x i
  have d0 := dg_le x i
  have d1 := dg_le x (i + 1)
  have d2 := dg_le x (i + 2)
  have d43 := dg_le (43 * x) i
  have d55 := dg_le (55 * x) i
  have d67 := dg_le (67 * x) i
  norm_num at h8 h86 h110 h134 b43 b55 b67
  have mem : d ∈ ([8, 86, 110, 134] : List ℕ) := by simpa using hd
  apply List.mem_flatMap.mpr
  refine ⟨d, mem, List.mem_map.mpr ⟨k, List.mem_range.mpr hk, ?_⟩⟩
  unfold anchorState3 decode3 realTS3
  congr 1 <;> norm_num <;> omega

def fwd3 : ℕ → List TS3
  | 0 => starts3.dedup
  | n + 1 => ((fwd3 n).flatMap succsE3).dedup

def live3 (K : ℕ) : ℕ → List TS3
  | 0 => fwd3 K
  | n + 1 => (fwd3 K).filter fun s => (succsE3 s).any fun t => t ∈ live3 K n

theorem realTS3_mem_fwd (x : ℝ) :
    ∀ n i, (∀ j, i ≤ j → j ≤ i + n → Legal3 x j) → realTS3 x i ∈ fwd3 n := by
  intro n
  induction n with
  | zero => intro i _; exact List.mem_dedup.2 (real_mem3 x i)
  | succ n ih =>
    intro i h
    refine List.mem_dedup.2 (List.mem_flatMap.2 ⟨realTS3 x (i + 1), ih (i + 1) ?_, ?_⟩)
    · intro j hj1 hj2; exact h j (by omega) (by omega)
    · exact realTS3_step x i (h i le_rfl (by omega))

theorem mem_live3_window (K : ℕ) (x : ℝ) (lo hi : ℕ) (hL : ∀ j, lo ≤ j → j < hi → Legal3 x j) :
    ∀ n i, lo + n ≤ i → i + K + 1 ≤ hi → realTS3 x i ∈ live3 K n := by
  have hf : ∀ i, lo ≤ i → i + K + 1 ≤ hi → realTS3 x i ∈ fwd3 K := fun i hi1 hi2 =>
    realTS3_mem_fwd x K i fun j hj1 hj2 => hL j (by omega) (by omega)
  intro n
  induction n with
  | zero => intro i hi1 hi2; exact hf i (by omega) hi2
  | succ n ih =>
    intro i hi1 hi2
    refine List.mem_filter.2 ⟨hf i (by omega) hi2,
      List.any_eq_true.2 ⟨realTS3 x (i - 1), ?_, ?_⟩⟩
    · have := realTS3_step x (i - 1) (hL (i - 1) (by omega) (by omega))
      rwa [show i - 1 + 1 = i by omega] at this
    · exact decide_eq_true (ih (i - 1) (by omega) (by omega))

/-! ## The live list and the potential tables (`experiments/menu_upper/gen_five_cycle_tables.py`) -/

/-- The live states (forward `9` layers from the anchors, `3` backward-alive filters). -/
def liveL : List TS3 := [
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩,
  ⟨21, 27, 33, 1, 0, 0, 1, 1, 1⟩,
  ⟨32, 41, 50, 1, 1, 0, 0, 0, 0⟩,
  ⟨16, 20, 25, 0, 1, 1, 0, 1, 0⟩,
  ⟨8, 10, 12, 0, 0, 1, 0, 0, 1⟩,
  ⟨4, 5, 6, 0, 0, 0, 0, 0, 0⟩,
  ⟨2, 2, 3, 0, 0, 0, 0, 1, 0⟩,
  ⟨1, 1, 1, 0, 0, 0, 0, 0, 1⟩,
  ⟨22, 28, 34, 1, 0, 0, 0, 0, 0⟩,
  ⟨11, 14, 17, 0, 1, 0, 0, 0, 0⟩,
  ⟨7, 9, 11, 0, 0, 1, 0, 0, 0⟩,
  ⟨28, 36, 44, 1, 0, 1, 1, 1, 1⟩,
  ⟨39, 50, 61, 1, 1, 1, 0, 0, 0⟩,
  ⟨28, 36, 44, 1, 0, 1, 0, 0, 0⟩,
  ⟨27, 34, 42, 1, 0, 1, 0, 1, 0⟩,
  ⟨13, 17, 21, 0, 1, 0, 1, 0, 0⟩,
  ⟨34, 43, 53, 1, 1, 0, 0, 1, 0⟩,
  ⟨20, 26, 32, 0, 1, 1, 1, 0, 0⟩,
  ⟨25, 32, 39, 1, 0, 0, 0, 0, 0⟩,
  ⟨14, 18, 22, 0, 1, 0, 0, 0, 0⟩,
  ⟨41, 52, 64, 1, 1, 1, 0, 1, 0⟩,
  ⟨31, 40, 49, 1, 0, 1, 1, 0, 0⟩,
  ⟨5, 6, 8, 0, 0, 0, 0, 1, 0⟩,
  ⟨20, 25, 31, 0, 1, 1, 0, 1, 0⟩,
  ⟨30, 38, 47, 1, 0, 1, 0, 1, 0⟩,
  ⟨35, 45, 55, 1, 1, 0, 1, 1, 1⟩,
  ⟨31, 39, 48, 1, 0, 1, 0, 1, 0⟩,
  ⟨19, 24, 30, 0, 1, 1, 0, 1, 0⟩,
  ⟨10, 13, 16, 0, 0, 1, 0, 0, 0⟩,
  ⟨40, 51, 62, 1, 1, 1, 0, 0, 0⟩,
  ⟨26, 33, 41, 1, 0, 0, 0, 1, 0⟩,
  ⟨1, 1, 2, 0, 0, 0, 0, 1, 0⟩,
  ⟨17, 22, 27, 0, 1, 1, 0, 0, 0⟩,
  ⟨23, 29, 36, 1, 0, 0, 0, 1, 0⟩,
  ⟨6, 8, 10, 0, 0, 1, 1, 0, 0⟩,
  ⟨19, 24, 29, 0, 1, 1, 0, 0, 1⟩,
  ⟨38, 49, 60, 1, 1, 1, 1, 0, 0⟩,
  ⟨37, 47, 58, 1, 1, 0, 0, 1, 0⟩,
  ⟨2, 3, 4, 0, 0, 0, 1, 0, 0⟩,
  ⟨37, 47, 57, 1, 1, 0, 0, 0, 1⟩,
  ⟨9, 12, 15, 0, 0, 1, 1, 0, 0⟩,
  ⟨22, 28, 34, 1, 0, 0, 0, 0, 1⟩,
  ⟨34, 44, 54, 1, 1, 0, 1, 0, 0⟩,
  ⟨33, 42, 51, 1, 1, 0, 0, 0, 1⟩,
  ⟨3, 4, 5, 0, 0, 0, 0, 0, 0⟩,
  ⟨40, 51, 62, 1, 1, 1, 0, 0, 1⟩,
  ⟨13, 16, 20, 0, 1, 0, 0, 1, 0⟩,
  ⟨38, 48, 59, 1, 1, 1, 0, 1, 0⟩,
  ⟨9, 11, 14, 0, 0, 1, 0, 1, 0⟩,
  ⟨18, 23, 28, 0, 1, 1, 0, 0, 0⟩,
  ⟨15, 19, 23, 0, 1, 0, 0, 0, 1⟩,
  ⟨26, 33, 40, 1, 0, 0, 0, 0, 1⟩,
  ⟨29, 37, 45, 1, 0, 1, 0, 0, 0⟩,
  ⟨14, 18, 22, 0, 1, 0, 1, 1, 1⟩,
  ⟨36, 46, 56, 1, 1, 0, 0, 0, 0⟩]

/-- Potential: the number of components below (equal iff same component). -/
def phiL : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11, 10, 10, 10, 10, 12, 10, 12, 11, 10, 27,
  10, 27, 12, 10, 24, 12, 10, 26, 12, 10, 12, 20, 18, 23, 12, 27, 10, 25, 12, 10, 12, 21, 19, 27,
  17, 22, 15, 14, 12, 16, 12, 12, 13]

/-- Run budget: the number of cycles at or below. -/
def betaL : List ℕ := [1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 4, 3, 2, 2, 2, 2, 4, 2, 4, 3, 2, 5, 2, 5, 4, 2,
  4, 4, 2, 4, 4, 2, 4, 4, 4, 4, 4, 5, 2, 4, 4, 2, 4, 4, 4, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4]

/-- The in-cycle state one index deeper (identity off cycles). -/
def nxtL : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 41, 53, 19, 25, 15, 9, 14, 18, 20, 10, 11, 12, 23,
  28, 45, 32, 13, 26, 36, 17, 29, 40, 38, 42, 33, 34, 35, 16, 21, 22, 39, 27, 31, 30, 43, 44, 37,
  46, 47, 48, 49, 24, 51, 50, 52, 54]

/-- Cycle length (`1` off cycles). -/
def perL : List ℕ := [1, 1, 1, 1, 1, 1, 1, 1, 1, 13, 13, 2, 13, 13, 13, 13, 13, 13, 13, 2, 13, 4,
  13, 4, 13, 13, 1, 13, 13, 1, 13, 13, 13, 1, 1, 1, 13, 4, 13, 1, 13, 13, 13, 1, 1, 4, 1, 1, 1, 1,
  13, 1, 13, 13, 1]

/-- `1` on cycle states. -/
def cycL : List ℕ := [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0]

theorem live_sub : (live3 9 3).all (· ∈ liveL) = true ∧ liveL.length = 55 := by decide +kernel

theorem mem_liveL {s : TS3} (h : s ∈ live3 9 3) : s ∈ liveL := by
  have := List.all_eq_true.1 live_sub.1 s h
  simpa using this

/-! ## The certificate on indices -/

def z0 : TS3 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def st (u : ℕ) : TS3 := liveL.getD u z0
def phi (u : ℕ) : ℕ := phiL.getD u 0
def beta (u : ℕ) : ℕ := betaL.getD u 0
def nxt (u : ℕ) : ℕ := nxtL.getD u 0
def per (u : ℕ) : ℕ := perL.getD u 1
def cycB (u : ℕ) : Bool := cycL.getD u 0 == 1

/-- `v` is one index deeper than `u` along a legal step. -/
def edgeB (v u : ℕ) : Bool := decide (st u ∈ succsE3 (st v))

/-- **Potential certificate** (kernel): on every live edge `phi` does not increase deeper, an
equal step is the in-cycle step, and a non-run step out of a cycle drops the run budget; on cycle
states the budget is positive, the period is in `[1, 13]`, `nxt` stays on the cycle with the same
period, and `per` steps of `nxt` return. -/
def CertPotP (ph : List ℕ) : Bool :=
  (List.range 55).all fun u => (List.range 55).all fun v =>
    (!edgeB v u || (decide (ph.getD v 0 ≤ ph.getD u 0) &&
      (!(ph.getD v 0 == ph.getD u 0) || (cycB u && v == nxt u)) &&
      (!(cycB u && v != nxt u) || decide (beta v < beta u)))) &&
    (!decide (ph.getD v 0 ≤ ph.getD u 0) || decide (beta v ≤ beta u))

def CertPot : Bool := CertPotP phiL

def CertCyc : Bool :=
  (List.range 55).all fun u => decide (beta u ≤ 5) && decide (1 ≤ phi u) &&
    (!cycB u || (decide (1 ≤ beta u) && decide (1 ≤ per u) && decide (per u ≤ 13) &&
      decide (nxt u < 55) && cycB (nxt u) && per (nxt u) == per u && nxt^[per u] u == u))

theorem certPot : CertPot = true := by decide +kernel
theorem certCyc : CertCyc = true := by decide +kernel

/-- Teeth: a flat potential fails (an equal-potential edge off the cycles is not a run step). -/
theorem cert_teeth : CertPotP (phiL.map fun _ => 1) = false := by decide +kernel

theorem pot_edge {u v : ℕ} (hu : u < 55) (hv : v < 55) (e : edgeB v u = true) :
    phi v ≤ phi u ∧ (phi v = phi u → cycB u = true ∧ v = nxt u) ∧
      (cycB u = true → v ≠ nxt u → beta v < beta u) := by
  have h := List.all_eq_true.1 (List.all_eq_true.1 certPot u (List.mem_range.2 hu)) v
    (List.mem_range.2 hv)
  rw [e] at h
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, -⟩ := h
  refine ⟨by simpa [phi] using h1, fun hp => ?_, fun hc hn => ?_⟩
  · have : (phiL.getD v 0 == phiL.getD u 0) = true := by simpa [phi] using hp
    rw [this] at h2
    simpa using h2
  · have : (cycB u && v != nxt u) = true := by simp [hc, hn]
    rw [this] at h3
    simpa using h3

theorem beta_mono (u v : ℕ) (h : phi v ≤ phi u) : beta v ≤ beta u := by
  by_cases hu : u < 55
  · by_cases hv : v < 55
    · have c := List.all_eq_true.1 (List.all_eq_true.1 certPot u (List.mem_range.2 hu)) v
        (List.mem_range.2 hv)
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
        decide_eq_false_iff_not] at c
      rcases c.2 with c | c
      · exact absurd h c
      · exact c
    · have : beta v = 0 := by
        unfold beta; rw [List.getD_eq_default]; simp [betaL]; omega
      omega
  · have p0 : phi u = 0 := by unfold phi; rw [List.getD_eq_default]; simp [phiL]; omega
    by_cases hv : v < 55
    · have c := List.all_eq_true.1 certCyc v (List.mem_range.2 hv)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at c
      omega
    · have : beta v = 0 := by
        unfold beta; rw [List.getD_eq_default]; simp [betaL]; omega
      omega

theorem cyc_facts {u : ℕ} (hc : cycB u = true) :
    u < 55 ∧ 1 ≤ beta u ∧ 1 ≤ per u ∧ per u ≤ 13 ∧ cycB (nxt u) = true ∧
      per (nxt u) = per u ∧ nxt^[per u] u = u := by
  have hu : u < 55 := by
    by_contra h
    have : cycB u = false := by
      unfold cycB; rw [List.getD_eq_default]; · decide
      simp [cycL]; omega
    simp_all
  have c := List.all_eq_true.1 certCyc u (List.mem_range.2 hu)
  simp only [hc, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at c
  exact ⟨hu, c.2.1.1.1.1.1.1, c.2.1.1.1.1.1.2, c.2.1.1.1.1.2, c.2.1.1.2, c.2.1.2, c.2.2⟩

/-- The run relation: the in-cycle step one index deeper. -/
def runR (u v : ℕ) : Prop := cycB u = true ∧ v = nxt u

theorem returns {u : ℕ} (hc : cycB u = true) : Returns runR per u := by
  intro w w0 hw
  have it : ∀ m, m ≤ per u → w m = nxt^[m] u := by
    intro m
    induction m with
    | zero => intro _; simpa using w0
    | succ m ih =>
      intro hm
      rw [(hw m (by omega)).2, ih (by omega), Function.iterate_succ_apply']
  rw [it _ le_rfl]; exact (cyc_facts hc).2.2.2.2.2.2

/-! ## Window structure -/

private theorem toSeg {digits : ℕ → ℕ} {P G r N E : ℕ}
    (h : RunSegments digits P G r N E) : Segments digits P G r N E := by
  induction h with
  | short bound => exact .short bound
  | run gap hp hP periodic _ ih => exact .run gap hp hP periodic ih

/-- **Window structure for `{43, 55, 67}`**: no `11` in `43x, 55x, 67x` at starts in `[lo, hi)`
splits the digits of `x` on `[lo + 3, hi − 9)` into at most five periodic blocks of period `≤ 13`,
each after a gap of at most `55` digits. -/
theorem window_segments (x : ℝ) (lo hi : ℕ) (h : ∀ j, lo ≤ j → j < hi → Legal3 x j) :
    Segments (dig x) 13 55 5 (lo + 3) (hi - 9) := by
  classical
  have alive : ∀ i, lo + 3 ≤ i → i < hi - 9 → realTS3 x i ∈ liveL := fun i h1 h2 =>
    mem_liveL (mem_live3_window 9 x lo hi h 3 i h1 (by omega))
  let s : ℕ → ℕ := fun i => liveL.idxOf (realTS3 x i)
  have sK : ∀ i, lo + 3 ≤ i → i < hi - 9 → s i < 55 := fun i h1 h2 => by
    have := List.idxOf_lt_length_iff.2 (alive i h1 h2); simpa [live_sub.2] using this
  have sst : ∀ i, lo + 3 ≤ i → i < hi - 9 → st (s i) = realTS3 x i := fun i h1 h2 => by
    unfold st; rw [List.getD_eq_getElem _ _ (by simpa [live_sub.2] using sK i h1 h2)]
    exact List.getElem_idxOf (List.idxOf_lt_length_iff.2 (alive i h1 h2))
  have edge : ∀ i, lo + 3 ≤ i → i + 1 < hi - 9 → edgeB (s (i + 1)) (s i) = true := by
    intro i h1 h2
    unfold edgeB; rw [sst i h1 (by omega), sst (i + 1) (by omega) h2]
    exact decide_eq_true (realTS3_step x i (h i (by omega) (by omega)))
  have seg := segments_of_potential (K := 55) (P := 13) (N := lo + 3) (E := hi - 9) (d := dig x)
    (g := fun u => (st u).y0) (s := s) (Φ := phi) (β := beta) (run := runR)
    (cyc := fun u => cycB u = true) (per := per)
    sK
    (fun i h1 h2 => by rw [sst i h1 h2, dig_eq]; rfl)
    (fun i h1 h2 => (pot_edge (sK i h1 (by omega)) (sK (i + 1) (by omega) h2) (edge i h1 h2)).1)
    (fun i h1 h2 hp =>
      (pot_edge (sK i h1 (by omega)) (sK (i + 1) (by omega) h2) (edge i h1 h2)).2.1 hp)
    beta_mono
    (fun u v ⟨hc, hv⟩ => ⟨hc, by rw [hv]; exact (cyc_facts hc).2.2.2.2.1,
      by rw [hv]; exact (cyc_facts hc).2.2.2.2.2.1⟩)
    (fun i h1 h2 hc hn => (pot_edge (sK i h1 (by omega)) (sK (i + 1) (by omega) h2)
      (edge i h1 h2)).2.2 hc (fun e => hn ⟨hc, e⟩))
    (fun i _ _ hc => (cyc_facts hc).2.1)
    (fun i _ _ hc => ⟨(cyc_facts hc).2.2.1, (cyc_facts hc).2.2.2.1, returns hc⟩)
    5 (lo + 3) le_rfl (fun hlt => by
      have c := List.all_eq_true.1 certCyc (s (lo + 3)) (List.mem_range.2 (sK _ le_rfl hlt))
      simp only [Bool.and_eq_true, decide_eq_true_eq] at c
      exact c.1.1)
  exact toSeg seg

end NormalNumbers.SqrtTwoRoutes.FiveCycleSegments
