/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FiveThirdsHeight
import NormalNumbers.SqrtTwoRoutes.CarryStateAnchors

/-!
# Window structure for the menu `{1, 31, 33}`: at most four periodic blocks

Read `OneSevenNineHeight.lean` (the same design for `{1, 7, 9}`) and
`FourStageCompatibility.lean`.  Census in
`experiments/rigid_height/{bridge13133.py, gen_bridge13133.py}`, 2026-11-26 (the finite-graph
bridge for `{1, 31, 33}`).

The `(31, 33)` pair automaton of `RigidCert` with the extra ban "no `11` in `y`" has four live
cycles: zero, a period-`5` cycle (`10000` per lap), a second period-`5` cycle (`10100` per lap)
and `(10)^∞`, in that order from shallow to deep, with one single-state transient between each
consecutive pair.

* `stepE`, `succsE`: the filtered automaton, with the deterministic step.
* `startA`, `realPS_mem_startA`: the `99` anchored start states (`CarryStateAnchors`).
* `fwdA`, `liveA`, `layer_sizes`: forward layers and the live set (`99, 61, 42, 31, 24, 20, 19`
  states, then a `16`-state live set at `L = 3`).
* `rkE`, `phE`, `wordE`, `clsE`: ranks, `ℤ/5` phases on the two period-`5` ranks, and the class of
  an edge: for a period-`5` rank, the state has that rank, its bit is the word letter at its
  phase, and the phase advances by one along the edge whenever the deeper state has the same
  rank.  The rank gate lets the class hold on rank-changing edges too.
* `CertE`, `certE` (kernel): every live edge is rank-monotone and satisfies the class;
  `certE_teeth`: merging the two period-`5` ranks fails.
* `per_of_clsE`: a class held on `[c, t)` makes the digits periodic there (period `1`, `2` or
  `5`).
* `segments_of_mono_genP`: `FiveThirdsHeight.segments_of_mono_gen` with any period bound `P`.
* **`window_segments13133`**: no `11` in `x`, `31x`, `33x` at starts in `[lo, hi)` gives
  `Segments (dig x) 5 0 4 (lo + 3) (hi − 9)`.
* `zeroT`, `tenT`, `FactorOK` (kernel), `complete_of_path`, **`window_factor13133`**: the states of
  the same trimmed window are a factor of a complete live path `π` that starts at zero, takes
  only live edges and lies in the `(10)` cycle from a bounded index on, with `11` shallower
  padding states.  The condensation of the live set is a chain of seven components, so no stage
  can be skipped.  This does not identify a window with a literal zero-prefixed splice: the
  digits are the labels `y₀` of `π`, and the arithmetic bridge to the splice is separate.

**Weight.**  The structural half of a `{1, 31, 33}` height upper bound, unconditional on `β`:
every long legal window is at most four periodic blocks (periods `1`, `5`, `5`, `2`) with no
gaps.  It is not itself a height bound: turning blocks into a coefficient needs the joint
estimates (`FiveThirdsJoint.cut_of_segments` handles three blocks), and the `{1, 31, 33}` upper
`7` is `FourStageSeven.uniform_seven`, built on `window_factor13133`.
-/

namespace NormalNumbers.SqrtTwoRoutes.OneThirtyoneThirtythreeWindow

open NormalNumbers NormalNumbers.SqrtTwoRoutes TriplePin RigidRatio RigidCert FewCycleWindow
open DictionaryWindow PeriodicBlocks TwoFrequencyDivergence RecurrentComplexity RigidPairWindow
open RigidHeight FiveThirdsHeight

/-! ## The filtered automaton -/

/-- The deterministic step: reading the shallower bit `y₀` fixes both carries and both digits. -/
def stepE (t : PS) (y0 : ℕ) : PS :=
  ⟨(31 * y0 + t.ca) / 2, (33 * y0 + t.cb) / 2, y0, t.y0, t.y1, (31 * y0 + t.ca) % 2,
    (33 * y0 + t.cb) % 2⟩

/-- Successors of the `(31, 33)` pair automaton that also keep `y` free of `11`. -/
def succsE (t : PS) : List PS :=
  ([0, 1].map (stepE t)).filter fun s => s.da * t.da == 0 && s.db * t.db == 0 && s.y0 * s.y1 == 0

/-- The three `11` bans at index `j`. -/
def Legal13 (y : ℝ) (j : ℕ) : Prop := LegalP 31 33 y j ∧ dg y j * dg y (j + 1) = 0

theorem realPS_stepE (y : ℝ) (j : ℕ) (h : Legal13 y j) :
    realPS 31 33 y j ∈ succsE (realPS 31 33 y (j + 1)) := by
  obtain ⟨⟨hda, hdb⟩, hy⟩ := h
  obtain ⟨a0, a1⟩ := cm_bounds 31 (by norm_num) y j
  obtain ⟨b0, b1⟩ := cm_bounds 33 (by norm_num) y j
  obtain ⟨a0', _⟩ := cm_bounds 31 (by norm_num) y (j + 1)
  obtain ⟨b0', _⟩ := cm_bounds 33 (by norm_num) y (j + 1)
  have colA := col_m 31 y j
  have colB := col_m 33 y j
  have e1 := Int.toNat_of_nonneg a0; have e2 := Int.toNat_of_nonneg b0
  have e3 := Int.toNat_of_nonneg a0'; have e4 := Int.toNat_of_nonneg b0'
  have := dg_le y j; have := dg_le ((31 : ℕ) * y) j; have := dg_le ((33 : ℕ) * y) j
  have eq : realPS 31 33 y j = stepE (realPS 31 33 y (j + 1)) (dg y j) := by
    simp only [realPS, stepE, PS.mk.injEq, true_and]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  unfold succsE
  rw [List.mem_filter, eq]
  refine ⟨?_, ?_⟩
  · have hd : dg y j = 0 ∨ dg y j = 1 := by omega
    rcases hd with h0 | h0 <;> rw [h0] <;> simp
  · rw [← eq]
    simp only [realPS, Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨by simpa [mul_comm] using hda, by simpa [mul_comm] using hdb⟩, hy⟩

/-! ## Start set, layers and the live set -/

/-- The `99` anchored start states (`CarryStateAnchors`): the distinct anchors with no
`11` at the top of `y`. -/
def startA : List PS := CarryStateAnchors.starts.dedup.filter fun s => s.y0 * s.y1 == 0

theorem realPS_mem_startA (y : ℝ) (i : ℕ) (h : Legal13 y i) : realPS 31 33 y i ∈ startA := by
  refine List.mem_filter.2 ⟨List.mem_dedup.2 (CarryStateAnchors.real_mem y i), ?_⟩
  simpa [realPS] using h.2

def fwdA : ℕ → List PS
  | 0 => startA
  | n + 1 => ((fwdA n).flatMap succsE).dedup

def liveA (K : ℕ) : ℕ → List PS
  | 0 => fwdA K
  | n + 1 => (fwdA K).filter fun s => (succsE s).any fun t => t ∈ liveA K n

theorem layer_sizes : (List.range 7).map (fun n => (fwdA n).length) = [99, 61, 42, 31, 24, 20, 19]
    ∧ (liveA 6 3).length = 16 := by decide +kernel

theorem realPS_mem_fwdA (y : ℝ) :
    ∀ n i, (∀ j, i ≤ j → j ≤ i + n → Legal13 y j) → realPS 31 33 y i ∈ fwdA n := by
  intro n
  induction n with
  | zero => intro i h; exact realPS_mem_startA y i (h i le_rfl (by omega))
  | succ n ih =>
    intro i h
    refine List.mem_dedup.2 (List.mem_flatMap.2 ⟨realPS 31 33 y (i + 1), ih (i + 1) ?_, ?_⟩)
    · intro j hj1 hj2; exact h j (by omega) (by omega)
    · exact realPS_stepE y i (h i le_rfl (by omega))

theorem mem_liveA_window (K : ℕ) (y : ℝ) (lo hi : ℕ) (hL : ∀ j, lo ≤ j → j < hi → Legal13 y j) :
    ∀ n i, lo + n ≤ i → i + K + 1 ≤ hi → realPS 31 33 y i ∈ liveA K n := by
  have hf : ∀ i, lo ≤ i → i + K + 1 ≤ hi → realPS 31 33 y i ∈ fwdA K := fun i hi1 hi2 =>
    realPS_mem_fwdA y K i fun j hj1 hj2 => hL j (by omega) (by omega)
  intro n
  induction n with
  | zero => intro i hi1 hi2; exact hf i (by omega) hi2
  | succ n ih =>
    intro i hi1 hi2
    refine List.mem_filter.2 ⟨hf i (by omega) hi2,
      List.any_eq_true.2 ⟨realPS 31 33 y (i - 1), ?_, ?_⟩⟩
    · have := realPS_stepE y (i - 1) (hL (i - 1) (by omega) (by omega))
      rwa [show i - 1 + 1 = i by omega] at this
    · exact decide_eq_true (ih (i - 1) (by omega) (by omega))

/-! ## Ranks, phases and classes -/

/-- Ranks on the live set: `3` zero and its transient, `2` the `10000` cycle and its transient,
`1` the `10100` cycle and its transient; absent states (the `(10)` cycle) have rank `0`. -/
def rkE : List (PS × ℕ) := [
  (⟨0, 0, 0, 0, 0, 0, 0⟩, 3), (⟨0, 0, 0, 0, 0, 1, 1⟩, 3), (⟨1, 1, 0, 0, 0, 0, 0⟩, 2),
  (⟨2, 2, 0, 0, 0, 0, 0⟩, 2), (⟨2, 2, 0, 0, 0, 1, 1⟩, 2), (⟨4, 4, 0, 0, 1, 0, 0⟩, 2),
  (⟨5, 5, 0, 0, 1, 0, 0⟩, 1), (⟨5, 5, 0, 0, 1, 0, 1⟩, 1), (⟨8, 8, 0, 1, 0, 0, 1⟩, 2),
  (⟨9, 9, 0, 1, 0, 0, 1⟩, 1), (⟨10, 10, 0, 1, 0, 0, 1⟩, 1), (⟨16, 17, 1, 0, 0, 0, 0⟩, 2),
  (⟨18, 19, 1, 0, 0, 0, 0⟩, 1), (⟨20, 21, 1, 0, 1, 0, 0⟩, 1)]

/-- Phases in `ℤ/5` on the two period-`5` ranks; one index deeper adds one. -/
def phE : List (PS × ℕ) := [
  (⟨1, 1, 0, 0, 0, 0, 0⟩, 4), (⟨2, 2, 0, 0, 0, 0, 0⟩, 0), (⟨2, 2, 0, 0, 0, 1, 1⟩, 0),
  (⟨4, 4, 0, 0, 1, 0, 0⟩, 1), (⟨5, 5, 0, 0, 1, 0, 0⟩, 4), (⟨5, 5, 0, 0, 1, 0, 1⟩, 4),
  (⟨8, 8, 0, 1, 0, 0, 1⟩, 2), (⟨9, 9, 0, 1, 0, 0, 1⟩, 2), (⟨10, 10, 0, 1, 0, 0, 1⟩, 0),
  (⟨16, 17, 1, 0, 0, 0, 0⟩, 3), (⟨18, 19, 1, 0, 0, 0, 0⟩, 3), (⟨20, 21, 1, 0, 1, 0, 0⟩, 1)]

def phaseE (s : PS) : ℕ := ((phE.find? fun p => p.1 == s).map (·.2)).getD 0

/-- Output bit by rank and phase. -/
def wordE : ℕ → ℕ → ℕ
  | 1, p => [0, 1, 0, 1, 0].getD p 0
  | _, p => [0, 0, 0, 1, 0].getD p 0

/-- The class of an edge from the deeper state `t` to the shallower state `s`, by rank. -/
def clsE : ℕ → PS → PS → Bool
  | 0, s, _ => s.y0 == s.y2
  | 3, s, _ => s.y0 == s.y1
  | k, s, t => rankP rkE s == k && s.y0 == wordE k (phaseE s) &&
      (rankP rkE t != k || phaseE t == (phaseE s + 1) % 5)

def perE : ℕ → ℕ
  | 0 => 2
  | 3 => 1
  | _ => 5

theorem perE_pos (k : ℕ) : 1 ≤ perE k ∧ perE k ≤ 5 := by
  unfold perE; split <;> omega

theorem phase_lt (s : PS) : phaseE s < 5 := by
  unfold phaseE
  cases h : phE.find? (fun p => p.1 == s) with
  | none => simp
  | some p =>
    have hp := List.mem_of_find?_eq_some h
    simp only [Option.map_some, Option.getD_some]
    have hall : ∀ q ∈ phE, q.2 < 5 := by decide
    exact hall p hp

theorem rank_lt (s : PS) : rankP rkE s < 4 := by
  unfold rankP
  cases h : rkE.find? (fun p => p.1 == s) with
  | none => simp
  | some p =>
    have hp := List.mem_of_find?_eq_some h
    simp only [Option.map_some, Option.getD_some]
    have hall : ∀ q ∈ rkE, q.2 < 4 := by decide
    exact hall p hp

/-- A period-`5` class held on `[c, t)` makes the digits `5`-periodic there. -/
theorem per_five (y : ℝ) (k c t : ℕ)
    (h : ∀ j, c ≤ j → j < t → rankP rkE (realPS 31 33 y j) = k ∧
      (realPS 31 33 y j).y0 = wordE k (phaseE (realPS 31 33 y j)) ∧
      (rankP rkE (realPS 31 33 y (j + 1)) ≠ k ∨
        phaseE (realPS 31 33 y (j + 1)) = (phaseE (realPS 31 33 y j) + 1) % 5)) :
    PerSeq (dig y) 5 c t := by
  intro j hj1 hj2
  have adv : ∀ i, i < 5 → phaseE (realPS 31 33 y (j + i + 1)) =
      (phaseE (realPS 31 33 y (j + i)) + 1) % 5 := by
    intro i hi
    rcases (h (j + i) (by omega) (by omega)).2.2 with hne | hph
    · exact absurd (h (j + i + 1) (by omega) (by omega)).1 hne
    · exact hph
  have p0 := adv 0 (by norm_num); have p1 := adv 1 (by norm_num); have p2 := adv 2 (by norm_num)
  have p3 := adv 3 (by norm_num); have p4 := adv 4 (by norm_num)
  have l0 := phase_lt (realPS 31 33 y j)
  simp only [Nat.add_zero] at p0
  rw [show j + 1 + 1 = j + 2 by ring] at p1
  rw [show j + 2 + 1 = j + 3 by ring] at p2
  rw [show j + 3 + 1 = j + 4 by ring] at p3
  rw [show j + 4 + 1 = j + 5 by ring] at p4
  have same : phaseE (realPS 31 33 y (j + 5)) = phaseE (realPS 31 33 y j) := by omega
  have w0 := (h j hj1 (by omega)).2.1
  have w5 := (h (j + 5) (by omega) (by omega)).2.1
  have r0 := (h j hj1 (by omega)).1
  have r5 := (h (j + 5) (by omega) (by omega)).1
  have e0 : (realPS 31 33 y j).y0 = dg y j := rfl
  have e5 : (realPS 31 33 y (j + 5)).y0 = dg y (j + 5) := rfl
  rw [dig_eq, dig_eq, ← e0, ← e5, w0, w5, same]

theorem per_of_clsE (y : ℝ) (k c t : ℕ)
    (h : ∀ j, c ≤ j → j < t → clsE k (realPS 31 33 y j) (realPS 31 33 y (j + 1)) = true) :
    PerSeq (dig y) (perE k) c t := by
  have five : (k ≠ 0 ∧ k ≠ 3) → PerSeq (dig y) 5 c t := by
    intro hk
    refine per_five y k c t fun j hj1 hj2 => ?_
    have w := h j hj1 hj2
    have e : clsE k (realPS 31 33 y j) (realPS 31 33 y (j + 1)) =
        (rankP rkE (realPS 31 33 y j) == k &&
          (realPS 31 33 y j).y0 == wordE k (phaseE (realPS 31 33 y j)) &&
          (rankP rkE (realPS 31 33 y (j + 1)) != k ||
            phaseE (realPS 31 33 y (j + 1)) == (phaseE (realPS 31 33 y j) + 1) % 5)) := by
      unfold clsE; split <;> simp_all
    rw [e] at w
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at w
    exact ⟨w.1.1, w.1.2, w.2⟩
  intro j hj1 hj2
  rw [dig_eq, dig_eq]
  have := dg_le y j; have := dg_le y (j+1); have := dg_le y (j+2)
  rcases k with _ | _ | _ | _ | k
  · have w := h j hj1 (by simp only [perE] at hj2; omega)
    simp only [clsE, realPS, beq_iff_eq] at w
    simp only [perE]; exact w
  · have := five ⟨by omega, by omega⟩ j hj1 (by simpa [perE] using hj2)
    simpa [perE, dig_eq] using this
  · have := five ⟨by omega, by omega⟩ j hj1 (by simpa [perE] using hj2)
    simpa [perE, dig_eq] using this
  · have w := h j hj1 (by simp only [perE] at hj2; omega)
    simp only [clsE, realPS, beq_iff_eq] at w
    simp only [perE]; exact w
  · have := five ⟨by omega, by omega⟩ j hj1 (by simpa [perE] using hj2)
    simpa [perE, dig_eq] using this

/-! ## The certificate -/

/-- **Rank certificate**: every live edge is rank-monotone and satisfies the class. -/
def CertE (rk : List (PS × ℕ)) : Bool :=
  (liveA 6 3).all fun s => (liveA 6 3).all fun t =>
    !(s ∈ succsE t) || (decide (rankP rk t ≤ rankP rk s) && clsE (rankP rk s) s t)

theorem certE : CertE rkE = true := by decide +kernel

/-- Teeth: merging the `10100` cycle into the `10000` rank fails. -/
theorem certE_teeth : CertE (rkE.map fun p => (p.1, if p.2 = 1 then 2 else p.2)) = false := by
  decide +kernel

theorem certE_edge {s t : PS} (hs : s ∈ liveA 6 3) (ht : t ∈ liveA 6 3) (hst : s ∈ succsE t) :
    rankP rkE t ≤ rankP rkE s ∧ clsE (rankP rkE s) s t = true := by
  have hc := certE
  unfold CertE at hc
  have h1 := (List.all_eq_true.1 hc) s hs
  have h2 := (List.all_eq_true.1 h1) t ht
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, decide_eq_true_eq] at h2
  rcases h2 with h | h
  · simp_all
  · exact h

/-! ## Window structure -/

/-- `FiveThirdsHeight.segments_of_mono_gen` with any period bound `P`. -/
theorem segments_of_mono_genP (D : ℕ → ℕ) (W : ℕ → ℕ → Prop) (pr : ℕ → ℕ) (P : ℕ)
    (hpr : ∀ k, 1 ≤ pr k ∧ pr k ≤ P)
    (hper : ∀ k c t, (∀ j, c ≤ j → j < t → W k j) → PerSeq D (pr k) c t)
    (f g : ℕ → ℕ) (s0 e : ℕ)
    (mono : ∀ j, s0 ≤ j → j + 1 < e → f (j+1) ≤ f j)
    (same : ∀ j, s0 ≤ j → j + 1 < e → f (j+1) = f j → g (j+1) = g j)
    (win : ∀ j, s0 ≤ j → j < e → W (g j) j) :
    ∀ R s, s0 ≤ s → (∀ j, s ≤ j → j < e → f j < R) → Segments D P 0 R s e := by
  intro R
  induction R with
  | zero =>
    intro s _ hR
    refine Segments.short (by_contra fun hlt => ?_)
    exact absurd (hR s le_rfl (by omega)) (by omega)
  | succ R ih =>
    intro s hs0 hR
    by_cases hse : e ≤ s
    · exact Segments.short (by omega)
    have hex : ∃ k, s + k = e ∨ f (s + k) < f s := ⟨e - s, Or.inl (by omega)⟩
    classical
    let k := Nat.find hex
    have hk := Nat.find_spec hex
    have hmin : ∀ k' < k, ¬(s + k' = e ∨ f (s + k') < f s) := fun k' hk' => Nat.find_min hex hk'
    have hke : s + k ≤ e := by
      by_contra hc
      exact hmin (e - s) (by omega) (Or.inl (by omega))
    have const : ∀ j, s ≤ j → j < s + k → f j = f s := by
      intro j hj1 hj2
      have down : ∀ i, i ≤ j - s → f (s + i) ≤ f s := by
        intro i
        induction i with
        | zero => intro _; simp
        | succ i ihi =>
          intro hi
          exact (mono (s + i) (by omega) (by omega)).trans (ihi (by omega))
      have le := down (j - s) le_rfl
      rw [show s + (j - s) = j by omega] at le
      have nlt := hmin (j - s) (by omega)
      rw [show s + (j - s) = j by omega] at nlt
      push Not at nlt
      exact le_antisymm le nlt.2
    have hk0 : 0 < k := by
      by_contra h0
      have k0 : k = 0 := by omega
      have hk' : s + k = e ∨ f (s + k) < f s := hk
      rw [k0] at hk'
      simp only [Nat.add_zero, lt_self_iff_false, or_false] at hk'
      omega
    have rest : Segments D P 0 R (s + k) e := by
      apply ih (s + k) (by omega)
      intro j hj1 hj2
      have hlt : f (s + k) < f s := by
        rcases hk with h | h
        · omega
        · exact h
      have down : ∀ i, i ≤ j - (s + k) → f (s + k + i) ≤ f (s + k) := by
        intro i
        induction i with
        | zero => intro _; simp
        | succ i ihi =>
          intro hi
          exact (mono (s + k + i) (by omega) (by omega)).trans (ihi (by omega))
      have le := down (j - (s + k)) le_rfl
      rw [show s + k + (j - (s + k)) = j by omega] at le
      have := hR s le_rfl (by omega)
      omega
    have gconst : ∀ i, s + i < s + k → g (s + i) = g s := by
      intro i
      induction i with
      | zero => intro _; rfl
      | succ i ihi =>
        intro hi
        rw [← ihi (by omega)]
        exact same (s + i) (by omega) (by omega)
          ((const (s + i + 1) (by omega) (by omega)).trans
            (const (s + i) (by omega) (by omega)).symm)
    exact Segments.run (c := s) (t := s + k) (p := pr (g s)) (by omega)
      (hpr _).1 (hpr _).2
      (hper _ s (s + k) fun j hj1 hj2 => by
        obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj1
        have := win (s + i) (by omega) (by omega)
        rwa [gconst i hj2] at this)
      rest

/-- **Window structure for `{1, 31, 33}`**: at most four periodic blocks. -/
theorem window_segments13133 (y : ℝ) (lo hi : ℕ) (h : ∀ j, lo ≤ j → j < hi → Legal13 y j) :
    Segments (dig y) 5 0 4 (lo + 3) (hi - 9) := by
  have alive : ∀ i, lo + 3 ≤ i → i + 7 ≤ hi → realPS 31 33 y i ∈ liveA 6 3 :=
    fun i hi1 hi2 => mem_liveA_window 6 y lo hi h 3 i hi1 hi2
  have edge (j : ℕ) (hj0 : lo + 3 ≤ j) (hj : j < hi - 9) := certE_edge
    (alive j hj0 (by omega)) (alive (j+1) (by omega) (by omega))
    (realPS_stepE y j (h j (by omega) (by omega)))
  exact segments_of_mono_genP (dig y)
    (fun k j => clsE k (realPS 31 33 y j) (realPS 31 33 y (j + 1)) = true) perE 5 perE_pos
    (per_of_clsE y) (fun j => rankP rkE (realPS 31 33 y j))
    (fun j => rankP rkE (realPS 31 33 y j)) (lo + 3) (hi - 9)
    (fun j hj0 hj => (edge j hj0 (by omega)).1) (fun _ _ _ e => e)
    (fun j hj0 hj => (edge j hj0 hj).2)
    4 (lo + 3) le_rfl (fun j _ _ => rank_lt _)

/-! ## Every window is a factor of a complete path -/

/-- A shallower live step toward zero, for each live state. -/
def zeroT : List (PS × PS) := [
  (⟨0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0⟩),
  (⟨0, 0, 0, 0, 0, 1, 1⟩, ⟨0, 0, 0, 0, 0, 0, 0⟩),
  (⟨1, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 1⟩),
  (⟨2, 2, 0, 0, 0, 0, 0⟩, ⟨1, 1, 0, 0, 0, 0, 0⟩),
  (⟨2, 2, 0, 0, 0, 1, 1⟩, ⟨1, 1, 0, 0, 0, 0, 0⟩),
  (⟨4, 4, 0, 0, 1, 0, 0⟩, ⟨2, 2, 0, 0, 0, 0, 0⟩),
  (⟨5, 5, 0, 0, 1, 0, 0⟩, ⟨2, 2, 0, 0, 0, 1, 1⟩),
  (⟨5, 5, 0, 0, 1, 0, 1⟩, ⟨18, 19, 1, 0, 0, 0, 0⟩),
  (⟨8, 8, 0, 1, 0, 0, 1⟩, ⟨4, 4, 0, 0, 1, 0, 0⟩),
  (⟨9, 9, 0, 1, 0, 0, 1⟩, ⟨20, 21, 1, 0, 1, 0, 0⟩),
  (⟨10, 10, 0, 1, 0, 0, 1⟩, ⟨5, 5, 0, 0, 1, 0, 0⟩),
  (⟨10, 11, 0, 1, 0, 0, 0⟩, ⟨5, 5, 0, 0, 1, 0, 1⟩),
  (⟨16, 17, 1, 0, 0, 0, 0⟩, ⟨8, 8, 0, 1, 0, 0, 1⟩),
  (⟨18, 19, 1, 0, 0, 0, 0⟩, ⟨9, 9, 0, 1, 0, 0, 1⟩),
  (⟨20, 21, 1, 0, 1, 0, 0⟩, ⟨10, 10, 0, 1, 0, 0, 1⟩),
  (⟨20, 22, 1, 0, 1, 1, 0⟩, ⟨10, 11, 0, 1, 0, 0, 0⟩)]

/-- A deeper live step toward (and then around) the `(10)` cycle. -/
def tenT : List (PS × PS) := [
  (⟨0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 1⟩),
  (⟨0, 0, 0, 0, 0, 1, 1⟩, ⟨1, 1, 0, 0, 0, 0, 0⟩),
  (⟨1, 1, 0, 0, 0, 0, 0⟩, ⟨2, 2, 0, 0, 0, 1, 1⟩),
  (⟨2, 2, 0, 0, 0, 0, 0⟩, ⟨4, 4, 0, 0, 1, 0, 0⟩),
  (⟨2, 2, 0, 0, 0, 1, 1⟩, ⟨5, 5, 0, 0, 1, 0, 0⟩),
  (⟨4, 4, 0, 0, 1, 0, 0⟩, ⟨8, 8, 0, 1, 0, 0, 1⟩),
  (⟨5, 5, 0, 0, 1, 0, 0⟩, ⟨10, 10, 0, 1, 0, 0, 1⟩),
  (⟨5, 5, 0, 0, 1, 0, 1⟩, ⟨10, 11, 0, 1, 0, 0, 0⟩),
  (⟨8, 8, 0, 1, 0, 0, 1⟩, ⟨16, 17, 1, 0, 0, 0, 0⟩),
  (⟨9, 9, 0, 1, 0, 0, 1⟩, ⟨18, 19, 1, 0, 0, 0, 0⟩),
  (⟨10, 10, 0, 1, 0, 0, 1⟩, ⟨20, 21, 1, 0, 1, 0, 0⟩),
  (⟨10, 11, 0, 1, 0, 0, 0⟩, ⟨20, 22, 1, 0, 1, 1, 0⟩),
  (⟨16, 17, 1, 0, 0, 0, 0⟩, ⟨1, 1, 0, 0, 0, 0, 0⟩),
  (⟨18, 19, 1, 0, 0, 0, 0⟩, ⟨5, 5, 0, 0, 1, 0, 1⟩),
  (⟨20, 21, 1, 0, 1, 0, 0⟩, ⟨9, 9, 0, 1, 0, 0, 1⟩),
  (⟨20, 22, 1, 0, 1, 1, 0⟩, ⟨10, 11, 0, 1, 0, 0, 0⟩)]

/-- The `(10)` cycle. -/
def tenC : List PS := [⟨20, 22, 1, 0, 1, 1, 0⟩, ⟨10, 11, 0, 1, 0, 0, 0⟩]

def look (tbl : List (PS × PS)) (s : PS) : PS := ((tbl.find? fun p => p.1 == s).map (·.2)).getD s

def toZero : PS → PS := look zeroT
def toTen : PS → PS := look tenT
def zeroS : PS := ⟨0, 0, 0, 0, 0, 0, 0⟩

/-- The extension tables are live steps, reach zero in `11` shallower steps and the `(10)` cycle
in `12` deeper steps. -/
def FactorOK : Bool :=
  (liveA 6 3).all (fun s => (toZero s ∈ liveA 6 3) && (toZero s ∈ succsE s) &&
    (toTen s ∈ liveA 6 3) && (s ∈ succsE (toTen s)) && (toZero^[11] s == zeroS) &&
    (toTen^[12] s ∈ tenC)) && tenC.all (fun s => toTen s ∈ tenC)

theorem factorOK : FactorOK = true := by decide +kernel

theorem factor_facts :
    (∀ s ∈ liveA 6 3, toZero s ∈ liveA 6 3 ∧ toZero s ∈ succsE s ∧ toTen s ∈ liveA 6 3 ∧
      s ∈ succsE (toTen s) ∧ toZero^[11] s = zeroS ∧ toTen^[12] s ∈ tenC) ∧
    (∀ s ∈ tenC, toTen s ∈ tenC) := by
  have h := factorOK
  unfold FactorOK at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  refine ⟨fun s hs => ?_, h.2⟩
  obtain ⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩ := h.1 s hs
  exact ⟨a1, a2, a3, a4, a5, a6⟩

theorem iter_live_zero (k : ℕ) {s : PS} (hs : s ∈ liveA 6 3) : toZero^[k] s ∈ liveA 6 3 := by
  induction k with
  | zero => exact hs
  | succ k ih => rw [Function.iterate_succ_apply']; exact (factor_facts.1 _ ih).1

theorem iter_live_ten (k : ℕ) {s : PS} (hs : s ∈ liveA 6 3) : toTen^[k] s ∈ liveA 6 3 := by
  induction k with
  | zero => exact hs
  | succ k ih => rw [Function.iterate_succ_apply']; exact (factor_facts.1 _ ih).2.2.1

theorem iter_ten_cycle (k : ℕ) {s : PS} (hs : s ∈ liveA 6 3) (hk : 12 ≤ k) :
    toTen^[k] s ∈ tenC := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction m with
  | zero => exact (factor_facts.1 s hs).2.2.2.2.2
  | succ m ih =>
    rw [show 12 + (m + 1) = (12 + m) + 1 by ring, Function.iterate_succ_apply']
    exact factor_facts.2 _ (ih (by omega))

/-- **Factor completion**: a live path on `[a, a + n)` is a factor of a complete live path, which
starts at zero (index `0`, shallowest), takes only live edges, and lies in the `(10)` cycle from
index `n + 22` on; the window sits at offset `11`. -/
theorem complete_of_path (w : ℕ → PS) (a n : ℕ) (hn : 0 < n)
    (hl : ∀ j, a ≤ j → j < a + n → w j ∈ liveA 6 3)
    (he : ∀ j, a ≤ j → j + 1 < a + n → w j ∈ succsE (w (j + 1))) :
    ∃ π : ℕ → PS, (∀ i, π i ∈ liveA 6 3) ∧ (∀ i, π i ∈ succsE (π (i + 1))) ∧ π 0 = zeroS ∧
      (∀ i, n + 22 ≤ i → π i ∈ tenC) ∧ ∀ j, a ≤ j → j < a + n → w j = π (j - a + 11) := by
  have w0 := hl a le_rfl (by omega)
  have wl := hl (a + n - 1) (by omega) (by omega)
  let π : ℕ → PS := fun i =>
    if i < 11 then toZero^[11 - i] (w a)
    else if i < 11 + n then w (a + (i - 11))
    else toTen^[i - (11 + n) + 1] (w (a + n - 1))
  have live : ∀ i, π i ∈ liveA 6 3 := by
    intro i
    simp only [π]
    split_ifs with h1 h2
    · exact iter_live_zero _ w0
    · exact hl _ (by omega) (by omega)
    · exact iter_live_ten _ wl
  refine ⟨π, live, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases h1 : i + 1 < 11
    · simp only [π, if_pos (show i < 11 by omega), if_pos h1]
      rw [show 11 - i = (11 - (i + 1)) + 1 by omega, Function.iterate_succ_apply']
      exact (factor_facts.1 _ (iter_live_zero _ w0)).2.1
    by_cases h2 : i + 1 = 11
    · simp only [π, if_pos (show i < 11 by omega), if_neg h1,
        if_pos (show i + 1 < 11 + n by omega)]
      rw [show 11 - i = 1 by omega, Function.iterate_one, show a + (i + 1 - 11) = a by omega]
      exact (factor_facts.1 _ w0).2.1
    by_cases h3 : i + 1 < 11 + n
    · simp only [π, if_neg (show ¬ i < 11 by omega), if_pos (show i < 11 + n by omega), if_neg h1,
        if_pos h3]
      rw [show a + (i + 1 - 11) = a + (i - 11) + 1 by omega]
      exact he _ (by omega) (by omega)
    by_cases h4 : i + 1 = 11 + n
    · simp only [π, if_neg (show ¬ i < 11 by omega), if_pos (show i < 11 + n by omega), if_neg h1,
        if_neg h3]
      rw [show i + 1 - (11 + n) + 1 = 1 by omega, Function.iterate_one,
        show a + (i - 11) = a + n - 1 by omega]
      exact (factor_facts.1 _ wl).2.2.2.1
    · simp only [π, if_neg (show ¬ i < 11 by omega), if_neg (show ¬ i < 11 + n by omega),
        if_neg h1, if_neg h3]
      rw [show i + 1 - (11 + n) + 1 = (i - (11 + n) + 1) + 1 by omega, Function.iterate_succ_apply']
      exact (factor_facts.1 _ (iter_live_ten _ wl)).2.2.2.1
  · simp only [π, if_pos (show 0 < 11 by norm_num)]
    exact (factor_facts.1 _ w0).2.2.2.2.1
  · intro i hi
    simp only [π, if_neg (show ¬ i < 11 by omega), if_neg (show ¬ i < 11 + n by omega)]
    exact iter_ten_cycle _ wl (by omega)
  · intro j hj1 hj2
    simp only [π, if_neg (show ¬ j - a + 11 < 11 by omega),
      if_pos (show j - a + 11 < 11 + n by omega), show a + (j - a + 11 - 11) = j by omega]

/-- **Window factor for `{1, 31, 33}`**: the states of a legal window are a factor of a complete
live path from zero to the `(10)` cycle, with `11` shallower and at most `11` deeper padding
states.  The window's digits are the labels `y₀` of those states. -/
theorem window_factor13133 (y : ℝ) (lo hi : ℕ) (hw : lo + 3 < hi - 9)
    (h : ∀ j, lo ≤ j → j < hi → Legal13 y j) :
    ∃ π : ℕ → PS, (∀ i, π i ∈ liveA 6 3) ∧ (∀ i, π i ∈ succsE (π (i + 1))) ∧ π 0 = zeroS ∧
      (∀ i, (hi - 9 - (lo + 3)) + 22 ≤ i → π i ∈ tenC) ∧
      ∀ j, lo + 3 ≤ j → j < hi - 9 → realPS 31 33 y j = π (j - (lo + 3) + 11) := by
  have alive : ∀ i, lo + 3 ≤ i → i + 7 ≤ hi → realPS 31 33 y i ∈ liveA 6 3 :=
    fun i hi1 hi2 => mem_liveA_window 6 y lo hi h 3 i hi1 hi2
  obtain ⟨π, h1, h2, h3, h4, h5⟩ := complete_of_path (fun j => realPS 31 33 y j) (lo + 3)
    (hi - 9 - (lo + 3)) (by omega) (fun j hj1 hj2 => alive j hj1 (by omega))
    (fun j hj1 hj2 => realPS_stepE y j (h j (by omega) (by omega)))
  exact ⟨π, h1, h2, h3, h4, fun j hj1 hj2 => h5 j hj1 (by omega)⟩

end NormalNumbers.SqrtTwoRoutes.OneThirtyoneThirtythreeWindow
