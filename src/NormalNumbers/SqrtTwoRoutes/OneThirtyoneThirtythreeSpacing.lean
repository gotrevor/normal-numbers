/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.OneThirtyoneThirtythreeWindow

/-!
# Crossing spacings on the `{1, 31, 33}` live graph

Read `../../../MAZE.md` and `OneThirtyoneThirtythreeWindow.lean`.

A complete live path `π` (`OneThirtyoneThirtythreeWindow.complete_of_path`: index `0` is zero,
`π i ∈ succsE (π (i + 1))`) passes three crossing edges, where the periodic-tail
certificate is nonzero: `X₁` from zero to `(0,0,0,0,0,1,1)`, `X₂` from `(1,1,0,0,0,0,0)` to
`(2,2,0,0,0,1,1)`, `X₃` from `(18,19,1,0,0,0,0)` to `(5,5,0,0,1,0,1)` (shallow end first).

* `stE`, `ckE`, `crossE`: a stage on the `16` live states (number of crossings passed) and a
  `ℤ/5` clock on stages `1` and `2`.
* `SpacingCert`, `spacingCert` (kernel): every live edge either is a crossing and raises the stage
  by one, or keeps the stage and (on stages `1`, `2`) advances the clock by one;
  `spacingCert_teeth`: moving the clock of `(1,1,0,0,0,0,0)` breaks it.
* `drift`: along a live path the stage never drops, and while it holds at `1` or `2` the clock
  counts indices mod `5`.
* `cross_unique`: each crossing edge occurs at most once on a live path.
* **`spacing12`**: crossings `X₁` at `j₁` and `X₂` at `j₂` give `j₂ = j₁ + 2 + 5a`.
* **`spacing23`**: crossings `X₂` at `j₂` and `X₃` at `j₃` give `j₃ = j₂ + 6 + 5b`.
* `min12`, `min23` (kernel): live edge chains attaining `a = 0` and `b = 0`.

**Weight.**  The two spacing lemmas for the completed-number formula
`2^(-j₁)/124 + 2^(-j₂)/124 + 2^(-j₃)/372`.  Purely combinatorial: they fix the residues of the
transition times mod `5` and their minimum gaps.  The upper `7`
(`FourStageSeven.uniform_seven`) needs only the minimum gaps, which
`FourStageWindowSplice.spacing` proves independently; the mod-`5` residues are a refinement.
-/

namespace NormalNumbers.SqrtTwoRoutes.OneThirtyoneThirtythreeSpacing

open NormalNumbers NormalNumbers.SqrtTwoRoutes RigidCert OneThirtyoneThirtythreeWindow

def x1s : PS := zeroS
def x1t : PS := ⟨0, 0, 0, 0, 0, 1, 1⟩
def x2s : PS := ⟨1, 1, 0, 0, 0, 0, 0⟩
def x2t : PS := ⟨2, 2, 0, 0, 0, 1, 1⟩
def x3s : PS := ⟨18, 19, 1, 0, 0, 0, 0⟩
def x3t : PS := ⟨5, 5, 0, 0, 1, 0, 1⟩

/-- Stages: crossings passed (zero has stage `0`, absent states too). -/
def stE : List (PS × ℕ) := [
  (⟨0, 0, 0, 0, 0, 1, 1⟩, 1), (⟨1, 1, 0, 0, 0, 0, 0⟩, 1), (⟨2, 2, 0, 0, 0, 0, 0⟩, 1),
  (⟨4, 4, 0, 0, 1, 0, 0⟩, 1), (⟨8, 8, 0, 1, 0, 0, 1⟩, 1), (⟨16, 17, 1, 0, 0, 0, 0⟩, 1),
  (⟨2, 2, 0, 0, 0, 1, 1⟩, 2), (⟨5, 5, 0, 0, 1, 0, 0⟩, 2), (⟨9, 9, 0, 1, 0, 0, 1⟩, 2),
  (⟨10, 10, 0, 1, 0, 0, 1⟩, 2), (⟨18, 19, 1, 0, 0, 0, 0⟩, 2), (⟨20, 21, 1, 0, 1, 0, 0⟩, 2),
  (⟨5, 5, 0, 0, 1, 0, 1⟩, 3), (⟨10, 11, 0, 1, 0, 0, 0⟩, 3), (⟨20, 22, 1, 0, 1, 1, 0⟩, 3)]

/-- Clocks in `ℤ/5` on stages `1` and `2`: one index deeper adds one. -/
def ckE : List (PS × ℕ) := [
  (⟨1, 1, 0, 0, 0, 0, 0⟩, 1), (⟨2, 2, 0, 0, 0, 0, 0⟩, 2), (⟨4, 4, 0, 0, 1, 0, 0⟩, 3),
  (⟨8, 8, 0, 1, 0, 0, 1⟩, 4), (⟨5, 5, 0, 0, 1, 0, 0⟩, 1), (⟨9, 9, 0, 1, 0, 0, 1⟩, 4),
  (⟨10, 10, 0, 1, 0, 0, 1⟩, 2), (⟨20, 21, 1, 0, 1, 0, 0⟩, 3)]

def stage (s : PS) : ℕ := rankP stE s
def clock (s : PS) : ℕ := rankP ckE s

/-- The crossing index of an edge from the shallower `s` to the deeper `t` (`0`: none). -/
def crossE (s t : PS) : ℕ :=
  if s = x1s ∧ t = x1t then 1 else if s = x2s ∧ t = x2t then 2
  else if s = x3s ∧ t = x3t then 3 else 0

def EdgeOK (ck : List (PS × ℕ)) (s t : PS) : Bool :=
  if crossE s t = 0 then
    stage t == stage s && (stage s == 0 || stage s == 3 || rankP ck t == (rankP ck s + 1) % 5)
  else stage s + 1 == crossE s t && stage t == crossE s t

/-- **Spacing certificate**: every live edge passes `EdgeOK`. -/
def SpacingCert (ck : List (PS × ℕ)) : Bool :=
  (liveA 6 3).all fun s => (liveA 6 3).all fun t => !(s ∈ succsE t) || EdgeOK ck s t

theorem spacingCert : SpacingCert ckE = true := by decide +kernel

/-- Teeth: moving the clock of `(1,1,0,0,0,0,0)` by one fails. -/
theorem spacingCert_teeth :
    SpacingCert (ckE.map fun p => (p.1, if p.1 = x2s then 2 else p.2)) = false := by
  decide +kernel

theorem edge_step {s t : PS} (hs : s ∈ liveA 6 3) (ht : t ∈ liveA 6 3) (hst : s ∈ succsE t) :
    stage s ≤ stage t ∧
      (stage t = stage s → (stage s = 1 ∨ stage s = 2) → clock t = (clock s + 1) % 5) ∧
      (crossE s t ≠ 0 → stage t = crossE s t ∧ stage s + 1 = crossE s t) := by
  have hc := spacingCert
  unfold SpacingCert at hc
  have h1 := (List.all_eq_true.1 hc) s hs
  have h2 := (List.all_eq_true.1 h1) t ht
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h2
  rcases h2 with h | h
  · exact absurd hst h
  unfold EdgeOK at h
  split_ifs at h with hx
  · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    refine ⟨by omega, fun _ hk => ?_, fun h0 => absurd hx h0⟩
    rcases h.2 with (h0 | h3) | hk'
    · omega
    · omega
    · exact hk'
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨by omega, fun _ => by omega, fun _ => ⟨h.2, h.1⟩⟩

/-- Along a live path the stage never drops; while it holds at `1` or `2` the clock counts
indices mod `5`. -/
theorem drift (π : ℕ → PS) (hl : ∀ i, π i ∈ liveA 6 3) (he : ∀ i, π i ∈ succsE (π (i + 1)))
    (i : ℕ) : ∀ n, stage (π i) ≤ stage (π (i + n)) ∧
      (stage (π (i + n)) = stage (π i) → (stage (π i) = 1 ∨ stage (π i) = 2) →
        clock (π (i + n)) % 5 = (clock (π i) + n) % 5) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨m, c⟩ := ih
    obtain ⟨m', c', -⟩ := edge_step (hl (i + n)) (hl (i + n + 1)) (he (i + n))
    rw [show i + (n + 1) = i + n + 1 by omega]
    refine ⟨le_trans m m', fun hs hk => ?_⟩
    have e1 : stage (π (i + n)) = stage (π i) := by omega
    have := c e1 hk
    have := c' (by omega) (by omega)
    omega

theorem stages : stage x1s = 0 ∧ stage x1t = 1 ∧ stage x2s = 1 ∧ stage x2t = 2 ∧
    stage x3s = 2 ∧ stage x3t = 3 := by decide

theorem clocks : clock x1t = 0 ∧ clock x2s = 1 ∧ clock x2t = 0 ∧ clock x3s = 0 := by decide

/-- Each crossing edge occurs at most once on a live path. -/
theorem cross_unique (π : ℕ → PS) (hl : ∀ i, π i ∈ liveA 6 3)
    (he : ∀ i, π i ∈ succsE (π (i + 1))) {j j' : ℕ} (hx : crossE (π j) (π (j + 1)) ≠ 0)
    (hjj : crossE (π j') (π (j' + 1)) = crossE (π j) (π (j + 1))) : j = j' := by
  have key : ∀ a b, crossE (π a) (π (a + 1)) ≠ 0 →
      crossE (π b) (π (b + 1)) = crossE (π a) (π (a + 1)) → a < b → False := by
    intro a b ha hab hlt
    have sa := ((edge_step (hl a) (hl (a + 1)) (he a)).2.2 ha).1
    have sb := ((edge_step (hl b) (hl (b + 1)) (he b)).2.2 (by omega)).2
    have d := (drift π hl he (a + 1) (b - (a + 1))).1
    rw [show a + 1 + (b - (a + 1)) = b by omega] at d
    omega
  rcases Nat.lt_trichotomy j j' with h | h | h
  · exact (key j j' hx hjj h).elim
  · exact h
  · exact (key j' j (by omega) hjj.symm h).elim

/-- **First spacing**: crossings `X₁` at `j₁` and `X₂` at `j₂` give `j₂ = j₁ + 2 + 5a`. -/
theorem spacing12 (π : ℕ → PS) (hl : ∀ i, π i ∈ liveA 6 3) (he : ∀ i, π i ∈ succsE (π (i + 1)))
    {j1 j2 : ℕ} (h1 : π j1 = x1s ∧ π (j1 + 1) = x1t) (h2 : π j2 = x2s ∧ π (j2 + 1) = x2t) :
    ∃ a, j2 = j1 + 2 + 5 * a := by
  obtain ⟨s1, s2, s3, s4, -, -⟩ := stages
  obtain ⟨c1, c2, -, -⟩ := clocks
  have ord : j1 + 1 ≤ j2 := by
    by_contra hc
    have d := (drift π hl he (j2 + 1) (j1 + 1 - (j2 + 1))).1
    rw [show j2 + 1 + (j1 + 1 - (j2 + 1)) = j1 + 1 by omega, h1.2, h2.2] at d
    omega
  have d := drift π hl he (j1 + 1) (j2 - (j1 + 1))
  rw [show j1 + 1 + (j2 - (j1 + 1)) = j2 by omega, h1.2, h2.1] at d
  have := d.2 (by omega) (by omega)
  rw [c1, c2] at this
  exact ⟨(j2 - (j1 + 1)) / 5, by omega⟩

/-- **Second spacing**: crossings `X₂` at `j₂` and `X₃` at `j₃` give `j₃ = j₂ + 6 + 5b`. -/
theorem spacing23 (π : ℕ → PS) (hl : ∀ i, π i ∈ liveA 6 3) (he : ∀ i, π i ∈ succsE (π (i + 1)))
    {j2 j3 : ℕ} (h2 : π j2 = x2s ∧ π (j2 + 1) = x2t) (h3 : π j3 = x3s ∧ π (j3 + 1) = x3t) :
    ∃ b, j3 = j2 + 6 + 5 * b := by
  obtain ⟨-, -, -, s4, s5, s6⟩ := stages
  obtain ⟨-, -, c3, c4⟩ := clocks
  have ord : j2 + 1 ≤ j3 := by
    by_contra hc
    have d := (drift π hl he (j3 + 1) (j2 + 1 - (j3 + 1))).1
    rw [show j3 + 1 + (j2 + 1 - (j3 + 1)) = j2 + 1 by omega, h2.2, h3.2] at d
    omega
  have ne : j3 ≠ j2 + 1 := by
    intro h
    have : π j3 = π (j2 + 1) := by rw [h]
    rw [h3.1, h2.2] at this
    exact absurd this (by decide)
  have d := drift π hl he (j2 + 1) (j3 - (j2 + 1))
  rw [show j2 + 1 + (j3 - (j2 + 1)) = j3 by omega, h2.2, h3.1] at d
  have := d.2 (by omega) (by omega)
  rw [c3, c4] at this
  exact ⟨(j3 - (j2 + 1)) / 5 - 1, by omega⟩

/-- Consecutive live edges along a list, shallow end first. -/
def chainE : List PS → Bool
  | s :: t :: rest => (s ∈ liveA 6 3) && (t ∈ liveA 6 3) && (s ∈ succsE t) && chainE (t :: rest)
  | _ => true

/-- `a = 0` is attained: `X₁` at `0`, `X₂` at `2`. -/
theorem min12 : chainE [x1s, x1t, x2s, x2t] = true := by decide +kernel

/-- `b = 0` is attained: `X₂` at `0`, `X₃` at `6`. -/
theorem min23 : chainE [x2s, x2t, ⟨5, 5, 0, 0, 1, 0, 0⟩, ⟨10, 10, 0, 1, 0, 0, 1⟩,
    ⟨20, 21, 1, 0, 1, 0, 0⟩, ⟨9, 9, 0, 1, 0, 0, 1⟩, x3s, x3t] = true := by decide +kernel

end NormalNumbers.SqrtTwoRoutes.OneThirtyoneThirtythreeSpacing
