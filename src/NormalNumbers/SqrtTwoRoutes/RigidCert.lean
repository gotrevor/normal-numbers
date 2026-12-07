/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RigidRatio

/-!
# Kernel certificates of rigidity for a multiplier `m`

Read `../../../MAZE.md` and `docs/sqrt-two-routes/square-runs.md` ("Rigid ratios").

The **multiplier automaton** for `m` has states `(c, x₀, x₁, x₂, d)`: the true carry `cᵢ` of `m·x`
at index `i`, the digit window `xᵢ xᵢ₊₁ xᵢ₊₂` of `x`, and the digit `dᵢ` of `m·x`.  A step goes one
index shallower and obeys the column identity `m·xᵢ + cᵢ₊₁ = dᵢ + 2cᵢ` (`Adder.carry_column`)
together with the two `11` bans.  Every boundary carry is allowed.

`rigid_of_cert`: suppose there is a rank on the live states (`alive m K L`) that never increases
one index deeper.  Suppose also that each rank level has one window class: all `000`, alternating
(`010` / `101`), or exactly one `1` per window.  Then `m` is rigid.  Along the real digit path the
rank is eventually constant, and the window class then forces a tail of period `2` or `3`, which an
irrational number does not have (`irrational_no_period`).

Instances: `rigid_eleven` (**`11` is rigid**, discharging `RigidRatio.ElevenRigid`) and the
soundness control `rigid_three_cert`, which re-derives `three_rigid` from the same pipeline.  The
opposite control `seven_two_cycles` is kernel-checked: for `m = 7` the live state `(2,0,1,0,0)` lies
on two distinct cycles (periods `3` and `2`) through it.  So no window class fits its level, and no
certificate exists, matching `RigidRatio.cert_seven`.
-/

namespace NormalNumbers.SqrtTwoRoutes.RigidCert

open NormalNumbers NormalNumbers.Adder MultiImageRigidity TriplePin RigidRatio

/-! ## The automaton -/

/-- Multiplier-automaton state at index `i`. -/
structure MS where
  c : ℕ
  x0 : ℕ
  x1 : ℕ
  x2 : ℕ
  d : ℕ
deriving DecidableEq, Repr

/-- All states with `0/1` entries, carry `< m`, and an `x` window avoiding `11`. -/
def allMS (m : ℕ) : List MS :=
  ((List.range m).flatMap fun c => [0, 1].flatMap fun a => [0, 1].flatMap fun b =>
    [0, 1].flatMap fun e => [0, 1].map fun d => (⟨c, a, b, e, d⟩ : MS)).filter
    fun s => s.x0 * s.x1 == 0 && s.x1 * s.x2 == 0

/-- One step shallower from the state `t` at index `i + 1`: new digit `x₀`, new digit `d`, new
carry `c`. -/
def okStep (m : ℕ) (t : MS) (x0 d c : ℕ) : Bool :=
  x0 * t.x0 == 0 && d * t.d == 0 && m * x0 + t.c == d + 2 * c

/-- Legal shallower successors. -/
def succs (m : ℕ) (t : MS) : List MS :=
  [0, 1].flatMap fun x0 => [0, 1].flatMap fun d =>
    ((List.range m).filter fun c => okStep m t x0 d c).map fun c => ⟨c, x0, t.x0, t.x1, d⟩

/-- States with a legal deeper history of length `n`. -/
def fwd (m : ℕ) : ℕ → List MS
  | 0 => allMS m
  | n + 1 => ((fwd m n).flatMap (succs m)).dedup

/-- States of `fwd m K` with a shallower future of length `n` inside `fwd m K`. -/
def live (m K : ℕ) : ℕ → List MS
  | 0 => fwd m K
  | n + 1 => (fwd m K).filter fun s => (succs m s).any fun t => t ∈ live m K n

/-- The live states. -/
def alive (m K L : ℕ) : List MS := live m K L

/-- Window classes: `0` all zero, `1` alternating, `2` exactly one `1`. -/
def winOK : ℕ → MS → Bool
  | 0, s => s.x0 == 0 && s.x1 == 0 && s.x2 == 0
  | 1, s => s.x2 == s.x0 && s.x0 + s.x1 == 1
  | _, s => s.x0 + s.x1 + s.x2 == 1

/-- Rank lookup. -/
def rankOf (tbl : List (MS × ℕ)) (s : MS) : ℕ := ((tbl.find? fun p => p.1 == s).map (·.2)).getD 0

/-- **The certificate**: ranks never increase one index deeper, and each live state satisfies the
window class of its rank. -/
def Cert (m K L : ℕ) (tbl : List (MS × ℕ)) (cls : ℕ → ℕ) : Bool :=
  (alive m K L).all fun s => winOK (cls (rankOf tbl s)) s &&
    (alive m K L).all fun t => !(s ∈ succs m t) || decide (rankOf tbl t ≤ rankOf tbl s)

/-! ## Soundness: real digits make a legal path -/

/-- The true carry of `m·x`. -/
noncomputable def cm (m : ℕ) (x : ℝ) (i : ℕ) : ℤ := carryT m 0 x 0 i

theorem cm_bounds (m : ℕ) (hm : 0 < m) (x : ℝ) (i : ℕ) : 0 ≤ cm m x i ∧ cm m x i ≤ m - 1 := by
  have h := carryT_le m 0 x 0 i (by omega)
  exact ⟨carryT_nonneg _ _ _ _ _, by unfold cm; simpa using h⟩

theorem col_m (m : ℕ) (x : ℝ) (i : ℕ) :
    (m : ℤ) * dg x i + cm m x (i + 1) = dg (m * x) i + 2 * cm m x i := by
  have h := carry_column m 0 x 0 i
  simp only [Nat.cast_zero, zero_mul, add_zero] at h
  rw [dg_eq, dg_eq]
  unfold cm
  exact h

/-- The true state at index `i`. -/
noncomputable def realMS (m : ℕ) (x : ℝ) (i : ℕ) : MS :=
  ⟨(cm m x i).toNat, dg x i, dg x (i + 1), dg x (i + 2), dg (m * x) i⟩

/-- The two `11` bans at index `i`. -/
def LegalM (m : ℕ) (x : ℝ) (i : ℕ) : Prop :=
  dg x i * dg x (i + 1) = 0 ∧ dg (m * x) i * dg (m * x) (i + 1) = 0

theorem realMS_step (m : ℕ) (hm : 0 < m) (x : ℝ) (i : ℕ) (h : LegalM m x i) :
    realMS m x i ∈ succs m (realMS m x (i + 1)) := by
  obtain ⟨hx, hd⟩ := h
  obtain ⟨a0, a1⟩ := cm_bounds m hm x i
  obtain ⟨b0, b1⟩ := cm_bounds m hm x (i + 1)
  have col := col_m m x i
  have t1 := Int.toNat_of_nonneg a0
  have t2 := Int.toNat_of_nonneg b0
  have := dg_le x i; have := dg_le (m * x) i
  unfold succs
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false]
  refine ⟨dg x i, by omega, dg (m * x) i, by omega, (cm m x i).toNat, ⟨by omega, ?_⟩, rfl⟩
  simp only [okStep, realMS, beq_iff_eq, Bool.and_eq_true]
  refine ⟨⟨by simpa [mul_comm] using hx, by simpa [mul_comm] using hd⟩, ?_⟩
  have : ((m * dg x i + (cm m x (i + 1)).toNat : ℕ) : ℤ)
      = ((dg (m * x) i + 2 * (cm m x i).toNat : ℕ) : ℤ) := by push_cast; omega
  exact_mod_cast this

theorem realMS_mem_allMS (m : ℕ) (hm : 0 < m) (x : ℝ) (i : ℕ) (h0 : LegalM m x i)
    (h1 : LegalM m x (i + 1)) : realMS m x i ∈ allMS m := by
  obtain ⟨a0, a1⟩ := cm_bounds m hm x i
  have t1 := Int.toNat_of_nonneg a0
  have := dg_le x i; have := dg_le x (i + 1); have := dg_le x (i + 2); have := dg_le (m * x) i
  unfold allMS
  refine List.mem_filter.2 ⟨?_, ?_⟩
  · simp only [List.mem_flatMap, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
      or_false]
    exact ⟨(cm m x i).toNat, by omega, dg x i, by omega, dg x (i + 1), by omega, dg x (i + 2),
      by omega, dg (m * x) i, by omega, rfl⟩
  · simp only [realMS, Bool.and_eq_true, beq_iff_eq]
    exact ⟨h0.1, h1.1⟩

theorem realMS_mem_fwd (m : ℕ) (hm : 0 < m) (x : ℝ) : ∀ n i,
    (∀ j, i ≤ j → j ≤ i + n + 1 → LegalM m x j) → realMS m x i ∈ fwd m n := by
  intro n
  induction n with
  | zero =>
    intro i h
    exact realMS_mem_allMS m hm x i (h i le_rfl (by omega)) (h (i + 1) (by omega) (by omega))
  | succ n ih =>
    intro i h
    refine List.mem_dedup.2 (List.mem_flatMap.2 ⟨realMS m x (i + 1), ih (i + 1) ?_, ?_⟩)
    · intro j hj1 hj2; exact h j (by omega) (by omega)
    · exact realMS_step m hm x i (h i le_rfl (by omega))

theorem realMS_mem_live (m K : ℕ) (hm : 0 < m) (x : ℝ) (M : ℕ)
    (hL : ∀ j, M ≤ j → LegalM m x j) : ∀ n i, M + n ≤ i → realMS m x i ∈ live m K n := by
  have hf : ∀ i, M ≤ i → realMS m x i ∈ fwd m K := fun i hi =>
    realMS_mem_fwd m hm x K i fun j hj _ => hL j (by omega)
  intro n
  induction n with
  | zero => intro i hi; exact hf i (by omega)
  | succ n ih =>
    intro i hi
    refine List.mem_filter.2 ⟨hf i (by omega), List.any_eq_true.2 ⟨realMS m x (i - 1), ?_, ?_⟩⟩
    · have := realMS_step m hm x (i - 1) (hL (i - 1) (by omega))
      rwa [show i - 1 + 1 = i by omega] at this
    · exact decide_eq_true (ih (i - 1) (by omega))

/-! ## Pure tail lemmas -/

/-- A nonincreasing `ℕ`-valued sequence is eventually constant. -/
theorem eventually_const (f : ℕ → ℕ) (i0 : ℕ) (h : ∀ j, i0 ≤ j → f (j + 1) ≤ f j) :
    ∃ i1, i0 ≤ i1 ∧ ∀ j, i1 ≤ j → f j = f i1 := by
  classical
  have hex : ∃ v, ∃ j, i0 ≤ j ∧ f j = v := ⟨f i0, i0, le_rfl, rfl⟩
  obtain ⟨j1, hj1, hv⟩ := Nat.find_spec hex
  refine ⟨j1, hj1, fun j hj => ?_⟩
  have mono : ∀ k, f (j1 + k) ≤ f j1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => exact (h (j1 + k) (by omega)).trans ih
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  have lo := Nat.find_min' hex ⟨j1 + k, by omega, rfl⟩
  have := mono k
  omega

/-- An irrational number has no eventual period `p ≥ 1`. -/
theorem irrational_no_period {x : ℝ} (hx : Irrational x) {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    ∃ j, n ≤ j ∧ dg x (j + p) ≠ dg x j := by
  by_contra hno
  push Not at hno
  have hf0 := Int.fract_nonneg x
  obtain ⟨k, hk⟩ := CofiniteLink.dyadic_of_tail_eq (Int.fract_nonneg (Int.fract x * 2 ^ p)) hf0
    (M := n) fun i hi => by
      rw [CofiniteLink.digitOf_fract_shift hf0 p i, show p + i = i + p by ring]
      exact hno i hi
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  have e : Int.fract (Int.fract x * 2 ^ p) - Int.fract x = k / 2 ^ n := by
    rw [eq_div_iff hpos.ne']; linarith
  have h4 : Int.fract (Int.fract x * 2 ^ p) = 2 ^ p * Int.fract x - ⌊Int.fract x * 2 ^ p⌋ := by
    rw [Int.fract]; ring
  have hfx : Int.fract x = x - ⌊x⌋ := rfl
  have hq : (1 : ℝ) < 2 ^ p := one_lt_pow₀ (by norm_num) (by omega)
  have hq' : ((2 : ℚ) ^ p - 1) ≠ 0 := by
    have : (1 : ℚ) < 2 ^ p := one_lt_pow₀ (by norm_num) (by omega)
    linarith
  apply hx
  refine ⟨((k : ℚ) / 2 ^ n + ⌊Int.fract x * 2 ^ p⌋) / (2 ^ p - 1) + ⌊x⌋, ?_⟩
  push_cast
  set A : ℝ := (k : ℝ) / 2 ^ n
  set F : ℝ := (⌊Int.fract x * 2 ^ p⌋ : ℝ)
  have hden : (2 : ℝ) ^ p - 1 ≠ 0 := by linarith
  rw [div_add' _ _ _ hden, div_eq_iff hden]
  have : (2 ^ p - 1) * Int.fract x = A + F := by rw [← e, h4]; ring
  rw [hfx] at this
  linarith

/-! ## The certificate theorem -/

theorem cert_rank_mono {m K L : ℕ} {tbl : List (MS × ℕ)} {cls : ℕ → ℕ}
    (hc : Cert m K L tbl cls = true) {s t : MS} (hs : s ∈ alive m K L) (ht : t ∈ alive m K L)
    (hst : s ∈ succs m t) : rankOf tbl t ≤ rankOf tbl s := by
  unfold Cert at hc
  have h1 := (List.all_eq_true.1 hc) s hs
  simp only [Bool.and_eq_true, List.all_eq_true] at h1
  have := h1.2 t ht
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at this
  rcases this with h | h
  · simp_all
  · exact h

theorem cert_win {m K L : ℕ} {tbl : List (MS × ℕ)} {cls : ℕ → ℕ}
    (hc : Cert m K L tbl cls = true) {s : MS} (hs : s ∈ alive m K L) :
    winOK (cls (rankOf tbl s)) s = true := by
  unfold Cert at hc
  have h1 := (List.all_eq_true.1 hc) s hs
  simp only [Bool.and_eq_true] at h1
  exact h1.1

/-- **Rigidity from a certificate.** -/
theorem rigid_of_cert (m K L : ℕ) (hm : 0 < m) (tbl : List (MS × ℕ)) (cls : ℕ → ℕ)
    (hc : Cert m K L tbl cls = true) : Rigid 1 m := by
  intro x hx h1 hm1
  simp only [Nat.cast_one, one_mul] at h1
  obtain ⟨M1, H1⟩ := h1
  obtain ⟨M2, H2⟩ := hm1
  set M := M1 + M2
  have hL : ∀ j, M ≤ j → LegalM m x j := fun j hj => by
    have g1 := H1 j (by omega); have g2 := H2 j (by omega)
    rw [occursAt_pair_iff] at g1 g2
    exact ⟨bits_mul_eq_zero (dg_le _ _) (dg_le _ _) g1, bits_mul_eq_zero (dg_le _ _) (dg_le _ _) g2⟩
  have hA : ∀ i, M + L ≤ i → realMS m x i ∈ alive m K L := fun i hi =>
    realMS_mem_live m K hm x M hL L i hi
  set f : ℕ → ℕ := fun i => rankOf tbl (realMS m x i)
  have hmono : ∀ j, M + L ≤ j → f (j + 1) ≤ f j := fun j hj =>
    cert_rank_mono hc (hA j hj) (hA (j + 1) (by omega)) (realMS_step m hm x j (hL j (by omega)))
  obtain ⟨i1, hi1, hconst⟩ := eventually_const f (M + L) hmono
  have hw : ∀ j, i1 ≤ j → winOK (cls (f i1)) (realMS m x j) = true := fun j hj => by
    have := cert_win hc (hA j (by omega))
    rwa [show rankOf tbl (realMS m x j) = f i1 from hconst j hj] at this
  have hb : ∀ j, dg x j ≤ 1 := dg_le x
  -- each window class forces a short period
  rcases hcls : cls (f i1) with _ | _ | k
  · obtain ⟨j, hj, hne⟩ := irrational_no_period hx (p := 2) (by norm_num) i1
    have := hw j hj; rw [hcls] at this
    simp only [winOK, realMS, Bool.and_eq_true, beq_iff_eq] at this
    exact hne (by omega)
  · obtain ⟨j, hj, hne⟩ := irrational_no_period hx (p := 2) (by norm_num) i1
    have := hw j hj; rw [hcls] at this
    simp only [winOK, realMS, Bool.and_eq_true, beq_iff_eq] at this
    exact hne this.1
  · obtain ⟨j, hj, hne⟩ := irrational_no_period hx (p := 3) (by norm_num) i1
    have a := hw j hj; have b := hw (j + 1) (by omega)
    rw [hcls] at a b
    simp only [winOK, realMS, beq_iff_eq] at a b
    rw [show j + 1 + 1 = j + 2 by ring, show j + 1 + 2 = j + 3 by ring] at b
    exact hne (by omega)

/-! ## Instances -/

/-- Ranks and classes for `m = 11`: zero state (rank 0, class zero), the `1/7` cycle (rank 1,
exactly one `1`), the `1/3` cycle (rank 2, alternating). -/
def tbl11 : List (MS × ℕ) :=
  [(⟨0, 0, 0, 0, 0⟩, 0), (⟨1, 0, 0, 1, 1⟩, 1), (⟨3, 0, 1, 0, 0⟩, 1), (⟨6, 1, 0, 0, 0⟩, 1),
   (⟨3, 0, 1, 0, 1⟩, 2), (⟨7, 1, 0, 1, 0⟩, 2)]

def cls11 : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | _ => 1

theorem cert11 : Cert 11 8 1 tbl11 cls11 = true := by decide +kernel

/-- **`11` is a rigid ratio** (discharges the open node `ElevenRigid`). -/
theorem rigid_eleven : ElevenRigid := rigid_of_cert 11 8 1 (by norm_num) tbl11 cls11 cert11

/-- Control: `m = 3` through the same pipeline (zero state, a transient state, the `2/3` cycle). -/
def tbl3 : List (MS × ℕ) :=
  [(⟨0, 0, 0, 0, 0⟩, 2), (⟨0, 0, 0, 1, 1⟩, 1), (⟨1, 0, 1, 0, 0⟩, 0), (⟨2, 1, 0, 1, 0⟩, 0)]

def cls3 : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | _ => 0

theorem cert3 : Cert 3 3 1 tbl3 cls3 = true := by decide +kernel

theorem rigid_three_cert : Rigid 1 3 := rigid_of_cert 3 3 1 (by norm_num) tbl3 cls3 cert3

/-- Opposite control: for `m = 7` the live state `(2,0,1,0,0)` has two distinct live deeper
neighbours, on a period-3 and a period-2 cycle through it.  So one rank level would need windows
`100` and `101`, which no class allows. -/
theorem seven_two_cycles :
    let s : MS := ⟨2, 0, 1, 0, 0⟩
    let a : MS := ⟨4, 1, 0, 0, 0⟩
    let b : MS := ⟨4, 1, 0, 1, 1⟩
    let c : MS := ⟨1, 0, 0, 1, 0⟩
    s ∈ alive 7 5 1 ∧ a ∈ alive 7 5 1 ∧ b ∈ alive 7 5 1 ∧ c ∈ alive 7 5 1 ∧
      s ∈ succs 7 a ∧ s ∈ succs 7 b ∧ a ∈ succs 7 c ∧ c ∈ succs 7 s ∧ b ∈ succs 7 s := by
  decide +kernel

/-- Teeth: the checker rejects a wrong class map for `11` (every level forced to "exactly one 1"). -/
theorem cert11_teeth : Cert 11 8 1 tbl11 (fun _ => 2) = false := by decide +kernel

/-- Teeth: the checker rejects every single-level certificate for `7` (all three classes). -/
theorem cert7_teeth : ∀ k ∈ [0, 1, 2], Cert 7 5 1 [] (fun _ => k) = false := by decide +kernel

/-- Teeth: the live set for `11` is exactly the six states of `tbl11`. -/
theorem alive11_card : (alive 11 8 1).length = 6 ∧ ∀ s ∈ alive 11 8 1, s ∈ tbl11.map (·.1) := by
  decide +kernel

/-! ## Pairs of multipliers: `a·y` and `b·y` -/

/-- Pair-automaton state at index `i`: carries of `a·y` and `b·y`, the window of `y`, and the
digits of `a·y` and `b·y`. -/
structure PS where
  ca : ℕ
  cb : ℕ
  y0 : ℕ
  y1 : ℕ
  y2 : ℕ
  da : ℕ
  db : ℕ
deriving DecidableEq, Repr

def allPS (a b : ℕ) : List PS :=
  (List.range a).flatMap fun ca => (List.range b).flatMap fun cb => [0, 1].flatMap fun u =>
    [0, 1].flatMap fun v => [0, 1].flatMap fun w => [0, 1].flatMap fun da =>
      [0, 1].map fun db => (⟨ca, cb, u, v, w, da, db⟩ : PS)

def okP (a b : ℕ) (t : PS) (y0 da db ca cb : ℕ) : Bool :=
  da * t.da == 0 && db * t.db == 0 && a * y0 + t.ca == da + 2 * ca && b * y0 + t.cb == db + 2 * cb

def succsP (a b : ℕ) (t : PS) : List PS :=
  [0, 1].flatMap fun y0 => [0, 1].flatMap fun da => [0, 1].flatMap fun db =>
    (List.range a).flatMap fun ca =>
      ((List.range b).filter fun cb => okP a b t y0 da db ca cb).map fun cb =>
        ⟨ca, cb, y0, t.y0, t.y1, da, db⟩

def fwdP (a b : ℕ) : ℕ → List PS
  | 0 => allPS a b
  | n + 1 => ((fwdP a b n).flatMap (succsP a b)).dedup

def liveP (a b K : ℕ) : ℕ → List PS
  | 0 => fwdP a b K
  | n + 1 => (fwdP a b K).filter fun s => (succsP a b s).any fun t => t ∈ liveP a b K n

/-- Window classes on `y`: `0` zero, `1` alternating, `2` exactly one `1`, `3` exactly two. -/
def winP : ℕ → PS → Bool
  | 0, s => s.y0 == 0 && s.y1 == 0 && s.y2 == 0
  | 1, s => s.y2 == s.y0 && s.y0 + s.y1 == 1
  | 2, s => s.y0 + s.y1 + s.y2 == 1
  | _, s => s.y0 + s.y1 + s.y2 == 2

def rankP (tbl : List (PS × ℕ)) (s : PS) : ℕ := ((tbl.find? fun p => p.1 == s).map (·.2)).getD 0

def CertP (a b K L : ℕ) (tbl : List (PS × ℕ)) (cls : ℕ → ℕ) : Bool :=
  (liveP a b K L).all fun s => winP (cls (rankP tbl s)) s &&
    (liveP a b K L).all fun t => !(s ∈ succsP a b t) || decide (rankP tbl t ≤ rankP tbl s)

noncomputable def realPS (a b : ℕ) (y : ℝ) (i : ℕ) : PS :=
  ⟨(cm a y i).toNat, (cm b y i).toNat, dg y i, dg y (i + 1), dg y (i + 2), dg (a * y) i,
    dg (b * y) i⟩

def LegalP (a b : ℕ) (y : ℝ) (i : ℕ) : Prop :=
  dg (a * y) i * dg (a * y) (i + 1) = 0 ∧ dg (b * y) i * dg (b * y) (i + 1) = 0

theorem realPS_step (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (y : ℝ) (i : ℕ) (h : LegalP a b y i) :
    realPS a b y i ∈ succsP a b (realPS a b y (i + 1)) := by
  obtain ⟨hda, hdb⟩ := h
  obtain ⟨a0, a1⟩ := cm_bounds a ha y i
  obtain ⟨b0, b1⟩ := cm_bounds b hb y i
  obtain ⟨a0', _⟩ := cm_bounds a ha y (i + 1)
  obtain ⟨b0', _⟩ := cm_bounds b hb y (i + 1)
  have colA := col_m a y i
  have colB := col_m b y i
  have := Int.toNat_of_nonneg a0; have := Int.toNat_of_nonneg b0
  have := Int.toNat_of_nonneg a0'; have := Int.toNat_of_nonneg b0'
  have := dg_le y i; have := dg_le (a * y) i; have := dg_le (b * y) i
  unfold succsP
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false]
  refine ⟨dg y i, by omega, dg (a * y) i, by omega, dg (b * y) i, by omega, (cm a y i).toNat,
    by omega, (cm b y i).toNat, ⟨by omega, ?_⟩, rfl⟩
  simp only [okP, realPS, beq_iff_eq, Bool.and_eq_true]
  refine ⟨⟨⟨by simpa [mul_comm] using hda, by simpa [mul_comm] using hdb⟩, ?_⟩, ?_⟩
  · have : ((a * dg y i + (cm a y (i + 1)).toNat : ℕ) : ℤ)
        = ((dg (a * y) i + 2 * (cm a y i).toNat : ℕ) : ℤ) := by push_cast; omega
    exact_mod_cast this
  · have : ((b * dg y i + (cm b y (i + 1)).toNat : ℕ) : ℤ)
        = ((dg (b * y) i + 2 * (cm b y i).toNat : ℕ) : ℤ) := by push_cast; omega
    exact_mod_cast this

theorem realPS_mem_allPS (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (y : ℝ) (i : ℕ) :
    realPS a b y i ∈ allPS a b := by
  obtain ⟨a0, a1⟩ := cm_bounds a ha y i
  obtain ⟨b0, b1⟩ := cm_bounds b hb y i
  have := Int.toNat_of_nonneg a0; have := Int.toNat_of_nonneg b0
  have := dg_le y i; have := dg_le y (i + 1); have := dg_le y (i + 2)
  have := dg_le (a * y) i; have := dg_le (b * y) i
  unfold allPS
  simp only [List.mem_flatMap, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false]
  exact ⟨(cm a y i).toNat, by omega, (cm b y i).toNat, by omega, dg y i, by omega, dg y (i + 1),
    by omega, dg y (i + 2), by omega, dg (a * y) i, by omega, dg (b * y) i, by omega, rfl⟩

theorem realPS_mem_fwdP (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (y : ℝ) : ∀ n i,
    (∀ j, i ≤ j → j ≤ i + n → LegalP a b y j) → realPS a b y i ∈ fwdP a b n := by
  intro n
  induction n with
  | zero => intro i _; exact realPS_mem_allPS a b ha hb y i
  | succ n ih =>
    intro i h
    refine List.mem_dedup.2 (List.mem_flatMap.2 ⟨realPS a b y (i + 1), ih (i + 1) ?_, ?_⟩)
    · intro j hj1 hj2; exact h j (by omega) (by omega)
    · exact realPS_step a b ha hb y i (h i le_rfl (by omega))

theorem realPS_mem_liveP (a b K : ℕ) (ha : 0 < a) (hb : 0 < b) (y : ℝ) (M : ℕ)
    (hL : ∀ j, M ≤ j → LegalP a b y j) : ∀ n i, M + n ≤ i → realPS a b y i ∈ liveP a b K n := by
  have hf : ∀ i, M ≤ i → realPS a b y i ∈ fwdP a b K := fun i hi =>
    realPS_mem_fwdP a b ha hb y K i fun j hj _ => hL j (by omega)
  intro n
  induction n with
  | zero => intro i hi; exact hf i (by omega)
  | succ n ih =>
    intro i hi
    refine List.mem_filter.2 ⟨hf i (by omega), List.any_eq_true.2 ⟨realPS a b y (i - 1), ?_, ?_⟩⟩
    · have := realPS_step a b ha hb y (i - 1) (hL (i - 1) (by omega))
      rwa [show i - 1 + 1 = i by omega] at this
    · exact decide_eq_true (ih (i - 1) (by omega))

/-- **Rigidity of a ratio `b/a` from a certificate.** -/
theorem rigid_of_certP (a b K L : ℕ) (ha : 0 < a) (hb : 0 < b) (tbl : List (PS × ℕ))
    (cls : ℕ → ℕ) (hc : CertP a b K L tbl cls = true) : Rigid a b := by
  intro y hy h1 h2
  obtain ⟨M1, H1⟩ := h1
  obtain ⟨M2, H2⟩ := h2
  set M := M1 + M2
  have hL : ∀ j, M ≤ j → LegalP a b y j := fun j hj => by
    have g1 := H1 j (by omega); have g2 := H2 j (by omega)
    rw [occursAt_pair_iff] at g1 g2
    exact ⟨bits_mul_eq_zero (dg_le _ _) (dg_le _ _) g1, bits_mul_eq_zero (dg_le _ _) (dg_le _ _) g2⟩
  have hA : ∀ i, M + L ≤ i → realPS a b y i ∈ liveP a b K L := fun i hi =>
    realPS_mem_liveP a b K ha hb y M hL L i hi
  have hcert : ∀ s ∈ liveP a b K L, winP (cls (rankP tbl s)) s = true ∧
      ∀ t ∈ liveP a b K L, s ∈ succsP a b t → rankP tbl t ≤ rankP tbl s := by
    intro s hs
    unfold CertP at hc
    have h1 := (List.all_eq_true.1 hc) s hs
    simp only [Bool.and_eq_true, List.all_eq_true] at h1
    refine ⟨h1.1, fun t ht hst => ?_⟩
    have := h1.2 t ht
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at this
    rcases this with h | h
    · simp_all
    · exact h
  set f : ℕ → ℕ := fun i => rankP tbl (realPS a b y i)
  have hmono : ∀ j, M + L ≤ j → f (j + 1) ≤ f j := fun j hj =>
    (hcert _ (hA j hj)).2 _ (hA (j + 1) (by omega)) (realPS_step a b ha hb y j (hL j (by omega)))
  obtain ⟨i1, hi1, hconst⟩ := eventually_const f (M + L) hmono
  have hw : ∀ j, i1 ≤ j → winP (cls (f i1)) (realPS a b y j) = true := fun j hj => by
    have := (hcert _ (hA j (by omega))).1
    rwa [show rankP tbl (realPS a b y j) = f i1 from hconst j hj] at this
  have hb' : ∀ j, dg y j ≤ 1 := dg_le y
  rcases hcls : cls (f i1) with _ | _ | _ | k
  · obtain ⟨j, hj, hne⟩ := irrational_no_period hy (p := 2) (by norm_num) i1
    have := hw j hj; rw [hcls] at this
    simp only [winP, realPS, Bool.and_eq_true, beq_iff_eq] at this
    exact hne (by omega)
  · obtain ⟨j, hj, hne⟩ := irrational_no_period hy (p := 2) (by norm_num) i1
    have := hw j hj; rw [hcls] at this
    simp only [winP, realPS, Bool.and_eq_true, beq_iff_eq] at this
    exact hne this.1
  · obtain ⟨j, hj, hne⟩ := irrational_no_period hy (p := 3) (by norm_num) i1
    have u := hw j hj; have v := hw (j + 1) (by omega)
    rw [hcls] at u v
    simp only [winP, realPS, beq_iff_eq] at u v
    rw [show j + 1 + 1 = j + 2 by ring, show j + 1 + 2 = j + 3 by ring] at v
    exact hne (by omega)
  · obtain ⟨j, hj, hne⟩ := irrational_no_period hy (p := 3) (by norm_num) i1
    have u := hw j hj; have v := hw (j + 1) (by omega)
    rw [hcls] at u v
    simp only [winP, realPS, beq_iff_eq] at u v
    rw [show j + 1 + 1 = j + 2 by ring, show j + 1 + 2 = j + 3 by ring] at v
    have := hb' j; have := hb' (j + 1); have := hb' (j + 2); have := hb' (j + 3)
    exact hne (by omega)

/-- Ranks for `(3, 5)`: zero states (3, zero), the transient `001` state (2, one `1`), the `3/7`
cycle (1, exactly two `1`s), the `1/3` cycle (0, alternating). -/
def tbl35 : List (PS × ℕ) :=
  [(⟨0, 0, 0, 0, 0, 0, 0⟩, 3), (⟨0, 0, 0, 0, 0, 0, 1⟩, 3), (⟨0, 1, 0, 0, 1, 1, 0⟩, 2),
   (⟨1, 2, 0, 1, 1, 0, 0⟩, 1), (⟨2, 4, 1, 1, 0, 1, 0⟩, 1), (⟨2, 3, 1, 0, 1, 0, 1⟩, 1),
   (⟨2, 3, 1, 0, 1, 0, 0⟩, 0), (⟨1, 1, 0, 1, 0, 0, 1⟩, 0)]

def cls35 : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 2
  | _ => 0

theorem cert35 : CertP 3 5 7 3 tbl35 cls35 = true := by decide +kernel

/-- **`5/3` is a rigid ratio** (discharges the open node `FiveThirdsRigid`). -/
theorem rigid_five_thirds : FiveThirdsRigid := rigid_of_certP 3 5 7 3 (by norm_num) (by norm_num)
  tbl35 cls35 cert35

/-- Teeth: the pair checker rejects `(1, 7)` with any single-level class. -/
theorem certP17_teeth : ∀ k ∈ [0, 1, 2, 3], CertP 1 7 5 3 [] (fun _ => k) = false := by
  decide +kernel

end NormalNumbers.SqrtTwoRoutes.RigidCert
