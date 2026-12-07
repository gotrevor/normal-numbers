/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.TrioIntercepts
import NormalNumbers.SqrtTwoRoutes.TrioComplexity

/-!
# The 46 depth-one exclusion keys never survive a window `[N, 4N + 19)` of the trio 🚪

A **key** `(w₁, w₃, w₅)` excludes one triple from each of
`√2, 3√2, 5√2`.  The 120-cell automaton `c = ⌊120 fract(2^n √2)⌋` (`c ↦ 2c` or `2c + 1` mod 120,
`cell_succ`) reads the triple of `m √2` at `n` as `code m c = ((m c) mod 120) / 15` for
`m = 1, 3, 5` (`occurs_code`, since `15` is divisible by each `m`) and the digit of `√2` as `c / 60`
(`dg_cell`).  A window avoids the key iff every cell in it is `allowed`.  Of the 512 keys, 304 have
a positive-entropy survivor graph and 208 have only simple cycles; the depth histogram
(cyclic components on one condensation path) is `46, 100, 56, 6` for depth `1, 2, 3, 4`, cycle
periods `1, …, 5` (`experiments/depth_one_keys_gen.py` reproduces both).

Certificate per depth-one key (`certOK`, checked by `decide +kernel` for all 46: `all_certs`):
`phase` (2 = before a cycle, 1 = on a cycle, 0 = after) never increases along an allowed edge;
`rank < 120` strictly decreases on phase-2 and phase-0 edges; on phase 1 the allowed successor is
forced (`nxt`) and `nxt^[60] = id`.

* `long_avoid_false`: a certified key cannot be avoided on `[N, E)` with `E ≥ 2N + 485`: the walk is
  on its cycle on `[N + 120, E - 121]`, so the digits of `√2` are `60`-periodic there, and
  `TrioComplexity.cap` (the quadratic norm of `√2`) bounds that run.
* **`depth_one_exclusion`**: for every depth-one key and EVERY `N`, some `n ∈ [N, 4N + 19)` shows
  `w₁` in `√2` or `w₃` in `3√2` or `w₅` in `5√2`.  Large `N ≥ 233` by `long_avoid_false`; small `N`
  by `TrioIntercepts.three_cover`.

**Weight.**  Unconditional and for all `N`, but only for 46 of the 512 exclusion patterns; the
other 466 are not touched here (100 depth-two keys, 62 deeper keys, and the 304 positive-entropy
keys, where separation-only arguments cannot conclude).  It does not give `TrioThreeAllN`.  The
inputs are the quadratic norm of `√2` and a finite graph certificate; no novelty claimed.
-/

namespace NormalNumbers.SqrtTwoRoutes.DepthOneKeys

open NormalNumbers TriplePin

/-! ## The 120-cell automaton -/

/-- The cell `⌊120 fract (2^n x)⌋`. -/
noncomputable def cell (x : ℝ) (n : ℕ) : ℕ := ⌊120 * Int.fract (2 ^ n * x)⌋₊

theorem cell_bounds (x : ℝ) (n : ℕ) :
    (cell x n : ℝ) ≤ 120 * Int.fract (2 ^ n * x) ∧ 120 * Int.fract (2 ^ n * x) < cell x n + 1 ∧
      cell x n < 120 := by
  have h0 := Int.fract_nonneg (2 ^ n * x)
  have h1 := Int.fract_lt_one (2 ^ n * x)
  refine ⟨Nat.floor_le (by positivity), Nat.lt_floor_add_one _, ?_⟩
  have := Nat.floor_le (show 0 ≤ 120 * Int.fract (2 ^ n * x) by positivity)
  have : (cell x n : ℝ) < 120 := by unfold cell; linarith
  exact_mod_cast this

theorem cell_succ (x : ℝ) (n : ℕ) :
    cell x (n + 1) = 2 * cell x n % 120 ∨ cell x (n + 1) = (2 * cell x n + 1) % 120 := by
  obtain ⟨a1, a2, a3⟩ := cell_bounds x n
  set y := Int.fract (2 ^ n * x)
  set c := cell x n
  have hy : Int.fract (2 ^ (n + 1) * x) = Int.fract (2 * y) := by
    rw [MenuCoverEleven.fract_two_mul_fract, show (2 : ℝ) ^ (n + 1) * x = 2 * (2 ^ n * x) by ring]
  have hc' : cell x (n + 1) = ⌊120 * Int.fract (2 * y)⌋₊ := by unfold cell; rw [hy]
  have hy0 := Int.fract_nonneg (2 ^ n * x)
  rcases lt_or_ge c 60 with h6 | h6
  · have hc6 : (c : ℝ) + 1 ≤ 60 := by exact_mod_cast h6
    have hfr : Int.fract (2 * y) = 2 * y := Int.fract_eq_self.mpr ⟨by positivity, by linarith⟩
    rw [hc', hfr]
    have hlo : ((2 * c : ℕ) : ℝ) ≤ 120 * (2 * y) := by push_cast; linarith
    have hhi : 120 * (2 * y) < ((2 * c : ℕ) : ℝ) + 2 := by push_cast; linarith
    rcases lt_or_ge (120 * (2 * y)) (((2 * c : ℕ) : ℝ) + 1) with hm | hm
    · left
      rw [Nat.floor_eq_iff (by positivity)]
      rw [Nat.mod_eq_of_lt (by omega)]; exact ⟨hlo, hm⟩
    · right
      rw [Nat.floor_eq_iff (by positivity), Nat.mod_eq_of_lt (by omega)]
      push_cast at hm hhi ⊢; constructor <;> linarith
  · have hc6 : (60 : ℝ) ≤ c := by exact_mod_cast h6
    have hc12 : (c : ℝ) < 120 := by exact_mod_cast a3
    have hy1 := Int.fract_lt_one (2 ^ n * x)
    have hfl : ⌊2 * y⌋ = 1 := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    have hfr : Int.fract (2 * y) = 2 * y - 1 := by rw [Int.fract, hfl]; push_cast; ring
    rw [hc', hfr]
    have hlo : ((2 * c - 120 : ℕ) : ℝ) ≤ 120 * (2 * y - 1) := by
      rw [Nat.cast_sub (by omega)]; push_cast; linarith
    have hhi : 120 * (2 * y - 1) < ((2 * c - 120 : ℕ) : ℝ) + 2 := by
      rw [Nat.cast_sub (by omega)]; push_cast; linarith
    have hm1 : 2 * c % 120 = 2 * c - 120 := by omega
    have hm2 : (2 * c + 1) % 120 = 2 * c - 120 + 1 := by omega
    rcases lt_or_ge (120 * (2 * y - 1)) (((2 * c - 120 : ℕ) : ℝ) + 1) with hm | hm
    · left
      rw [hm1, Nat.floor_eq_iff (by linarith)]; exact ⟨hlo, hm⟩
    · right
      rw [hm2, Nat.floor_eq_iff (by linarith)]
      push_cast at hm hhi ⊢; constructor <;> linarith

/-- The digit of `x` is `c / 60`. -/
theorem dg_cell (x : ℝ) (n : ℕ) : dg x n = cell x n / 60 := by
  obtain ⟨a1, a2, a3⟩ := cell_bounds x n
  have hd := PairSqrtCount.dg_eq_floor x n
  have h0 := Int.fract_nonneg (2 ^ n * x)
  rcases lt_or_ge (cell x n) 60 with h | h
  · have h' : (cell x n : ℝ) + 1 ≤ 60 := by exact_mod_cast h
    rw [show ⌊2 * Int.fract (2 ^ n * x)⌋ = 0 by
      rw [Int.floor_eq_iff]; constructor <;> push_cast <;> linarith] at hd
    have : dg x n = 0 := by exact_mod_cast hd
    omega
  · have h' : (60 : ℝ) ≤ cell x n := by exact_mod_cast h
    have h1 := Int.fract_lt_one (2 ^ n * x)
    rw [show ⌊2 * Int.fract (2 ^ n * x)⌋ = 1 by
      rw [Int.floor_eq_iff]; constructor <;> push_cast <;> linarith] at hd
    have : dg x n = 1 := by exact_mod_cast hd
    omega

/-- The triple code of `m x` read from the cell. -/
def code (m c : ℕ) : ℕ := m * c % 120 / 15

/-- The binary triple with code `t`. -/
def word3 (t : ℕ) : List ℕ := [t / 4 % 2, t / 2 % 2, t % 2]

lemma word3_digits (t : ℕ) : ∀ d ∈ word3 t, d < 2 := by
  intro d hd
  simp only [word3, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl <;> omega

lemma blockNatVal_word3 {t : ℕ} (ht : t < 8) : blockNatVal 2 (word3 t) = t := by
  interval_cases t <;> rfl

/-- **The cell reads the triple of `m x`** (`m ∈ {1, 3, 5}`). -/
theorem occurs_code {m : ℕ} (hm : m = 1 ∨ m = 3 ∨ m = 5) (x : ℝ) (n : ℕ) :
    OccursAt 2 ((m : ℝ) * x) (word3 (code m (cell x n))) n := by
  obtain ⟨a1, a2, a3⟩ := cell_bounds x n
  set X := Int.fract (2 ^ n * x)
  set c := cell x n
  set q := m * c / 120
  set s := m * c % 120
  set t := code m c
  have hts : t = s / 15 := rfl
  have ht8 : t < 8 := by rw [hts]; omega
  have hcs : m * c = 120 * q + s := (Nat.div_add_mod _ _).symm
  have hss : 15 * t ≤ s ∧ s + m ≤ 15 * t + 15 := by
    rw [hts]; rcases hm with rfl | rfl | rfl <;> omega
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hcsR : (m : ℝ) * c = 120 * q + s := by exact_mod_cast hcs
  have hlo : (m : ℝ) * c ≤ 120 * (m * X) := by nlinarith
  have hhi : 120 * (m * X) < (m : ℝ) * c + m := by nlinarith
  have hs1 : (15 : ℝ) * t ≤ s := by exact_mod_cast hss.1
  have hs2 : (s : ℝ) + m ≤ 15 * t + 15 := by exact_mod_cast hss.2
  have ht7 : (t : ℝ) ≤ 7 := by exact_mod_cast (show t ≤ 7 by omega)
  have hfl : ⌊(m : ℝ) * X⌋ = q := by
    rw [Int.floor_eq_iff]; push_cast; constructor <;> nlinarith
  have hfr : Int.fract ((m : ℝ) * x * 2 ^ n) = (m : ℝ) * X - q := by
    rw [show (m : ℝ) * x * 2 ^ n = (m : ℝ) * (2 ^ n * x) by ring,
      ← PairSqrtCount.fract_mul_fract, Int.fract, hfl]; push_cast; ring
  rw [occursAt_iff_orbit_mem 2 le_rfl _ _ (word3_digits _) n, blockNatVal_word3 ht8]
  change Int.fract ((m : ℝ) * x * ((2 : ℕ) : ℝ) ^ n) ∈ _
  rw [show (((2 : ℕ) : ℝ)) = 2 by norm_num, hfr]
  simp only [word3, List.length_cons, List.length_nil, Set.mem_Ico]
  push_cast
  constructor <;> nlinarith

/-! ## The certificate -/

/-- A key `(w₁, w₃, w₅)` allows the cells where no multiplier shows its excluded triple. -/
def allowed (w : ℕ × ℕ × ℕ) (c : ℕ) : Bool :=
  code 1 c != w.1 && code 3 c != w.2.1 && code 5 c != w.2.2

/-- Phase (`2` before, `1` on, `0` after the cycle). -/
def ph (d : List ℕ) (c : ℕ) : ℕ := d.getD c 0 % 3

/-- Rank inside the transient parts. -/
def rk (d : List ℕ) (c : ℕ) : ℕ := d.getD c 0 / 3

/-- The forced cycle successor. -/
def nxt (w : ℕ × ℕ × ℕ) (d : List ℕ) (c : ℕ) : ℕ :=
  if allowed w (2 * c % 120) && ph d (2 * c % 120) == 1 then 2 * c % 120 else (2 * c + 1) % 120

/-- One allowed edge `c → c'`. -/
def edgeOK (w : ℕ × ℕ × ℕ) (d : List ℕ) (c c' : ℕ) : Bool :=
  decide (ph d c' ≤ ph d c) &&
    (ph d c != 2 || ph d c' != 2 || decide (rk d c' < rk d c)) &&
    (ph d c != 0 || ph d c' != 0 || decide (rk d c' < rk d c)) &&
    (ph d c != 1 || ph d c' != 1 || c' == nxt w d c)

/-- The depth-one certificate for a key. -/
def certOK (w : ℕ × ℕ × ℕ) (d : List ℕ) : Bool :=
  (List.range 120).all fun c => !allowed w c ||
    (decide (rk d c < 120) &&
      (!allowed w (2 * c % 120) || edgeOK w d c (2 * c % 120)) &&
      (!allowed w ((2 * c + 1) % 120) || edgeOK w d c ((2 * c + 1) % 120)) &&
      (ph d c != 1 || (nxt w d)^[60] c == c))

structure Cert (w : ℕ × ℕ × ℕ) (d : List ℕ) : Prop where
  rank : ∀ c < 120, allowed w c = true → rk d c < 120
  edge : ∀ c < 120, allowed w c = true → ∀ c', (c' = 2 * c % 120 ∨ c' = (2 * c + 1) % 120) →
    allowed w c' = true → edgeOK w d c c' = true
  per : ∀ c < 120, allowed w c = true → ph d c = 1 → (nxt w d)^[60] c = c

theorem cert_of {w : ℕ × ℕ × ℕ} {d : List ℕ} (h : certOK w d = true) : Cert w d := by
  unfold certOK at h
  rw [List.all_eq_true] at h
  have H : ∀ c < 120, allowed w c = true → _ := fun c hc ha => by
    have := h c (List.mem_range.2 hc)
    rw [ha] at this
    simpa only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq] using this
  refine ⟨fun c hc ha => (H c hc ha).1.1.1, fun c hc ha c' hc' ha' => ?_,
    fun c hc ha hp => ?_⟩
  · obtain ⟨⟨⟨_, h1⟩, h2⟩, _⟩ := H c hc ha
    rcases hc' with rfl | rfl
    · rcases h1 with h | h
      · rw [ha'] at h; exact absurd h (by simp)
      · exact h
    · rcases h2 with h | h
      · rw [ha'] at h; exact absurd h (by simp)
      · exact h
  · obtain ⟨_, h3⟩ := H c hc ha
    rcases h3 with h | h
    · exact absurd hp h
    · exact h

/-! ## Walks in an avoided window -/

section Walk

variable {w : ℕ × ℕ × ℕ} {d : List ℕ} (C : Cert w d) {N E : ℕ}
  (H : ∀ n, N ≤ n → n < E → allowed w (cell (Real.sqrt 2) n) = true)
include C H

theorem step_edge {n : ℕ} (h1 : N ≤ n) (h2 : n + 1 < E) :
    edgeOK w d (cell (Real.sqrt 2) n) (cell (Real.sqrt 2) (n + 1)) = true :=
  C.edge _ (cell_bounds _ n).2.2 (H n h1 (by omega)) _ (cell_succ _ n) (H (n + 1) (by omega) h2)

theorem ph_mono {n : ℕ} (h1 : N ≤ n) (h2 : n + 1 < E) : ph d (cell (Real.sqrt 2) (n + 1)) ≤ ph d (cell (Real.sqrt 2) n) := by
  have := step_edge C H h1 h2
  unfold edgeOK at this
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.1.1.1

theorem ph_le {a j : ℕ} (ha : N ≤ a) (haj : a ≤ j) (hj : j < E) : ph d (cell (Real.sqrt 2) j) ≤ ph d (cell (Real.sqrt 2) a) := by
  induction j, haj using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj' ih => exact (ph_mono C H (by omega) hj).trans (ih (by omega))

theorem pre_run {a : ℕ} (ha : N ≤ a) :
    ∀ i, a + i < E → (∀ j ≤ i, ph d (cell (Real.sqrt 2) (a + j)) = 2) → rk d (cell (Real.sqrt 2) (a + i)) + i ≤ rk d (cell (Real.sqrt 2) a) := by
  intro i
  induction i with
  | zero => intro _ _; simp
  | succ i ih =>
    intro hE hph
    have h1 := ih (by omega) fun j hj => hph j (by omega)
    have he := step_edge C H (n := a + i) (by omega) (by omega)
    unfold edgeOK at he
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne, ne_eq] at he
    have p1 := hph i (by omega)
    have p2 := hph (i + 1) le_rfl
    rw [show a + (i + 1) = a + i + 1 by ring] at p2 ⊢
    rcases he.1.1.2 with ((h | h) | h)
    · exact absurd p1 h
    · exact absurd p2 h
    · omega

theorem post_run {a : ℕ} (ha : N ≤ a) :
    ∀ i, a + i < E → (∀ j ≤ i, ph d (cell (Real.sqrt 2) (a + j)) = 0) → rk d (cell (Real.sqrt 2) (a + i)) + i ≤ rk d (cell (Real.sqrt 2) a) := by
  intro i
  induction i with
  | zero => intro _ _; simp
  | succ i ih =>
    intro hE hph
    have h1 := ih (by omega) fun j hj => hph j (by omega)
    have he := step_edge C H (n := a + i) (by omega) (by omega)
    unfold edgeOK at he
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne, ne_eq] at he
    have p1 := hph i (by omega)
    have p2 := hph (i + 1) le_rfl
    rw [show a + (i + 1) = a + i + 1 by ring] at p2 ⊢
    rcases he.1.2 with ((h | h) | h)
    · exact absurd p1 h
    · exact absurd p2 h
    · omega

theorem cyc_step {n : ℕ} (h1 : N ≤ n) (h2 : n + 1 < E) (p1 : ph d (cell (Real.sqrt 2) n) = 1)
    (p2 : ph d (cell (Real.sqrt 2) (n + 1)) = 1) : cell (Real.sqrt 2) (n + 1) = nxt w d (cell (Real.sqrt 2) n) := by
  have he := step_edge C H h1 h2
  unfold edgeOK at he
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at he
  rcases he.2 with ((h | h) | h)
  · exact absurd p1 h
  · exact absurd p2 h
  · exact h

/-- **A certified key is not avoided on a window with `E ≥ 2N + 485`.** -/
theorem long_avoid_false (hE : 2 * N + 485 ≤ E) : False := by
  set a := N + 120
  set b := E - 121
  have hph3 : ∀ n, ph d (cell (Real.sqrt 2) n) < 3 := fun n => Nat.mod_lt _ (by norm_num)
  -- the phase at `a` is at most one
  have ha1 : ph d (cell (Real.sqrt 2) a) ≤ 1 := by
    by_contra hc
    have hall : ∀ j ≤ 120, ph d (cell (Real.sqrt 2) (N + j)) = 2 := fun j hj => by
      have := ph_le C H (a := N + j) (j := a) (by omega) (by omega) (by omega)
      have := hph3 (N + j); omega
    have := pre_run C H (a := N) le_rfl 120 (by omega) hall
    have := C.rank _ (cell_bounds _ N).2.2 (H N le_rfl (by omega))
    omega
  -- the phase at `b` is at least one
  have hb1 : 1 ≤ ph d (cell (Real.sqrt 2) b) := by
    by_contra hc
    have hall : ∀ j ≤ 120, ph d (cell (Real.sqrt 2) (b + j)) = 0 := fun j hj => by
      have := ph_le C H (a := b) (j := b + j) (by omega) (by omega) (by omega)
      omega
    have := post_run C H (a := b) (by omega) 120 (by omega) hall
    have := C.rank _ (cell_bounds _ b).2.2 (H b (by omega) (by omega))
    omega
  have hcyc : ∀ j, a ≤ j → j ≤ b → ph d (cell (Real.sqrt 2) j) = 1 := fun j h1 h2 => by
    have := ph_le C H (a := a) (j := j) (by omega) h1 (by omega)
    have := ph_le C H (a := j) (j := b) (by omega) h2 (by omega)
    omega
  have hiter : ∀ j, a ≤ j → ∀ t, j + t ≤ b → cell (Real.sqrt 2) (j + t) = (nxt w d)^[t] (cell (Real.sqrt 2) j) := by
    intro j hj t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      rw [Function.iterate_succ_apply', ← ih (by omega), ← add_assoc]
      exact cyc_step C H (by omega) (by omega) (hcyc _ (by omega) (by omega))
        (hcyc _ (by omega) (by omega))
  have hper : WindowedBlock.PeriodicOn (((1 : ℕ) : ℝ) * Real.sqrt 2) 60 a (b + 1) := by
    intro i hi hib
    show dg _ (i + 60) = dg _ i
    rw [Nat.cast_one, one_mul, dg_cell, dg_cell, hiter i hi 60 (by omega),
      C.per _ (cell_bounds _ i).2.2 (H i (by omega) (by omega)) (hcyc i hi (by omega))]
  have := TrioComplexity.cap (m := 1) (by norm_num) (by norm_num) (p := 60) (by norm_num)
    (by omega) hper
  omega

end Walk

/-! ## The 46 depth-one keys (data from `experiments/depth_one_keys_gen.py --lean`) -/

/-- The 46 depth-one keys with their certificates `3 rank + phase` per cell. -/
def depthOne : List ((ℕ × ℕ × ℕ) × List ℕ) := [
  ((0, 3, 1), [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 3, 3, 0, 0, 0, 0, 2, 2, 2, 2, 2, 8, 9, 3, 0, 1, 1, 12, 6, 9, 3, 6, 6, 6, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 5, 6, 3, 0, 0, 0, 0, 12, 1, 1, 12, 9, 9, 3, 3, 0, 6, 0, 0, 3, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 6, 9, 3, 6, 6, 6, 0, 0, 0, 12, 9, 9, 3, 15, 12, 18, 21, 1]),
  ((0, 3, 4), [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 5, 8, 5, 2, 2, 2, 2, 2, 2, 2, 2, 8, 0, 0, 0, 1, 1, 12, 0, 6, 3, 6, 6, 6, 2, 2, 5, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 5, 11, 8, 5, 5, 5, 11, 0, 1, 1, 9, 9, 9, 0, 0, 0, 3, 0, 0, 0, 3, 3, 3, 3, 0, 0, 0, 0, 0, 2, 2, 0, 6, 3, 6, 6, 6, 0, 0, 0, 9, 9, 9, 0, 12, 12, 15, 18, 1]),
  ((1, 0, 2), [0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 3, 3, 2, 2, 2, 2, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 2, 2, 2, 0, 0, 6, 0, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 9, 6, 0, 0, 0, 0, 0, 0, 0, 5, 5, 2, 5, 5, 3, 9, 6, 6, 3, 3, 3, 3, 12, 0, 0, 0, 0, 0, 0, 12, 9, 6, 6, 15, 3, 0, 15, 12, 18, 6, 18, 21, 24, 1]),
  ((1, 0, 5), [0, 0, 0, 0, 0, 3, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 9, 0, 6, 3, 3, 3, 15, 12, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 3, 1, 15, 12, 2, 2, 2, 2, 2, 2, 0, 0, 6, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 12, 9, 6, 18, 15, 0, 0, 0, 0, 0, 1, 18, 0, 0, 0, 3, 9, 0, 6, 3, 3, 3, 15, 12, 21, 0, 0, 1, 21, 0, 12, 9, 6, 18, 24, 3, 0, 0, 0, 27, 6, 0, 30, 33, 1]),
  ((1, 1, 4), [1, 6, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 0, 0, 0, 1, 1, 6, 0, 0, 0, 0, 0, 0, 0, 0, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 2, 2, 2, 5, 5, 5, 0, 1, 1, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 3, 6, 3, 3, 3, 5, 8, 8, 2, 2, 2, 0, 0, 0, 6, 9, 6, 0, 0, 0, 3, 9, 12, 0, 6, 15, 9, 18, 1]),
  ((1, 3, 4), [1, 9, 6, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 5, 0, 0, 0, 1, 1, 15, 0, 6, 3, 9, 9, 6, 2, 2, 5, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 3, 0, 0, 0, 0, 2, 2, 2, 2, 2, 5, 5, 8, 0, 1, 1, 9, 12, 12, 0, 0, 0, 3, 0, 0, 0, 6, 6, 3, 3, 0, 0, 0, 0, 0, 2, 2, 0, 6, 3, 9, 9, 6, 0, 0, 0, 9, 12, 12, 0, 12, 15, 15, 18, 1]),
  ((1, 4, 2), [1, 9, 6, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 3, 3, 2, 2, 2, 2, 14, 14, 8, 8, 8, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 2, 2, 2, 0, 0, 0, 0, 0, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 9, 6, 0, 0, 0, 11, 11, 5, 5, 5, 5, 2, 5, 5, 0, 0, 6, 6, 3, 3, 3, 3, 12, 0, 0, 0, 0, 0, 0, 3, 9, 6, 6, 15, 0, 0, 6, 12, 18, 3, 15, 21, 24, 1]),
  ((1, 4, 5), [1, 9, 6, 6, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 3, 3, 3, 6, 12, 0, 0, 0, 8, 14, 2, 5, 5, 5, 2, 2, 2, 2, 8, 8, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 3, 9, 6, 9, 15, 2, 17, 8, 8, 5, 5, 11, 0, 0, 0, 2, 2, 2, 2, 2, 2, 3, 6, 12, 18, 0, 0, 0, 0, 0, 5, 5, 5, 9, 21, 0, 0, 0, 0, 24, 3, 0, 27, 30, 1]),
  ((1, 4, 6), [1, 9, 6, 6, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 3, 3, 3, 6, 12, 1, 1, 12, 0, 0, 0, 0, 3, 6, 5, 5, 2, 2, 5, 5, 8, 5, 8, 2, 2, 2, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 9, 6, 9, 1, 1, 0, 3, 9, 8, 5, 8, 11, 11, 5, 0, 0, 0, 0, 3, 3, 2, 2, 2, 2, 0, 0, 0, 0, 0, 2, 2, 2, 5, 5, 2, 2, 5, 5, 0, 0, 0, 0, 3, 1]),
  ((2, 1, 4), [1, 6, 3, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 11, 5, 5, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 6, 0, 3, 3, 3, 3, 3, 14, 8, 8, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 3, 9, 6, 6, 6, 17, 11, 5, 5, 5, 5, 0, 0, 0, 6, 12, 9, 0, 0, 0, 3, 9, 15, 0, 6, 18, 9, 21, 1]),
  ((2, 4, 1), [1, 3, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 6, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 3, 9, 3, 3, 3, 0, 0, 6, 3, 0, 0, 0, 0, 2, 2, 2, 2, 5, 5, 5, 2, 2, 5, 5, 5, 0, 0, 6, 12, 6, 3, 9, 3, 0, 0, 0, 0, 0, 0, 0, 3, 15, 9, 12, 3, 0, 0, 6, 18, 15, 3, 21, 18, 24, 1]),
  ((2, 4, 4), [1, 12, 9, 6, 6, 3, 0, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 5, 5, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 14, 8, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 3, 0, 3, 3, 3, 0, 0, 8, 8, 8, 2, 2, 2, 2, 2, 2, 2, 5, 5, 0, 0, 0, 5, 5, 5, 0, 0, 6, 6, 6, 3, 11, 11, 5, 5, 0, 0, 0, 0, 0, 3, 9, 9, 0, 0, 0, 0, 6, 12, 0, 3, 15, 6, 18, 1]),
  ((3, 3, 5), [1, 18, 15, 9, 3, 12, 6, 6, 0, 0, 9, 6, 3, 3, 3, 0, 0, 0, 0, 0, 0, 6, 3, 0, 0, 0, 0, 0, 0, 0, 5, 5, 2, 5, 5, 5, 5, 11, 11, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 8, 8, 8, 14, 14, 0, 6, 3, 0, 0, 0, 0, 0, 0, 0, 5, 5, 2, 5, 5, 0, 0, 0, 0, 0, 9, 6, 2, 2, 2, 8, 8, 8, 0, 0, 12, 0, 0, 0, 3, 15, 0, 18, 21, 1]),
  ((3, 4, 6), [1, 21, 18, 9, 15, 3, 6, 6, 12, 0, 0, 0, 3, 3, 3, 3, 9, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 3, 3, 6, 6, 12, 1, 1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 3, 3, 3, 3, 9, 6, 9, 1, 1, 0, 0, 0, 2, 2, 2, 2, 2, 2, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 2, 5, 5, 5, 5, 2, 2, 5, 8, 0, 0, 0, 0, 3, 1]),
  ((3, 5, 2), [1, 39, 36, 0, 33, 18, 0, 0, 0, 30, 15, 9, 2, 2, 2, 2, 2, 2, 9, 27, 12, 6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 6, 3, 24, 0, 9, 9, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 15, 9, 3, 0, 0, 0, 3, 21, 0, 0, 0, 6, 6, 0, 0, 0, 0, 0, 0, 0, 5, 5, 5, 2, 2, 2, 2, 2, 2, 2, 9, 9, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 15, 3, 18, 21, 1]),
  ((3, 6, 0), [0, 0, 0, 11, 8, 8, 8, 8, 5, 5, 5, 5, 2, 5, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 3, 6, 1, 1, 9, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 14, 11, 11, 8, 8, 8, 8, 5, 5, 0, 0, 0, 0, 0, 0, 0, 3, 6, 1, 1, 6, 6, 0, 0, 0, 0, 0, 0, 0, 17, 14, 11, 11, 8, 2, 0, 0, 0, 2, 2, 2, 2, 2, 2, 20, 14, 11, 2, 5, 0, 0, 0, 0, 0, 0, 0, 3, 6, 1]),
  ((3, 6, 1), [1, 3, 0, 0, 0, 0, 8, 5, 8, 5, 5, 5, 5, 5, 2, 2, 2, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 1, 1, 9, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 11, 11, 8, 8, 5, 8, 5, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 1, 6, 6, 0, 0, 0, 0, 0, 0, 0, 5, 14, 14, 11, 11, 2, 2, 2, 2, 0, 0, 0, 2, 2, 2, 17, 17, 14, 5, 5, 0, 0, 0, 0, 0, 0, 0, 3, 6, 1]),
  ((3, 6, 2), [1, 24, 21, 0, 15, 18, 0, 0, 0, 12, 15, 9, 5, 5, 5, 2, 2, 2, 6, 9, 12, 6, 6, 0, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 3, 6, 0, 9, 9, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 8, 8, 5, 2, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 6, 6, 0, 0, 0, 0, 0, 0, 0, 5, 5, 5, 11, 8, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 8, 14, 11, 5, 5, 0, 0, 0, 0, 0, 0, 0, 3, 6, 1]),
  ((3, 6, 3), [1, 12, 9, 9, 6, 0, 6, 6, 3, 0, 0, 0, 3, 3, 3, 0, 0, 0, 2, 2, 2, 8, 8, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 1, 1, 0, 5, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 0, 0, 0, 0, 0, 0, 0, 0, 6, 1, 1, 0, 0, 0, 2, 2, 2, 2, 2, 2, 5, 5, 5, 5, 8, 2, 2, 2, 2, 2, 2, 2, 5, 5, 5, 0, 0, 0, 5, 5, 0, 0, 0, 0, 0, 0, 0, 3, 6, 1]),
  ((3, 6, 5), [1, 21, 18, 9, 15, 12, 6, 6, 0, 12, 9, 6, 3, 3, 3, 0, 0, 0, 6, 9, 0, 6, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 6, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 0, 0, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 3, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 5, 5, 2, 5, 5, 2, 2, 2, 2, 5, 5, 5, 2, 2, 2, 8, 8, 8, 5, 8, 0, 0, 0, 0, 0, 0, 0, 3, 6, 1]),
  ((3, 6, 6), [1, 15, 12, 9, 9, 6, 6, 6, 6, 0, 3, 3, 3, 3, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 6, 1, 1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 3, 6, 1, 1, 0, 0, 0, 2, 2, 2, 2, 2, 2, 0, 0, 0, 2, 5, 2, 2, 2, 2, 2, 2, 2, 5, 5, 5, 2, 5, 8, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1]),
  ((3, 7, 2), [1, 24, 21, 0, 6, 18, 0, 0, 0, 3, 15, 9, 3, 3, 3, 0, 12, 1, 0, 0, 12, 6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 1, 0, 0, 0, 0, 0, 9, 9, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 6, 6, 1, 3, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 6, 6, 0, 0, 0, 0, 0, 0, 0, 5, 5, 5, 2, 2, 5, 5, 5, 2, 2, 2, 2, 0, 0, 0, 8, 8, 8, 8, 5, 5, 2, 11, 11, 11, 0, 0, 0, 0, 0]),
  ((3, 7, 5), [1, 18, 15, 9, 6, 12, 6, 6, 0, 3, 9, 6, 3, 3, 3, 0, 0, 0, 0, 0, 0, 6, 3, 0, 0, 0, 0, 0, 0, 0, 5, 5, 2, 5, 5, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 5, 5, 2, 5, 5, 5, 5, 5, 2, 2, 5, 5, 2, 2, 2, 8, 8, 8, 8, 5, 8, 0, 0, 0, 11, 0, 0, 0, 0, 0]),
  ((4, 0, 2), [0, 0, 0, 0, 0, 11, 0, 0, 0, 8, 5, 8, 8, 8, 8, 2, 2, 2, 5, 5, 2, 2, 5, 5, 5, 5, 5, 2, 5, 5, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 5, 5, 2, 5, 5, 0, 0, 0, 0, 0, 0, 0, 3, 6, 0, 0, 0, 0, 0, 0, 3, 3, 3, 6, 9, 3, 0, 6, 6, 12, 6, 9, 15, 18, 1]),
  ((4, 0, 5), [0, 0, 0, 0, 0, 11, 11, 11, 2, 5, 5, 8, 8, 8, 8, 0, 0, 0, 2, 2, 2, 2, 5, 5, 5, 2, 2, 5, 5, 5, 0, 0, 0, 0, 0, 0, 0, 6, 6, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 3, 1, 6, 6, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 3, 9, 9, 0, 0, 0, 0, 0, 1, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6, 12, 0, 0, 1, 12, 0, 3, 3, 3, 9, 15, 3, 0, 0, 0, 18, 6, 0, 21, 24, 1]),
  ((4, 1, 1), [1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 5, 5, 8, 5, 2, 5, 5, 5, 2, 2, 2, 2, 2, 2, 2, 5, 2, 0, 0, 0, 2, 2, 2, 2, 2, 2, 0, 0, 0, 1, 1, 6, 3, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 1, 6, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 3, 3, 3, 3, 3, 0, 6, 6, 6, 6, 9, 9, 12, 15, 1]),
  ((4, 1, 2), [1, 6, 3, 0, 0, 0, 0, 0, 0, 0, 8, 5, 8, 8, 8, 2, 2, 2, 5, 5, 5, 2, 2, 2, 2, 5, 5, 2, 5, 5, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 3, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 0, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 6, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 6, 0, 9, 6, 0, 0, 0, 3, 3, 3, 6, 9, 12, 0, 6, 6, 12, 15, 9, 18, 21, 1]),
  ((4, 1, 4), [1, 6, 3, 0, 0, 0, 0, 0, 0, 0, 5, 5, 0, 0, 0, 5, 5, 5, 2, 2, 2, 2, 2, 2, 2, 8, 5, 5, 5, 5, 2, 2, 2, 2, 2, 2, 0, 0, 0, 1, 1, 6, 0, 0, 0, 0, 0, 0, 0, 0, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 5, 5, 0, 1, 1, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 8, 8, 2, 2, 2, 0, 0, 0, 3, 3, 3, 0, 0, 0, 3, 6, 6, 0, 6, 9, 9, 12, 1]),
  ((4, 1, 5), [1, 6, 3, 0, 0, 0, 0, 0, 0, 0, 5, 5, 11, 14, 8, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 8, 11, 5, 5, 5, 0, 0, 0, 0, 0, 0, 0, 6, 6, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 2, 5, 8, 8, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 3, 9, 9, 0, 6, 3, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 0, 6, 6, 12, 9, 6, 2, 2, 2, 5, 5, 5, 9, 15, 12, 0, 0, 0, 18, 15, 0, 21, 24, 1]),
  ((4, 1, 6), [1, 6, 3, 0, 0, 0, 0, 0, 0, 0, 5, 5, 14, 17, 17, 2, 2, 2, 0, 0, 0, 2, 2, 2, 2, 11, 11, 14, 14, 5, 0, 0, 0, 0, 0, 0, 0, 6, 6, 1, 1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 5, 8, 5, 8, 8, 11, 11, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 3, 9, 1, 1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 2, 2, 2, 5, 5, 5, 5, 5, 8, 5, 8, 0, 0, 0, 0, 3, 1]),
  ((4, 1, 7), [1, 6, 3, 0, 0, 0, 0, 0, 0, 0, 5, 2, 11, 14, 20, 2, 2, 2, 2, 2, 2, 0, 0, 0, 2, 8, 11, 11, 14, 17, 0, 0, 0, 0, 0, 0, 0, 6, 6, 1, 1, 6, 3, 0, 0, 0, 0, 0, 0, 0, 5, 5, 8, 8, 8, 8, 11, 11, 14, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 3, 9, 1, 1, 6, 3, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 5, 2, 5, 5, 5, 5, 8, 8, 8, 8, 11, 0, 0, 0]),
  ((4, 2, 5), [1, 21, 18, 3, 15, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 9, 9, 2, 2, 2, 2, 2, 2, 2, 5, 5, 5, 0, 0, 0, 0, 0, 0, 0, 6, 6, 0, 0, 0, 21, 3, 0, 0, 0, 3, 9, 15, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 3, 9, 9, 0, 24, 3, 6, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6, 12, 27, 9, 2, 2, 2, 2, 2, 2, 9, 15, 30, 0, 0, 0, 18, 33, 0, 36, 39, 1]),
  ((4, 3, 1), [1, 3, 0, 0, 0, 0, 8, 5, 2, 2, 5, 5, 5, 5, 2, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 2, 2, 2, 2, 2, 2, 0, 0, 0, 1, 1, 9, 6, 9, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 1, 12, 6, 6, 3, 3, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 9, 3, 3, 3, 3, 0, 0, 0, 12, 6, 6, 3, 15, 9, 18, 21, 1]),
  ((4, 4, 2), [1, 21, 18, 0, 15, 3, 0, 0, 0, 12, 0, 0, 8, 8, 8, 2, 2, 2, 6, 9, 0, 0, 0, 0, 0, 5, 5, 2, 5, 5, 0, 0, 0, 0, 0, 0, 0, 3, 6, 0, 14, 14, 8, 8, 8, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 11, 11, 5, 5, 5, 5, 2, 5, 5, 0, 0, 0, 0, 0, 0, 0, 3, 6, 0, 0, 0, 0, 0, 0, 3, 3, 3, 6, 9, 0, 0, 6, 6, 12, 3, 9, 15, 18, 1]),
  ((5, 3, 3), [1, 18, 6, 15, 3, 0, 12, 6, 0, 0, 0, 0, 9, 9, 3, 0, 0, 0, 0, 0, 5, 5, 11, 11, 3, 6, 6, 6, 0, 0, 5, 5, 5, 0, 0, 0, 5, 5, 2, 2, 2, 2, 2, 2, 2, 8, 8, 8, 0, 0, 3, 3, 3, 0, 3, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 8, 14, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 5, 5, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 3, 0, 3, 6, 6, 9, 12, 1]),
  ((5, 3, 6), [1, 24, 18, 21, 3, 15, 18, 6, 0, 0, 3, 12, 9, 15, 3, 0, 0, 0, 0, 0, 0, 0, 3, 9, 3, 6, 12, 6, 0, 0, 5, 5, 5, 2, 2, 5, 5, 5, 2, 2, 2, 2, 0, 0, 0, 0, 3, 6, 0, 0, 3, 3, 3, 9, 3, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 6, 0, 0, 2, 2, 2, 2, 0, 0, 0, 0, 3, 1]),
  ((5, 6, 3), [1, 21, 9, 18, 6, 0, 15, 9, 3, 0, 0, 0, 9, 12, 6, 0, 0, 0, 5, 5, 5, 5, 11, 17, 6, 6, 6, 9, 3, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 8, 8, 14, 3, 3, 3, 3, 3, 0, 6, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 5, 5, 5, 11, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 3, 6, 1]),
  ((6, 3, 1), [1, 3, 0, 0, 0, 0, 5, 5, 2, 2, 5, 5, 2, 2, 2, 0, 0, 0, 0, 0, 2, 2, 2, 2, 3, 3, 0, 0, 0, 0, 5, 11, 11, 8, 5, 8, 9, 3, 0, 1, 1, 9, 6, 9, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 2, 2, 2, 8, 5, 8, 5, 5, 2, 2, 5, 5, 6, 3, 0, 0, 0, 0, 12, 1, 1, 12, 6, 3, 3, 3, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 3, 3, 6, 6, 9, 1]),
  ((6, 3, 2), [1, 30, 27, 0, 3, 24, 0, 0, 0, 0, 21, 9, 5, 5, 5, 0, 0, 0, 0, 0, 18, 12, 6, 3, 2, 2, 2, 2, 2, 2, 0, 0, 0, 11, 5, 5, 8, 8, 17, 2, 15, 9, 6, 9, 3, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 8, 8, 2, 2, 2, 2, 5, 5, 5, 2, 14, 8, 0, 0, 0, 12, 6, 3, 3, 3, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 3, 3, 6, 6, 9, 1]),
  ((6, 3, 5), [1, 24, 21, 15, 3, 18, 12, 6, 0, 0, 15, 6, 6, 9, 3, 0, 0, 0, 0, 0, 0, 12, 3, 3, 3, 3, 6, 6, 0, 0, 5, 5, 2, 5, 5, 5, 5, 11, 11, 0, 0, 0, 6, 9, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 3, 0, 0, 0, 0, 0, 2, 2, 2, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 8, 8, 8, 14, 14, 2, 2, 2, 2, 3, 3, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 6, 9, 1]),
  ((6, 4, 3), [1, 18, 15, 15, 12, 0, 12, 12, 9, 0, 0, 0, 6, 9, 9, 3, 6, 0, 2, 2, 0, 0, 0, 0, 0, 3, 3, 6, 6, 0, 0, 0, 3, 0, 0, 0, 12, 12, 9, 1, 1, 0, 8, 5, 5, 2, 2, 2, 2, 2, 0, 0, 0, 0, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 5, 2, 2, 6, 9, 9, 3, 6, 0, 15, 1, 1, 0, 0, 0, 5, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 3, 6, 9, 1]),
  ((6, 6, 3), [1, 18, 9, 15, 6, 0, 12, 9, 3, 0, 0, 0, 6, 9, 6, 0, 0, 0, 2, 2, 2, 8, 8, 5, 3, 3, 3, 6, 3, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 1, 1, 0, 5, 5, 5, 2, 2, 2, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 0, 0, 0, 0, 0, 0, 0, 0, 6, 1, 1, 0, 0, 0, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 6, 1]),
  ((6, 7, 2), [1, 33, 30, 0, 6, 27, 0, 0, 0, 3, 24, 18, 6, 9, 12, 0, 21, 1, 0, 0, 21, 12, 15, 3, 3, 3, 6, 0, 9, 3, 0, 0, 0, 18, 1, 0, 0, 0, 0, 0, 15, 18, 6, 9, 12, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 6, 0, 0, 2, 2, 2, 2, 2, 2, 12, 15, 1, 3, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 12, 15, 3, 3, 3, 6, 0, 9, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 3, 0, 0, 0, 0, 0]),
  ((6, 7, 5), [1, 24, 21, 18, 6, 18, 12, 15, 0, 3, 15, 6, 6, 9, 12, 0, 0, 0, 0, 0, 0, 12, 3, 3, 3, 3, 6, 6, 9, 3, 5, 5, 2, 5, 5, 0, 0, 0, 0, 0, 0, 0, 6, 9, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 3, 3, 0, 6, 0, 0, 2, 2, 2, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 2, 2, 2, 2, 3, 3, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0]),
  ((7, 4, 3), [1, 18, 15, 12, 12, 0, 9, 9, 9, 0, 0, 0, 6, 6, 6, 3, 6, 0, 2, 2, 0, 0, 0, 0, 0, 3, 3, 3, 3, 0, 0, 0, 3, 0, 0, 0, 9, 9, 9, 1, 1, 0, 11, 5, 5, 5, 8, 11, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 5, 2, 2, 6, 6, 6, 3, 6, 0, 12, 1, 1, 0, 0, 0, 8, 2, 2, 2, 2, 2, 2, 2, 2, 5, 8, 5, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ((7, 4, 6), [1, 21, 18, 12, 15, 3, 9, 9, 12, 0, 0, 0, 6, 6, 6, 3, 9, 6, 0, 0, 0, 0, 0, 0, 0, 3, 3, 3, 3, 3, 0, 0, 6, 0, 3, 3, 9, 9, 12, 1, 1, 12, 0, 0, 0, 0, 3, 6, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 6, 6, 6, 3, 9, 6, 12, 1, 1, 0, 3, 9, 8, 2, 2, 2, 2, 2, 0, 0, 0, 0, 3, 3, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
]

theorem depthOne_length : depthOne.length = 46 := by decide

/-- **All 46 certificates check.** -/
theorem all_certs : depthOne.all (fun p => certOK p.1 p.2) = true := by decide +kernel

/-- Avoiding the key at `n` puts the cell of `√2` in the allowed set. -/
theorem allowed_of_avoid {w : ℕ × ℕ × ℕ} {n : ℕ}
    (h1 : ¬ OccursAt 2 (Real.sqrt 2) (word3 w.1) n)
    (h3 : ¬ OccursAt 2 (3 * Real.sqrt 2) (word3 w.2.1) n)
    (h5 : ¬ OccursAt 2 (5 * Real.sqrt 2) (word3 w.2.2) n) :
    allowed w (cell (Real.sqrt 2) n) = true := by
  have o1 := occurs_code (m := 1) (Or.inl rfl) (Real.sqrt 2) n
  have o3 := occurs_code (m := 3) (Or.inr (Or.inl rfl)) (Real.sqrt 2) n
  have o5 := occurs_code (m := 5) (Or.inr (Or.inr rfl)) (Real.sqrt 2) n
  unfold allowed
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
  refine ⟨⟨fun h => h1 ?_, fun h => h3 ?_⟩, fun h => h5 ?_⟩
  · rw [← h]; simpa using o1
  · rw [← h]; simpa using o3
  · rw [← h]; simpa using o5

/-- **The 46 depth-one keys are excluded in every window `[N, 4N + 19)`**, for EVERY `N`: some
`n` in the window shows `w₁` in `√2`, or `w₃` in `3√2`, or `w₅` in `5√2`. -/
theorem depth_one_exclusion : ∀ p ∈ depthOne, ∀ N : ℕ, ∃ n, N ≤ n ∧ n < 4 * N + 19 ∧
    (OccursAt 2 (Real.sqrt 2) (word3 p.1.1) n ∨ OccursAt 2 (3 * Real.sqrt 2) (word3 p.1.2.1) n ∨
      OccursAt 2 (5 * Real.sqrt 2) (word3 p.1.2.2) n) := by
  intro p hp N
  by_contra hno
  push Not at hno
  rcases le_or_gt N 232 with hN | hN
  · obtain ⟨m, hm, Hm⟩ := TrioIntercepts.three_cover N (by omega)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    have hl : ∀ t, (word3 t).length = 3 := fun t => rfl
    rcases hm with rfl | rfl | rfl
    · obtain ⟨i, h1, h2, h3⟩ := Hm (word3 p.1.1) (hl _) (word3_digits _)
      exact (hno i h1 h2).1 (by simpa using h3)
    · obtain ⟨i, h1, h2, h3⟩ := Hm (word3 p.1.2.1) (hl _) (word3_digits _)
      exact (hno i h1 h2).2.1 (by simpa using h3)
    · obtain ⟨i, h1, h2, h3⟩ := Hm (word3 p.1.2.2) (hl _) (word3_digits _)
      exact (hno i h1 h2).2.2 (by simpa using h3)
  · have C := cert_of (List.all_eq_true.1 all_certs p hp)
    exact long_avoid_false C (N := N) (E := 4 * N + 19)
      (fun n h1 h2 => allowed_of_avoid (hno n h1 h2).1 (hno n h1 h2).2.1 (hno n h1 h2).2.2)
      (by omega)

end NormalNumbers.SqrtTwoRoutes.DepthOneKeys
