/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.MenuCertChecker
import NormalNumbers.SqrtTwoRoutes.TrioLanguageWords

/-!
# Menu cell grids with wider successor fields, and real orbits as walks on them

`MenuCert.Data` packs the successor range `[A i, B i)` in 13-bit fields, so it
holds at most `8191` cells; the eighteen-menu grid has `15640`.  **`Grid`** is the grid half of
`MenuCert.Data` (`menu, D, K, PB, Pt, Ab, Bb, Lab`, no branching tree) with the successor width
`AW` as a field; `cellOK` and `globalOK` are `MenuCert.Data.cellOK` / `globalOK` verbatim.
**`itinerary`** is `MenuGridWalk.itinerary` with `Data` replaced by
`Grid`, proof unchanged: every real `x` walks along `links`, and the cell readout gives the
leading triple of every `m x`.
-/

namespace NormalNumbers.SqrtTwoRoutes.MenuGridWide
open NormalNumbers MenuCert PowThreeBridge RecurrentComplexity TwoFrequency

/-- A menu cell grid: breakpoints `Pt` (`PB` bits), successor ranges `Ab`, `Bb` (`AW` bits). -/
structure Grid where
  menu : List ℕ
  D : ℕ
  K : ℕ
  PB : ℕ
  Pt : ℕ → ℕ
  AW : ℕ
  Ab : ℕ → ℕ
  Bb : ℕ → ℕ
  Lab : List (ℕ → ℕ)

namespace Grid

variable (d : Grid)

def P (i : ℕ) : ℕ := rdb d.PB d.Pt i
def A (i : ℕ) : ℕ := rdb d.AW d.Ab i
def B (i : ℕ) : ℕ := rdb d.AW d.Bb i
def lab (k i : ℕ) : ℕ := rdb 3 (d.Lab.getD k fun _ => 0) i
def mul (k : ℕ) : ℕ := d.menu.getD k 0

def cellOK (i : ℕ) : Bool :=
  decide (d.P i < d.P (i + 1)) &&
  (List.range d.menu.length).all (fun k =>
    decide ((8 * d.mul k * d.P (i + 1) - 1) / d.D ≤ 8 * d.mul k * d.P i / d.D) &&
    d.lab k i == 8 * d.mul k * d.P i / d.D % 8) &&
  !(decide (2 * d.P i < d.D) && decide (d.D < 2 * d.P (i + 1))) &&
  (let s := if 2 * d.P (i + 1) ≤ d.D then 0 else d.D
   d.P (d.A i) == 2 * d.P i - s && d.P (d.B i) == 2 * d.P (i + 1) - s &&
     decide (d.A i < d.B i) && decide (d.B i ≤ d.K))

def globalOK : Bool :=
  d.P 0 == 0 && d.P d.K == d.D && decide (0 < d.K) && decide (0 < d.menu.length) &&
    d.menu.all (fun m => decide (0 < m)) && (List.range d.K).all d.cellOK

end Grid

variable (d : Grid)
open Grid

/-- The cell graph's edges. -/
def links (u v : ℕ) := u < d.K ∧ v < d.K ∧ d.A u ≤ v ∧ v < d.B u

theorem globalOK_spec (h : d.globalOK = true) :
    d.P 0 = 0 ∧ d.P d.K = d.D ∧ 0 < d.K ∧ 0 < d.menu.length ∧ (∀ m ∈ d.menu, 0 < m) ∧
      ∀ i < d.K, d.cellOK i = true := by
  simpa [globalOK, Bool.and_eq_true, List.all_eq_true, and_assoc] using h

theorem cellOK_spec {i : ℕ} (h : d.cellOK i = true) :
    d.P i < d.P (i + 1) ∧
    (∀ k < d.menu.length, (8 * d.mul k * d.P (i + 1) - 1) / d.D ≤ 8 * d.mul k * d.P i / d.D ∧
      d.lab k i = 8 * d.mul k * d.P i / d.D % 8) ∧
    ¬ (2 * d.P i < d.D ∧ d.D < 2 * d.P (i + 1)) ∧
    d.P (d.A i) = 2 * d.P i - (if 2 * d.P (i + 1) ≤ d.D then 0 else d.D) ∧
    d.P (d.B i) = 2 * d.P (i + 1) - (if 2 * d.P (i + 1) ≤ d.D then 0 else d.D) ∧
    d.A i < d.B i ∧ d.B i ≤ d.K := by
  simp only [cellOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    beq_iff_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  obtain ⟨⟨⟨h4, h5⟩, h6⟩, h7⟩ := h4
  exact ⟨h1, h2, by simpa using h3, h4, h5, h6, h7⟩

private theorem locate (hg : d.globalOK = true) {q : ℕ} (hq : q < d.D) :
    ∃ i < d.K, d.P i ≤ q ∧ q < d.P (i+1) := by
  obtain ⟨h0,hK,kpos,_⟩ := globalOK_spec d hg
  have endhit : q < d.P ((d.K-1)+1) := by rwa [show d.K-1+1=d.K by omega,hK]
  let ex : ∃ i, q < d.P (i+1) := ⟨_,endhit⟩
  let i := Nat.find ex
  have upper : q < d.P (i+1) := Nat.find_spec ex
  have bound : i ≤ d.K-1 := Nat.find_min' ex endhit
  refine ⟨i,by omega,?_,upper⟩
  by_cases hi : i=0
  · simp [hi,h0]
  · have h := Nat.find_min ex (show i-1 < i by omega)
    rwa [show i-1+1=i by omega,not_lt] at h

private theorem ordered (hg : d.globalOK = true) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ d.K) :
    d.P i ≤ d.P j := by
  induction hij with
  | refl => exact Nat.le_refl _
  | @step j h ih =>
    have h' := (cellOK_spec d ((globalOK_spec d hg).2.2.2.2.2 j (by omega))).1
    exact (ih (by omega)).trans h'.le

/-- The breakpoints are monotone (public form of `ordered`). -/
theorem P_mono (hg : d.globalOK = true) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ d.K) :
    d.P i ≤ d.P j := ordered d hg hij hj

/-- The breakpoints are strictly increasing. -/
theorem P_strict (hg : d.globalOK = true) {i j : ℕ} (hij : i < j) (hj : j ≤ d.K) :
    d.P i < d.P j :=
  (cellOK_spec d ((globalOK_spec d hg).2.2.2.2.2 i (by omega))).1.trans_le
    (ordered d hg hij hj)

private theorem step_bucket (hg : d.globalOK = true) (_hd : 0 < d.D) {i j q q' : ℕ}
    (hi : i < d.K) (hj : j < d.K) (hq : d.P i ≤ q ∧ q < d.P (i+1))
    (hq' : d.P j ≤ q' ∧ q' < d.P (j+1)) (hraw : q' = 2*q%d.D ∨ q'=(2*q+1)%d.D) :
    d.A i ≤ j ∧ j < d.B i := by
  obtain ⟨_,_,hn,hA,hB,hab,hbk⟩ := cellOK_spec d ((globalOK_spec d hg).2.2.2.2.2 i hi)
  have last := (globalOK_spec d hg).2.1
  have hmax : d.P (i+1) ≤ d.D := last ▸ ordered d hg (i:=i+1) (j:=d.K) (by omega) (by omega)
  obtain ⟨b,hb,eq⟩ : ∃ b ≤ 1, q'=(2*q+b)%d.D := by
    rcases hraw with h|h
    · exact ⟨0,by decide,by simpa using h⟩
    · exact ⟨1,by decide,h⟩
  have brackets : d.P (d.A i) ≤ q' ∧ q' < d.P (d.B i) := by
    by_cases hhalf : 2*d.P (i+1) ≤ d.D
    · rw [if_pos hhalf,Nat.sub_zero] at hA hB
      rw [eq,Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [if_neg hhalf] at hA hB
      have ge : d.D ≤ 2*q+b := by omega
      rw [eq,Nat.mod_eq_sub_mod ge,Nat.mod_eq_of_lt (by omega)]
      omega
  constructor
  · by_contra! e
    have := ordered d hg (i:=j+1) (j:=d.A i) (by omega) (by omega)
    omega
  · by_contra! e
    have := ordered d hg e hj.le
    omega

private theorem interval_cell (x : ℝ) (n m D a b : ℕ) (hm : 0 < m) (hD : 0 < D)
    (ha : a ≤ cellQ D x n) (hb : cellQ D x n < b) (hfit : (m*b-1)/D ≤ m*a/D) :
    cellQ m x n = m*a/D := by
  have h0 := cellQ_bounds D x n
  have hl : (a:ℝ) ≤ D*orb x n := (by exact_mod_cast ha : (a:ℝ) ≤ cellQ D x n).trans h0.1
  have hu : (D:ℝ)*orb x n < b := h0.2.trans_le (by exact_mod_cast (show cellQ D x n+1 ≤ b by omega))
  have low := Nat.div_mul_le_self (m*a) D
  have hh := Nat.lt_mul_div_succ (m*b-1) hD
  have high : m*b ≤ D*(m*a/D+1) := by
    have bound : D*((m*b-1)/D+1) ≤ D*(m*a/D+1) := Nat.mul_le_mul_left D (Nat.succ_le_succ hfit)
    omega
  have loR : (↑(m*a/D):ℝ)*D ≤ (m:ℝ)*a := by exact_mod_cast low
  have hiR : (m:ℝ)*b ≤ (D:ℝ)*(↑(m*a/D)+1) := by exact_mod_cast high
  have dm : 0 < (D:ℝ) := by exact_mod_cast hD
  have mm : 0 < (m:ℝ) := by exact_mod_cast hm
  have hzn : 0 ≤ orb x n := Int.fract_nonneg _
  apply (Nat.floor_eq_iff (mul_nonneg mm.le hzn)).2
  constructor
  · apply le_of_mul_le_mul_right _ dm
    calc
      _ ≤ (m:ℝ)*a := loR
      _ ≤ (m:ℝ)*(D*orb x n) := mul_le_mul_of_nonneg_left hl mm.le
      _ = _ := by ring
  · apply lt_of_mul_lt_mul_right _ dm.le
    calc
      _ = (m:ℝ)*(D*orb x n) := by ring
      _ < (m:ℝ)*b := mul_lt_mul_of_pos_left hu mm
      _ ≤ _ := by simpa [mul_comm] using hiR

/-- Half-open cells work for rational and irrational orbits alike. -/
theorem itinerary (hg : d.globalOK = true) (hD : 0 < d.D) (x : ℝ) :
    ∃ s : ℕ → ℕ, (∀ n, s n < d.K) ∧ (∀ n, links d (s n) (s (n+1))) ∧
    (∀ k : Fin d.menu.length, ∀ n, qk ((d.mul k:ℝ)*x) 3 n = d.lab k (s n)) ∧
    ∀ k : Fin d.menu.length, ∀ n, cellQ (8*d.mul k) x n = 8*d.mul k*d.P (s n)/d.D := by
  choose s small lower upper using fun n => locate d hg (cellQ_lt hD x n)
  have actual (k : Fin d.menu.length) (n : ℕ) := ((cellOK_spec d
    ((globalOK_spec d hg).2.2.2.2.2 (s n) (small n))).2.1 k k.isLt)
  have positive (k : Fin d.menu.length) : 0 < d.mul k := by
    apply (globalOK_spec d hg).2.2.2.2.1
    simp [Grid.mul]
  have exactCell (k : Fin d.menu.length) (n : ℕ) :=
    interval_cell x n (8*d.mul k) d.D (d.P (s n)) (d.P (s n+1))
      (by have := positive k; omega) hD (lower n) (upper n) (actual k n).1
  refine ⟨s,small,fun n => ⟨small n,small (n+1),step_bucket d hg hD (small n) (small (n+1))
    ⟨lower n,upper n⟩ ⟨lower (n+1),upper (n+1)⟩ (cellQ_step hD x n)⟩,?_,exactCell⟩
  intro k n
  rw [qk_cell x (w:=3) (m:=d.mul k) (k:=1) (Q:=8*d.mul k) (by decide) (by simp) n,exactCell,(actual k n).2]
  simp

end NormalNumbers.SqrtTwoRoutes.MenuGridWide
