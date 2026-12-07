/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FiveWindow

/-!
# One signed statistic drifts on every subwindow of a failing window

If no member of `x, 3x, 5x`
has all eight triples starting in `[N, N + T]`, the covering argument of `FiveWindow` picks ONE
key and ONE certificate `c` for the whole window; the telescope then applies on every subwindow.
So the single signed count

  `signed c x M L = w1 (2 S_x - L) + w3 (2 S_3x - L) + w5 (2 S_5x - L)`
  `  + p1 (4 P_x - L) + p5 (4 P_5x - L)`

(one-counts `S` and overlapping `11` counts `P` over the starts `[M, M + L)`) satisfies
`signed c x (N + u) (v - u) ≥ slope (v - u) - span` for EVERY `0 ≤ u ≤ v ≤ T` (`chain_drift`).

* **`SubwindowEscape x N T`** (the named target, the negation of that disjunction): for every key
  `i < 512` and every certificate `c` of it, SOME subwindow `[N + u, N + v)` has
  `signed c x (N + u) (v - u) < slope (v - u) - span`.  `member_of_subwindows`: it forces one
  member to show all eight triples in `[N, N + T]`.  Different certificates may use different
  subwindows, and no simultaneous return of the five counts at any one scale is needed;
  `five_window` is the special case `u = 0, v = T` with all five counts near their means.
* Size (numerics, `chain_certs.json`): 718 certificates, 133 distinct normalized directions
  `w / slope` (127 primitive integer weight vectors), `span / slope ≤ 34`.

**Weight.**  A reformulation with the same finite certificates, aimed at arithmetic inputs: one
signed digit statistic of `x, 3x, 5x` must lose its drift on some subwindow.  On a fixed finite
window `SubwindowEscape` for `√2` is a finite computation (`SqrtTwoFirstEscape`: it holds on
`[0, 67]` and fails for `T ≤ 66`); for arbitrarily late or prescribed growing windows it is OPEN.
A survival census (numerics): 196 of the 718 constraints lose on every irrational tail
(five normalized directions), the other 522 admit irrational controls with permanent drift.
-/

namespace NormalNumbers.SqrtTwoRoutes.FiveWindow

open NormalNumbers TriplePin TrioMaximalComponents UniversalEscapeWord
open DepthOneKeys hiding allowed
open BalanceDrift (nx step_bit)
open LocalWindow (allowed winOnes winPairs)

/-- The signed weighted count of certificate `c` over the starts `[M, M + L)`. -/
noncomputable def signed (c : FCert) (x : ℝ) (M L : ℕ) : ℤ :=
  c.w1 * (2 * (winOnes ((1 : ℕ) * x) M L : ℤ) - L) +
    c.w3 * (2 * (winOnes ((3 : ℕ) * x) M L : ℤ) - L) +
    c.w5 * (2 * (winOnes ((5 : ℕ) * x) M L : ℤ) - L) +
    c.p1 * (4 * (winPairs ((1 : ℕ) * x) M L : ℤ) - L) +
    c.p5 * (4 * (winPairs ((5 : ℕ) * x) M L : ℤ) - L)

theorem signed_eq (c : FCert) (x : ℝ) (M L : ℕ) :
    signed c x M L = ∑ t ∈ Finset.range L, c.score (cell x (M + t)) := (sum_score c x M L).symm

/-- **Drift on a subwindow** for a certificate whose mask holds the window. -/
theorem drift_sub {i : ℕ} {c : FCert} (hc : c.check i = true) {x : ℝ} {N T : ℕ}
    (hA : ∀ n, N ≤ n → n ≤ N + T → allowed i (cell x n) = true)
    (hM : ∀ n, N ≤ n → n ≤ N + T → c.inM (cell x n) = true) {u v : ℕ} (huv : u ≤ v)
    (hv : v ≤ T) : (c.slope : ℤ) * (v - u : ℕ) - c.span ≤ signed c x (N + u) (v - u) := by
  set L := v - u
  have hstep : ∀ j < L, c.pot (cell x (N + u + (j + 1))) - c.pot (cell x (N + u + j)) ≤
      c.score (cell x (N + u + j)) - c.slope := by
    intro j hj
    obtain ⟨b, hb, e⟩ := step_bit x (N + u + j)
    rw [show N + u + (j + 1) = N + u + j + 1 by ring, e]
    exact c.check_edge hc (cell_bounds x _).2.2 hb (hA _ (by omega) (by omega))
      (hM _ (by omega) (by omega)) (by rw [← e]; exact hA _ (by omega) (by omega))
      (by rw [← e]; exact hM _ (by omega) (by omega))
  have ht := LocalWindow.telescope_lt (fun j => c.score (cell x (N + u + j)))
    (fun j => c.pot (cell x (N + u + j))) c.slope L hstep
  have h0 : c.pot (cell x (N + u + 0)) ≤ c.span :=
    c.check_span hc (cell_bounds x _).2.2 (hA _ (by omega) (by omega)) (hM _ (by omega) (by omega))
  have h1 := c.pot_nonneg (cell x (N + u + L))
  rw [signed_eq]
  linarith

/-- **One certificate for the whole failing window**: its signed count drifts on every
subwindow. -/
theorem chain_drift {x : ℝ} {N T : ℕ} (h : ¬ Member x N T) :
    ∃ i < 512, ∃ c ∈ (keyData i).certs, ∀ u v, u ≤ v → v ≤ T →
      (c.slope : ℤ) * (v - u : ℕ) - c.span ≤ signed c x (N + u) (v - u) := by
  obtain ⟨i, hi, hA⟩ := LocalWindow.key_of_missing h
  have hok := all_ok i hi
  obtain ⟨c, hcm, hM⟩ := cover hok (f := fun k => cell x (N + k)) (T := T)
    (fun k => (cell_bounds x _).2.2)
    (fun k _ => by
      obtain ⟨b, hb, e⟩ := step_bit x (N + k)
      exact ⟨b, hb, by simpa [add_assoc] using e⟩)
    (fun k hk => hA _ (by omega) (by omega))
  have hcc : c.check i = true := by
    simp only [KeyData.ok, Bool.and_eq_true, List.all_eq_true] at hok
    exact hok.1 c hcm
  refine ⟨i, hi, c, hcm, fun u v huv hv => drift_sub hcc hA (fun n h1 h2 => ?_) huv hv⟩
  have := hM (n - N) (by omega)
  rwa [show N + (n - N) = n by omega] at this

/-- **The named target**: every certificate loses its drift on some subwindow. -/
def SubwindowEscape (x : ℝ) (N T : ℕ) : Prop :=
  ∀ i < 512, ∀ c ∈ (keyData i).certs, ∃ u v, u ≤ v ∧ v ≤ T ∧
    signed c x (N + u) (v - u) < (c.slope : ℤ) * (v - u : ℕ) - c.span

/-- **`SubwindowEscape` forces one member with all eight triples in `[N, N + T]`.** -/
theorem member_of_subwindows {x : ℝ} {N T : ℕ} (h : SubwindowEscape x N T) : Member x N T := by
  by_contra hm
  obtain ⟨i, hi, c, hc, hd⟩ := chain_drift hm
  obtain ⟨u, v, huv, hv, hlt⟩ := h i hi c hc
  exact absurd (hd u v huv hv) (not_le.2 hlt)

end NormalNumbers.SqrtTwoRoutes.FiveWindow
