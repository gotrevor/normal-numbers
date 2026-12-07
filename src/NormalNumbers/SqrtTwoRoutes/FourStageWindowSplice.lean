/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FourStagePathValue
import NormalNumbers.SqrtTwoRoutes.FourStageShells

/-!
# Minimum crossing gaps and spaced window values

Read `FourStagePathValue.lean`.

* `dist`, `dist_table` (kernel): shortest distances from zero on the `16` live states.
* **`spacing`**: on a complete live path the crossings satisfy the minimum gaps `2` and `6` and the
  last crossing deadline.  (`OneThirtyoneThirtythreeSpacing` gives the exact residues mod `5`.)
* **`spaced_window_value`**: `FourStagePathValue.window_value` with those spacings.

**Weight.**  The combinatorial input the four-stage upper needs; no arithmetic.
-/

namespace NormalNumbers.SqrtTwoRoutes.FourStageWindowSplice
open NormalNumbers TriplePin RigidCert OneThirtyoneThirtythreeWindow FourStagePathValue
open TwoFrequency FourStageShells

/-- Shortest distance from the zero state to each reachable state. -/
def dist (s : PS) : ℕ :=
  match (label s).1 with
  | 0 => 0 | 3 => 1 | 6 => 2 | 12 | 15 => 3 | 24 | 30 => 4
  | 48 | 60 => 5 | 96 | 120 => 6 | 54 => 7 | 108 => 8
  | 31 => 9 | 62 => 10 | _ => 11

theorem dist_table : (liveA 6 3).all (fun s => (liveA 6 3).all fun t =>
    decide (s∈succsE t → dist t ≤ dist s+1 ∧
      (label s).2 ≤ (label t).2 ∧
      ((label s).2<1 ∧ 1≤(label t).2 → dist s=0) ∧
      ((label s).2<2 ∧ 2≤(label t).2 → dist s=2) ∧
      ((label s).2<3 ∧ 3≤(label t).2 → dist s=8))) = true := by decide +kernel

theorem spacing {π : ℕ → PS} (live : ∀ i, π i ∈ liveA 6 3)
    (edge : ∀ i, π i ∈ succsE (π (i+1))) {a b c m : ℕ} (term : π m ∈ tenC)
    (ha : (label (π a)).2<1 ∧ 1≤(label (π (a+1))).2)
    (hb : (label (π b)).2<2 ∧ 2≤(label (π (b+1))).2)
    (hc : (label (π c)).2<3 ∧ 3≤(label (π (c+1))).2) :
    a+2≤b ∧ b+6≤c ∧ c < m := by
  have chk := dist_table
  simp only [List.all_eq_true,decide_eq_true_eq] at chk
  have ok (i : ℕ) := chk _ (live i) _ (live (i+1)) (edge i)
  have mono : Monotone (fun i => (label (π i)).2) := monotone_nat_of_le_succ fun i => (ok i).2.1
  have ab : a≤b := by
    by_contra! h
    have := mono (show b+1≤a by omega)
    dsimp at this; omega
  have bc : b≤c := by
    by_contra! h
    have := mono (show c+1≤b by omega)
    dsimp at this; omega
  have reach (i j : ℕ) (h : i≤j) : dist (π j) ≤ dist (π i)+(j-i) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    induction k with
    | zero => simp
    | succ k ih =>
      have inc := (ok (i+k)).1
      rw [Nat.add_assoc] at inc
      have prev := ih (by omega)
      omega
  have rab := reach a b ab
  have rbc := reach b c bc
  have da := (ok a).2.2.1 ha
  have db := (ok b).2.2.2.1 hb
  have dc := (ok c).2.2.2.2 hc
  refine ⟨by omega,by omega,?_⟩
  by_contra! cm
  have h := mono cm
  dsimp at h
  have := level_terminal term
  omega

theorem spaced_window_value (y : ℝ) (lo hi : ℕ) (hw : lo+3 < hi-9)
    (legal : ∀ j, lo ≤ j → j < hi → Legal13 y j) :
    ∃ a b c k : ℕ, a+2≤b ∧ b+6≤c ∧ c < (hi-9-(lo+3))+22 ∧ k < 2^11 ∧
      |((k:ℝ)+orb y (lo+3))/2^11 -
        (1/(124*2^a)+1/(124*2^b)+1/(372*2^c))| <
        1/(2:ℝ)^(hi-9-(lo+3)+11) := by
  let r := lo+3
  let n := hi-9-r
  obtain ⟨π,live,edge,start,finish,matchW⟩ := window_factor13133 y lo hi hw legal
  obtain ⟨a,b,c,ha,hb,hc,bound,step,val⟩ := path_value π live edge start (finish (n+22) le_rfl)
  let w := tail π a b c
  obtain ⟨k,hk⟩ := prefix_value π w step 11
  have b0 := bound 0
  have b11 := bound 11
  change (2:ℝ)^11*w 0 = k+w 11 at hk
  change 0≤w 0 ∧ w 0<1 at b0
  change 0≤w 11 ∧ w 11<1 at b11
  obtain ⟨ab,bc,cm⟩ := spacing live edge (finish (n+22) le_rfl) ((ha a).mpr rfl) ((hb b).mpr rfl)
    ((hc c).mpr rfl)
  refine ⟨a,b,c,k,ab,bc,cm,?_,?_⟩
  · have small : (k:ℝ) < 2048 := by norm_num at hk; linarith [b0.2,b11.1]
    have kn : k < 2048 := by exact_mod_cast small
    exact kn
  have same (i : ℕ) (lt : i<n) : 2*w (11+i) = dg y (r+i) + w (11+(i+1)) := by
    have matchS := matchW (r+i) (by dsimp [r]; omega) (by dsimp [n,r] at lt ⊢; omega)
    have bit := congrArg PS.y0 matchS
    change dg y (r+i) = (π (r+i-(lo+3)+11)).y0 at bit
    rw [show r+i-(lo+3)+11 = 11+i by dsimp [r]; omega] at bit
    rw [bit]
    exact step (11+i)
  have err := factor_error y w r 11 n bound same
  change |((k:ℝ)+orb y r)/2^11 - _| < 1/(2:ℝ)^(n+11)
  rw [←val]
  change |((k:ℝ)+orb y r)/2^11 - w 0| < _
  rw [show ((k:ℝ)+orb y r)/2^11 - w 0 = (orb y r-w 11)/2^11 by
    norm_num at hk ⊢; linarith, abs_div,abs_of_pos (by positivity : (0:ℝ)<2^11),pow_add]
  simpa only [div_div] using div_lt_div_of_pos_right err (show 0<(2:ℝ)^11 by positivity)

end NormalNumbers.SqrtTwoRoutes.FourStageWindowSplice
