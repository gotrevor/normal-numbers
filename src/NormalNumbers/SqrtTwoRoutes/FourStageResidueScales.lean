/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FourStageWindowSplice
import NormalNumbers.SqrtTwoRoutes.OneThirtyoneThirtythreeSpacing

/-!
# The later splice scales of a `{1, 31, 33}` window are powers of `32`

Read `FourStageWindowSplice.lean` and `OneThirtyoneThirtythreeSpacing.lean`.

`FourStageWindowSplice.spaced_window_value` puts every legal window near
`1/(124·2^a) + 1/(124·2^b) + 1/(372·2^c)`, which is `fullQ S T U / 124` with `S = 2^a`,
`T = 2^(b−a−2)`, `U = 2^(c−b−6)`.  The exact crossing spacings fix `b − a − 2` and `c − b − 6` as
multiples of `5`.

* `label_stage` (kernel): the level `(label s).2` is the stage of
  `OneThirtyoneThirtythreeSpacing` on every live state.
* `jump_cross`: an edge where the level rises past `k` is the crossing `Xₖ`.
* **`residue_window_value`**: every legal window is within `2^(−n−11)` of
  `1/(124·2^a) + 1/(124·2^(a+2+5α)) + 1/(372·2^(a+8+5α+5β))`, with `a + 8 + 5α + 5β < n + 22`.
* **`residue_fullQ`**: that number is `fullQ (2^a) (32^α) (32^β) / 124`.

**Weight.**  A restriction on the shapes the four-stage arithmetic must handle: `T` and `U` are
powers of `32`, so `T ≡ U ≡ 1 (mod 31)`, and `T/U` is a power of `32`.  The proved upper
(`FourStageSeven.uniform_seven`) holds for arbitrary dyadic `T, U`.  Whether the
restriction lowers its coefficient is OPEN.
-/

namespace NormalNumbers.SqrtTwoRoutes.FourStageResidueScales

open NormalNumbers TriplePin RigidCert TwoFrequency OneThirtyoneThirtythreeWindow
open FourStagePathValue FourStageWindowSplice FourStageShells OneThirtyoneThirtythreeSpacing

theorem label_stage_cert : (liveA 6 3).all (fun s => (label s).2 == stage s) = true := by
  decide +kernel

theorem label_stage {s : PS} (hs : s ∈ liveA 6 3) : (label s).2 = stage s := by
  have h := List.all_eq_true.1 label_stage_cert s hs
  simpa using h

/-- An edge across which the stage rises past `k` is the crossing `Xₖ`. -/
theorem jump_cross {s t : PS} (hs : s ∈ liveA 6 3) (ht : t ∈ liveA 6 3) (hst : s ∈ succsE t)
    {k : ℕ} (h : stage s < k ∧ k ≤ stage t) : crossE s t = k := by
  obtain ⟨-, -, hx⟩ := edge_step hs ht hst
  by_cases h0 : crossE s t = 0
  · have hc := spacingCert
    unfold SpacingCert at hc
    have h2 := (List.all_eq_true.1 ((List.all_eq_true.1 hc) s hs)) t ht
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h2
    rcases h2 with h2 | h2
    · exact absurd hst h2
    · unfold EdgeOK at h2
      rw [if_pos h0] at h2
      simp only [Bool.and_eq_true, beq_iff_eq] at h2
      omega
  · obtain ⟨e1, e2⟩ := hx h0
    omega

theorem cross_one {s t : PS} (h : crossE s t = 1) : s = x1s ∧ t = x1t := by
  unfold crossE at h; split_ifs at h with h1 h2 h3 <;> first | exact h1 | omega

theorem cross_two {s t : PS} (h : crossE s t = 2) : s = x2s ∧ t = x2t := by
  unfold crossE at h; split_ifs at h with h1 h2 h3 <;> first | exact h2 | omega

theorem cross_three {s t : PS} (h : crossE s t = 3) : s = x3s ∧ t = x3t := by
  unfold crossE at h; split_ifs at h with h1 h2 h3 <;> first | exact h3 | omega

/-- **Residue window value**: the later scales of the approximating splice are powers of `32`. -/
theorem residue_window_value (y : ℝ) (lo hi : ℕ) (hw : lo+3 < hi-9)
    (legal : ∀ j, lo ≤ j → j < hi → Legal13 y j) :
    ∃ a α β k : ℕ, a+8+5*α+5*β < (hi-9-(lo+3))+22 ∧ k < 2^11 ∧
      |((k:ℝ)+orb y (lo+3))/2^11 -
        (1/(124*2^a)+1/(124*2^(a+2+5*α))+1/(372*2^(a+8+5*α+5*β)))| <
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
  obtain ⟨-,-,cm⟩ := spacing live edge (finish (n+22) le_rfl) ((ha a).mpr rfl) ((hb b).mpr rfl)
    ((hc c).mpr rfl)
  have jump (i k : ℕ) (h : (label (π i)).2 < k ∧ k ≤ (label (π (i+1))).2) :
      crossE (π i) (π (i+1)) = k := by
    rw [label_stage (live i), label_stage (live (i+1))] at h
    exact jump_cross (live i) (live (i+1)) (edge i) h
  have x1 := cross_one (jump a 1 ((ha a).mpr rfl))
  have x2 := cross_two (jump b 2 ((hb b).mpr rfl))
  have x3 := cross_three (jump c 3 ((hc c).mpr rfl))
  obtain ⟨α, hα⟩ := spacing12 π live edge x1 x2
  obtain ⟨β, hβ⟩ := spacing23 π live edge x2 x3
  refine ⟨a,α,β,k,by omega,?_,?_⟩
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
  rw [show a+2+5*α = b by omega, show a+8+5*α+5*β = c by omega, ←val]
  change |((k:ℝ)+orb y r)/2^11 - w 0| < _
  rw [show ((k:ℝ)+orb y r)/2^11 - w 0 = (orb y r-w 11)/2^11 by
    norm_num at hk ⊢; linarith, abs_div,abs_of_pos (by positivity : (0:ℝ)<2^11),pow_add]
  simpa only [div_div] using div_lt_div_of_pos_right err (show 0<(2:ℝ)^11 by positivity)

/-- The residue splice is `fullQ (2^a) (32^α) (32^β)` up to the normalization `124`. -/
theorem residue_fullQ (a α β : ℕ) :
    124*(1/(124*(2:ℝ)^a)+1/(124*2^(a+2+5*α))+1/(372*2^(a+8+5*α+5*β))) =
      fullQ ((2:ℝ)^a) ((32:ℝ)^α) ((32:ℝ)^β) := by
  unfold fullQ midQ firstQ
  rw [show (32:ℝ) = 2^5 by norm_num, ←pow_mul, ←pow_mul]
  simp only [pow_add]
  field_simp
  ring

end NormalNumbers.SqrtTwoRoutes.FourStageResidueScales
