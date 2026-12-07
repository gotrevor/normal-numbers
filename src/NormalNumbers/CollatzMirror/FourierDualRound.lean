/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.FourierDualKilled

/-!
# Rounds of the killed dual walk (Tao's Case 3, the deterministic part)

Lane G, lap 4.  Ingredients (5)–(6) of the plan for `DeepDecay`, as a value-function argument
on the killed walk `cosK` (`FourierDualKilled.lean`), run up to an absolute time `N`:
`valK θ S G N k B = cosK θ S G (N - k) k B`.

Levels `L 0 < L 1 < ⋯ < L R` of `|phase|` and depths `η i`.  A *round-`i` start* is a lattice
point with `L i ≤ |phase| < g L i` (`g = 9·2^G`, the largest capped step).  The kill set must
contain

* every point at time `k1` with `|phase| ≥ ε` (`hk1`: the walk left the initial run too early),
* every point at time `k2` with `|phase| < L i` (`hk2`: it left too late),
* every round-`i` start in `(k1, k2)` of depth `≤ η i` (`hdeep`: deep black points).

Then from any point below `L 0` the killed walk is at most `(1 - γ/4)^R` (`valK_rounds`).

The steps:
* `valK_passage`: below a level, the walk is bounded by its bound on the first-passage band;
* `valK_white`: a white point loses the factor `1 - γ`;
* `valK_run`: a black run started at depth `> η` loses `1 - γ/4`.  Inside the run the phase
  error is the exact real `9^a 2^c δ`; a run exit is white unless the exit gap overshoots the
  white band `(ε, 1 - ε)`, and the overshooting gaps weigh at most three times the white band
  (`far_le_three_white`: `P(b ≥ f) ≤ 3 P(b = f - 5)` for `f ≥ 7`).
-/

namespace NormalNumbers.ConjecturePoolCollatzFourier

open Finset

/-- The killed walk run to the absolute time `N`. -/
noncomputable def valK (θ : ℝ) (S : ℕ → ℕ → Prop) (G N k B : ℕ) : ℝ := cosK θ S G (N - k) k B

/-- The largest capped step factor `9·2^G`. -/
noncomputable def jumpR (G : ℕ) : ℝ := 9 * 2 ^ G

theorem one_le_jumpR (G : ℕ) : 1 ≤ jumpR G := by
  unfold jumpR
  have : (1 : ℝ) ≤ 2 ^ G := one_le_pow₀ (by norm_num)
  linarith

theorem jumpR_mul_le_sq (G : ℕ) {y : ℝ} (hy : 0 ≤ y) : jumpR G * y ≤ jumpR G ^ 2 * y := by
  have h1 := one_le_jumpR G
  have : jumpR G * y ≤ jumpR G * (jumpR G * y) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hy h1) (by linarith)
  calc jumpR G * y ≤ jumpR G * (jumpR G * y) := this
    _ = jumpR G ^ 2 * y := by ring

theorem jumpR_sq_mul_le_cube (G : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    jumpR G ^ 2 * y ≤ jumpR G ^ 3 * y := by
  have h1 := one_le_jumpR G
  have : jumpR G ^ 2 * y ≤ jumpR G * (jumpR G ^ 2 * y) :=
    le_mul_of_one_le_left (by positivity) h1
  calc jumpR G ^ 2 * y ≤ jumpR G * (jumpR G ^ 2 * y) := this
    _ = jumpR G ^ 3 * y := by ring

section

variable {θ : ℝ} {S : ℕ → ℕ → Prop} {G N : ℕ}

theorem valK_of_mem {k B : ℕ} (h : S k B) : valK θ S G N k B = 0 := cosK_of_mem _ h

theorem valK_nonneg (k B : ℕ) : 0 ≤ valK θ S G N k B := cosK_nonneg _ _ _ _ _ _

theorem valK_le_one (k B : ℕ) : valK θ S G N k B ≤ 1 := cosK_le_one _ _ _ _ _ _

theorem valK_succ {k B : ℕ} (hk : k < N) (h : ¬ S k B) : valK θ S G N k B =
    ∑ b ∈ range (G + 1), stepW (conePhase θ k B) b * valK θ S G N (k + 1) (B + b) := by
  unfold valK
  rw [show N - k = (N - (k + 1)) + 1 by omega, cosK_succ_of_not_mem _ h]

/-- The capped one-step mass at phase `x`. -/
theorem sum_stepW_le (x : ℝ) (G : ℕ) :
    ∑ b ∈ range (G + 1), stepW x b ≤ 1 - (1 - |Real.cos (Real.pi * x)|) / 4 := by
  rw [← tsum_realWgt]
  exact (summable_realWgt x).sum_le_tsum _ (fun b _ => stepW_nonneg x b)

theorem sum_stepW_le_one (x : ℝ) (G : ℕ) : ∑ b ∈ range (G + 1), stepW x b ≤ 1 := by
  have := sum_stepW_le x G
  have := abs_nonneg (Real.cos (Real.pi * x))
  have := Real.abs_cos_le_one (Real.pi * x)
  linarith

theorem abs_conePhase_succ (k B b : ℕ) :
    |conePhase θ (k + 1) (B + b)| = 9 * 2 ^ b * |conePhase θ k B| := by
  rw [conePhase_succ, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 9 * 2 ^ b)]

theorem abs_conePhase_succ_le {k B b : ℕ} (hb : b ≤ G) :
    |conePhase θ (k + 1) (B + b)| ≤ jumpR G * |conePhase θ k B| := by
  rw [abs_conePhase_succ]
  unfold jumpR
  have : (2 : ℝ) ^ b ≤ 2 ^ G := pow_le_pow_right₀ (by norm_num) hb
  gcongr

theorem le_abs_conePhase_succ (k B b : ℕ) :
    |conePhase θ k B| ≤ |conePhase θ (k + 1) (B + b)| := by
  rw [abs_conePhase_succ]
  have : (1 : ℝ) ≤ 2 ^ b := one_le_pow₀ (by norm_num)
  exact le_mul_of_one_le_left (abs_nonneg _) (by linarith)

/-- **First passage.**  Below the level `L`, the walk is bounded by its bound `M` on the
first-passage band `[L, gL)`, provided the walk is killed if still below `L` at time `k2`. -/
theorem valK_passage {k2 : ℕ} (hN : k2 ≤ N) {L M : ℝ} (hM0 : 0 ≤ M)
    (hkill : ∀ B, |conePhase θ k2 B| < L → S k2 B)
    (hM : ∀ k ≤ k2, ∀ B, L ≤ |conePhase θ k B| → |conePhase θ k B| < jumpR G * L →
      valK θ S G N k B ≤ M) :
    ∀ k ≤ k2, ∀ B, |conePhase θ k B| < L → valK θ S G N k B ≤ M := by
  suffices h : ∀ d k, k2 - k = d → k ≤ k2 → ∀ B, |conePhase θ k B| < L →
      valK θ S G N k B ≤ M from fun k hk => h _ k rfl hk
  intro d
  induction d with
  | zero =>
    intro k hd hk B hB
    have hk' : k = k2 := by omega
    subst hk'
    rw [valK_of_mem (hkill B hB)]
    exact hM0
  | succ d ih =>
    intro k hd hk B hB
    by_cases hS : S k B
    · rw [valK_of_mem hS]; exact hM0
    rw [valK_succ (by omega) hS]
    calc ∑ b ∈ range (G + 1), stepW (conePhase θ k B) b * valK θ S G N (k + 1) (B + b)
        ≤ ∑ b ∈ range (G + 1), stepW (conePhase θ k B) b * M := by
          refine Finset.sum_le_sum fun b hb => mul_le_mul_of_nonneg_left ?_ (stepW_nonneg _ _)
          have hbG : b ≤ G := by rw [Finset.mem_range] at hb; omega
          by_cases hL : L ≤ |conePhase θ (k + 1) (B + b)|
          · refine hM (k + 1) (by omega) _ hL ?_
            have h1 := abs_conePhase_succ_le (θ := θ) (k := k) (B := B) hbG
            have hg : 0 < jumpR G := lt_of_lt_of_le one_pos (one_le_jumpR G)
            calc |conePhase θ (k + 1) (B + b)| ≤ jumpR G * |conePhase θ k B| := h1
              _ < jumpR G * L := mul_lt_mul_of_pos_left hB hg
          · push_neg at hL
            exact ih (k + 1) (by omega) (by omega) _ hL
      _ = (∑ b ∈ range (G + 1), stepW (conePhase θ k B) b) * M := by rw [Finset.sum_mul]
      _ ≤ 1 * M := mul_le_mul_of_nonneg_right (sum_stepW_le_one _ G) hM0
      _ = M := one_mul M

/-- **A white point loses `1 - γ`.** -/
theorem valK_white {k B : ℕ} (hk : k < N) {M : ℝ} (hM0 : 0 ≤ M)
    (hw : epsW < |conePhase θ k B - round (conePhase θ k B)|)
    (hch : ∀ b ≤ G, valK θ S G N (k + 1) (B + b) ≤ M) :
    valK θ S G N k B ≤ (1 - gamW) * M := by
  have hg1 : 0 ≤ 1 - gamW := by have := gamW_le_one; linarith
  by_cases hS : S k B
  · rw [valK_of_mem hS]; positivity
  rw [valK_succ hk hS]
  set x := conePhase θ k B
  have hcos := abs_cos_le_of_white hw
  calc ∑ b ∈ range (G + 1), stepW x b * valK θ S G N (k + 1) (B + b)
      ≤ ∑ b ∈ range (G + 1), stepW x b * M := by
        refine Finset.sum_le_sum fun b hb => mul_le_mul_of_nonneg_left ?_ (stepW_nonneg _ _)
        exact hch b (by rw [Finset.mem_range] at hb; omega)
    _ = (∑ b ∈ range (G + 1), stepW x b) * M := by rw [Finset.sum_mul]
    _ ≤ (1 - gamW) * M := by
        refine mul_le_mul_of_nonneg_right ?_ hM0
        have := sum_stepW_le x G
        unfold gamW
        linarith

/-- **No live walk survives past time `k1` above `ε`.**  If every point at time `k1` with
`|phase| ≥ ε` is killed, every earlier point with `|phase| ≥ ε` has value `0`. -/
theorem valK_doomed {k1 : ℕ} (hN : k1 ≤ N) (hk1 : ∀ B, epsW ≤ |conePhase θ k1 B| → S k1 B) :
    ∀ k ≤ k1, ∀ B, epsW ≤ |conePhase θ k B| → valK θ S G N k B = 0 := by
  suffices h : ∀ d k, k1 - k = d → k ≤ k1 → ∀ B, epsW ≤ |conePhase θ k B| →
      valK θ S G N k B = 0 from fun k hk => h _ k rfl hk
  intro d
  induction d with
  | zero =>
    intro k hd hk B hB
    have hk' : k = k1 := by omega
    subst hk'
    exact valK_of_mem (hk1 B hB)
  | succ d ih =>
    intro k hd hk B hB
    by_cases hS : S k B
    · exact valK_of_mem hS
    rw [valK_succ (by omega) hS]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [ih (k + 1) (by omega) (by omega) _ (hB.trans (le_abs_conePhase_succ k B b)), mul_zero]

end

/-! ## The exit masses of a black run -/

/-- **Overshooting the white band is rare.**  For an error `0 < r ≤ ε`, the capped Pascal mass
of the gaps `b` with `9·2^b r ≥ 1 - ε` is at most three times the mass of the gaps with
`ε < 9·2^b r < 1 - ε`. -/
theorem far_le_three_white {r : ℝ} (hr : 0 < r) (hrε : r ≤ epsW) (G : ℕ) :
    ∑ b ∈ range (G + 1), pasP b * (if 1 - epsW ≤ 9 * 2 ^ b * r then 1 else 0) ≤
      3 * ∑ b ∈ range (G + 1), pasP b *
        (if epsW < 9 * 2 ^ b * r ∧ 9 * 2 ^ b * r < 1 - epsW then 1 else 0) := by
  classical
  have hε := epsW_pos
  have hεv : epsW = 1 / 2 ^ 10 := rfl
  by_cases hex : ∃ b ∈ range (G + 1), 1 - epsW ≤ 9 * 2 ^ b * r
  swap
  · push_neg at hex
    rw [Finset.sum_eq_zero fun b hb => by rw [if_neg (not_le.mpr (hex b hb)), mul_zero]]
    have := Finset.sum_nonneg fun b (_ : b ∈ range (G + 1)) => mul_nonneg (pasP_nonneg b)
      (by split_ifs <;> norm_num : (0 : ℝ) ≤ if epsW < 9 * 2 ^ b * r ∧ 9 * 2 ^ b * r < 1 - epsW
        then 1 else 0)
    linarith
  have hex' : ∃ b, 1 - epsW ≤ 9 * 2 ^ b * r := by
    obtain ⟨b, _, hb⟩ := hex; exact ⟨b, hb⟩
  set f := Nat.find hex' with hf
  have hf_spec : 1 - epsW ≤ 9 * 2 ^ f * r := Nat.find_spec hex'
  have hfG : f ≤ G := by
    obtain ⟨b, hb, hb'⟩ := hex
    rw [Finset.mem_range] at hb
    have := Nat.find_min' hex' hb'
    omega
  -- `f ≥ 7`: `9·2^f ε ≥ 1 - ε` forces `2^f > 64`
  have hf7 : 7 ≤ f := by
    by_contra hlt
    push_neg at hlt
    have h64 : (2 : ℝ) ^ f ≤ 64 := by
      have : (2 : ℝ) ^ f ≤ 2 ^ 6 := pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at this ⊢; exact this
    have : 9 * 2 ^ f * r ≤ 9 * 64 * epsW := by
      have := mul_le_mul h64 hrε hr.le (by norm_num)
      linarith
    rw [hεv] at this hf_spec
    norm_num at this hf_spec
    linarith
  obtain ⟨e, he⟩ : ∃ e, f = e + 7 := ⟨f - 7, by omega⟩
  -- the far mass is at most the Pascal tail from `f`
  have hfar : ∑ b ∈ range (G + 1), pasP b * (if 1 - epsW ≤ 9 * 2 ^ b * r then 1 else 0) ≤
      ((e : ℝ) + 7) * (1 / 2 : ℝ) ^ (e + 6) := by
    have htail := tsum_pascal_tail (e + 6)
    have hsum := summable_pascal_ind (e + 6 + 1)
    calc ∑ b ∈ range (G + 1), pasP b * (if 1 - epsW ≤ 9 * 2 ^ b * r then 1 else 0)
        ≤ ∑ b ∈ range (G + 1), (1 / 2 : ℝ) ^ b * ((b - 1 : ℕ) : ℝ) *
            (if e + 6 + 1 ≤ b then 1 else 0) := by
          refine Finset.sum_le_sum fun b _ => ?_
          unfold pasP
          by_cases hb : 1 - epsW ≤ 9 * 2 ^ b * r
          · have := Nat.find_min' hex' hb
            rw [if_pos hb, if_pos (by omega)]
          · rw [if_neg hb, mul_zero]
            have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ b * ((b - 1 : ℕ) : ℝ) := by positivity
            split_ifs <;> simp [this]
      _ ≤ ∑' b : ℕ, (1 / 2 : ℝ) ^ b * ((b - 1 : ℕ) : ℝ) * (if e + 6 + 1 ≤ b then 1 else 0) :=
          hsum.sum_le_tsum _ (fun b _ => mul_nonneg (by positivity) (by split_ifs <;> norm_num))
      _ = ((e : ℝ) + 7) * (1 / 2 : ℝ) ^ (e + 6) := by
          rw [htail]; push_cast; ring
  -- the gap `f - 5` lands in the white band
  have hwhite : epsW < 9 * 2 ^ (e + 2) * r ∧ 9 * 2 ^ (e + 2) * r < 1 - epsW := by
    constructor
    · have h32 : 9 * 2 ^ f * r = 32 * (9 * 2 ^ (e + 2) * r) := by
        rw [he, show e + 7 = (e + 2) + 5 by omega, pow_add]; ring
      rw [h32] at hf_spec
      rw [hεv] at hf_spec ⊢
      linarith
    · have := Nat.find_min hex' (show e + 2 < f by omega)
      push_neg at this
      exact this
  have hmem : e + 2 ∈ range (G + 1) := by rw [Finset.mem_range]; omega
  have hone : pasP (e + 2) ≤ ∑ b ∈ range (G + 1), pasP b *
      (if epsW < 9 * 2 ^ b * r ∧ 9 * 2 ^ b * r < 1 - epsW then 1 else 0) := by
    have := Finset.single_le_sum (f := fun b => pasP b *
      (if epsW < 9 * 2 ^ b * r ∧ 9 * 2 ^ b * r < 1 - epsW then (1 : ℝ) else 0))
      (fun b _ => mul_nonneg (pasP_nonneg b) (by split_ifs <;> norm_num)) hmem
    simp only [if_pos hwhite, mul_one] at this
    exact this
  have hpas : ((e : ℝ) + 7) * (1 / 2 : ℝ) ^ (e + 6) ≤ 3 * pasP (e + 2) := by
    unfold pasP
    rw [show e + 2 - 1 = e + 1 by omega, show e + 6 = (e + 2) + 4 by omega, pow_add]
    have hP : (0 : ℝ) < (1 / 2 : ℝ) ^ (e + 2) := by positivity
    have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
    have key : ((e : ℝ) + 7) * (1 / 2) ^ 4 ≤ 3 * ((e + 1 : ℕ) : ℝ) := by
      push_cast; norm_num; linarith
    calc ((e : ℝ) + 7) * ((1 / 2) ^ (e + 2) * (1 / 2) ^ 4)
        = (1 / 2) ^ (e + 2) * (((e : ℝ) + 7) * (1 / 2) ^ 4) := by ring
      _ ≤ (1 / 2) ^ (e + 2) * (3 * ((e + 1 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left key hP.le
      _ = 3 * ((1 / 2) ^ (e + 2) * ((e + 1 : ℕ) : ℝ)) := by ring
  linarith

/-- The exit-mass inequality of a black run: with the three gap classes `cont` (still black),
`white` (exit into the white band) and `far` (overshoot), the weighted mass
`Σ p_b (1 - γ/4 [cont] - γ [white])` is at most `1 - γ/4`. -/
theorem run_mass_le {r : ℝ} (hr : 0 < r) (hrε : r ≤ epsW) (G : ℕ) {M : ℝ} (hM0 : 0 ≤ M) :
    ∑ b ∈ range (G + 1), pasP b *
      (if 9 * 2 ^ b * r ≤ epsW then (1 - gamW / 4) * M
        else if 9 * 2 ^ b * r < 1 - epsW then (1 - gamW) * M else M) ≤ (1 - gamW / 4) * M := by
  classical
  set A := ∑ b ∈ range (G + 1), pasP b * (if 9 * 2 ^ b * r ≤ epsW then 1 else 0)
  set E := ∑ b ∈ range (G + 1), pasP b *
    (if epsW < 9 * 2 ^ b * r ∧ 9 * 2 ^ b * r < 1 - epsW then 1 else 0)
  set F := ∑ b ∈ range (G + 1), pasP b * (if 1 - epsW ≤ 9 * 2 ^ b * r then 1 else 0)
  have hFE := far_le_three_white hr hrε G
  have hsplit : ∀ b : ℕ, pasP b *
      (if 9 * 2 ^ b * r ≤ epsW then (1 - gamW / 4) * M
        else if 9 * 2 ^ b * r < 1 - epsW then (1 - gamW) * M else M) =
      M * (pasP b * (if 9 * 2 ^ b * r ≤ epsW then 1 else 0)) * (1 - gamW / 4) +
      M * (pasP b * (if epsW < 9 * 2 ^ b * r ∧ 9 * 2 ^ b * r < 1 - epsW then 1 else 0)) *
        (1 - gamW) +
      M * (pasP b * (if 1 - epsW ≤ 9 * 2 ^ b * r then 1 else 0)) := by
    intro b
    by_cases h1 : 9 * 2 ^ b * r ≤ epsW
    · have h2 : ¬ (epsW < 9 * 2 ^ b * r ∧ 9 * 2 ^ b * r < 1 - epsW) := fun h => by linarith [h.1]
      have h3 : ¬ (1 - epsW ≤ 9 * 2 ^ b * r) := by
        have := epsW_lt_half; intro h; linarith
      rw [if_pos h1, if_pos h1, if_neg h2, if_neg h3]; ring
    · push_neg at h1
      by_cases h2 : 9 * 2 ^ b * r < 1 - epsW
      · rw [if_neg (not_le.mpr h1), if_pos h2, if_neg (not_le.mpr h1), if_pos ⟨h1, h2⟩,
          if_neg (not_le.mpr h2)]; ring
      · push_neg at h2
        rw [if_neg (not_le.mpr h1), if_neg (not_lt.mpr h2), if_neg (not_le.mpr h1),
          if_neg (fun h => absurd h.2 (not_lt.mpr h2)), if_pos h2]; ring
  have htot : A + E + F ≤ 1 := by
    have hpt : ∀ b : ℕ, pasP b * (if 9 * 2 ^ b * r ≤ epsW then 1 else 0) +
        pasP b * (if epsW < 9 * 2 ^ b * r ∧ 9 * 2 ^ b * r < 1 - epsW then 1 else 0) +
        pasP b * (if 1 - epsW ≤ 9 * 2 ^ b * r then 1 else 0) = pasP b := by
      intro b
      by_cases h1 : 9 * 2 ^ b * r ≤ epsW
      · have h2 : ¬ (epsW < 9 * 2 ^ b * r ∧ 9 * 2 ^ b * r < 1 - epsW) :=
          fun h => by linarith [h.1]
        have h3 : ¬ (1 - epsW ≤ 9 * 2 ^ b * r) := by
          have := epsW_lt_half; intro h; linarith
        rw [if_pos h1, if_neg h2, if_neg h3]; ring
      · push_neg at h1
        by_cases h2 : 9 * 2 ^ b * r < 1 - epsW
        · rw [if_neg (not_le.mpr h1), if_pos ⟨h1, h2⟩, if_neg (not_le.mpr h2)]; ring
        · push_neg at h2
          rw [if_neg (not_le.mpr h1), if_neg (fun h => absurd h.2 (not_lt.mpr h2)),
            if_pos h2]; ring
    have := sum_pasP_le_one G
    simp only [A, E, F, ← Finset.sum_add_distrib, hpt]
    exact this
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun b _ => mul_nonneg (pasP_nonneg b)
    (by split_ifs <;> norm_num)
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun b _ => mul_nonneg (pasP_nonneg b)
    (by split_ifs <;> norm_num)
  have hF0 : 0 ≤ F := Finset.sum_nonneg fun b _ => mul_nonneg (pasP_nonneg b)
    (by split_ifs <;> norm_num)
  simp only [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  have hg0 := gamW_pos
  have hg1 := gamW_le_one
  -- `M(A(1-γ/4) + E(1-γ) + F) ≤ M(1-γ/4)`
  have key : A * (1 - gamW / 4) + E * (1 - gamW) + F ≤ 1 - gamW / 4 := by
    have h1 : (1 - gamW / 4) * (A + E + F) ≤ (1 - gamW / 4) * 1 :=
      mul_le_mul_of_nonneg_left htot (by linarith)
    have h2 : gamW * F ≤ gamW * (3 * E) := mul_le_mul_of_nonneg_left hFE hg0.le
    have e : A * (1 - gamW / 4) + E * (1 - gamW) + F =
        (1 - gamW / 4) * (A + E + F) + (gamW * F - gamW * (3 * E)) / 4 := by ring
    rw [e]
    linarith
  calc M * A * (1 - gamW / 4) + M * E * (1 - gamW) + M * F
      = M * (A * (1 - gamW / 4) + E * (1 - gamW) + F) := by ring
    _ ≤ M * (1 - gamW / 4) := mul_le_mul_of_nonneg_left key hM0
    _ = (1 - gamW / 4) * M := by ring

section

variable {θ : ℝ} {S : ℕ → ℕ → Prop} {G N : ℕ}

/-- **A black run loses `1 - γ/4`.**  At a black point with phase error `δ`, `0 < |δ| ≤ ε`
(`36^m |δ| > ε`), if the run and its exits stay below `U` (`g² |phase| ε < U |δ|`), the walk is
at most `(1 - γ/4) M`, given the bound `M` below `U` and `(1 - γ) M` at white points whose
children stay below `U`. -/
theorem valK_run {k2 : ℕ} (hN : k2 ≤ N) {U M : ℝ} (hM0 : 0 ≤ M)
    (hkill : ∀ B, |conePhase θ k2 B| < U → S k2 B)
    (hM : ∀ k ≤ k2, ∀ B, |conePhase θ k B| < U → valK θ S G N k B ≤ M)
    (hW : ∀ k ≤ k2, ∀ B, epsW < |conePhase θ k B - round (conePhase θ k B)| →
      jumpR G * |conePhase θ k B| < U → valK θ S G N k B ≤ (1 - gamW) * M) :
    ∀ m : ℕ, ∀ k ≤ k2, ∀ B,
      |conePhase θ k B - round (conePhase θ k B)| ≤ epsW →
      epsW < 36 ^ m * |conePhase θ k B - round (conePhase θ k B)| →
      jumpR G ^ 2 * |conePhase θ k B| * epsW <
        U * |conePhase θ k B - round (conePhase θ k B)| →
      valK θ S G N k B ≤ (1 - gamW / 4) * M := by
  have hg1 : 1 ≤ jumpR G := one_le_jumpR G
  have hgam : 0 ≤ 1 - gamW / 4 := by have := gamW_le_one; linarith
  have hgam' : 0 ≤ 1 - gamW := by have := gamW_le_one; linarith
  intro m
  induction m with
  | zero =>
    intro k hk B hbl hm
    rw [pow_zero, one_mul] at hm
    linarith
  | succ m ih =>
    intro k hk B hbl hm hU
    set x := conePhase θ k B with hx
    set δ := x - round x with hδ
    have hδ0 : 0 < |δ| := by
      by_contra h
      push_neg at h
      have : |δ| = 0 := le_antisymm h (abs_nonneg _)
      rw [this, mul_zero] at hm
      linarith [epsW_pos]
    have hε := epsW_pos
    -- the point itself lies below `U / g²`
    have hxU : jumpR G ^ 2 * |x| < U := by
      have h1 : U * |δ| ≤ U * epsW := by
        have hU0 : 0 ≤ U := by
          by_contra hneg; push_neg at hneg
          have : 0 ≤ jumpR G ^ 2 * |x| * epsW := by positivity
          have : U * |δ| ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg.le (abs_nonneg _)
          linarith
        exact mul_le_mul_of_nonneg_left hbl hU0
      have := lt_of_lt_of_le hU h1
      have h2 : jumpR G ^ 2 * |x| * epsW < U * epsW := this
      exact lt_of_mul_lt_mul_right h2 hε.le
    have hxU' : |x| < U := by
      have : |x| ≤ jumpR G ^ 2 * |x| :=
        le_mul_of_one_le_left (abs_nonneg x) (one_le_pow₀ hg1)
      linarith
    by_cases hk2 : k = k2
    · subst hk2
      rw [valK_of_mem (hkill B hxU')]
      positivity
    by_cases hS : S k B
    · rw [valK_of_mem hS]; positivity
    rw [valK_succ (by omega) hS]
    calc ∑ b ∈ range (G + 1), stepW x b * valK θ S G N (k + 1) (B + b)
        ≤ ∑ b ∈ range (G + 1), pasP b *
            (if 9 * 2 ^ b * |δ| ≤ epsW then (1 - gamW / 4) * M
              else if 9 * 2 ^ b * |δ| < 1 - epsW then (1 - gamW) * M else M) := by
          refine Finset.sum_le_sum fun b hb => ?_
          have hbG : b ≤ G := by rw [Finset.mem_range] at hb; omega
          have hchild : conePhase θ (k + 1) (B + b) = 9 * 2 ^ b * x := conePhase_succ θ k B b
          have hround := round_child x b
          have hval0 := valK_nonneg (θ := θ) (S := S) (G := G) (N := N) (k + 1) (B + b)
          have habsc : |conePhase θ (k + 1) (B + b)| ≤ jumpR G * |x| :=
            abs_conePhase_succ_le hbG
          -- gaps `0, 1` carry no weight
          by_cases hb2 : b < 2
          · have : stepW x b = 0 := by
              unfold stepW realWgt
              interval_cases b <;> simp
            rw [this, zero_mul]
            refine mul_nonneg (pasP_nonneg b) ?_
            split_ifs <;> positivity
          push_neg at hb2
          refine mul_le_mul (stepW_le x b) ?_ hval0 (pasP_nonneg b)
          have h9 : (0 : ℝ) < 9 * 2 ^ b := by positivity
          have habsδ : |9 * 2 ^ b * δ| = 9 * 2 ^ b * |δ| := by
            rw [abs_mul, abs_of_pos h9]
          split_ifs with hc hw
          · -- still black: the error is the exact real `9·2^b δ`
            have hr0 : round (9 * 2 ^ b * δ) = 0 :=
              round_eq_zero_of_abs_le (by rw [habsδ]; exact hc)
            have herr : conePhase θ (k + 1) (B + b) - round (conePhase θ (k + 1) (B + b)) =
                9 * 2 ^ b * δ := by
              rw [hchild, hround, hr0]; simp [← hδ]
            refine ih (k + 1) (by omega) (B + b) ?_ ?_ ?_
            · rw [herr, habsδ]; exact hc
            · rw [herr, habsδ]
              have h36 : (36 : ℝ) ≤ 9 * 2 ^ b := by
                have : (4 : ℝ) ≤ 2 ^ b := by
                  have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hb2
                  norm_num at this ⊢; linarith
                linarith
              calc epsW < 36 ^ (m + 1) * |δ| := hm
                _ = 36 ^ m * (36 * |δ|) := by ring
                _ ≤ 36 ^ m * (9 * 2 ^ b * |δ|) := by gcongr
            · rw [herr, habsδ, hchild, abs_mul, abs_of_pos h9]
              have := mul_lt_mul_of_pos_left hU h9
              have e1 : jumpR G ^ 2 * (9 * 2 ^ b * |x|) * epsW =
                  9 * 2 ^ b * (jumpR G ^ 2 * |x| * epsW) := by ring
              have e2 : U * (9 * 2 ^ b * |δ|) = 9 * 2 ^ b * (U * |δ|) := by ring
              rw [e1, e2]
              exact this
          · -- exit into the white band
            push_neg at hc
            have hwh : epsW < |conePhase θ (k + 1) (B + b) -
                round (conePhase θ (k + 1) (B + b))| := by
              rw [hchild, hround]
              exact lt_abs_sub_round_of_mid (by rw [habsδ]; exact hc) (by rw [habsδ]; exact hw)
            refine hW (k + 1) (by omega) (B + b) hwh ?_
            have hle : jumpR G * |x| ≤ jumpR G ^ 2 * |x| := jumpR_mul_le_sq G (abs_nonneg x)
            calc jumpR G * |conePhase θ (k + 1) (B + b)| ≤ jumpR G * (jumpR G * |x|) :=
                  mul_le_mul_of_nonneg_left habsc (by linarith)
              _ = jumpR G ^ 2 * |x| := by ring
              _ < U := hxU
          · -- overshoot: the crude bound below `U`
            refine hM (k + 1) (by omega) (B + b) ?_
            have : jumpR G * |x| ≤ jumpR G ^ 2 * |x| := jumpR_mul_le_sq G (abs_nonneg x)
            linarith
      _ ≤ (1 - gamW / 4) * M := run_mass_le hδ0 hbl G hM0

end

section

variable {θ : ℝ} {S : ℕ → ℕ → Prop} {G N : ℕ}

/-- White points whose children stay below `U` lose `1 - γ` against the bound below `U`. -/
theorem valK_white_of_below {k2 : ℕ} (hN : k2 ≤ N) {U M : ℝ} (hM0 : 0 ≤ M)
    (hkill : ∀ B, |conePhase θ k2 B| < U → S k2 B)
    (hM : ∀ k ≤ k2, ∀ B, |conePhase θ k B| < U → valK θ S G N k B ≤ M) :
    ∀ k ≤ k2, ∀ B, epsW < |conePhase θ k B - round (conePhase θ k B)| →
      jumpR G * |conePhase θ k B| < U → valK θ S G N k B ≤ (1 - gamW) * M := by
  intro k hk B hw hU
  have hg1 := one_le_jumpR G
  have hxU : |conePhase θ k B| < U :=
    lt_of_le_of_lt (le_mul_of_one_le_left (abs_nonneg _) hg1) hU
  have hgam' : 0 ≤ 1 - gamW := by have := gamW_le_one; linarith
  by_cases hk2 : k = k2
  · subst hk2; rw [valK_of_mem (hkill B hxU)]; positivity
  exact valK_white (by omega) hM0 hw fun b hb =>
    hM (k + 1) (by omega) _ (lt_of_le_of_lt (abs_conePhase_succ_le hb) hU)

/-- **The rounds.**  With levels `L i` growing by `g³ ε / η i`, a kill set containing the early
exits (`hk1`), the late exits (`hk2`) and the deep round starts (`hdeep`), the killed walk from
below `L 0` is at most `(1 - γ/4)^R`. -/
theorem valK_rounds {k1 k2 R : ℕ} (hk12 : k1 ≤ k2) (hN : k2 ≤ N)
    {L η : ℕ → ℝ} (hL0 : epsW ≤ L 0) (hη0 : ∀ i, 0 < η i) (hηε : ∀ i, η i ≤ epsW)
    (hgrow : ∀ i < R, jumpR G ^ 3 * L i * epsW ≤ L (i + 1) * η i)
    (hk1 : ∀ B, epsW ≤ |conePhase θ k1 B| → S k1 B)
    (hk2 : ∀ i ≤ R, ∀ B, |conePhase θ k2 B| < L i → S k2 B)
    (hdeep : ∀ i < R, ∀ k, k1 < k → k < k2 → ∀ B, L i ≤ |conePhase θ k B| →
      |conePhase θ k B| < jumpR G * L i → ¬ S k B →
      η i < |conePhase θ k B - round (conePhase θ k B)|) :
    ∀ k ≤ k2, ∀ B, |conePhase θ k B| < L 0 → valK θ S G N k B ≤ (1 - gamW / 4) ^ R := by
  have hg1 := one_le_jumpR G
  have hgpos : 0 < jumpR G := by linarith
  have hε := epsW_pos
  have hgam : 0 ≤ 1 - gamW / 4 := by have := gamW_le_one; linarith
  have hgam' : 0 ≤ 1 - gamW := by have := gamW_le_one; linarith
  have hg2 : 1 ≤ jumpR G ^ 2 := one_le_pow₀ hg1
  -- the levels stay above `ε`
  have hLε : ∀ i ≤ R, epsW ≤ L i := by
    intro i
    induction i with
    | zero => intro _; exact hL0
    | succ i ih =>
      intro hi
      have hLi := ih (by omega)
      have hgr := hgrow i (by omega)
      have hg3 : 1 ≤ jumpR G ^ 3 := one_le_pow₀ hg1
      have hηi := hη0 i
      have h1 : L i * η i ≤ jumpR G ^ 3 * L i * epsW := by
        have : L i * η i ≤ L i * epsW := mul_le_mul_of_nonneg_left (hηε i) (by linarith)
        have : L i * epsW ≤ jumpR G ^ 3 * (L i * epsW) :=
          le_mul_of_one_le_left (mul_nonneg (by linarith) hε.le) hg3
        calc L i * η i ≤ jumpR G ^ 3 * (L i * epsW) := by linarith
          _ = jumpR G ^ 3 * L i * epsW := by ring
      have h2 : L i * η i ≤ L (i + 1) * η i := h1.trans hgr
      have := le_of_mul_le_mul_right h2 hηi
      linarith
  -- each level is at least `g²` times the previous one
  have hLg : ∀ i < R, jumpR G ^ 2 * L i ≤ L (i + 1) := by
    intro i hi
    have hLi := hLε i (by omega)
    have hgr := hgrow i hi
    have hηi := hη0 i
    have h1 : jumpR G ^ 2 * L i * η i ≤ jumpR G ^ 3 * L i * epsW := by
      have hL0' : 0 ≤ jumpR G ^ 2 * L i := mul_nonneg (by positivity) (by linarith)
      have : jumpR G ^ 2 * L i * η i ≤ jumpR G ^ 2 * L i * epsW :=
        mul_le_mul_of_nonneg_left (hηε i) hL0'
      have h3 : jumpR G ^ 3 = jumpR G * jumpR G ^ 2 := by ring
      have : jumpR G ^ 2 * L i * epsW ≤ jumpR G ^ 3 * L i * epsW := by
        have := jumpR_sq_mul_le_cube G (y := L i * epsW) (mul_nonneg (by linarith) hε.le)
        calc jumpR G ^ 2 * L i * epsW = jumpR G ^ 2 * (L i * epsW) := by ring
          _ ≤ jumpR G ^ 3 * (L i * epsW) := this
          _ = jumpR G ^ 3 * L i * epsW := by ring
      linarith
    exact le_of_mul_le_mul_right (h1.trans hgr) hηi
  -- downward induction over the rounds
  have claim : ∀ j ≤ R, ∀ k ≤ k2, ∀ B, L (R - j) ≤ |conePhase θ k B| →
      |conePhase θ k B| < jumpR G * L (R - j) → valK θ S G N k B ≤ (1 - gamW / 4) ^ j := by
    intro j
    induction j with
    | zero => intro _ k _ B _ _; rw [pow_zero]; exact valK_le_one k B
    | succ j ih =>
      intro hj k hk B hlo hhi
      set i := R - (j + 1) with hi
      have hi1 : R - j = i + 1 := by omega
      have hiR : i < R := by omega
      set M := (1 - gamW / 4) ^ j with hMdef
      have hM0 : 0 ≤ M := pow_nonneg hgam j
      have hP : ∀ k ≤ k2, ∀ B, |conePhase θ k B| < L (i + 1) → valK θ S G N k B ≤ M := by
        refine valK_passage hN hM0 (hk2 (i + 1) (by omega)) ?_
        intro k' hk' B' h1 h2
        rw [← hi1] at h1 h2
        exact ih (by omega) k' hk' B' h1 h2
      have hW := valK_white_of_below hN hM0 (hk2 (i + 1) (by omega)) hP
      have hLi := hLε i (by omega)
      have hLgi := hLg i hiR
      have hφpos : 0 ≤ |conePhase θ k B| := abs_nonneg _
      rw [pow_succ']
      by_cases hk1' : k ≤ k1
      · rw [valK_doomed (hk12.trans hN) hk1 k hk1' B (hLi.trans hlo)]
        positivity
      push_neg at hk1'
      have hbelow : |conePhase θ k B| < L (i + 1) := by
        have : jumpR G * L i ≤ jumpR G ^ 2 * L i := jumpR_mul_le_sq G (by linarith)
        linarith
      by_cases hk2' : k = k2
      · subst hk2'
        rw [valK_of_mem (hk2 (i + 1) (by omega) B hbelow)]
        positivity
      by_cases hS : S k B
      · rw [valK_of_mem hS]; positivity
      have hδ := hdeep i hiR k hk1' (by omega) B hlo hhi hS
      by_cases hwh : epsW < |conePhase θ k B - round (conePhase θ k B)|
      · refine (hW k hk B hwh ?_).trans ?_
        · calc jumpR G * |conePhase θ k B| < jumpR G * (jumpR G * L i) :=
                mul_lt_mul_of_pos_left hhi hgpos
            _ = jumpR G ^ 2 * L i := by ring
            _ ≤ L (i + 1) := hLgi
        · have := gamW_pos
          exact mul_le_mul_of_nonneg_right (by linarith) hM0
      push_neg at hwh
      have hδ0 : 0 < |conePhase θ k B - round (conePhase θ k B)| := (hη0 i).trans hδ
      obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt
        (epsW / |conePhase θ k B - round (conePhase θ k B)|) (by norm_num : (1 : ℝ) < 36)
      rw [div_lt_iff₀ hδ0] at hm
      refine valK_run hN hM0 (hk2 (i + 1) (by omega)) hP hW m k hk B hwh hm ?_
      have hL1 : 0 < L (i + 1) := lt_of_lt_of_le hε (hLε (i + 1) (by omega))
      calc jumpR G ^ 2 * |conePhase θ k B| * epsW
          < jumpR G ^ 2 * (jumpR G * L i) * epsW := by
            have h0 : 0 < jumpR G ^ 2 * epsW := by positivity
            have := mul_lt_mul_of_pos_left hhi h0
            calc jumpR G ^ 2 * |conePhase θ k B| * epsW
                = jumpR G ^ 2 * epsW * |conePhase θ k B| := by ring
              _ < jumpR G ^ 2 * epsW * (jumpR G * L i) := this
              _ = jumpR G ^ 2 * (jumpR G * L i) * epsW := by ring
        _ = jumpR G ^ 3 * L i * epsW := by ring
        _ ≤ L (i + 1) * η i := hgrow i hiR
        _ < L (i + 1) * |conePhase θ k B - round (conePhase θ k B)| :=
            mul_lt_mul_of_pos_left hδ hL1
  have h0 := claim R le_rfl
  rw [Nat.sub_self] at h0
  exact valK_passage hN (pow_nonneg hgam R) (hk2 0 (by omega)) h0

end

end NormalNumbers.ConjecturePoolCollatzFourier
