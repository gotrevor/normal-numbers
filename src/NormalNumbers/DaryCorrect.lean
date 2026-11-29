/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CFCorrect
import NormalNumbers.DaryDigits

/-!
# W5 — correctness of the schedule, d-ary side (B–Y §2.2)

Per base `d` and stage `s` (with `d` active, `d ≤ tSched s`), the Lemma-13
payload puts `xstar` in a definite order-`mSched s d` cell and reads off a
GOOD block of new base-`d` digits up to order `mSched (s+1) d`
(`xstar_dary_step` + `digit_window_eq`).  This file sets up the accessors
and the `badBlocks ↔ HasDiscLt` bridge; the chain (Lemma 9), the `m`-growth
estimates, and the final simple-normality limits build on it.
-/

namespace NormalNumbers

open MeasureTheory

/-! ## Accessors -/

/-- The d-ary cell order of stage `s` at base `d`. -/
noncomputable def mSched (s d : ℕ) : ℕ := (sched s).B.m d

/-- The d-ary cell index of stage `s` at base `d`. -/
noncomputable def jSched (s d : ℕ) : ℤ := (sched s).B.j d

theorem xstar_mem_Ioo : xstar ∈ Set.Ioo (0 : ℝ) 1 := (xstar_mem 0).1

/-- **The d-ary payload at `xstar`** (SchedStep payloads 5, 9, 10 combined):
for an active base, `xstar` lies in a definite cell of stage `s`'s block and
its refined sub-cell carries a good digit block, gaining at least
`kminFn (tSched (s+1))` digits. -/
theorem xstar_dary_step (s d : ℕ) (hd2 : 2 ≤ d) (hdt : d ≤ tSched s) :
    ∃ k : ℕ, mSched (s + 1) d = mSched s d + k ∧
      kminFn (tSched (s + 1)) ≤ k ∧
      ∃ i : ℕ, i < 2 ∧ xstar ∈ daryCell d (mSched s d) (jSched s d + i) 1 ∧
        ∃ β : Fin k → Fin d,
          β ∉ badBlocks d k (schedEps (tSched (s + 1))) ∧
          xstar ∈ daryCell d (mSched s d + k)
            ((jSched s d + i) * d ^ k
              + blockNatVal d (List.ofFn fun l => (β l : ℕ))) 1 := by
  obtain ⟨u, m₁, j₁, r₁, ht, hw, hlen, hpos, hold, hstart, hK, hCF, hgrow,
    hgood, -⟩ := sched_step s
  have hdt' : d ≤ tSched (s + 1) := le_trans hdt (sched_t_mono (Nat.le_succ s))
  obtain ⟨hm₁, hj₁⟩ := hold d hd2 hdt
  have hx : xstar ∈ cfCylinder ((sched (s + 1)).B.w) := xstar_mem (s + 1)
  have hgrow' := hgrow d hd2 hdt'
  obtain ⟨i, hi2, hcell, hβex⟩ := hgood d hd2 hdt' xstar hx
  -- make the digit gain `k` opaque BEFORE destructuring `∃ β` (the `set`
  -- rewrite is only type-correct while `β` is still bound)
  set k : ℕ := (sched (s + 1)).B.m d - m₁ d with hk
  clear_value k
  obtain ⟨β, hβ, hsub⟩ := hβex
  rw [hm₁, hj₁] at hcell hsub
  refine ⟨k, ?_, ?_, i, hi2, hcell, β, hβ, hsub⟩
  · have hms : mSched s d = m₁ d := hm₁.symm
    show (sched (s + 1)).B.m d = mSched s d + k
    omega
  · show kminFn ((sched (s + 1)).t) ≤ k
    omega

/-- The cell index of `xstar`'s cell is nonnegative (it is the floor of a
positive number below `d^m`). -/
theorem jSched_add_nonneg {s d : ℕ} (hd : 1 ≤ d) {i : ℕ}
    (hcell : xstar ∈ daryCell d (mSched s d) (jSched s d + i) 1) :
    0 ≤ jSched s d + i := by
  have hfloor := floor_eq_of_mem_daryCell_one hd hcell
  rw [← hfloor]
  have hx0 : 0 ≤ xstar := xstar_mem_Ioo.1.le
  positivity

/-! ## The `badBlocks ↔ HasDiscLt` bridge -/

/-- Avoiding the bad-block set is exactly the deviation-form discrepancy
bound of B–Y Lemma 9. -/
theorem hasDiscLt_ofFn_of_notMem_badBlocks {d k : ℕ} {ε : ℝ}
    {β : Fin k → Fin d} (hβ : β ∉ badBlocks d k ε) :
    HasDiscLt (List.ofFn β) ε := by
  intro c
  rw [badBlocks, Finset.mem_filter] at hβ
  push Not at hβ
  have h := hβ (Finset.mem_univ β) c
  rw [← digitCount_eq_count_ofFn, List.length_ofFn]
  exact h

/-- `HasDiscLt` is monotone in the accuracy. -/
theorem HasDiscLt.mono {b : ℕ} {u : List (Fin b)} {ε ε' : ℝ}
    (h : HasDiscLt u ε) (hε : ε ≤ ε') : HasDiscLt u ε' := fun c =>
  lt_of_lt_of_le (h c) (mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg _))

/-- **The per-stage digit window of `xstar`** (a, b combined): at each stage
with base `d` active, `xstar` gains `k ≥ kminFn` new base-`d` digits, and
that digit window is a `schedEps (tSched (s+1))`-good block. -/
theorem xstar_dary_window (s d : ℕ) (hd2 : 2 ≤ d) (hdt : d ≤ tSched s) :
    ∃ k : ℕ, mSched (s + 1) d = mSched s d + k ∧
      kminFn (tSched (s + 1)) ≤ k ∧
      ∃ β : Fin k → Fin d,
        HasDiscLt (List.ofFn β) (schedEps (tSched (s + 1))) ∧
        (List.range k).map (fun l => digitOf d xstar (mSched s d + l))
          = List.ofFn fun i => (β i : ℕ) := by
  obtain ⟨k, hm, hkmin, i, hi2, hcell, β, hβ, hsub⟩ :=
    xstar_dary_step s d hd2 hdt
  have hd1 : 1 ≤ d := by omega
  have hJ : 0 ≤ jSched s d + i := jSched_add_nonneg hd1 hcell
  exact ⟨k, hm, hkmin, β, hasDiscLt_ofFn_of_notMem_badBlocks hβ,
    digit_window_eq hd1 hJ hsub⟩

/-! ## Continuant growth (for the `m`-growth estimates) -/

/-- Fibonacci doubling: `2^j ≤ fib (2j + 1)`. -/
theorem two_pow_le_fib (j : ℕ) : 2 ^ j ≤ Nat.fib (2 * j + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : 2 * (j + 1) + 1 = (2 * j + 1) + 2 := by omega
    rw [h1, Nat.fib_add_two, pow_succ]
    have h2 : Nat.fib (2 * j + 1) ≤ Nat.fib (2 * j + 1 + 1) :=
      Nat.fib_mono (Nat.le_succ _)
    omega

/-- Exponential continuant growth: a genuine word of length `n` has
`cfK ≥ 2^(n/2)` (integer division). -/
theorem two_pow_le_cfK (u : List ℕ) (hpos : ∀ a ∈ u, 1 ≤ a) :
    2 ^ (u.length / 2) ≤ cfK u := by
  have h1 := fib_le_cfK u hpos
  have h2 : 2 * (u.length / 2) + 1 ≤ u.length + 1 := by omega
  calc 2 ^ (u.length / 2) ≤ Nat.fib (2 * (u.length / 2) + 1) :=
        two_pow_le_fib _
    _ ≤ Nat.fib (u.length + 1) := Nat.fib_mono h2
    _ ≤ cfK u := h1

/-- **The per-stage `d`-power bracket** (foundation of the `m`-growth estimate,
DIRECTIVE item (c)): at every stage `s` with base `d` active, `d^{mSched s d}`
is pinned within a constant factor of `cfK (wSched s)²`.  Both bounds come
straight from the brick: the LOWER from the ratio field `d^{-m} ≤ 2d·|I_w|`
(with `|I_w| ≤ 1/cfK²`), the UPPER from the `≤ 2`-cell containment
`|I_w| ≤ 2·d^{-m}` (with `|I_w| ≥ 1/(2·cfK²)`).  This is the interval that will
turn the per-stage digit gain `k = mSched (s+1) d − mSched s d` into a bounded
multiple of `log cfK (uSched s)`: dividing the bracket at `s+1` by the bracket
at `s` gives `cfK (uSched s)²/(8d) ≤ d^k ≤ 32d·cfK (uSched s)²`. -/
theorem dpow_mSched_bracket (s d : ℕ) (hd2 : 2 ≤ d) (hdt : d ≤ tSched s) :
    (cfK (wSched s) : ℝ) ^ 2 / (2 * d) ≤ (d : ℝ) ^ (mSched s d) ∧
      (d : ℝ) ^ (mSched s d) ≤ 4 * (cfK (wSched s) : ℝ) ^ 2 := by
  have hw_ne : wSched s ≠ [] := wSched_ne s
  have hw_pos : ∀ a ∈ wSched s, 1 ≤ a := wSched_pos s
  set Q : ℝ := (cfK (wSched s) : ℝ) with hQ
  set D : ℝ := (cfK (wSched s).dropLast : ℝ) with hD
  have hd1 : 1 ≤ d := le_trans (by norm_num) hd2
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd1
  have hQ1 : (1 : ℝ) ≤ Q := by rw [hQ]; exact_mod_cast one_le_cfK (wSched s) hw_pos
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le one_pos hQ1
  have hD0 : (0 : ℝ) ≤ D := by rw [hD]; positivity
  have hDQ : D ≤ Q := by rw [hD, hQ]; exact_mod_cast cfK_dropLast_le (wSched s) hw_pos
  have hQQD : (0 : ℝ) < Q * (Q + D) := by positivity
  have hmeq : mSched s d = (sched s).B.m d := rfl
  have hwB : wSched s = (sched s).B.w := rfl
  have hP0 : (0 : ℝ) < (d : ℝ) ^ (mSched s d) := by positivity
  have hvol : volume (cfCylinder (wSched s)) = ENNReal.ofReal (1 / (Q * (Q + D))) := by
    rw [hQ, hD]; exact volume_cfCylinder (wSched s) hw_ne hw_pos
  -- LOWER bound `Q²/(2d) ≤ d^m` from the ratio field.
  have hlow : Q ^ 2 / (2 * d) ≤ (d : ℝ) ^ (mSched s d) := by
    have hratio := (sched s).B.hratio d hd2 hdt
    rw [← hwB, hvol] at hratio
    rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * d)] at hratio
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at hratio
    -- hratio : ((d)^((sched s).B.m d))⁻¹ ≤ 2*d * (1/(Q*(Q+D)))
    rw [← hmeq] at hratio
    have hcross : Q * (Q + D) ≤ 2 * (d : ℝ) * (d : ℝ) ^ (mSched s d) := by
      rw [inv_eq_one_div, mul_one_div, div_le_div_iff₀ hP0 hQQD, one_mul] at hratio
      linarith [hratio]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * d)]
    nlinarith [hcross, mul_nonneg hQ0.le hD0]
  -- UPPER bound `d^m ≤ 4Q²` from the ≤2-cell containment.
  have hup : (d : ℝ) ^ (mSched s d) ≤ 4 * Q ^ 2 := by
    have hr2 : ((sched s).B.r d : ℝ) ≤ 2 := by exact_mod_cast (sched s).B.hr2 d hd2 hdt
    have hupvol : volume (cfCylinder (wSched s))
        ≤ ENNReal.ofReal (2 / (d : ℝ) ^ (mSched s d)) := by
      calc volume (cfCylinder (wSched s))
          ≤ volume (daryCell d ((sched s).B.m d) ((sched s).B.j d) ((sched s).B.r d)) := by
            rw [hwB]; exact measure_mono ((sched s).B.hsub d hd2 hdt)
        _ = ENNReal.ofReal (((sched s).B.r d : ℝ) / (d : ℝ) ^ ((sched s).B.m d)) :=
            volume_daryCell d ((sched s).B.m d) hd1 ((sched s).B.j d) ((sched s).B.r d)
        _ ≤ ENNReal.ofReal (2 / (d : ℝ) ^ (mSched s d)) := by
            rw [← hmeq]
            exact ENNReal.ofReal_le_ofReal
              (div_le_div_of_nonneg_right hr2 (pow_nonneg hdR.le _))
    rw [hvol, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hupvol
    -- hupvol : 1/(Q*(Q+D)) ≤ 2/d^m
    have hcross : (d : ℝ) ^ (mSched s d) ≤ 2 * (Q * (Q + D)) := by
      rw [div_le_div_iff₀ hQQD hP0, one_mul] at hupvol
      linarith [hupvol]
    nlinarith [hcross, hDQ, hQ0, mul_le_mul_of_nonneg_left hDQ hQ0.le]
  exact ⟨hlow, hup⟩

/-- The digits of the block appended at step `s` are genuine (`≥ 1`). -/
theorem uSched_pos (s : ℕ) : ∀ a ∈ uSched s, 1 ≤ a := by
  intro a ha
  have hmem : a ∈ wSched (s + 1) := by
    rw [wSched_succ]; exact List.mem_append_right _ ha
  exact wSched_pos (s + 1) a hmem

/-- **Per-stage `d`-power gain bracket** (c1): dividing `dpow_mSched_bracket` at
`s+1` by the one at `s`, the multiplicative digit gain `d^k` (where
`k = mSched (s+1) d − mSched s d`) is pinned within a constant factor of
`cfK (uSched s)²`.  Stated in cleared (division-free) form.  Upper via
`cfK (w++u) ≤ 2 cfK w cfK u`, lower via `cfK w cfK u ≤ cfK (w++u)`. -/
theorem dpow_gain_bracket (s d : ℕ) (hd2 : 2 ≤ d) (hdt : d ≤ tSched s) {k : ℕ}
    (hk : mSched (s + 1) d = mSched s d + k) :
    (cfK (uSched s) : ℝ) ^ 2 ≤ 8 * d * (d : ℝ) ^ k ∧
      (d : ℝ) ^ k ≤ 32 * d * (cfK (uSched s) : ℝ) ^ 2 := by
  have hd1 : 1 ≤ d := le_trans (by norm_num) hd2
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd1
  have hdt1 : d ≤ tSched (s + 1) := le_trans hdt (sched_t_mono (Nat.le_succ s))
  obtain ⟨hlo_s, hup_s⟩ := dpow_mSched_bracket s d hd2 hdt
  obtain ⟨hlo_s1, hup_s1⟩ := dpow_mSched_bracket (s + 1) d hd2 hdt1
  set Ws : ℝ := (cfK (wSched s) : ℝ) with hWs
  set Ws1 : ℝ := (cfK (wSched (s + 1)) : ℝ) with hWs1
  set U : ℝ := (cfK (uSched s) : ℝ) with hU
  have hWs0 : (0 : ℝ) < Ws := by
    rw [hWs]; exact_mod_cast lt_of_lt_of_le one_pos (one_le_cfK _ (wSched_pos s))
  have hU0 : (0 : ℝ) < U := by
    rw [hU]; exact_mod_cast lt_of_lt_of_le one_pos (one_le_cfK _ (uSched_pos s))
  -- quasi-multiplicativity of the continuant along `w(s+1) = w s ++ u s`
  have happ_up : Ws1 ≤ 2 * (Ws * U) := by
    rw [hWs1, hWs, hU, wSched_succ]
    exact_mod_cast cfK_append_le (wSched s) (uSched s) (wSched_ne s) (uSched_ne s)
      (wSched_pos s) (uSched_pos s)
  have happ_lo : Ws * U ≤ Ws1 := by
    rw [hWs1, hWs, hU, wSched_succ]
    exact_mod_cast cfK_mul_le_append (wSched s) (uSched s) (wSched_ne s) (uSched_ne s)
      (wSched_pos s) (uSched_pos s)
  have hWs10 : (0 : ℝ) < Ws1 := lt_of_lt_of_le (by positivity) happ_lo
  -- factor `d^{m(s+1)} = d^{m s} · d^k`
  have hsplit : (d : ℝ) ^ (mSched (s + 1) d)
      = (d : ℝ) ^ (mSched s d) * (d : ℝ) ^ k := by rw [hk, pow_add]
  have hms0 : (0 : ℝ) < (d : ℝ) ^ (mSched s d) := by positivity
  have hdk0 : (0 : ℝ) < (d : ℝ) ^ k := by positivity
  have hWs2 : (0 : ℝ) < Ws ^ 2 := by positivity
  -- cleared bracket hypotheses (division removed)
  have hlo_s1' : Ws1 ^ 2 ≤ 2 * d * ((d : ℝ) ^ (mSched s d) * (d : ℝ) ^ k) := by
    have h := hlo_s1
    rw [hsplit, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * d)] at h
    nlinarith [h]
  have hup_s1' : (d : ℝ) ^ (mSched s d) * (d : ℝ) ^ k ≤ 4 * Ws1 ^ 2 := by
    have h := hup_s1; rw [hsplit] at h; linarith [h]
  have hlo_s' : Ws ^ 2 ≤ 2 * d * (d : ℝ) ^ (mSched s d) := by
    have h := hlo_s
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * d)] at h
    nlinarith [h]
  -- squared quasi-multiplicativity
  have sqlo2 : Ws ^ 2 * U ^ 2 ≤ Ws1 ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr happ_lo)
      (by positivity : (0 : ℝ) ≤ Ws1 + Ws * U)]
  have squp2 : Ws1 ^ 2 ≤ 4 * (Ws ^ 2 * U ^ 2) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr happ_up)
      (by positivity : (0 : ℝ) ≤ 2 * (Ws * U) + Ws1)]
  refine ⟨?_, ?_⟩
  · -- lower: U² ≤ 8d·d^k
    have hchain : Ws ^ 2 * U ^ 2 ≤ 8 * d * (Ws ^ 2 * (d : ℝ) ^ k) := by
      have t1 : Ws ^ 2 * U ^ 2
          ≤ 2 * d * ((d : ℝ) ^ (mSched s d) * (d : ℝ) ^ k) := le_trans sqlo2 hlo_s1'
      have t2 : 2 * d * ((d : ℝ) ^ (mSched s d) * (d : ℝ) ^ k)
          ≤ 8 * d * (Ws ^ 2 * (d : ℝ) ^ k) := by
        nlinarith [mul_le_mul_of_nonneg_left hup_s
          (by positivity : (0 : ℝ) ≤ 2 * d * (d : ℝ) ^ k)]
      exact le_trans t1 t2
    nlinarith [hchain, hWs2]
  · -- upper: d^k ≤ 32d·U²
    have hchain : Ws ^ 2 * (d : ℝ) ^ k ≤ 32 * d * (Ws ^ 2 * U ^ 2) := by
      have t1 : Ws ^ 2 * (d : ℝ) ^ k
          ≤ 2 * d * ((d : ℝ) ^ (mSched s d) * (d : ℝ) ^ k) := by
        nlinarith [mul_le_mul_of_nonneg_right hlo_s'
          (by positivity : (0 : ℝ) ≤ (d : ℝ) ^ k)]
      have t2 : 2 * d * ((d : ℝ) ^ (mSched s d) * (d : ℝ) ^ k)
          ≤ 2 * d * (4 * Ws1 ^ 2) := by
        nlinarith [mul_le_mul_of_nonneg_left hup_s1'
          (by positivity : (0 : ℝ) ≤ 2 * d)]
      have t3 : 2 * d * (4 * Ws1 ^ 2) ≤ 32 * d * (Ws ^ 2 * U ^ 2) := by
        nlinarith [mul_le_mul_of_nonneg_left squp2
          (by positivity : (0 : ℝ) ≤ 2 * d)]
      exact le_trans (le_trans t1 t2) t3
    nlinarith [hchain, hWs2]

/-- **(c2) the log of the gain bracket**: taking `Real.log` of `dpow_gain_bracket`
turns the per-stage digit gain `k = mSched (s+1) d − mSched s d` into a two-sided
bound by `log cfK (uSched s)`, in division-free `k·log d` form (`log d > 0` since
`d ≥ 2`).  This is the shape the interior estimate sums: the numerator uses the
upper bound (`k` small when `cfK (uSched s)` is small — good-length control),
the denominator the lower bound (`Σ k_j` large via `two_pow_le_cfK`). -/
theorem log_gain_bracket (s d : ℕ) (hd2 : 2 ≤ d) (hdt : d ≤ tSched s) {k : ℕ}
    (hk : mSched (s + 1) d = mSched s d + k) :
    2 * Real.log (cfK (uSched s)) - Real.log (8 * d) ≤ (k : ℝ) * Real.log d ∧
      (k : ℝ) * Real.log d
        ≤ 2 * Real.log (cfK (uSched s)) + Real.log (32 * d) := by
  obtain ⟨hlo, hup⟩ := dpow_gain_bracket s d hd2 hdt hk
  have hd1 : 1 ≤ d := le_trans (by norm_num) hd2
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd1
  set U : ℝ := (cfK (uSched s) : ℝ) with hU
  have hU0 : (0 : ℝ) < U := by
    rw [hU]; exact_mod_cast lt_of_lt_of_le one_pos (one_le_cfK _ (uSched_pos s))
  have hdk0 : (0 : ℝ) < (d : ℝ) ^ k := by positivity
  have hlogdk : Real.log ((d : ℝ) ^ k) = (k : ℝ) * Real.log d := by rw [Real.log_pow]
  have hlogU2 : Real.log (U ^ 2) = 2 * Real.log U := by
    rw [Real.log_pow]; push_cast; ring
  have h8d : (8 : ℝ) * d ≠ 0 := (mul_pos (by norm_num : (0 : ℝ) < 8) hdR).ne'
  have h32d : (32 : ℝ) * d ≠ 0 := (mul_pos (by norm_num : (0 : ℝ) < 32) hdR).ne'
  have hdkne : ((d : ℝ) ^ k) ≠ 0 := hdk0.ne'
  have hU2ne : (U ^ 2) ≠ 0 := (pow_pos hU0 2).ne'
  refine ⟨?_, ?_⟩
  · have h := Real.log_le_log (pow_pos hU0 2) hlo
    rw [hlogU2, Real.log_mul h8d hdkne, hlogdk] at h
    linarith [h]
  · have h := Real.log_le_log hdk0 hup
    rw [hlogdk, Real.log_mul h32d hU2ne, hlogU2] at h
    linarith [h]

/-- **(c3a) the numerator bound**: feeding the good-length control
`cfK (uSched s) ≤ exp(goodC · nFn (tSched (s+1)))` (from `uSched_spec`) into the
upper half of `log_gain_bracket`, the per-stage digit gain `k` obeys
`k · log d ≤ 2·goodC·n_{s+1} + log(32d)` — i.e. `k` grows at most linearly in the
stage length `n_{s+1} = nFn (tSched (s+1))`.  This is the numerator of the
interior ratio `k_{s+1} / (m_d(s) − m_d(s₀))`. -/
theorem gain_le (s d : ℕ) (hd2 : 2 ≤ d) (hdt : d ≤ tSched s) {k : ℕ}
    (hk : mSched (s + 1) d = mSched s d + k) :
    (k : ℝ) * Real.log d
      ≤ 2 * goodC * nFn (tSched (s + 1)) + Real.log (32 * d) := by
  obtain ⟨-, hup⟩ := log_gain_bracket s d hd2 hdt hk
  have hgood := (uSched_spec s).2.2.1
  have hU0 : (0 : ℝ) < (cfK (uSched s) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le one_pos (one_le_cfK _ (uSched_pos s))
  have hlog : Real.log (cfK (uSched s)) ≤ goodC * nFn (tSched (s + 1)) := by
    have h := Real.log_le_log hU0 hgood
    rwa [Real.log_exp] at h
  linarith [hup, hlog]

/-- **(c3b) the denominator building block**: the lower half of
`dpow_mSched_bracket` together with `two_pow_le_cfK` on `wSched s` pins the
accumulated digit count from below by the word length —
`m_d(s) · log d ≥ 2·⌊L_s/2⌋·log 2 − log(2d)` where `L_s = |wSched s|`.  Since the
denominator of the interior ratio is `m_d(s) − m_d(s₀)` and `L_s → ∞`, this
grows like `(log 2 / log d)·L_s`, beating the numerator's `∼ n_{s+1}` under the
schedule dominance `t·n(t) ≤ L`. -/
theorem le_mSched_mul_log (s d : ℕ) (hd2 : 2 ≤ d) (hdt : d ≤ tSched s) :
    2 * (((wSched s).length / 2 : ℕ) : ℝ) * Real.log 2 - Real.log (2 * d)
      ≤ (mSched s d : ℝ) * Real.log d := by
  obtain ⟨hlo, -⟩ := dpow_mSched_bracket s d hd2 hdt
  have hd1 : 1 ≤ d := le_trans (by norm_num) hd2
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd1
  set W : ℝ := (cfK (wSched s) : ℝ) with hW
  have hW0 : (0 : ℝ) < W := by
    rw [hW]; exact_mod_cast lt_of_lt_of_le one_pos (one_le_cfK _ (wSched_pos s))
  have hcleared : W ^ 2 ≤ 2 * d * (d : ℝ) ^ (mSched s d) := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * d)] at hlo
    nlinarith [hlo]
  have h2d : (2 : ℝ) * d ≠ 0 := (mul_pos (by norm_num : (0 : ℝ) < 2) hdR).ne'
  have hdmne : ((d : ℝ) ^ (mSched s d)) ≠ 0 :=
    (by positivity : (0 : ℝ) < (d : ℝ) ^ (mSched s d)).ne'
  have hlogcl : (2 : ℝ) * Real.log W
      ≤ Real.log (2 * d) + (mSched s d : ℝ) * Real.log d := by
    have h := Real.log_le_log (pow_pos hW0 2) hcleared
    rw [Real.log_mul h2d hdmne] at h
    simp only [Real.log_pow] at h
    push_cast at h
    linarith [h]
  have htwo : (2 : ℝ) ^ ((wSched s).length / 2) ≤ W := by
    rw [hW]; exact_mod_cast two_pow_le_cfK (wSched s) (wSched_pos s)
  have hlogW : (((wSched s).length / 2 : ℕ) : ℝ) * Real.log 2 ≤ Real.log W := by
    have h := Real.log_le_log
      (by positivity : (0 : ℝ) < (2 : ℝ) ^ ((wSched s).length / 2)) htwo
    rwa [Real.log_pow] at h
  linarith [hlogcl, hlogW]

/-- **(c4-core) the stage-length ratio vanishes**: `n_{s+1}/L_s → 0`, where
`n_{s+1} = nFn (tSched (s+1))` is the stage length and `L_s = |wSched s|` the
accumulated word length.  Immediate from the schedule dominance
`tSched (s+1)·n_{s+1} ≤ L_s` (so the ratio is `≤ 1/tSched (s+1)`) and `tSched → ∞`.
This is the engine that drives the interior ratio `k_{s+1}/(m_d(s)−m_d(s₀))` to
`0`: numerator `∼ n_{s+1}` (c3a), denominator `∼ L_s` (c3b). -/
theorem tendsto_nFn_div_wSched_length :
    Filter.Tendsto (fun s => (nFn (tSched (s + 1)) : ℝ) / (wSched s).length)
      Filter.atTop (nhds 0) := by
  have htN : Filter.Tendsto (fun s => tSched (s + 1)) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro T
    obtain ⟨s₀, hs₀⟩ := sched_t_tendsto T
    exact ⟨s₀, fun s hs => le_trans hs₀ (sched_t_mono (by omega))⟩
  have htL : Filter.Tendsto (fun s => (tSched (s + 1) : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp htN
  have hinv : Filter.Tendsto (fun s => ((tSched (s + 1) : ℝ))⁻¹)
      Filter.atTop (nhds 0) := tendsto_inv_atTop_zero.comp htL
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv
    (Filter.Eventually.of_forall (fun s => by positivity)) ?_
  filter_upwards [htL.eventually_ge_atTop 1] with s hs
  have hL0 : (0 : ℝ) < (wSched s).length := by
    exact_mod_cast List.length_pos_of_ne_nil (wSched_ne s)
  have ht0 : (0 : ℝ) < (tSched (s + 1) : ℝ) := lt_of_lt_of_le one_pos hs
  have hdom : (tSched (s + 1) : ℝ) * (nFn (tSched (s + 1)) : ℝ)
      ≤ ((wSched s).length : ℝ) := by
    have h := uSched_dominance s
    rw [uSched_length] at h
    exact_mod_cast h
  rw [inv_eq_one_div, div_le_div_iff₀ hL0 ht0]
  nlinarith [hdom]

/-- **(c4) numerator, clean form**: the per-stage digit gain is at most a
constant times the stage length, `k ≤ Cnum·n_{s+1}` with
`Cnum = (2·goodC + log(32d))/log d`.  Absorbs the additive `log(32d)` of
`gain_le` using `n_{s+1} ≥ 1`.  Feeds the interior ratio numerator. -/
theorem gain_le_mul_nFn (s d : ℕ) (hd2 : 2 ≤ d) (hdt : d ≤ tSched s) {k : ℕ}
    (hk : mSched (s + 1) d = mSched s d + k) :
    (k : ℝ)
      ≤ (2 * goodC + Real.log (32 * d)) / Real.log d * nFn (tSched (s + 1)) := by
  have hgain := gain_le s d hd2 hdt hk
  have hdR1 : (1 : ℝ) < d := by exact_mod_cast hd2
  have hlogd : 0 < Real.log d := Real.log_pos hdR1
  have hn1 : (1 : ℝ) ≤ (nFn (tSched (s + 1)) : ℝ) := by
    exact_mod_cast nFn_pos (tSched (s + 1))
  have hlog32d : 0 ≤ Real.log (32 * d) := by
    apply Real.log_nonneg
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd2
    nlinarith [this]
  rw [div_mul_eq_mul_div, le_div_iff₀ hlogd]
  -- goal: k * log d ≤ (2 goodC + log 32d) * n_{s+1}
  nlinarith [hgain, mul_le_mul_of_nonneg_left hn1 hlog32d]

/-- **`mSched` is monotone once `d` is active**: past the stage where `d`
enters (`d ≤ tSched s`), the accumulated digit count never decreases (it only
gains digits, `xstar_dary_step`). -/
theorem mSched_mono_of_active {s₀ d : ℕ} (hd2 : 2 ≤ d) (hdt : d ≤ tSched s₀) :
    Monotone fun s => mSched (s₀ + s) d := by
  have hstep : ∀ s, mSched (s₀ + s) d ≤ mSched (s₀ + s + 1) d := by
    intro s
    have hdts : d ≤ tSched (s₀ + s) := le_trans hdt (sched_t_mono (by omega))
    obtain ⟨k, hk, -, -⟩ := xstar_dary_step (s₀ + s) d hd2 hdts
    omega
  intro a b hab
  obtain ⟨c, rfl⟩ := Nat.le.dest hab
  simp only
  induction c with
  | zero => simp
  | succ c ih =>
    have hs := hstep (a + c)
    have heq : s₀ + (a + (c + 1)) = s₀ + (a + c) + 1 := by omega
    rw [heq]
    have hprev : mSched (s₀ + a) d ≤ mSched (s₀ + (a + c)) d := ih (by omega)
    omega

/-- **(c4) denominator lower bound**: past a stage `s₀` past which `d` is
active, the accumulated digit count `m_d(s) − m_d(s₀)` grows at least
linearly in the word length `L_s`, eventually.  From `le_mSched_mul_log`
(`m_d(s)·log d ≥ 2⌊L_s/2⌋·log 2 − log(2d)`), `⌊L_s/2⌋ ≥ (L_s − 1)/2`, and
`L_s → ∞` (`wSched_length_ge`) swamping the fixed offset `m_d(s₀)` and the
additive constants — with room to spare, using `cden = log 2 / (2 log d)`. -/
theorem eventually_cden_mul_length_le_mSched_sub (s₀ d : ℕ) (hd2 : 2 ≤ d)
    (hdt : d ≤ tSched s₀) :
    ∃ S, ∀ s, S ≤ s →
      (Real.log 2 / (2 * Real.log d)) * (wSched s).length
        ≤ (mSched s d : ℝ) - (mSched s₀ d : ℝ) := by
  have hdR1 : (1 : ℝ) < d := by exact_mod_cast hd2
  have hlogd : 0 < Real.log d := Real.log_pos hdR1
  -- eventually L_s is large enough to swamp the fixed offset
  have hLtendsto : Filter.Tendsto (fun s => ((wSched s).length : ℝ))
      Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro T
    obtain ⟨T', hT'⟩ := exists_nat_ge T
    refine ⟨T' + s₀, fun s hs => ?_⟩
    have h := wSched_length_ge s₀ (s - s₀)
    have heq : s₀ + (s - s₀) = s := by omega
    rw [heq] at h
    have hlen : T' ≤ (wSched s).length := by omega
    calc T ≤ (T' : ℝ) := hT'
      _ ≤ (wSched s).length := by exact_mod_cast hlen
  obtain ⟨S, hS⟩ := (hLtendsto.eventually_ge_atTop
    ((2 * ((mSched s₀ d : ℝ) * Real.log d) + 2 * Real.log 2 + 2 * Real.log (2 * d))
      / (Real.log 2))).exists_forall_of_atTop
  refine ⟨max S s₀, fun s hs => ?_⟩
  have hSs : S ≤ s := le_trans (le_max_left _ _) hs
  have hs0s : s₀ ≤ s := le_trans (le_max_right _ _) hs
  have hdts : d ≤ tSched s := le_trans hdt (sched_t_mono hs0s)
  have hmono : mSched s₀ d ≤ mSched s d := by
    have h := mSched_mono_of_active (s₀ := s₀) hd2 hdt
    have := h (a := 0) (b := s - s₀) (by omega)
    simpa [Nat.add_sub_cancel' hs0s] using this
  have hlow := le_mSched_mul_log s d hd2 hdts
  have hfloor : (2 : ℝ) * (((wSched s).length / 2 : ℕ) : ℝ)
      ≥ ((wSched s).length : ℝ) - 1 := by
    have h2 : (wSched s).length ≤ 2 * ((wSched s).length / 2) + 1 := by omega
    have h3 : ((wSched s).length : ℝ) ≤ 2 * (((wSched s).length / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast h2
    linarith
  have hL := hS s hSs
  have hLR : (2 * ((mSched s₀ d : ℝ) * Real.log d) + 2 * Real.log 2 + 2 * Real.log (2 * d))
      / Real.log 2 ≤ ((wSched s).length : ℝ) := hL
  rw [div_le_iff₀ (Real.log_pos (by norm_num))] at hLR
  have hm0R : (mSched s₀ d : ℝ) ≤ (mSched s d : ℝ) := by exact_mod_cast hmono
  have hlog2nn : (0:ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hfloor' : 2 * ((((wSched s).length / 2 : ℕ) : ℝ)) * Real.log 2
      ≥ (((wSched s).length : ℝ) - 1) * Real.log 2 :=
    mul_le_mul_of_nonneg_right hfloor hlog2nn
  have hms : (mSched s d : ℝ) * Real.log d
      ≥ ((wSched s).length : ℝ) * Real.log 2 - Real.log 2 - Real.log (2 * d) := by
    nlinarith [hlow, hfloor']
  have h2ms : 2 * ((mSched s d : ℝ) * Real.log d)
      ≥ 2 * ((wSched s).length : ℝ) * Real.log 2 - 2 * Real.log 2 - 2 * Real.log (2 * d) :=
    by linarith [hms]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0:ℝ) < 2 * Real.log d)]
  nlinarith [h2ms, hLR, hm0R]

/-- **(c4) numerator ratio → 0**: the per-stage digit gain, divided by the word
length, vanishes.  Squeeze of `gain_le_mul_nFn` (`gain ≤ Cnum·n_{s+1}`, once `d`
is active) against `n_{s+1}/L_s → 0` (`tendsto_nFn_div_wSched_length`). -/
theorem tendsto_gain_div_length (d : ℕ) (hd2 : 2 ≤ d) :
    Filter.Tendsto
      (fun s => ((mSched (s + 1) d - mSched s d : ℕ) : ℝ) / (wSched s).length)
      Filter.atTop (nhds 0) := by
  have hupper : Filter.Tendsto
      (fun s => ((2 * goodC + Real.log (32 * d)) / Real.log d)
        * ((nFn (tSched (s + 1)) : ℝ) / (wSched s).length))
      Filter.atTop (nhds 0) := by
    have h := tendsto_nFn_div_wSched_length.const_mul
      ((2 * goodC + Real.log (32 * d)) / Real.log d)
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Filter.Eventually.of_forall (fun s => by positivity)) ?_
  obtain ⟨s₀, hs₀⟩ := sched_t_tendsto d
  filter_upwards [Filter.eventually_ge_atTop s₀] with s hs
  have hdt : d ≤ tSched s := le_trans hs₀ (sched_t_mono hs)
  obtain ⟨k, hk, -⟩ := xstar_dary_step s d hd2 hdt
  have hsub : mSched (s + 1) d - mSched s d = k := by omega
  rw [hsub, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (gain_le_mul_nFn s d hd2 hdt hk) (by positivity)

/-- **(c4-full) the interior ratio vanishes**: the per-stage digit gain
`k_{s+1}` is eventually a vanishing fraction of the accumulated digit count
`m_d(s) − m_d(s₀)` past any fixed reference stage `s₀` where `d` is active.
Squeeze of the numerator ratio `tendsto_gain_div_length` (`→ 0` against `L_s`)
through the denominator lower bound `eventually_cden_mul_length_le_mSched_sub`
(`m_d(s) − m_d(s₀) ≥ cden · L_s` eventually): ratio `≤ (num/L_s) / cden → 0`.
This is the interior condition that drives `xstar_dary_freq_tendsto`. -/
theorem tendsto_gain_div_mSched_sub (s₀ d : ℕ) (hd2 : 2 ≤ d) (hdt : d ≤ tSched s₀) :
    Filter.Tendsto
      (fun s => ((mSched (s + 1) d - mSched s d : ℕ) : ℝ)
        / ((mSched s d : ℝ) - (mSched s₀ d : ℝ)))
      Filter.atTop (nhds 0) := by
  have hdR1 : (1 : ℝ) < d := by exact_mod_cast hd2
  set cden : ℝ := Real.log 2 / (2 * Real.log d) with hcden
  have hcdenpos : 0 < cden := by
    rw [hcden]
    exact div_pos (Real.log_pos (by norm_num)) (by positivity [Real.log_pos hdR1])
  obtain ⟨S, hS⟩ := eventually_cden_mul_length_le_mSched_sub s₀ d hd2 hdt
  have hnum := tendsto_gain_div_length d hd2
  have hupper : Filter.Tendsto
      (fun s => (((mSched (s + 1) d - mSched s d : ℕ) : ℝ) / (wSched s).length) / cden)
      Filter.atTop (nhds 0) := by
    have h := hnum.div_const cden
    simpa using h
  have hlowerev : ∀ᶠ s in Filter.atTop,
      (0:ℝ) ≤ ((mSched (s + 1) d - mSched s d : ℕ) : ℝ)
        / ((mSched s d : ℝ) - (mSched s₀ d : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop S] with s hs
    have hden := hS s hs
    have hLpos : 0 < (wSched s).length := List.length_pos_of_ne_nil (wSched_ne s)
    have hLposR : (0:ℝ) < (wSched s).length := by exact_mod_cast hLpos
    have hdenpos : 0 < (mSched s d : ℝ) - (mSched s₀ d : ℝ) := by
      calc (0:ℝ) < cden * (wSched s).length := by positivity
        _ ≤ _ := hden
    exact div_nonneg (Nat.cast_nonneg _) hdenpos.le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    hlowerev ?_
  filter_upwards [Filter.eventually_ge_atTop S, Filter.eventually_ge_atTop s₀]
    with s hs hs0
  have hden := hS s hs
  have hL0 : (0 : ℝ) ≤ (wSched s).length := Nat.cast_nonneg _
  have hkR : (0 : ℝ) ≤ ((mSched (s + 1) d - mSched s d : ℕ) : ℝ) := Nat.cast_nonneg _
  have hdenpos : 0 < (mSched s d : ℝ) - (mSched s₀ d : ℝ) := by
    have hLpos : 0 < (wSched s).length := List.length_pos_of_ne_nil (wSched_ne s)
    have hLposR : (0:ℝ) < (wSched s).length := by exact_mod_cast hLpos
    calc (0:ℝ) < cden * (wSched s).length := by positivity
      _ ≤ _ := hden
  have hLpos : 0 < (wSched s).length := List.length_pos_of_ne_nil (wSched_ne s)
  have hLposR : (0:ℝ) < (wSched s).length := by exact_mod_cast hLpos
  have hstep : (((mSched (s + 1) d - mSched s d : ℕ) : ℝ) / (wSched s).length) / cden
      = ((mSched (s + 1) d - mSched s d : ℕ) : ℝ) / ((wSched s).length * cden) := by
    rw [div_div]
  rw [hstep]
  exact div_le_div_of_nonneg_left hkR (mul_pos hLposR hcdenpos)
    (by rw [mul_comm]; exact hden)

/-! ## (d) the d-ary chain — tail decomposition -/

/-- A concrete choice of per-stage good digit block, `[]` when `d` is not
active at stage `s`. -/
noncomputable def dBlock (s d : ℕ) : List (Fin d) :=
  if h : 2 ≤ d ∧ d ≤ tSched s then
    List.ofFn (xstar_dary_window s d h.1 h.2).choose_spec.2.2.choose
  else []

/-- The chosen block's defining properties, once `d` is active. -/
theorem dBlock_spec (s d : ℕ) (hd2 : 2 ≤ d) (hdt : d ≤ tSched s) :
    HasDiscLt (dBlock s d) (schedEps (tSched (s + 1))) ∧
    (List.range (dBlock s d).length).map (fun l => digitOf d xstar (mSched s d + l))
      = (dBlock s d).map Fin.val ∧
    mSched (s + 1) d = mSched s d + (dBlock s d).length := by
  have hdb : dBlock s d
      = List.ofFn (xstar_dary_window s d hd2 hdt).choose_spec.2.2.choose := by
    unfold dBlock
    exact dite_eq_left ⟨hd2, hdt⟩
  rw [hdb]
  set W := xstar_dary_window s d hd2 hdt with hWdef
  set spec2 := W.choose_spec.2.2 with hspec2def
  have hm := W.choose_spec.1
  have hspecβ := spec2.choose_spec
  refine ⟨?_, ?_, ?_⟩
  · simpa using hspecβ.1
  · rw [List.length_ofFn]
    exact hspecβ.2.trans List.map_ofFn.symm
  · rw [List.length_ofFn]; exact hm

/-- Each chosen block gains at least `kminFn`, hence is nonempty. -/
theorem dBlock_length_pos (s d : ℕ) (hd2 : 2 ≤ d) (hdt : d ≤ tSched s) :
    0 < (dBlock s d).length := by
  have hdb : dBlock s d
      = List.ofFn (xstar_dary_window s d hd2 hdt).choose_spec.2.2.choose := by
    unfold dBlock
    exact dite_eq_left ⟨hd2, hdt⟩
  rw [hdb, List.length_ofFn]
  have hkmin := (xstar_dary_window s d hd2 hdt).choose_spec.2.1
  have h1 := one_le_kminFn (tSched (s + 1))
  omega

/-- **A helper splitting `List.range` over a sum**: `range (n+m) = range n ++
(range m shifted by n)`. -/
theorem range_add_eq (n m : ℕ) :
    List.range (n + m) = List.range n ++ (List.range m).map (n + ·) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show n + (m + 1) = (n + m) + 1 from by omega, List.range_succ, ih,
      List.range_succ, List.map_append, List.map_singleton, List.append_assoc]

/-- **The accumulated d-ary tail**: the concatenation of chosen good blocks
from stage `s₀` (active) through `s₀ + k`. -/
noncomputable def dTailList (s₀ d : ℕ) : ℕ → List (Fin d)
  | 0 => []
  | k + 1 => dTailList s₀ d k ++ dBlock (s₀ + k) d

theorem dTailList_length_eq (s₀ d : ℕ) (hd2 : 2 ≤ d) (hdt : d ≤ tSched s₀) :
    ∀ k, (dTailList s₀ d k).length = mSched (s₀ + k) d - mSched s₀ d := by
  intro k
  induction k with
  | zero => simp [dTailList]
  | succ k ih =>
    have hdts : d ≤ tSched (s₀ + k) := le_trans hdt (sched_t_mono (by omega))
    obtain ⟨-, -, hm⟩ := dBlock_spec (s₀ + k) d hd2 hdts
    have hmono : mSched s₀ d ≤ mSched (s₀ + k) d := by
      simpa using mSched_mono_of_active (s₀ := s₀) hd2 hdt (a := 0) (b := k) (by omega)
    rw [dTailList, List.length_append, ih]
    have heq : s₀ + (k + 1) = s₀ + k + 1 := by omega
    rw [heq, hm]
    omega

theorem dTailList_digit_eq (s₀ d : ℕ) (hd2 : 2 ≤ d) (hdt : d ≤ tSched s₀) :
    ∀ k, (List.range (dTailList s₀ d k).length).map
        (fun l => digitOf d xstar (mSched s₀ d + l))
      = (dTailList s₀ d k).map Fin.val := by
  intro k
  induction k with
  | zero => simp [dTailList]
  | succ k ih =>
    have hdts : d ≤ tSched (s₀ + k) := le_trans hdt (sched_t_mono (by omega))
    obtain ⟨-, hdig, hm⟩ := dBlock_spec (s₀ + k) d hd2 hdts
    have hlen := dTailList_length_eq s₀ d hd2 hdt k
    have hmono : mSched s₀ d ≤ mSched (s₀ + k) d := by
      simpa using mSched_mono_of_active (s₀ := s₀) hd2 hdt (a := 0) (b := k) (by omega)
    rw [dTailList, List.length_append, range_add_eq, List.map_append, List.map_append, ih]
    congr 1
    rw [List.map_map]
    have hshift : (fun l => digitOf d xstar (mSched s₀ d + l))
        ∘ ((dTailList s₀ d k).length + ·)
        = fun l => digitOf d xstar (mSched (s₀ + k) d + l) := by
      funext l
      simp only [Function.comp_apply]
      congr 1
      omega
    rw [hshift, ← hdig]

/-- **The good-tail chain**: past an active stage `s₀`, the accumulated
digit block over `k` stages has discrepancy `< ε` once `ε` clears the
level-`s₀+1` accuracy (monotone decreasing, so any later block is at least
as good). -/
theorem dTailList_hasDiscLt (s₀ d : ℕ) (hd2 : 2 ≤ d) (hdt : d ≤ tSched s₀)
    {ε : ℝ} (hε : schedEps (tSched (s₀ + 1)) ≤ ε) :
    ∀ k, 1 ≤ k → HasDiscLt (dTailList s₀ d k) ε := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · subst hk0
      have hdts : d ≤ tSched s₀ := hdt
      obtain ⟨hHDL, -, -⟩ := dBlock_spec s₀ d hd2 hdts
      simpa [dTailList] using hHDL.mono hε
    · have hdts : d ≤ tSched (s₀ + k) := le_trans hdt (sched_t_mono (by omega))
      obtain ⟨hHDL, -, -⟩ := dBlock_spec (s₀ + k) d hd2 hdts
      have hεk : schedEps (tSched (s₀ + k + 1)) ≤ ε := by
        have := schedEps_le (t := tSched (s₀ + 1)) (t' := tSched (s₀ + k + 1))
          (sched_t_mono (by omega))
        linarith
      rw [dTailList]
      exact HasDiscLt.append (ih hk0) (hHDL.mono hεk)

/-- **`mSched s d → ∞`** once `d` is active: `L_s → ∞` (`wSched_length_ge`)
forces `m_d(s) → ∞` through `le_mSched_mul_log`'s linear lower bound. -/
theorem mSched_tendsto_atTop (s₀ d : ℕ) (hd2 : 2 ≤ d) (hdt : d ≤ tSched s₀) :
    Filter.Tendsto (fun s => (mSched (s₀ + s) d : ℝ)) Filter.atTop Filter.atTop := by
  have hdR1 : (1 : ℝ) < d := by exact_mod_cast hd2
  have hlogd : 0 < Real.log d := Real.log_pos hdR1
  have hLtendsto : Filter.Tendsto (fun s => ((wSched (s₀ + s)).length : ℝ))
      Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro T
    obtain ⟨T', hT'⟩ := exists_nat_ge T
    refine ⟨T', fun s hs => ?_⟩
    have h := wSched_length_ge s₀ s
    have hlen : T' ≤ (wSched (s₀ + s)).length := by omega
    calc T ≤ (T' : ℝ) := hT'
      _ ≤ (wSched (s₀ + s)).length := by exact_mod_cast hlen
  rw [Filter.tendsto_atTop_atTop]
  intro T
  obtain ⟨S, hS⟩ := (hLtendsto.eventually_ge_atTop
    ((2 * (max T 0 * Real.log d) + Real.log 2 + Real.log (2 * d)) / Real.log 2))
    |>.exists_forall_of_atTop
  refine ⟨S, fun s hs => ?_⟩
  have hdts : d ≤ tSched (s₀ + s) := le_trans hdt (sched_t_mono (by omega))
  have hlow := le_mSched_mul_log (s₀ + s) d hd2 hdts
  have hfloor : (2 : ℝ) * (((wSched (s₀ + s)).length / 2 : ℕ) : ℝ)
      ≥ ((wSched (s₀ + s)).length : ℝ) - 1 := by
    have h2 : (wSched (s₀ + s)).length ≤ 2 * ((wSched (s₀ + s)).length / 2) + 1 := by omega
    have h3 : ((wSched (s₀ + s)).length : ℝ)
        ≤ 2 * (((wSched (s₀ + s)).length / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h2
    linarith
  have hL := hS s hs
  have hlog2nn : (0:ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hLR : 2 * (max T 0 * Real.log d) + Real.log 2 + Real.log (2 * d)
      ≤ (wSched (s₀ + s)).length * Real.log 2 := by
    rw [div_le_iff₀ (Real.log_pos (by norm_num))] at hL
    linarith [hL]
  have hms : (mSched (s₀ + s) d : ℝ) * Real.log d
      ≥ ((wSched (s₀ + s)).length : ℝ) * Real.log 2 - Real.log 2 - Real.log (2 * d) := by
    nlinarith [hlow, mul_le_mul_of_nonneg_right hfloor hlog2nn]
  have hTnn : (0:ℝ) ≤ max T 0 := le_max_right _ _
  have hfinal : (max T 0 : ℝ) * Real.log d ≤ (mSched (s₀ + s) d : ℝ) * Real.log d := by
    nlinarith [hms, hLR]
  have hTle : (max T 0 : ℝ) ≤ (mSched (s₀ + s) d : ℝ) :=
    le_of_mul_le_mul_right (by linarith [hfinal]) hlogd
  calc T ≤ (max T 0 : ℝ) := le_max_left _ _
    _ ≤ (mSched (s₀ + s) d : ℝ) := hTle

/-! ## Boundary: the fixed prefix before `s₀` becomes negligible -/

/-- The real base-`d` digit sequence, packaged as a `Fin d`-valued list of
length `n` (the fixed prefix `[0, n)`). -/
noncomputable def dFixedPrefix (d n : ℕ) (hd2 : 2 ≤ d) : List (Fin d) :=
  List.ofFn (fun i : Fin n => (⟨digitOf d xstar i, digitOf_lt d hd2 xstar i⟩ : Fin d))

theorem dFixedPrefix_digit_eq (d n : ℕ) (hd2 : 2 ≤ d) :
    (List.range n).map (digitOf d xstar) = (dFixedPrefix d n hd2).map Fin.val := by
  apply List.ext_getElem
  · simp [dFixedPrefix]
  · intro i h1 h2
    simp [dFixedPrefix]

theorem dFixedPrefix_length (d n : ℕ) (hd2 : 2 ≤ d) :
    (dFixedPrefix d n hd2).length = n := List.length_ofFn

/-- **The boundary step**: past a large enough number of stages `k` past the
active stage `s₀`, the fixed prefix `[0, m_d(s₀))` is short relative to the
accumulated good tail, so `hasDiscLt_short_append` gives the whole prefix
`[0, m_d(s₀+k+1))` discrepancy `< 2ε`. -/
theorem dFixedPrefix_append_dTailList_hasDiscLt (s₀ d : ℕ) (hd2 : 2 ≤ d)
    (hdt : d ≤ tSched s₀) {ε : ℝ} (hε0 : 0 < ε)
    (hε : schedEps (tSched (s₀ + 1)) ≤ ε) :
    ∃ S, ∀ k, S ≤ k →
      HasDiscLt (dFixedPrefix d (mSched s₀ d) hd2 ++ dTailList s₀ d (k + 1)) (2 * ε) := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨S, hS⟩ := ((mSched_tendsto_atTop s₀ d hd2 hdt).eventually_ge_atTop
    ((mSched s₀ d : ℝ) / ε + (mSched s₀ d : ℝ) + 1)).exists_forall_of_atTop
  refine ⟨S, fun k hSk => ?_⟩
  have hlen := dTailList_length_eq s₀ d hd2 hdt (k + 1)
  have hmono : mSched s₀ d ≤ mSched (s₀ + (k + 1)) d := by
    have h := mSched_mono_of_active (s₀ := s₀) hd2 hdt (a := 0) (b := k + 1) (by omega)
    simpa using h
  have hSk' := hS (k + 1) (by omega)
  have hshort : ((dFixedPrefix d (mSched s₀ d) hd2).length : ℝ)
      < ε * (dTailList s₀ d (k + 1)).length := by
    rw [dFixedPrefix_length, hlen]
    have hcast : ((mSched (s₀ + (k + 1)) d - mSched s₀ d : ℕ) : ℝ)
        = (mSched (s₀ + (k + 1)) d : ℝ) - (mSched s₀ d : ℝ) := Nat.cast_sub hmono
    rw [hcast]
    have h1 : (mSched s₀ d : ℝ) / ε + (mSched s₀ d : ℝ) + 1
        ≤ (mSched (s₀ + (k + 1)) d : ℝ) := hSk'
    have h2 := mul_le_mul_of_nonneg_right h1 hε0.le
    rw [add_mul, add_mul, div_mul_cancel₀ _ hε0.ne'] at h2
    nlinarith [h2]
  exact hasDiscLt_short_append hd1 (dTailList_hasDiscLt s₀ d hd2 hdt hε (k + 1) (by omega))
    hshort

/-! ## Interior: the next partial block stays short -/

/-- **The interior shortness bound**: past a large enough stage, the next
block is short relative to the accumulated good tail — extracted standalone
(from `tendsto_gain_div_mSched_sub`) so it can be reused against a LARGER
list whose length only exceeds the tail's (e.g. a fixed prefix prepended). -/
theorem dBlock_short_of_dTailList (s₀ d : ℕ) (hd2 : 2 ≤ d) (hdt : d ≤ tSched s₀)
    {ε : ℝ} (hε0 : 0 < ε) :
    ∃ S, 1 ≤ S ∧ ∀ k, S ≤ k →
      ((dBlock (s₀ + k) d).length : ℝ) < ε * (dTailList s₀ d k).length := by
  have hmem : Set.Iio ε ∈ nhds (0 : ℝ) := isOpen_Iio.mem_nhds hε0
  obtain ⟨S₁, hS₁⟩ := ((tendsto_gain_div_mSched_sub s₀ d hd2 hdt).eventually hmem)
    |>.exists_forall_of_atTop
  refine ⟨max S₁ 1, le_trans (le_max_right _ _) (le_refl _), fun k hk => ?_⟩
  have hk1 : 1 ≤ k := le_trans (le_max_right _ _) hk
  have hS1k : S₁ ≤ k := le_trans (le_max_left _ _) hk
  have hratio : ((mSched (s₀ + k + 1) d - mSched (s₀ + k) d : ℕ) : ℝ)
      / ((mSched (s₀ + k) d : ℝ) - (mSched s₀ d : ℝ)) < ε :=
    hS₁ (s₀ + k) (le_trans hS1k (by omega))
  have hdts : d ≤ tSched (s₀ + k) := le_trans hdt (sched_t_mono (by omega))
  obtain ⟨-, -, hm⟩ := dBlock_spec (s₀ + k) d hd2 hdts
  have hlen := dTailList_length_eq s₀ d hd2 hdt k
  have hmono : mSched s₀ d ≤ mSched (s₀ + k) d := by
    simpa using mSched_mono_of_active (s₀ := s₀) hd2 hdt (a := 0) (b := k) (by omega)
  have hdenpos : 0 < (mSched (s₀ + k) d : ℝ) - (mSched s₀ d : ℝ) := by
    have hlenpos : 0 < (dTailList s₀ d k).length := by
      have heqk : k = (k - 1) + 1 := by omega
      rw [heqk, dTailList, List.length_append]
      have hdts' : d ≤ tSched (s₀ + (k - 1)) := le_trans hdt (sched_t_mono (by omega))
      have := dBlock_length_pos (s₀ + (k - 1)) d hd2 hdts'
      omega
    rw [hlen] at hlenpos
    have hmono' : mSched s₀ d ≤ mSched (s₀ + k) d := hmono
    have : (0:ℝ) < ((mSched (s₀ + k) d - mSched s₀ d : ℕ) : ℝ) := by exact_mod_cast hlenpos
    rwa [Nat.cast_sub hmono'] at this
  have hnumeq : ((mSched (s₀ + k + 1) d - mSched (s₀ + k) d : ℕ) : ℝ)
      = ((dBlock (s₀ + k) d).length : ℝ) := by
    have heq2 : mSched (s₀ + k + 1) d - mSched (s₀ + k) d = (dBlock (s₀ + k) d).length := by
      omega
    rw [heq2]
  have hdeneq : (mSched (s₀ + k) d : ℝ) - (mSched s₀ d : ℝ)
      = ((dTailList s₀ d k).length : ℝ) := by
    rw [hlen]
    have := Nat.cast_sub hmono (R := ℝ)
    linarith [this]
  rw [hnumeq, hdeneq, div_lt_iff₀ (by rw [← hdeneq]; exact hdenpos)] at hratio
  exact hratio

theorem dTailList_append_take_hasDiscLt (s₀ d : ℕ) (hd2 : 2 ≤ d)
    (hdt : d ≤ tSched s₀) {ε : ℝ} (hε0 : 0 < ε) (hεg : schedEps (tSched (s₀ + 1)) ≤ ε) :
    ∃ S, 1 ≤ S ∧ ∀ k, S ≤ k → ∀ l, l ≤ (dBlock (s₀ + k) d).length →
      HasDiscLt (dTailList s₀ d k ++ (dBlock (s₀ + k) d).take l) (2 * ε) := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨S, hS1, hSshort⟩ := dBlock_short_of_dTailList s₀ d hd2 hdt hε0
  refine ⟨S, hS1, fun k hk l hl => ?_⟩
  have hk1 : 1 ≤ k := le_trans hS1 hk
  have hv : HasDiscLt (dTailList s₀ d k) ε := dTailList_hasDiscLt s₀ d hd2 hdt hεg k hk1
  exact hasDiscLt_append_take hd1 hv (hSshort k hk) l hl

/-! ## Locating the stage of a digit position -/

/-- Once `d` is active, `mSched` grows by at least `1` each stage (every
block is nonempty, `dBlock_length_pos`). -/
theorem mSched_ge_add (s₀ d : ℕ) (hd2 : 2 ≤ d) (hdt : d ≤ tSched s₀) :
    ∀ k, mSched s₀ d + k ≤ mSched (s₀ + k) d := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hdts : d ≤ tSched (s₀ + k) := le_trans hdt (sched_t_mono (by omega))
    have hpos := dBlock_length_pos (s₀ + k) d hd2 hdts
    obtain ⟨-, -, hm⟩ := dBlock_spec (s₀ + k) d hd2 hdts
    have heq : s₀ + (k + 1) = s₀ + k + 1 := by omega
    rw [heq, hm]
    omega

/-- Every digit position `p` past `m_d(s₀)` lies in a definite stage window
`[m_d(s), m_d(s+1))` with `s ≥ s₀` (mirrors `exists_stage`). -/
theorem exists_mSched_stage (s₀ d : ℕ) (hd2 : 2 ≤ d) (hdt : d ≤ tSched s₀)
    (p : ℕ) (hp : mSched s₀ d ≤ p) :
    ∃ s, s₀ ≤ s ∧ mSched s d ≤ p ∧ p < mSched (s + 1) d := by
  classical
  set Q : ℕ → Prop := fun k => mSched (s₀ + k) d ≤ p with hQdef
  have hQ0 : Q 0 := by simpa [hQdef] using hp
  have hQbig : ¬ Q (p + 1) := by
    have h := mSched_ge_add s₀ d hd2 hdt (p + 1)
    simp only [hQdef]
    omega
  set k := Nat.findGreatest Q (p + 1) with hkdef
  have hk : Q k := Nat.findGreatest_spec (Nat.zero_le _) hQ0
  have hkb : k ≤ p + 1 := Nat.findGreatest_le _
  have hkne : k ≠ p + 1 := fun h => hQbig (h ▸ hk)
  have hk1 : ¬ Q (k + 1) :=
    Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (by omega)
  refine ⟨s₀ + k, by omega, hk, ?_⟩
  have h2 : s₀ + k + 1 = s₀ + (k + 1) := by omega
  rw [h2]
  simp only [hQdef] at hk1
  omega

/-! ## Simple normality of `xstar` in base `d` -/

/-- Bridge back to real digit counts: the count of a value `c < d` in the
`ℕ`-valued image of a `Fin d` list equals the count of its `Fin d` witness in
the original list. -/
theorem count_map_val_eq {d : ℕ} (l : List (Fin d)) (c : ℕ) (hc : c < d) :
    (l.map Fin.val).count c = l.count (⟨c, hc⟩ : Fin d) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.count_cons]
    by_cases h : a.val = c
    · have ha : a = ⟨c, hc⟩ := Fin.ext h
      simp [h, ha, ih]
    · have ha : a ≠ ⟨c, hc⟩ := fun heq => h (heq ▸ rfl)
      simp [h, ha, ih]

/-- **Simple normality of `xstar` in base `d`** (B–Y §2.2, d-ary side): every
digit `c < d` occurs among the first `p` base-`d` digits of `xstar` with
frequency tending to `1/d`. -/
theorem xstar_dary_freq_tendsto (d : ℕ) (hd2 : 2 ≤ d) (c : ℕ) (hc : c < d) :
    Filter.Tendsto
      (fun p => (((List.range p).map (digitOf d xstar)).count c : ℝ) / p)
      Filter.atTop (nhds ((d : ℝ)⁻¹)) := by
  have hd1 : 1 ≤ d := by omega
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε5 : 0 < ε / 5 := by positivity
  -- pick an active stage `s₀` whose level clears the accuracy target
  obtain ⟨s₁, hs₁⟩ := sched_t_tendsto d
  obtain ⟨T, hT⟩ := exists_nat_ge (5 / ε)
  obtain ⟨s₂, hs₂⟩ := sched_t_tendsto T
  set s₀ := max s₁ s₂ with hs₀def
  have hs₁s₀ : s₁ ≤ s₀ := le_max_left _ _
  have hs₂s₀ : s₂ ≤ s₀ := le_max_right _ _
  have hdt : d ≤ tSched s₀ := le_trans hs₁ (sched_t_mono hs₁s₀)
  have hTt : T ≤ tSched (s₀ + 1) :=
    le_trans hs₂ (sched_t_mono (le_trans hs₂s₀ (by omega)))
  have hεg : schedEps (tSched (s₀ + 1)) ≤ ε / 5 := by
    rw [schedEps,
      div_le_div_iff₀ (by positivity : (0:ℝ) < (tSched (s₀+1) : ℝ) + 1) (by norm_num : (0:ℝ) < 5)]
    have hT0 : (0:ℝ) ≤ T := Nat.cast_nonneg _
    have hTtR : (T:ℝ) ≤ (tSched (s₀ + 1) : ℝ) := by exact_mod_cast hTt
    have h5ε : (5:ℝ) ≤ ε * T := by
      rw [div_le_iff₀ hε] at hT
      linarith [hT]
    nlinarith [hTtR, h5ε]
  obtain ⟨Sb, hSb⟩ := dFixedPrefix_append_dTailList_hasDiscLt s₀ d hd2 hdt hε5 hεg
  obtain ⟨Si, hSi1, hSishort⟩ := dBlock_short_of_dTailList s₀ d hd2 hdt hε5
  set S := max Sb Si + 1 with hSdef
  have hS1 : 1 ≤ S := by omega
  set N := max (mSched (s₀ + S) d) 1 with hNdef
  refine ⟨N, fun p hp => ?_⟩
  have hp1 : 1 ≤ p := le_trans (le_max_right _ _) hp
  have hpR : (0:ℝ) < p := by exact_mod_cast hp1
  have hpN : mSched (s₀ + S) d ≤ p := le_trans (le_max_left _ _) hp
  have hdtS : d ≤ tSched (s₀ + S) := le_trans hdt (sched_t_mono (by omega))
  obtain ⟨s, hSs, hsle, hslt⟩ := exists_mSched_stage (s₀ + S) d hd2 hdtS p hpN
  set K := s - s₀ with hKdef
  have hKS : S ≤ K := by omega
  have hK1 : 1 ≤ K := le_trans hS1 hKS
  have hsK : s = s₀ + K := by omega
  have hSbK : Sb ≤ K - 1 := by omega
  have hSiK : Si ≤ K := by omega
  have hboundary := hSb (K - 1) hSbK
  have hK1eq : K - 1 + 1 = K := by omega
  rw [hK1eq] at hboundary
  -- the accumulated good spine covers `[0, m_d(s))`
  set spine := dFixedPrefix d (mSched s₀ d) hd2 ++ dTailList s₀ d K with hspine
  have hspineLen : spine.length = mSched s d := by
    rw [hspine, List.length_append, dFixedPrefix_length,
      dTailList_length_eq s₀ d hd2 hdt K, hsK]
    have hmono : mSched s₀ d ≤ mSched (s₀ + K) d := by
      simpa using mSched_mono_of_active (s₀ := s₀) hd2 hdt (a := 0) (b := K) (by omega)
    omega
  have hdts : d ≤ tSched s := by rw [hsK]; exact le_trans hdt (sched_t_mono (by omega))
  set l := p - mSched s d with hldef
  have hlle : l ≤ (dBlock s d).length := by
    have hm := (dBlock_spec s d hd2 hdts).2.2
    omega
  have hshort : ((dBlock s d).length : ℝ) < (2 * (ε / 5)) * spine.length := by
    have h1 : ((dBlock (s₀ + K) d).length : ℝ) < (ε / 5) * (dTailList s₀ d K).length :=
      hSishort K hSiK
    rw [← hsK] at h1
    have h2 : ((dTailList s₀ d K).length : ℝ) ≤ (spine.length : ℝ) := by
      rw [hspine, List.length_append]
      have : (0:ℝ) ≤ (dFixedPrefix d (mSched s₀ d) hd2).length := Nat.cast_nonneg _
      push_cast
      linarith
    have hlennn : (0:ℝ) ≤ (spine.length : ℝ) := Nat.cast_nonneg _
    calc ((dBlock s d).length : ℝ) < (ε / 5) * (dTailList s₀ d K).length := h1
      _ ≤ (ε / 5) * spine.length := mul_le_mul_of_nonneg_left h2 hε5.le
      _ ≤ (2 * (ε / 5)) * spine.length := by nlinarith [hlennn]
  have hcombined := hasDiscLt_append_take hd1 hboundary hshort l hlle
  have hcombLen : (spine ++ (dBlock s d).take l).length = p := by
    rw [List.length_append, hspineLen, List.length_take, min_eq_left hlle]
    omega
  -- digit equality: the combined Fin-d list matches the real digit prefix
  have hdigeq : (spine ++ (dBlock s d).take l).map Fin.val
      = (List.range p).map (digitOf d xstar) := by
    have hfix := dFixedPrefix_digit_eq d (mSched s₀ d) hd2
    have htail := dTailList_digit_eq s₀ d hd2 hdt K
    rw [dTailList_length_eq s₀ d hd2 hdt K] at htail
    have hblkfull := (dBlock_spec s d hd2 hdts).2.1
    have hrangetake : (List.range (dBlock s d).length).take l = List.range l := by
      apply List.ext_getElem
      · simp; omega
      · intro i h1 h2; simp
    have hblktake : (List.range l).map (fun i => digitOf d xstar (mSched s d + i))
        = ((dBlock s d).take l).map Fin.val := by
      rw [← hrangetake, List.map_take, List.map_take, hblkfull]
    have hmono : mSched s₀ d ≤ mSched (s₀ + K) d := by
      simpa using mSched_mono_of_active (s₀ := s₀) hd2 hdt (a := 0) (b := K) (by omega)
    have step1 : List.range p
        = List.range (mSched s d) ++ (List.range l).map (mSched s d + ·) := by
      rw [← range_add_eq]; congr 1; omega
    have step2 : List.range (mSched s d)
        = List.range (mSched s₀ d) ++ (List.range (mSched (s₀ + K) d - mSched s₀ d)).map
            (mSched s₀ d + ·) := by
      rw [← range_add_eq]; congr 1; rw [hsK]; omega
    have hsplit : List.range p
        = List.range (mSched s₀ d) ++ (List.range (mSched (s₀ + K) d - mSched s₀ d)).map
            (mSched s₀ d + ·) ++ (List.range l).map (mSched s d + ·) := by
      rw [step1, step2, List.append_assoc]
    rw [List.map_append, List.map_append, hsplit, List.map_append, List.map_append,
      List.map_map, List.map_map]
    simp only [Function.comp_def]
    rw [hfix, htail, hblktake]
  -- assemble the final metric bound
  have hHDL := hcombined ⟨c, hc⟩
  rw [Real.dist_eq]
  have heq : (((List.range p).map (digitOf d xstar)).count c : ℝ) / p - (d:ℝ)⁻¹
      = ((((spine ++ (dBlock s d).take l).map Fin.val).count c : ℝ)
          - (spine ++ (dBlock s d).take l).length / d) / p := by
    rw [hdigeq, hcombLen]
    have hdR : (d:ℝ) ≠ 0 := by positivity
    field_simp
  rw [heq, count_map_val_eq _ c hc, abs_div, abs_of_pos hpR, div_lt_iff₀ hpR]
  calc |((spine ++ (dBlock s d).take l).count (⟨c, hc⟩ : Fin d) : ℝ)
        - (spine ++ (dBlock s d).take l).length / d|
      < 2 * (2 * (ε / 5)) * (spine ++ (dBlock s d).take l).length := hHDL
    _ = 4 * (ε / 5) * p := by rw [hcombLen]; ring
    _ ≤ ε * p := by nlinarith [hpR.le]

end NormalNumbers
