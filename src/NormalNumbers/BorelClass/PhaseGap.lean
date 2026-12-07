/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Architect
import NormalNumbers.BorelClass.PhasePencil

/-!
# The top-gap mechanism with a phase is exhausted

Lane E, laps 20–21.

Lap 17's `ShiftMultiplier.topGap_iff` classified the pairs `(A, q)` for which `A x² + q x` maps
`(0, 2/3)` into the top gap `[-1/3, 0)`: exactly `(1, -1)` and `(3, -2)`.  Lap 20 found that the
second block of a root of `d (A x² + B x) + C` carries a phase `ρ = C/d` mod `1`
(`PhasePencil.shift_of_root_phase`), so the right question has a third parameter.  This module
answers it:

* `phase_bounds`: the phase is pinned by the limit `x → 0⁺`;
* **`topGapPhase_iff`**: the top-gap closures are exactly `(0, 0, [2/3, 1))`,
  `(-1, 1, [2/3, 3/4))`, `(1, -1, {0} ∪ [11/12, 1))` and `(3, -2, {0})`;
* `topGapPhase_zero`: at `ρ = 0` it agrees with `topGap_iff` (control).

**One closure by another mechanism.**  The phase scan (`experiments/ruler_zero/probe21_phase_scan.js`:
`0 < |A| ≤ 8`, `|q| ≤ 10`, phases `r/d` with `d ∈ {3, 5, 7, 12}`, 5376 sets, exact interval
arithmetic) finds exactly one phase set outside the list above whose surviving cells keep a bounded
number of half-length prefixes (three, at depths `20, 28, 36`): `(3, -2, 11/12)`.  It closes by the
**second-level gap** `(7/12, 5/8)` of `K` (`phaseJoint_three_neg_two_eleven`), hence
**`secondGapPencil_hit`**: every irrational root in `(0, 1)` of `36x² - 12(2^L + 2)x + c`,
`c ≡ 11 (mod 12)`, has an `11`, for every `L`.  `not_topGap_three_neg_two_eleven` checks that this
is not a case of `topGapPhase_iff`.  As with the other closed classes, the `11` lies in a window
after digit `L`; none of this is recurrence.

The non-degenerate classes with `ρ ≠ 0` are the closed residue classes of `PhasePencil`
(`thirdPencil_hit` at `ρ = 2/3`, `twelfthPencil_hit` at `ρ = 11/12`); the interior phases
`2/3 < ρ < 3/4` and `11/12 < ρ < 1` put the `11` in a fixed prefix of the tail, because the phase
itself starts `0.1011…` or `0.111…`.
-/

namespace NormalNumbers.BorelClass.PhaseGap

open Filter Topology
open NormalNumbers.BorelClass.TopDimension
open NormalNumbers.BorelClass.Amplify
open NormalNumbers.BorelClass.BandZero (occurs_of_nat_hit)
open NormalNumbers.BorelClass.ShiftedPencil
open NormalNumbers.BorelClass.PhasePencil

/-- **The phase is pinned by the limit `x → 0⁺`.**  If the tail `A x² + q x + ρ` stays in
`[k + 2/3, k + 1)` on `(0, 2/3)`, then `k + 2/3 ≤ ρ ≤ k + 1`. -/
theorem phase_bounds {A q k : ℤ} {ρ : ℝ}
    (h : ∀ x : ℝ, 0 < x → x < 2 / 3 →
      (k : ℝ) + 2 / 3 ≤ (A : ℝ) * x ^ 2 + q * x + ρ ∧ (A : ℝ) * x ^ 2 + q * x + ρ < k + 1) :
    (k : ℝ) + 2 / 3 ≤ ρ ∧ ρ ≤ k + 1 := by
  have hc : Continuous (fun x : ℝ => (A : ℝ) * x ^ 2 + q * x + ρ) := by fun_prop
  have ht : Tendsto (fun x : ℝ => (A : ℝ) * x ^ 2 + q * x + ρ) (𝓝[>] 0) (𝓝 ρ) := by
    have := hc.continuousAt (x := 0) |>.tendsto
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
      zero_add] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x ∧ x < 2 / 3 := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 2 / 3 by norm_num)] with x hx
    exact hx
  constructor
  · exact ge_of_tendsto ht (hev.mono fun x hx => (h x hx.1 hx.2).1)
  · exact le_of_tendsto ht (hev.mono fun x hx => (h x hx.1 hx.2).2.le)

/-- **The top-gap closures with a phase.**  For integers `A, q` and a phase `ρ ∈ [0, 1)`, the image
of `(0, 2/3)` (the hull of `K` minus its ends) under `A x² + q x + ρ` lies in one translate
`[k + 2/3, k + 1)` of the top gap exactly for

* `(A, q) = (0, 0)` and `ρ ∈ [2/3, 1)` (degenerate: the constant phase),
* `(-1, 1)` and `ρ ∈ [2/3, 3/4)` (`PhasePencil.phaseJoint_neg_one_one`, `thirdPencil_hit`),
* `(1, -1)` and `ρ ∈ {0} ∪ [11/12, 1)` (`ShiftedPencil.succPencil_hit`,
  `PhasePencil.phaseJoint_one_neg_one`, `twelfthPencil_hit`),
* `(3, -2)` and `ρ = 0` (`ShiftedPencil.tangentPencil_hit`).

Convention as in `ShiftMultiplier.topGap_iff` (closed at `k + 2/3`, open at `k + 1`), which is the
case `ρ = 0` (`topGapPhase_zero`).  The tangent class `(-3, 2, 2/3)`
(`PhasePencil.thirdTangentPencil_hit`) is not in the list: its value at `x = 1/3` is exactly `1`,
so it is closed only up to that point (`PhasePencil.phaseJoint_neg_three_two`).

Proof: the limit `x → 0⁺` pins `ρ` (`phase_bounds`), so `A x² + q x ∈ [-1/3, 1/3)` with
oscillation below `1/3`; the values at `x = 1/2, 1/3, 1/4, 3/5, 33/50` are twelve integer linear
constraints on `(A, q)` whose only solutions are the four pairs; the values at `1/2` and `1/3`
then give `k` and the range of `ρ`.  So the top-gap mechanism with a rational phase is exhausted:
every other pencil `d (A x² + B x) + C` that two blocks close must close by something other than
the top gap. -/
@[blueprint (title := "The top-gap closures A x^2 + q x + rho (phase rho) are exactly (0,0,[2/3,1)), (-1,1,[2/3,3/4)), (1,-1,{0} u [11/12,1)), (3,-2,{0})")]
theorem topGapPhase_iff (A q : ℤ) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    (∃ k : ℤ, ∀ x : ℝ, 0 < x → x < 2 / 3 →
      (k : ℝ) + 2 / 3 ≤ (A : ℝ) * x ^ 2 + q * x + ρ ∧ (A : ℝ) * x ^ 2 + q * x + ρ < k + 1) ↔
      (A = 0 ∧ q = 0 ∧ 2 / 3 ≤ ρ) ∨ (A = -1 ∧ q = 1 ∧ 2 / 3 ≤ ρ ∧ ρ < 3 / 4) ∨
        (A = 1 ∧ q = -1 ∧ (ρ = 0 ∨ 11 / 12 ≤ ρ)) ∨ (A = 3 ∧ q = -2 ∧ ρ = 0) := by
  constructor
  · rintro ⟨k, h⟩
    obtain ⟨l0, l1⟩ := phase_bounds h
    -- the quadratic part lies in `[-1/3, 1/3)` and its oscillation is below `1/3`
    have hf : ∀ x : ℝ, 0 < x → x < 2 / 3 →
        -(1 / 3) ≤ (A : ℝ) * x ^ 2 + q * x ∧ (A : ℝ) * x ^ 2 + q * x < 1 / 3 := by
      intro x h0 h1
      obtain ⟨a, b⟩ := h x h0 h1
      constructor <;> linarith
    have hd : ∀ x y : ℝ, 0 < x → x < 2 / 3 → 0 < y → y < 2 / 3 →
        ((A : ℝ) * x ^ 2 + q * x) - ((A : ℝ) * y ^ 2 + q * y) < 1 / 3 := by
      intro x y hx0 hx1 hy0 hy1
      obtain ⟨a, b⟩ := h x hx0 hx1
      obtain ⟨c, d⟩ := h y hy0 hy1
      linarith
    obtain ⟨a1, b1⟩ := hf (1 / 2) (by norm_num) (by norm_num)
    obtain ⟨a2, b2⟩ := hf (1 / 3) (by norm_num) (by norm_num)
    obtain ⟨a3, b3⟩ := hf (1 / 4) (by norm_num) (by norm_num)
    obtain ⟨a4, b4⟩ := hf (3 / 5) (by norm_num) (by norm_num)
    have d1 := hd (3 / 5) (1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have d2 := hd (1 / 4) (3 / 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have d3 := hd (33 / 50) (1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have d4 := hd (1 / 4) (33 / 50) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have i1 : (-4 : ℤ) ≤ 3 * A + 6 * q := by
      have : ((-4 : ℤ) : ℝ) ≤ ((3 * A + 6 * q : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have i2 : 3 * A + 6 * q < 4 := by
      have : ((3 * A + 6 * q : ℤ) : ℝ) < ((4 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have i3 : (-3 : ℤ) ≤ A + 3 * q := by
      have : ((-3 : ℤ) : ℝ) ≤ ((A + 3 * q : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have i4 : A + 3 * q < 3 := by
      have : ((A + 3 * q : ℤ) : ℝ) < ((3 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have i5 : (-16 : ℤ) ≤ 3 * A + 12 * q := by
      have : ((-16 : ℤ) : ℝ) ≤ ((3 * A + 12 * q : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have i6 : 3 * A + 12 * q < 16 := by
      have : ((3 * A + 12 * q : ℤ) : ℝ) < ((16 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have i7 : (-25 : ℤ) ≤ 27 * A + 45 * q := by
      have : ((-25 : ℤ) : ℝ) ≤ ((27 * A + 45 * q : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have i8 : 27 * A + 45 * q < 25 := by
      have : ((27 * A + 45 * q : ℤ) : ℝ) < ((25 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have i9 : 357 * A + 420 * q < 400 := by
      have : ((357 * A + 420 * q : ℤ) : ℝ) < ((400 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have i10 : -357 * A - 420 * q < 400 := by
      have : ((-357 * A - 420 * q : ℤ) : ℝ) < ((400 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have i11 : 44772 * A + 49200 * q < 40000 := by
      have : ((44772 * A + 49200 * q : ℤ) : ℝ) < ((40000 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have i12 : -44772 * A - 49200 * q < 40000 := by
      have : ((-44772 * A - 49200 * q : ℤ) : ℝ) < ((40000 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have hq : -4 ≤ q ∧ q ≤ 3 := by omega
    have hcases : (A = 0 ∧ q = 0) ∨ (A = -1 ∧ q = 1) ∨ (A = 1 ∧ q = -1) ∨ (A = 3 ∧ q = -2) := by
      obtain ⟨hq1, hq2⟩ := hq
      interval_cases q <;> omega
    -- the integer `k`
    have kup : (k : ℝ) < 1 / 3 := by linarith
    have klo : (-1 : ℝ) ≤ k := by linarith
    have kup' : k ≤ 0 := by
      have : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
      have := (Int.cast_lt (R := ℝ)).1 this
      omega
    have klo' : -1 ≤ k := by exact_mod_cast klo
    obtain ⟨hk1, hk2⟩ := h (1 / 2) (by norm_num) (by norm_num)
    obtain ⟨hk3, hk4⟩ := h (1 / 3) (by norm_num) (by norm_num)
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left
      refine ⟨rfl, rfl, ?_⟩
      rcases (show k = -1 ∨ k = 0 by omega) with rfl | rfl
      · push_cast at hk2; norm_num at hk2; linarith
      · push_cast at l0; linarith
    · right; left
      refine ⟨rfl, rfl, ?_, ?_⟩
      · rcases (show k = -1 ∨ k = 0 by omega) with rfl | rfl
        · push_cast at hk2; norm_num at hk2; linarith
        · push_cast at l0; linarith
      · rcases (show k = -1 ∨ k = 0 by omega) with rfl | rfl
        · push_cast at hk2; norm_num at hk2; linarith
        · push_cast at hk2; norm_num at hk2; linarith
    · right; right; left
      refine ⟨rfl, rfl, ?_⟩
      rcases (show k = -1 ∨ k = 0 by omega) with rfl | rfl
      · left; push_cast at l1; linarith
      · right; push_cast at hk1; norm_num at hk1; linarith
    · right; right; right
      refine ⟨rfl, rfl, ?_⟩
      rcases (show k = -1 ∨ k = 0 by omega) with rfl | rfl
      · push_cast at l1 hk3; norm_num at hk3; linarith
      · push_cast at l1 hk3; norm_num at hk3; linarith
  · rintro (⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h1, h2⟩ | ⟨rfl, rfl, h | h⟩ | ⟨rfl, rfl, rfl⟩)
    · refine ⟨0, fun x _ _ => ?_⟩
      push_cast
      constructor <;> nlinarith
    · refine ⟨0, fun x hx0 hx1 => ?_⟩
      push_cast
      constructor <;> nlinarith [sq_nonneg (x - 1 / 2)]
    · subst h
      refine ⟨-1, fun x hx0 hx1 => ?_⟩
      push_cast
      constructor <;> nlinarith [sq_nonneg (x - 1 / 2)]
    · refine ⟨0, fun x hx0 hx1 => ?_⟩
      push_cast
      constructor <;> nlinarith [sq_nonneg (x - 1 / 2)]
    · refine ⟨-1, fun x hx0 hx1 => ?_⟩
      push_cast
      constructor <;> nlinarith [sq_nonneg (x - 1 / 3)]

/-- **Control: the case `ρ = 0` is lap 17's `ShiftMultiplier.topGap_iff`.** -/
theorem topGapPhase_zero (A q : ℤ) :
    (∃ k : ℤ, ∀ x : ℝ, 0 < x → x < 2 / 3 →
      (k : ℝ) + 2 / 3 ≤ (A : ℝ) * x ^ 2 + q * x + 0 ∧ (A : ℝ) * x ^ 2 + q * x + 0 < k + 1) ↔
      (A = 1 ∧ q = -1) ∨ (A = 3 ∧ q = -2) := by
  rw [topGapPhase_iff A q 0 le_rfl one_pos]
  constructor
  · rintro (⟨-, -, h⟩ | ⟨-, -, h, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩)
    · norm_num at h
    · norm_num at h
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, Or.inl rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, rfl⟩))

/-- **Agreement with `topGap_iff`.**  Lap 17's classification (stated with `-1/3 ≤ f < 0`) and the
phase classification at `ρ = 0` have the same answer. -/
theorem topGap_iff_agrees (A q : ℤ) :
    (∀ x : ℝ, 0 < x → x < 2 / 3 →
        -(1 / 3) ≤ (A : ℝ) * x ^ 2 + q * x ∧ (A : ℝ) * x ^ 2 + q * x < 0) ↔
      (∃ k : ℤ, ∀ x : ℝ, 0 < x → x < 2 / 3 →
        (k : ℝ) + 2 / 3 ≤ (A : ℝ) * x ^ 2 + q * x + 0 ∧ (A : ℝ) * x ^ 2 + q * x + 0 < k + 1) := by
  rw [ShiftMultiplier.topGap_iff, topGapPhase_zero]

/-! ## A closure by the second-level gap (the phase scan, lap 21) -/

/-- **No shift of an `11`-free real lies strictly inside a translate of the top gap.** -/
theorem not_free_of_shift_gap {y : ℝ} (hy0 : 0 ≤ y) (hf : FreeReal y) (L : ℕ) (k : ℤ)
    (h1 : 2 / 3 + (k : ℝ) < (2 : ℝ) ^ L * y) (h2 : (2 : ℝ) ^ L * y < 1 + k) : False := by
  have hs := freeReal_fract_shift hy0 hf L
  have e : Int.fract ((2 : ℝ) ^ L * y) = (2 : ℝ) ^ L * y - k := by
    rw [Int.fract_eq_iff]
    exact ⟨by linarith, by linarith, k, by ring⟩
  have := le_two_thirds (Int.fract_lt_one _) hs
  rw [e] at this
  linarith

/-- **The phase set `(3, -2, 11/12)` has at most four points, by the second-level gap.**  The
second block is `v = 7/12 + 3 (x - 1/3)²`.  For `x` outside `[1/6, 1/2]` it is in the top gap.
On `(1/6, 1/4)` and `(1/3, 1/2)` the point `x` itself is in a gap of `K`.  On `[1/4, 1/3)` the
value `v` lies in `(7/12, 5/8)`, the gap of `K` between `1/2 + K/8` and `5/8 + K/16`.  So this
closure is not a top-gap closure (`topGapPhase_iff` excludes `(3, -2, 11/12)`): it is the one
phase set in the scan box that closes by another mechanism
(`experiments/ruler_zero/probe21_phase_scan.js`: three half-prefixes at depths `20, 28, 36`). -/
theorem phaseJoint_three_neg_two_eleven :
    PhaseJoint 3 (-2) (11 / 12) ⊆ {0, 1 / 6, 1 / 3, 1 / 2} := by
  rintro x ⟨hx0, hx1, hf, h⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  by_contra hne
  simp only [not_or] at hne
  obtain ⟨hne0, hne6, hne3, hne2⟩ := hne
  have hx0' : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hne0)
  have hx23 : x ≤ 2 / 3 := le_two_thirds hx1 hf
  have hvx : ((3 : ℤ) : ℝ) * x ^ 2 + ((-2 : ℤ) : ℝ) * x + 11 / 12 = 3 * (x - 1 / 3) ^ 2 + 7 / 12 := by
    push_cast; ring
  rw [hvx] at h
  have hv0 : (0 : ℝ) ≤ 3 * (x - 1 / 3) ^ 2 + 7 / 12 := by positivity
  have hv1 : 3 * (x - 1 / 3) ^ 2 + 7 / 12 < 1 := by nlinarith
  have hfe : Int.fract (3 * (x - 1 / 3) ^ 2 + 7 / 12) = 3 * (x - 1 / 3) ^ 2 + 7 / 12 :=
    Int.fract_eq_self.2 ⟨hv0, hv1⟩
  rw [hfe] at h
  have hv23 : 3 * (x - 1 / 3) ^ 2 + 7 / 12 ≤ 2 / 3 := le_two_thirds hv1 h
  have h6 : 1 / 6 < x := lt_of_le_of_ne (by nlinarith) (Ne.symm hne6)
  have h2' : x < 1 / 2 := lt_of_le_of_ne (by nlinarith) hne2
  rcases lt_or_ge x (1 / 4) with hx4 | hx4
  · exact not_free_of_shift_gap hx0 hf 2 0 (by norm_num; linarith) (by norm_num; linarith)
  · rcases lt_or_ge (1 / 3) x with hx3 | hx3
    · exact not_free_of_shift_gap hx0 hf 1 0 (by norm_num; linarith) (by norm_num; linarith)
    · have hx3' : x < 1 / 3 := lt_of_le_of_ne hx3 hne3
      have hsq : 0 < (x - 1 / 3) ^ 2 := by
        apply sq_pos_of_ne_zero
        intro h'
        exact hne3 (by linarith)
      have hsq' : (x - 1 / 3) ^ 2 ≤ 1 / 144 := by nlinarith
      exact not_free_of_shift_gap hv0 h 3 4 (by norm_num; nlinarith) (by norm_num; nlinarith)

/-- **The pencil `36x² - 12(2^L + 2)x + c`, `c ≡ 11 (mod 12)`.**  Every root in `(0, 1)` other
than `1/6`, `1/3`, `1/2` has an `11`, for every `L`: the tail after `L` bits is
`7/12 + 3 (x - 1/3)²`, and `phaseJoint_three_neg_two_eleven` closes it by the second-level gap. -/
@[blueprint (title := "Every irrational root in (0,1) of 36x^2 - 12(2^L + 2)x + c with c = 11 mod 12 has an 11 in base 2 (second-level gap)")]
theorem secondGapPencil_hit {L : ℕ} {c : ℤ} (hc : c % 12 = 11) (x : ℝ) (hx0 : 0 < x)
    (hx1 : x < 1) (h6 : x ≠ 1 / 6) (h3 : x ≠ 1 / 3) (h2 : x ≠ 1 / 2)
    (hroot : 36 * x ^ 2 - 12 * (2 ^ L + 2) * x + c = 0) :
    ∃ n : ℕ, ⌊(2 : ℝ) ^ (n + 2) * x⌋₊ % 4 = 3 := by
  by_contra hno
  have hf : FreeReal x := fun n hn => hno ⟨n, hn⟩
  have hroot' : ((12 : ℕ) : ℝ) * (((3 : ℤ) : ℝ) * x ^ 2 + ((-(2 ^ L + 2) : ℤ) : ℝ) * x) + (c : ℝ)
      = 0 := by
    push_cast
    linear_combination hroot
  have hm := mem_phaseJoint_of_root (by norm_num) hx0.le hx1 hroot' hf L
  have e : (2 : ℤ) ^ L + -(2 ^ L + 2) = -2 := by ring
  rw [e] at hm
  have hc12 : c = 12 * (c / 12) + 11 := by omega
  have hcR : (c : ℝ) = 12 * ((c / 12 : ℤ) : ℝ) + 11 := by exact_mod_cast hc12
  have hph : (c : ℝ) / ((12 : ℕ) : ℝ) = 11 / 12 + ((c / 12 : ℤ) : ℝ) := by
    push_cast; linarith
  rw [hph, phaseJoint_add_intCast] at hm
  have := phaseJoint_three_neg_two_eleven hm
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
  rcases this with h | h | h | h
  · exact hx0.ne' h
  · exact h6 h
  · exact h3 h
  · exact h2 h

/-- No member of the pencil `36x² - 12(2^L + 2)x + c`, `c ≡ 11 (mod 12)`, is an
`Amplify.IsException`, at any height. -/
theorem secondGapPencil_no_exception {L : ℕ} {c : ℤ} (hc : c % 12 = 11) (H : ℕ) (x : ℝ)
    (hroot : 36 * x ^ 2 - 12 * (2 ^ L + 2) * x + c = 0) : ¬ IsException H x := by
  rintro ⟨hirr, hx0, hx1, hfree, -⟩
  have h6 : x ≠ 1 / 6 := fun h => hirr ⟨1 / 6, by rw [h]; push_cast; ring⟩
  have h3 : x ≠ 1 / 3 := fun h => hirr ⟨1 / 3, by rw [h]; push_cast; ring⟩
  have h2 : x ≠ 1 / 2 := fun h => hirr ⟨1 / 2, by rw [h]; push_cast; ring⟩
  obtain ⟨n, hn⟩ := occurs_of_nat_hit hx0.le (secondGapPencil_hit hc x hx0 hx1 h6 h3 h2 hroot)
  exact hfree n hn

/-- **Control: `(3, -2, 11/12)` is not a top-gap closure**, so the second-level gap is a second
mechanism and not a case of `topGapPhase_iff`. -/
theorem not_topGap_three_neg_two_eleven :
    ¬ ∃ k : ℤ, ∀ x : ℝ, 0 < x → x < 2 / 3 →
      (k : ℝ) + 2 / 3 ≤ ((3 : ℤ) : ℝ) * x ^ 2 + ((-2 : ℤ) : ℝ) * x + 11 / 12 ∧
        ((3 : ℤ) : ℝ) * x ^ 2 + ((-2 : ℤ) : ℝ) * x + 11 / 12 < k + 1 := by
  rw [topGapPhase_iff 3 (-2) (11 / 12) (by norm_num) (by norm_num)]
  norm_num

end NormalNumbers.BorelClass.PhaseGap
