/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib

/-!
# Bad runs of a doubling orbit are distinct rational lines

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts") and `RidoutCover`.
An elementary mechanism, independently checked and formalized.  Fix any real `ξ`,
a cofactor bound `Q` and a tolerance `β` with `3 Q β < 1`.  A WITNESS at index `u` is
`(q, p)` with `1 ≤ q ≤ Q` and `|q 2^u ξ - p| < β`; `u` is BAD when it has one.  The VALUE of
the witness is the rational `p/(q 2^u)`.

* `same_index`: two witnesses at one index have `p q' = p' q` (the integer `q p' - q' p` has
  modulus `< 2Qβ < 1`).
* `next_index`: witnesses at `u` and `u + 1` have `2 p q' = p' q` (modulus `< (2q' + q) β`).
  So every witness along a consecutive bad run has the same value (`run_const`).
* `fill`: if one value is witnessed at `u` and at `u' ≥ u`, it is witnessed at every
  `u'' ∈ [u, u']`, with denominator `gcd(q 2^u'', q' 2^u')`, cofactor `≤ q`, and residual at most
  the one at `u'` (a smaller multiple of the same `|ξ - v|`).
* **`runs_distinct`**: two witnesses separated by a GOOD index have different values.  So
  distinct maximal bad runs give distinct rational lines.
* `entry_residual`: if one value is witnessed at `u₀` and `u₁ ≥ u₀`, the entry residual is at
  most `Q β 2^-(u₁ - u₀)`: a run of length `L` improves the entry residual by `2^-(L-1)`, up to
  the factor `Q` from the cofactor change.

**POSITIVE (kernel), elementary, any real `ξ`.**  No Diophantine input.  The charging of long
runs to a line count (Bugeaud-Evertse Cor. 5.2 with an odd cofactor `q ≤ y^η`) is the next step
and is not done here; a constant `β` alone does not meet the power threshold at large `u`, so
only sufficiently long runs can be charged.
-/

namespace NormalNumbers.SqrtTwoRoutes.RunLines

/-- A witness at index `u`. -/
def Wit (ξ β : ℝ) (Q u q : ℕ) (p : ℤ) : Prop :=
  1 ≤ q ∧ q ≤ Q ∧ |(q : ℝ) * 2 ^ u * ξ - p| < β

/-- The rational value of a witness. -/
noncomputable def val (u q : ℕ) (p : ℤ) : ℝ := (p : ℝ) / ((q : ℝ) * 2 ^ u)

theorem int_eq_zero_of_abs_lt_one {n : ℤ} (h : |(n : ℝ)| < 1) : n = 0 := by
  have : |n| < 1 := by exact_mod_cast h
  rw [abs_lt] at this; omega

/-- Two witnesses at one index have the same value. -/
theorem same_index {ξ β : ℝ} {Q u q q' : ℕ} {p p' : ℤ} (hβ : 3 * Q * β < 1)
    (h : Wit ξ β Q u q p) (h' : Wit ξ β Q u q' p') : p * q' = p' * q := by
  obtain ⟨hq1, hqQ, hr⟩ := h
  obtain ⟨hq1', hqQ', hr'⟩ := h'
  have hqR : (q : ℝ) ≤ Q := by exact_mod_cast hqQ
  have hqR' : (q' : ℝ) ≤ Q := by exact_mod_cast hqQ'
  have hβ0 : 0 ≤ β := le_trans (abs_nonneg _) hr.le
  have key : ((q * p' - q' * p : ℤ) : ℝ) =
      (q' : ℝ) * ((q : ℝ) * 2 ^ u * ξ - p) - q * ((q' : ℝ) * 2 ^ u * ξ - p') := by
    push_cast; ring
  have hb : |((q * p' - q' * p : ℤ) : ℝ)| < 1 := by
    rw [key]
    calc |(q' : ℝ) * ((q : ℝ) * 2 ^ u * ξ - p) - q * ((q' : ℝ) * 2 ^ u * ξ - p')|
        ≤ q' * |(q : ℝ) * 2 ^ u * ξ - p| + q * |(q' : ℝ) * 2 ^ u * ξ - p'| := by
          refine (abs_sub _ _).trans ?_
          simp only [abs_mul, Nat.abs_cast, le_refl]
      _ ≤ Q * β + Q * β := by
          gcongr
      _ < 1 := by linarith
  have := int_eq_zero_of_abs_lt_one hb
  linarith

/-- Witnesses at `u` and `u + 1` have the same value. -/
theorem next_index {ξ β : ℝ} {Q u q q' : ℕ} {p p' : ℤ} (hβ : 3 * Q * β < 1)
    (h : Wit ξ β Q u q p) (h' : Wit ξ β Q (u + 1) q' p') : 2 * p * q' = p' * q := by
  obtain ⟨hq1, hqQ, hr⟩ := h
  obtain ⟨hq1', hqQ', hr'⟩ := h'
  have hqR : (q : ℝ) ≤ Q := by exact_mod_cast hqQ
  have hqR' : (q' : ℝ) ≤ Q := by exact_mod_cast hqQ'
  have key : ((q * p' - 2 * q' * p : ℤ) : ℝ) =
      2 * (q' : ℝ) * ((q : ℝ) * 2 ^ u * ξ - p) - q * ((q' : ℝ) * 2 ^ (u + 1) * ξ - p') := by
    push_cast; ring
  have hb : |((q * p' - 2 * q' * p : ℤ) : ℝ)| < 1 := by
    rw [key]
    calc |2 * (q' : ℝ) * ((q : ℝ) * 2 ^ u * ξ - p) - q * ((q' : ℝ) * 2 ^ (u + 1) * ξ - p')|
        ≤ 2 * q' * |(q : ℝ) * 2 ^ u * ξ - p| + q * |(q' : ℝ) * 2 ^ (u + 1) * ξ - p'| := by
          refine (abs_sub _ _).trans ?_
          simp only [abs_mul, Nat.abs_cast, abs_two, le_refl]
      _ ≤ 2 * Q * β + Q * β := by gcongr
      _ < 1 := by linarith
  have := int_eq_zero_of_abs_lt_one hb
  linarith

theorem val_eq_of_same {u q q' : ℕ} {p p' : ℤ} (hq : 1 ≤ q) (hq' : 1 ≤ q')
    (h : p * q' = p' * q) : val u q p = val u q' p' := by
  unfold val
  have h1 : (0 : ℝ) < q := by exact_mod_cast hq
  have h2 : (0 : ℝ) < q' := by exact_mod_cast hq'
  have hR : (p : ℝ) * q' = p' * q := by exact_mod_cast h
  rw [div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (2 : ℝ) ^ u * hR

theorem val_eq_of_next {u q q' : ℕ} {p p' : ℤ} (hq : 1 ≤ q) (hq' : 1 ≤ q')
    (h : 2 * p * q' = p' * q) : val u q p = val (u + 1) q' p' := by
  unfold val
  have h1 : (0 : ℝ) < q := by exact_mod_cast hq
  have h2 : (0 : ℝ) < q' := by exact_mod_cast hq'
  have hR : 2 * (p : ℝ) * q' = p' * q := by exact_mod_cast h
  rw [div_eq_div_iff (by positivity) (by positivity), pow_succ]
  linear_combination (2 : ℝ) ^ u * hR

/-- **Constant value along a bad run**, for any choice of witnesses. -/
theorem run_const {ξ β : ℝ} {Q : ℕ} (hβ : 3 * Q * β < 1) (qf : ℕ → ℕ) (pf : ℕ → ℤ) (a : ℕ) :
    ∀ L : ℕ, (∀ i ≤ L, Wit ξ β Q (a + i) (qf (a + i)) (pf (a + i))) →
      val (a + L) (qf (a + L)) (pf (a + L)) = val a (qf a) (pf a) := by
  intro L
  induction L with
  | zero => intro _; rfl
  | succ L ih =>
    intro hw
    have h1 := hw L (by omega)
    have h2 := hw (L + 1) le_rfl
    rw [show a + (L + 1) = a + L + 1 by ring] at h2 ⊢
    rw [← val_eq_of_next h1.1 h2.1 (next_index hβ h1 h2)]
    exact ih (fun i hi => hw i (by omega))

/-- **Fill**: a value witnessed at `u` and `u'` is witnessed at every index in between. -/
theorem fill {ξ β : ℝ} {Q u u' u'' q q' : ℕ} {p p' : ℤ} (h : Wit ξ β Q u q p)
    (h' : Wit ξ β Q u' q' p') (hv : val u q p = val u' q' p') (h1 : u ≤ u'') (h2 : u'' ≤ u') :
    ∃ q'' : ℕ, ∃ p'' : ℤ, Wit ξ β Q u'' q'' p'' ∧ val u'' q'' p'' = val u q p := by
  obtain ⟨hq1, hqQ, hr⟩ := h
  obtain ⟨hq1', hqQ', hr'⟩ := h'
  set v := val u q p with hvdef
  set X : ℕ := q * 2 ^ u'' with hX
  set Y : ℕ := q' * 2 ^ u' with hY
  have hXv : (X : ℝ) * v = ((p * 2 ^ (u'' - u) : ℤ) : ℝ) := by
    rw [hvdef, hX]; unfold val; push_cast
    have : (2 : ℝ) ^ u'' = 2 ^ (u'' - u) * 2 ^ u := by rw [← pow_add]; congr 1; omega
    rw [this]
    have hq : (0 : ℝ) < q := by exact_mod_cast hq1
    field_simp
  have hYv : (Y : ℝ) * v = (p' : ℝ) := by
    rw [hv, hY]; unfold val; push_cast
    have hq : (0 : ℝ) < q' := by exact_mod_cast hq1'
    field_simp
  set q'' := Nat.gcd q (q' * 2 ^ (u' - u'')) with hq''
  have hD : Nat.gcd X Y = q'' * 2 ^ u'' := by
    rw [hX, hY, hq'', show q' * 2 ^ u' = q' * 2 ^ (u' - u'') * 2 ^ u'' by
      rw [mul_assoc, ← pow_add]; congr 2; omega]
    exact Nat.gcd_mul_right _ _ _
  have hbez := Int.gcd_eq_gcd_ab (X : ℤ) (Y : ℤ)
  rw [Int.gcd_natCast_natCast, hD] at hbez
  set A := Int.gcdA (X : ℤ) (Y : ℤ)
  set B := Int.gcdB (X : ℤ) (Y : ℤ)
  refine ⟨q'', A * (p * 2 ^ (u'' - u)) + B * p', ⟨?_, ?_, ?_⟩, ?_⟩
  · exact Nat.pos_of_ne_zero (Nat.gcd_pos_of_pos_left _ hq1).ne'
  · exact (Nat.gcd_le_left _ hq1).trans hqQ
  · have hbR : ((q'' : ℝ) * 2 ^ u'') = (X : ℝ) * A + (Y : ℝ) * B := by
      have := congrArg (fun z : ℤ => (z : ℝ)) hbez
      push_cast at this; exact this
    have hval : ((A * (p * 2 ^ (u'' - u)) + B * p' : ℤ) : ℝ) = ((q'' : ℝ) * 2 ^ u'') * v := by
      rw [hbR]
      have e1 := hXv; have e2 := hYv
      push_cast at e1 ⊢
      linear_combination (-(A : ℝ)) * e1 - (B : ℝ) * e2
    rw [hval]
    have hres : |(q' : ℝ) * 2 ^ u' * ξ - p'| = (Y : ℝ) * |ξ - v| := by
      rw [← hYv, hY]; push_cast
      rw [show (q' : ℝ) * 2 ^ u' * ξ - q' * 2 ^ u' * v = (q' * 2 ^ u') * (ξ - v) by ring,
        abs_mul, abs_of_nonneg (by positivity)]
    have hle : ((q'' : ℝ) * 2 ^ u'') ≤ Y := by
      have : q'' * 2 ^ u'' ≤ Y := by
        rw [← hD]; exact Nat.gcd_le_right _ (by rw [hY]; positivity)
      exact_mod_cast this
    calc |(q'' : ℝ) * 2 ^ u'' * ξ - (q'' * 2 ^ u'') * v|
        = (q'' * 2 ^ u'') * |ξ - v| := by
          rw [show (q'' : ℝ) * 2 ^ u'' * ξ - (q'' * 2 ^ u'') * v = (q'' * 2 ^ u'') * (ξ - v) by
            ring, abs_mul, abs_of_nonneg (by positivity)]
      _ ≤ Y * |ξ - v| := mul_le_mul_of_nonneg_right hle (abs_nonneg _)
      _ < β := by rw [← hres]; exact hr'
  · have hbR : ((q'' : ℝ) * 2 ^ u'') = (X : ℝ) * A + (Y : ℝ) * B := by
      have := congrArg (fun z : ℤ => (z : ℝ)) hbez
      push_cast at this; exact this
    have hq''pos : (0 : ℝ) < (q'' : ℝ) * 2 ^ u'' := by
      have : 0 < q'' := Nat.gcd_pos_of_pos_left _ hq1
      positivity
    unfold val
    rw [div_eq_iff hq''pos.ne']
    have e1 := hXv; have e2 := hYv
    push_cast at e1 ⊢
    rw [hbR]
    linear_combination (-(A : ℝ)) * e1 - (B : ℝ) * e2

/-- **Distinct runs, distinct lines**: witnesses separated by a good index have different
values. -/
theorem runs_distinct {ξ β : ℝ} {Q u u' g q q' : ℕ} {p p' : ℤ} (h : Wit ξ β Q u q p)
    (h' : Wit ξ β Q u' q' p') (hg1 : u ≤ g) (hg2 : g ≤ u')
    (hgood : ∀ q'' p'', ¬ Wit ξ β Q g q'' p'') : val u q p ≠ val u' q' p' := by
  intro hv
  obtain ⟨q'', p'', hw, -⟩ := fill h h' hv hg1 hg2
  exact hgood q'' p'' hw

/-- **Entry residual**: one value witnessed at `u₀ ≤ u₁` has entry residual at most
`Q β 2^-(u₁ - u₀)`. -/
theorem entry_residual {ξ β : ℝ} {Q u₀ u₁ q₀ q₁ : ℕ} {p₀ p₁ : ℤ} (h₀ : Wit ξ β Q u₀ q₀ p₀)
    (h₁ : Wit ξ β Q u₁ q₁ p₁) (hv : val u₀ q₀ p₀ = val u₁ q₁ p₁) (hu : u₀ ≤ u₁) :
    |(q₀ : ℝ) * 2 ^ u₀ * ξ - p₀| ≤ Q * β / 2 ^ (u₁ - u₀) := by
  obtain ⟨hq0, hqQ0, -⟩ := h₀
  obtain ⟨hq1, -, hr1⟩ := h₁
  set v := val u₀ q₀ p₀ with hvdef
  have hq0R : (0 : ℝ) < q₀ := by exact_mod_cast hq0
  have hq1R : (1 : ℝ) ≤ q₁ := by exact_mod_cast hq1
  have hQ : (q₀ : ℝ) ≤ Q := by exact_mod_cast hqQ0
  have hp0 : (p₀ : ℝ) = (q₀ : ℝ) * 2 ^ u₀ * v := by
    rw [hvdef]; unfold val; field_simp
  have hp1 : (p₁ : ℝ) = (q₁ : ℝ) * 2 ^ u₁ * v := by
    rw [hv]; unfold val; field_simp
  have r0 : |(q₀ : ℝ) * 2 ^ u₀ * ξ - p₀| = q₀ * 2 ^ u₀ * |ξ - v| := by
    rw [hp0, show (q₀ : ℝ) * 2 ^ u₀ * ξ - q₀ * 2 ^ u₀ * v = (q₀ * 2 ^ u₀) * (ξ - v) by ring,
      abs_mul, abs_of_nonneg (by positivity)]
  have r1 : |(q₁ : ℝ) * 2 ^ u₁ * ξ - p₁| = q₁ * 2 ^ u₁ * |ξ - v| := by
    rw [hp1, show (q₁ : ℝ) * 2 ^ u₁ * ξ - q₁ * 2 ^ u₁ * v = (q₁ * 2 ^ u₁) * (ξ - v) by ring,
      abs_mul, abs_of_nonneg (by positivity)]
  rw [r1] at hr1
  rw [r0]
  have h2 : (2 : ℝ) ^ u₁ = 2 ^ (u₁ - u₀) * 2 ^ u₀ := by rw [← pow_add]; congr 1; omega
  rw [h2] at hr1
  have hpos : (0 : ℝ) < 2 ^ (u₁ - u₀) := by positivity
  rw [le_div_iff₀ hpos]
  have hd := abs_nonneg (ξ - v)
  have h2u : (0 : ℝ) < 2 ^ u₀ := by positivity
  -- q₀ 2^u₀ |ξ-v| 2^(u₁-u₀) ≤ Q * (q₁ 2^(u₁-u₀) 2^u₀ |ξ - v|) < Q β
  have hstep : (q₀ : ℝ) * 2 ^ u₀ * |ξ - v| * 2 ^ (u₁ - u₀) ≤
      Q * (q₁ * (2 ^ (u₁ - u₀) * 2 ^ u₀) * |ξ - v|) := by
    have : (q₀ : ℝ) ≤ Q * q₁ := by nlinarith
    have hz : (0 : ℝ) ≤ 2 ^ u₀ * |ξ - v| * 2 ^ (u₁ - u₀) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right this hz]
  have hQ0 : (0 : ℝ) ≤ Q := le_trans hq0R.le hQ
  nlinarith [mul_le_mul_of_nonneg_left hr1.le hQ0]

end NormalNumbers.SqrtTwoRoutes.RunLines
