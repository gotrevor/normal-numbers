/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.PlaneCentre

/-!
# Tangent crowding: the crowded centres sit on tangent lines at rational points

Lane E, laps 24–26; see `PlaneCentre.lean` (the node
`CollinearCrowding`, equivalent to `CubicCell.SharedCellCount`).

A crowded sub-box of `PlaneCentre` holds three centres `(p₁, p₂, q)` of shared roots on one line,
i.e. orthogonal to one polynomial `w₀ = (A, B, C)` (`crowded_common_poly`).  The lap-26 probe
(`experiments/ruler_zero/probe26_crowd.js`, exact `IsCentre` / `boxKey` / `crowdedRoots`) found:

* `crowdedRoots h = ∅` for `h ≤ 9`; the control (sub-boxes `64` times wider) has 21 and 212
  crowded roots at `h = 8, 9`.  So `PlaneCentre.uncrowded_ncard_le` covers every shared root up to
  height `512`.
* Crowding at the Lean scale starts at `h = 10` (18 roots, one sub-box, `w₀ = (7x − 4)²`).  The
  width at which crowding first appears falls with `h` (`2^8, 2^5, 2^1, 2^0` times the Lean
  width at `h = 7, 8, 9, 10`).
* Every crowded sub-box at widths up to `16×` lies on a **tangent line** of the parabola,
  `w₀ = (rx − p)²`, at a rational point `p/r` of the golden-mean set (`1/7`, `4/7`, `5/8`, …);
  transversal lines appear only at widths `≥ 32×` (5 of 97 crowded sub-boxes at `h = 10`, `64×`).

This module records the algebra of that configuration and splits the node.

* `centre_form`: a centre orthogonal to `(A, B, C)` has `A D' = A p₂² + B p₂ q + C q²`.
* `tangent_centre`: on the tangent line at `p/r` (`gcd (p, r) = 1`), `r | q`, and with `q = r m`,
  `s = p₂ − p m`: `D' = s²`.  So the centre is `p/r + s/(r m)`.
* `tangent_cross`, `tangent_cross_value`: the plane through `f = (a, b, c)` and `(rx − p)²` has
  normal `(b p² + 2 c p r, c r² − a p², −r β)`, `β = 2ap + br`, and `r p₂ − p q = r N` with
  `N = a p² + b p r + c r²`.  `pencil_value`, `pencil_deriv`: every member `f + t (rx − p)²` of the
  tangent pencil has the same `N` and `β`.  So the roots of the pencil near `p/r` are Newton steps
  `p/r − N/(rβ)` corrected at second order, and consecutive members share a cell.
* `tangentCrowded`, `transversalCrowded`, nodes `TangentCrowding`, `TransversalCrowding`,
  `collinearCrowding_of_split` (proved).

**Weight.**  Calibration only (no carry; cannot pass the sibling exponent `3/2`).  The question
of review lap 26 (can the tangent part be counted with the separation count of rationals near the
Cantor set, or does it need a finer count?) is answered in `TangentCount.lean`: it needs neither.
`TangentCrowding` is a theorem there (`TangentCount.tangentCrowding`); `TransversalCrowding` is
the one open node.
-/

namespace NormalNumbers.BorelClass.TangentCrowd

open NormalNumbers
open NormalNumbers.BorelClass.CubicCell
open NormalNumbers.BorelClass.PlaneCentre

/-! ## The algebra of a centre on a line -/

/-- **A centre on a line evaluates the line's binary form.**  If `(p₁, p₂, q)` is orthogonal to
`(A, B, C)`, then `A (p₂² − p₁ q) = A p₂² + B p₂ q + C q²`. -/
theorem centre_form {A B C p₁ p₂ q : ℤ} (h : A * p₁ + B * p₂ + C * q = 0) :
    A * (p₂ ^ 2 - p₁ * q) = A * p₂ ^ 2 + B * p₂ * q + C * q ^ 2 := by
  linear_combination (-q) * h

/-- **Centres on a tangent line.**  If `(p₁, p₂, q)` is orthogonal to `(r², −2pr, p²)` (the
polynomial `(rx − p)²`, tangent to the parabola `u = v²` at `p/r`) with `gcd (p, r) = 1`, then
`r ∣ q`, and writing `q = r m`, `s = p₂ − p m`, the discriminant is `D' = p₂² − p₁ q = s²`. -/
@[blueprint (title := "A centre on the tangent line at p/r is p/r + s/(rm) with D' = s^2")]
theorem tangent_centre {p r p₁ p₂ q : ℤ} (hr : r ≠ 0) (hpr : Int.gcd p r = 1)
    (h : r ^ 2 * p₁ + (-2 * p * r) * p₂ + p ^ 2 * q = 0) :
    ∃ m : ℤ, q = r * m ∧ p₂ ^ 2 - p₁ * q = (p₂ - p * m) ^ 2 := by
  have hdvd : r ∣ p ^ 2 * q := ⟨2 * p * p₂ - r * p₁, by linear_combination h⟩
  have hcop : Int.gcd r (p ^ 2) = 1 := by
    rw [Int.gcd_comm]
    exact Int.isCoprime_iff_gcd_eq_one.mp ((Int.isCoprime_iff_gcd_eq_one.mpr hpr).pow_left)
  obtain ⟨m, hm⟩ := Int.dvd_of_dvd_mul_right_of_gcd_one hdvd hcop
  refine ⟨m, hm, ?_⟩
  subst hm
  have h' : r * (r * p₁ - 2 * p * p₂ + p ^ 2 * m) = 0 := by linear_combination h
  have h'' : r * p₁ - 2 * p * p₂ + p ^ 2 * m = 0 :=
    (mul_eq_zero.mp h').resolve_left hr
  linear_combination (-m) * h''

/-- The normal of the plane spanned by `f = (a, b, c)` and `(rx − p)² = (r², −2pr, p²)` is
`f × (r², −2pr, p²) = (b p² + 2 c p r, c r² − a p², −r (2ap + br))`: it is orthogonal to both. -/
theorem tangent_cross (a b c p r : ℤ) :
    a * (b * p ^ 2 + 2 * c * p * r) + b * (c * r ^ 2 - a * p ^ 2) + c * (-(r * (2 * a * p + b * r))) = 0 ∧
    r ^ 2 * (b * p ^ 2 + 2 * c * p * r) + (-2 * p * r) * (c * r ^ 2 - a * p ^ 2) +
      p ^ 2 * (-(r * (2 * a * p + b * r))) = 0 := by
  constructor <;> ring

/-- **The tangent shift is the value at `p/r`.**  For the normal `(n₁, n₂, n₃)` of
`tangent_cross`, `r n₂ − p n₃ = r N` with `N = a p² + b p r + c r² = r² f(p/r)`; so the centre is
`p/r + N / (r (2ap + br))` (up to the content and the sign). -/
theorem tangent_cross_value (a b c p r : ℤ) :
    r * (c * r ^ 2 - a * p ^ 2) - p * (-(r * (2 * a * p + b * r))) =
      r * (a * p ^ 2 + b * p * r + c * r ^ 2) := by
  ring

/-- **The tangent pencil keeps the value at `p/r`.**  `f + t (rx − p)²` and `f` have the same
`N = r² f(p/r)`. -/
theorem pencil_value (a b c p r t : ℤ) :
    (a + t * r ^ 2) * p ^ 2 + (b + t * (-2 * p * r)) * p * r + (c + t * p ^ 2) * r ^ 2 =
      a * p ^ 2 + b * p * r + c * r ^ 2 := by
  ring

/-- **The tangent pencil keeps the slope at `p/r`.**  `f + t (rx − p)²` and `f` have the same
`β = 2ap + br = r f'(p/r)`. -/
theorem pencil_deriv (a b p r t : ℤ) :
    2 * (a + t * r ^ 2) * p + (b + t * (-2 * p * r)) * r = 2 * a * p + b * r := by
  ring

/-- The tangent pencil stays in the plane: if `f` and `(rx − p)²` are orthogonal to `ν`, so is
`f + t (rx − p)²`. -/
theorem pencil_mem_plane {a b c p r t p₁ p₂ q : ℤ} (hf : a * p₁ + b * p₂ + c * q = 0)
    (hw : r ^ 2 * p₁ + (-2 * p * r) * p₂ + p ^ 2 * q = 0) :
    (a + t * r ^ 2) * p₁ + (b + t * (-2 * p * r)) * p₂ + (c + t * p ^ 2) * q = 0 := by
  linear_combination hf + t * hw

/-! ## The split of the crowded roots -/

/-- The **tangent-crowded** roots at height `2^h`, depth `3h + 6`: crowded roots (`crowdedRoots`)
whose crowded sub-box has its three centres on the tangent line at a rational point `p/r`,
i.e. orthogonal to `(r², −2pr, p²)` with `0 < r`, `gcd (p, r) = 1`. -/
def tangentCrowded (h : ℕ) : Set ℝ :=
  {x | x ∈ sharedRoots (2 ^ h) (3 * h + 6) ∧ ∃ p₁ p₂ q, IsCentre (2 ^ h) x p₁ p₂ q ∧
    ∃ x' ∈ sharedRoots (2 ^ h) (3 * h + 6), ∃ p₁' p₂' q', IsCentre (2 ^ h) x' p₁' p₂' q' ∧
    ∃ x'' ∈ sharedRoots (2 ^ h) (3 * h + 6), ∃ p₁'' p₂'' q'', IsCentre (2 ^ h) x'' p₁'' p₂'' q'' ∧
      (p₁, p₂, q) ≠ (p₁', p₂', q') ∧ (p₁, p₂, q) ≠ (p₁'', p₂'', q'') ∧
      (p₁', p₂', q') ≠ (p₁'', p₂'', q'') ∧
      boxKey h p₂' q' = boxKey h p₂ q ∧ boxKey h p₂'' q'' = boxKey h p₂ q ∧
      ∃ p r : ℤ, 0 < r ∧ Int.gcd p r = 1 ∧
        r ^ 2 * p₁ + (-2 * p * r) * p₂ + p ^ 2 * (q : ℤ) = 0 ∧
        r ^ 2 * p₁' + (-2 * p * r) * p₂' + p ^ 2 * (q' : ℤ) = 0 ∧
        r ^ 2 * p₁'' + (-2 * p * r) * p₂'' + p ^ 2 * (q'' : ℤ) = 0}

theorem tangentCrowded_subset (h : ℕ) : tangentCrowded h ⊆ crowdedRoots h := by
  rintro x ⟨hx, p₁, p₂, q, hc, x', hx', p₁', p₂', q', hc', x'', hx'', p₁'', p₂'', q'', hc'',
    h1, h2, h3, hk', hk'', -⟩
  exact ⟨hx, p₁, p₂, q, hc, x', hx', p₁', p₂', q', hc', x'', hx'', p₁'', p₂'', q'', hc'',
    h1, h2, h3, hk', hk''⟩

/-- The **transversal-crowded** roots: crowded roots that are not tangent-crowded. -/
def transversalCrowded (h : ℕ) : Set ℝ := crowdedRoots h \ tangentCrowded h

/-- **A tangent-crowded root has a centre `p/r + s/(rm)` with `D' = s²`.** -/
theorem tangentCrowded_centre {h : ℕ} {x : ℝ} (hx : x ∈ tangentCrowded h) :
    ∃ p₁ p₂ q, IsCentre (2 ^ h) x p₁ p₂ q ∧ ∃ p r m : ℤ, 0 < r ∧ Int.gcd p r = 1 ∧
      (q : ℤ) = r * m ∧ p₂ ^ 2 - p₁ * (q : ℤ) = (p₂ - p * m) ^ 2 := by
  obtain ⟨_, p₁, p₂, q, hc, x', _, p₁', p₂', q', _, x'', _, p₁'', p₂'', q'', _,
    _, _, _, _, _, p, r, hr, hpr, ht, _, _⟩ := hx
  obtain ⟨m, hm, hD⟩ := tangent_centre hr.ne' hpr ht
  exact ⟨p₁, p₂, q, hc, p, r, m, hr, hpr, hm, hD⟩

/-- **Tangent crowding** (proved: `TangentCount.tangentCrowding`; this text predates the proof).
The tangent-crowded roots at height `2^h` number at most `C fib (3h + 8)`.

Evidence (`probe26_crowd.js`, exact, control = wider sub-boxes): `tangentCrowded h = ∅` for
`h ≤ 9`; 18 roots at `h = 10` (one sub-box, on `(7x − 4)²`), against 7682 shared roots and
`fib 38 = 39088169`.  The mechanism is explicit (`tangent_centre`, `tangent_cross_value`,
`pencil_value`, `pencil_deriv`): tangent pencils `f + t (rx − p)²` at rational points `p/r` of
the golden-mean set, roots near the Newton step `p/r − N/(r (2ap + br))`.  The proof uses none
of the pencil structure and no count of rationals near the Cantor set: two centres of one tangent
line are `r² / (q q')` apart (`TangentCount.tangent_sep`), and the sum over `p/r` is harmonic. -/
def TangentCrowding : Prop :=
  ∃ C : ℕ, ∀ h : ℕ, (tangentCrowded h).ncard ≤ C * Nat.fib (3 * h + 8)

/-- **Open node: transversal crowding.**  Not proved, not cited.  The crowded roots whose
sub-box line is not tangent at a rational point number at most `C fib (3h + 8)`.

Evidence (`probe26_crowd.js`): none at the Lean scale for `h ≤ 10`; transversal crowded sub-boxes
appear only for sub-boxes at least `32` times wider (5 of 97 crowded sub-boxes at `h = 10`, width
`64×`).  Believed true. -/
def TransversalCrowding : Prop :=
  ∃ C : ℕ, ∀ h : ℕ, (transversalCrowded h).ncard ≤ C * Nat.fib (3 * h + 8)

/-- **Collinear crowding splits into its tangent and transversal parts.** -/
@[blueprint (title := "Collinear crowding splits into tangent and transversal crowding")]
theorem collinearCrowding_of_split (hT : TangentCrowding) (hR : TransversalCrowding) :
    CollinearCrowding := by
  obtain ⟨C₁, hC₁⟩ := hT
  obtain ⟨C₂, hC₂⟩ := hR
  refine ⟨C₁ + C₂, fun h => ?_⟩
  have hfin : (crowdedRoots h).Finite :=
    ((cellRoots_finite _ _).subset (sharedRoots_subset _ _)).subset fun x hx => hx.1
  have hsplit : crowdedRoots h ⊆ tangentCrowded h ∪ transversalCrowded h := by
    intro x hx
    by_cases ht : x ∈ tangentCrowded h
    · exact Or.inl ht
    · exact Or.inr (Set.mem_sdiff_of_mem hx ht)
  calc (crowdedRoots h).ncard ≤ (tangentCrowded h ∪ transversalCrowded h).ncard :=
        Set.ncard_le_ncard hsplit
          ((hfin.subset (tangentCrowded_subset h)).union
            (hfin.subset (Set.sdiff_subset : crowdedRoots h \ tangentCrowded h ⊆ _)))
    _ ≤ (tangentCrowded h).ncard + (transversalCrowded h).ncard := Set.ncard_union_le _ _
    _ ≤ C₁ * Nat.fib (3 * h + 8) + C₂ * Nat.fib (3 * h + 8) := Nat.add_le_add (hC₁ h) (hC₂ h)
    _ = (C₁ + C₂) * Nat.fib (3 * h + 8) := by ring

/-- **The shared-cell count from the two crowding nodes.** -/
theorem sharedCellCount_of_split (hT : TangentCrowding) (hR : TransversalCrowding) :
    SharedCellCount :=
  sharedCellCount_of_collinearCrowding (collinearCrowding_of_split hT hR)

end NormalNumbers.BorelClass.TangentCrowd
