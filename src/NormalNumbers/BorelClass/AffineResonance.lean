/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Architect
import NormalNumbers.BorelClass.DiscriminantCost

/-!
# Resonant linear coefficients in affine quadratic moments

Writing a quadratic root as `(-B + sqrt D)/(2A)` separates its Fourier
phase into a rational centre phase and a radical phase.  The proposed next
step after `DiscriminantCost` was to complete the linear coefficient `B`
modulo `2A`.  This file records the exact boundary of that mechanism.

At a fixed time lag the frequency is

`h * b^n * (b^d - 1)`.

It is even as soon as `n > 0`.  Consequently every monic quadratic is in the
resonant regime `2A | t` on all but the first row of each fixed-lag time sum,
and its rational centre phase is one.  More sharply, the explicit monic
rectangle from `DiscriminantCost`, `X^2 - 2uX + c`, has integral centre `u`,
so its centre phases align at *every* integer frequency.  The signed root sum
on this load-bearing family is therefore exactly a square-root phase sum.

This does not refute cancellation of that radical sum.  It proves that linear-
coefficient completion alone supplies none of the required saving, and isolates
the remaining arithmetic input without taking absolute values over time.
-/

namespace NormalNumbers.BorelClass.AffineResonance

open NormalNumbers AffineHeight AffineFourier AffineSecondMoment
  DiscriminantCost DecayAeNormal
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- The integer frequency at time `n` and forward lag `d`. -/
def lagFrequency (b : ℕ) (h : ℤ) (n d : ℕ) : ℤ :=
  h * (b : ℤ) ^ n * ((b : ℤ) ^ d - 1)

/-- Reindexing an exponent pair by its smaller time and its lag. -/
theorem lagFrequency_eq_difference (b : ℕ) (h : ℤ) (n d : ℕ) :
    lagFrequency b h n d = h * ((b : ℤ) ^ (n + d) - (b : ℤ) ^ n) := by
  rw [pow_add]
  unfold lagFrequency
  ring

lemma two_dvd_pow_mul_pow_sub_one (b n d : ℕ) (hn : 0 < n) :
    2 ∣ b ^ n * (b ^ d - 1) := by
  apply even_iff_two_dvd.mp
  rcases Nat.even_or_odd b with hb | hb
  · exact (hb.pow_of_ne_zero hn.ne').mul_right _
  · have hodd : Odd (b ^ d) := hb.pow
    rcases hodd with ⟨k, hk⟩
    have heven : Even (b ^ d - 1) := ⟨k, by omega⟩
    exact heven.mul_left _

/-- Every positive-index fixed-lag frequency is even, in every integer base.
For an even base the factor comes from `b^n`; for an odd base it comes from
`b^d - 1`. -/
@[blueprint (title := "Positive-index lacunary lags are resonant for monic quadratics")]
theorem two_dvd_lagFrequency (b : ℕ) (hb : 1 ≤ b) (h : ℤ)
    {n : ℕ} (hn : 0 < n) (d : ℕ) :
    (2 : ℤ) ∣ lagFrequency b h n d := by
  have hnat := two_dvd_pow_mul_pow_sub_one b n d hn
  obtain ⟨k, hk⟩ := hnat
  refine ⟨h * k, ?_⟩
  unfold lagFrequency
  have hpow : 1 ≤ b ^ d := one_le_pow₀ hb
  have hsub : ((b ^ d - 1 : ℕ) : ℤ) = (b : ℤ) ^ d - 1 := by
    rw [Nat.cast_sub hpow]
    norm_cast
  calc
    h * (b : ℤ) ^ n * ((b : ℤ) ^ d - 1) =
        h * ((b ^ n * (b ^ d - 1) : ℕ) : ℤ) := by
          rw [Nat.cast_mul, Nat.cast_pow, hsub]
          ring
    _ = h * (2 * k) := by
      rw [hk]
      push_cast
      rfl
    _ = 2 * (h * k) := by ring

/-- The rational centre phase of a quadratic with leading coefficient `a`
and linear coefficient `lin`. -/
noncomputable def centerPhase (a : ℕ) (lin t : ℤ) : ℂ :=
  ee (-((t : ℝ) * (lin : ℝ)) / (2 * (a : ℝ)))

/-- The sum of the two formal quadratic-root phases with square-root part `s`.
No claim that the roots lie in `(0,1)` is built into this algebraic definition. -/
noncomputable def pairPhase (a : ℕ) (lin t : ℤ) (s : ℝ) : ℂ :=
  ee ((t : ℝ) * (-(lin : ℝ) + s) / (2 * (a : ℝ))) +
    ee ((t : ℝ) * (-(lin : ℝ) - s) / (2 * (a : ℝ)))

/-- Exact separation of the rational centre from the two radical phases. -/
theorem pairPhase_factor {a : ℕ} (ha : 0 < a) (lin t : ℤ) (s : ℝ) :
    pairPhase a lin t s = centerPhase a lin t *
      (ee ((t : ℝ) * s / (2 * (a : ℝ))) +
        ee (-((t : ℝ) * s) / (2 * (a : ℝ)))) := by
  have haR : (a : ℝ) ≠ 0 := by positivity
  unfold pairPhase centerPhase
  rw [mul_add (ee (-((t : ℝ) * (lin : ℝ)) / (2 * (a : ℝ))))]
  apply congrArg₂ (· + ·)
  · rw [← ee_add]
    congr 1
    field_simp <;> ring
  · rw [← ee_add]
    congr 1
    field_simp <;> ring

/-- The centre phase is trivial whenever its complete numerator is divisible
by `2a`.  The usual frequency resonance `2a | t` is a special case. -/
theorem centerPhase_eq_one_of_mul_resonant {a : ℕ} (ha : 0 < a) (lin t : ℤ)
    (hres : (2 * (a : ℤ)) ∣ t * lin) : centerPhase a lin t = 1 := by
  obtain ⟨q, hq⟩ := hres
  have haR : (a : ℝ) ≠ 0 := by positivity
  calc
    centerPhase a lin t = ee ((-q : ℤ) : ℝ) := by
      unfold centerPhase
      congr 1
      have hqR : (t : ℝ) * (lin : ℝ) = 2 * (a : ℝ) * q := by
        exact_mod_cast hq
      rw [hqR]
      field_simp
      norm_cast
    _ = 1 := ee_intCast (-q)

theorem centerPhase_eq_one_of_resonant {a : ℕ} (ha : 0 < a) (lin t : ℤ)
    (hres : (2 * (a : ℤ)) ∣ t) : centerPhase a lin t = 1 := by
  exact centerPhase_eq_one_of_mul_resonant ha lin t (hres.mul_right lin)

/-- At a resonant frequency the paired root phase has no rational-centre
cancellation at all. -/
theorem pairPhase_eq_radical_of_resonant {a : ℕ} (ha : 0 < a) (lin t : ℤ)
    (s : ℝ) (hres : (2 * (a : ℤ)) ∣ t) :
    pairPhase a lin t s =
      ee ((t : ℝ) * s / (2 * (a : ℝ))) +
        ee (-((t : ℝ) * s) / (2 * (a : ℝ))) := by
  rw [pairPhase_factor ha, centerPhase_eq_one_of_resonant ha lin t hres, one_mul]

/-- All monic centre phases are resonant after the first time index of a
fixed-lag sum. -/
theorem monic_centerPhase_lag (b : ℕ) (h lin : ℤ) {n : ℕ} (hn : 0 < n)
    (hb : 1 ≤ b) (d : ℕ) : centerPhase 1 lin (lagFrequency b h n d) = 1 := by
  apply centerPhase_eq_one_of_resonant (by norm_num)
  simpa using two_dvd_lagFrequency b hb h hn d

/-- Integer radicand attached to the monic rectangle point `(u,c)`. -/
def radicand (p : ℕ × ℕ) : ℤ := (p.1 : ℤ) ^ 2 - p.2

/-- The small root of `X^2 - 2uX + c`. -/
noncomputable def smallRoot (p : ℕ × ℕ) : ℝ :=
  p.1 - Real.sqrt (radicand p)

noncomputable def radicalPhase (p : ℕ × ℕ) (t : ℤ) : ℂ :=
  ee (-((t : ℝ) * Real.sqrt (radicand p)))

/-- The displayed small root is irrational, lies in `(0,1)`, and satisfies
the expected monic equation. -/
theorem smallRoot_spec {L : ℕ} {p : ℕ × ℕ} (hp : p ∈ rectangle L) :
    Irrational (smallRoot p) ∧ 0 < smallRoot p ∧ smallRoot p < 1 ∧
      smallRoot p ^ 2 + (-2 * (p.1 : ℝ)) * smallRoot p + p.2 = 0 := by
  rcases p with ⟨u, c⟩
  have hbounds := radicand_bounds hp
  have hpb := hp
  simp only [rectangle, Finset.product_eq_sprod, Finset.mem_product,
    Finset.mem_Icc] at hpb
  have hu0 : (0 : ℤ) < u := by exact_mod_cast (show 0 < u by omega)
  have hd0 : (0 : ℤ) ≤ (u : ℤ) ^ 2 - c := by
    nlinarith [sq_nonneg ((u : ℤ) - 1)]
  have hns := not_isSquare_between hu0 hbounds.1 hbounds.2
  have hirr : Irrational (smallRoot (u, c)) := by
    unfold smallRoot radicand
    exact ((irrational_sqrt_intCast_iff_of_nonneg hd0).mpr hns).natCast_sub u
  have hsq : (Real.sqrt (radicand (u, c) : ℝ)) ^ 2 = (u : ℝ) ^ 2 - c := by
    rw [Real.sq_sqrt]
    · unfold radicand
      push_cast
      rfl
    · change (0 : ℝ) ≤ (((u : ℤ) ^ 2 - c : ℤ) : ℝ)
      exact_mod_cast hd0
  have hs0 : 0 ≤ Real.sqrt (radicand (u, c) : ℝ) := Real.sqrt_nonneg _
  have huR : (1 : ℝ) ≤ u := by exact_mod_cast (show 1 ≤ u by omega)
  have hlo : ((u : ℝ) - 1) ^ 2 < (u : ℝ) ^ 2 - c := by
    exact_mod_cast hbounds.1
  have hhi : (u : ℝ) ^ 2 - c < (u : ℝ) ^ 2 := by
    exact_mod_cast hbounds.2
  refine ⟨hirr, ?_, ?_, ?_⟩ <;> unfold smallRoot
  · nlinarith
  · nlinarith
  · nlinarith

/-- The formula used by `monicRootSum` is the actual root exhibited in the
primitive discriminant block from `DiscriminantCost`. -/
@[blueprint (title := "The monic rectangle has explicit bounded-height roots")]
theorem smallRoot_mem_discRoots {L H : ℕ} (hH : 4 * L ≤ H)
    {p : ℕ × ℕ} (hp : p ∈ rectangle L) :
    smallRoot p ∈ discRoots H (disc p) := by
  rcases p with ⟨u, c⟩
  obtain ⟨hirr, hx0, hx1, heq⟩ := smallRoot_spec hp
  have hpb := hp
  simp only [rectangle, Finset.product_eq_sprod, Finset.mem_product,
    Finset.mem_Icc] at hpb
  have hH1 : (1 : ℤ) ≤ H := by exact_mod_cast (show 1 ≤ H by omega)
  have hu0 : (0 : ℤ) ≤ u := Int.natCast_nonneg _
  have hb : |(-2 * (u : ℤ))| ≤ (H : ℤ) := by
    rw [abs_mul, show |(-2 : ℤ)| = 2 by norm_num, abs_of_nonneg hu0]
    exact_mod_cast (show 2 * u ≤ H by omega)
  have hc : |(c : ℤ)| ≤ (H : ℤ) := by
    rw [abs_of_nonneg (Int.natCast_nonneg c)]
    exact_mod_cast (show c ≤ H by omega)
  have hpoly : (1 : ℝ) * smallRoot (u, c) ^ 2 +
      ((-2 * (u : ℤ) : ℤ) : ℝ) * smallRoot (u, c) + (c : ℤ) = 0 := by
    push_cast
    simpa using heq
  refine Finset.mem_filter.mpr ⟨(mem_roots H _).mpr ?_, ?_⟩
  · exact ⟨hirr, hx0, hx1, by simp,
      1, -2 * (u : ℤ), c, by norm_num, by simpa using hH1, hb, hc, hpoly⟩
  · refine ⟨1, -2 * (u : ℤ), c, by norm_num, by simpa using hH1,
      hb, hc, by simp, ?_, hpoly⟩
    dsimp [disc, radicand]
    ring

/-- Distinct rectangle parameters give distinct small roots.  Irrationality is
the essential input: subtracting two monic equations would otherwise express
the common root as a rational affine coefficient. -/
theorem smallRoot_injective (L : ℕ) : Set.InjOn smallRoot (rectangle L) := by
  rintro ⟨u, c⟩ hp ⟨v, d⟩ hq he
  have hu := smallRoot_spec hp
  have hv := smallRoot_spec hq
  rw [← he] at hv
  have hlin : (c : ℝ) + (-2 * (u : ℝ)) * smallRoot (u, c) =
      (d : ℝ) + (-2 * (v : ℝ)) * smallRoot (u, c) := by
    nlinarith [hu.2.2.2, hv.2.2.2]
  have hcoeff := affine_coefficients hu.1
    (a := (c : ℚ)) (b := -2 * (u : ℚ))
    (c := (d : ℚ)) (d := -2 * (v : ℚ)) (by
      push_cast
      exact hlin)
  have huv : u = v := by
    exact_mod_cast (show (u : ℚ) = v by linarith [hcoeff.2])
  have hcd : c = d := by exact_mod_cast hcoeff.1
  subst v
  subst d
  rfl

/-- The explicit finite set of small roots in the monic rectangle. -/
noncomputable def monicRoots (L : ℕ) : Finset ℝ :=
  (rectangle L).image smallRoot

theorem card_monicRoots (L : ℕ) : (monicRoots L).card = L ^ 2 := by
  rw [monicRoots, Finset.card_image_of_injOn (smallRoot_injective L), card_rectangle]

theorem monicRoots_subset_roots {L H : ℕ} (hH : 4 * L ≤ H) :
    monicRoots L ⊆ roots H := by
  intro x hx
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
  exact (Finset.mem_filter.mp (smallRoot_mem_discRoots hH hp)).1

/-- On the explicit monic family, the integral centre disappears from every
integer-frequency phase. -/
theorem smallRoot_phase_eq_radicalPhase (p : ℕ × ℕ) (t : ℤ) :
    ee ((t : ℝ) * smallRoot p) = radicalPhase p t := by
  unfold radicalPhase
  rw [show (t : ℝ) * smallRoot p =
      ((t * (p.1 : ℤ) : ℤ) : ℝ) +
        (-((t : ℝ) * Real.sqrt (radicand p))) by
    unfold smallRoot
    push_cast
    ring, ee_add, ee_intCast, one_mul]

noncomputable def monicRootSum (L : ℕ) (t : ℤ) : ℂ :=
  ∑ p ∈ rectangle L, ee ((t : ℝ) * smallRoot p)

noncomputable def radicalSum (L : ℕ) (t : ℤ) : ℂ :=
  ∑ p ∈ rectangle L, radicalPhase p t

/-- The signed sum over the explicit bounded-height monic roots is exactly a
two-dimensional radical exponential sum.  There is no remaining linear phase
to complete. -/
@[blueprint (title := "Monic quadratic lag sums reduce exactly to radical phases")]
theorem monicRootSum_eq_radicalSum (L : ℕ) (t : ℤ) :
    monicRootSum L t = radicalSum L t := by
  unfold monicRootSum radicalSum
  apply Finset.sum_congr rfl
  intro p _
  exact smallRoot_phase_eq_radicalPhase p t

/-- The same identity expressed using the actual finite root set, with no
parameter multiplicity. -/
@[blueprint (title := "A bounded-height monic root sum is a pure radical sum")]
theorem rootSum_monicRoots_eq_radicalSum (L : ℕ) (t : ℤ) :
    rootSum (monicRoots L) t = radicalSum L t := by
  rw [← monicRootSum_eq_radicalSum]
  unfold rootSum monicRootSum monicRoots
  rw [Finset.sum_image]
  intro p hp q hq he
  exact smallRoot_injective L hp hq he

/-- The signed completion of the rectangle's rational centres. -/
noncomputable def rectangleCenterCompletion (L : ℕ) (t : ℤ) : ℂ :=
  ∑ p ∈ rectangle L, centerPhase 1 (-2 * (p.1 : ℤ)) t

theorem rectangle_centerPhase_eq_one (p : ℕ × ℕ) (t : ℤ) :
    centerPhase 1 (-2 * (p.1 : ℤ)) t = 1 := by
  apply centerPhase_eq_one_of_mul_resonant (by norm_num)
  refine ⟨-(t * (p.1 : ℤ)), by ring⟩

/-- Even before taking absolute values, the rational-centre completion on the
monic rectangle is its full cardinality. -/
theorem rectangleCenterCompletion_eq (L : ℕ) (t : ℤ) :
    rectangleCenterCompletion L t = (L ^ 2 : ℕ) := by
  unfold rectangleCenterCompletion
  simp_rw [rectangle_centerPhase_eq_one]
  simp [card_rectangle]

theorem norm_rectangleCenterCompletion (L : ℕ) (t : ℤ) :
    ‖rectangleCenterCompletion L t‖ = (L : ℝ) ^ 2 := by
  rw [rectangleCenterCompletion_eq]
  push_cast
  simp

/-- At the affine height `9 H M^2`, the load-bearing monic rectangle has
`M^4` perfectly aligned centre phases.  Thus a signed completion in the
linear coefficient alone cannot meet the `delta^2 M^2` moment budget.

This conclusion is deliberately scoped to the centre factor.  The exact
identity `monicRootSum_eq_radicalSum` leaves radical cancellation open. -/
@[blueprint (title := "Linear-coefficient completion alone misses the affine moment budget")]
theorem monic_center_completion_obstruction {H M : ℕ} (hH : 1 ≤ H) (hM : 1 ≤ M)
    (t : ℤ) {delta : ℝ} (hd0 : 0 ≤ delta) (hd1 : delta ≤ 1) :
    4 * M ^ 2 ≤ 9 * H * M ^ 2 ∧
      ¬ ‖rectangleCenterCompletion (M ^ 2) t‖ < (M : ℝ) ^ 2 * delta ^ 2 := by
  constructor
  · nlinarith
  · rw [norm_rectangleCenterCompletion]
    push_cast
    have hm : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have hd : delta ^ 2 ≤ 1 := by nlinarith
    have hnonneg : 0 ≤ (M : ℝ) ^ 2 := sq_nonneg _
    have hbudget : (M : ℝ) ^ 2 * delta ^ 2 ≤ (M : ℝ) ^ 2 :=
      mul_le_of_le_one_right hnonneg hd
    have hm2 : (1 : ℝ) ≤ (M : ℝ) ^ 2 := by
      simpa using pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 by norm_num) hm 2
    have hfloor : (M : ℝ) ^ 2 ≤ ((M : ℝ) ^ 2) ^ 2 := by
      calc
        (M : ℝ) ^ 2 = (M : ℝ) ^ 2 * 1 := by ring
        _ ≤ (M : ℝ) ^ 2 * (M : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hm2 hnonneg
        _ = ((M : ℝ) ^ 2) ^ 2 := by ring
    exact not_lt_of_ge (hbudget.trans hfloor)

end NormalNumbers.BorelClass.AffineResonance
