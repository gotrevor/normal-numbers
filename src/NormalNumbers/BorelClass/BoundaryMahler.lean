/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.Amplify
import NormalNumbers.BorelClass.CharTwoSibling
import Architect

/-!
# A boundary-avoiding Mahler analogue, and its characteristic-2 sibling

`QuadTail.AllQuadHit` (every irrational quadratic in `(0,1)` has a binary `11`) says that the
golden-mean Cantor set `C = {x : binary x has no 11}` contains no quadratic irrational.  This is
the binary golden-mean analogue of Mahler's question for the middle-third Cantor set, which is
open even for quadratic irrationals.  A 2026 preprint (Gilson, arXiv 2601.11799, v1) claims, for
the middle-third set, an unconditional exit-time bound for quadratic irrationals whose orbit
stays a fixed distance away from the coarse Cantor boundaries; v2 makes the stronger claims
conditional.  The binary transcription of that restricted class is:

* `RunBounded one R`: every window of `R` consecutive digits contains a `1` (orbit away from
  `0` and `1/2 = 0.1000…`), and no `R` ones sit at a common distance two (orbit away from
  `1/3 = 0.0101…` and `2/3 = 0.1010…`);
* `GoldenBoundaryClass one R`: `11`-free and `RunBounded`.

The class still has positive entropy (concatenations of `100` and `1000` lie in it with
`R = 4`), so `BoundaryMahler R` ("no quadratic irrational in the class") is a weaker target
than `AllQuadHit` (`boundaryMahler_of_allQuadHit`), and is itself a Mahler-type statement for a
positive-dimensional Cantor set.

**The sibling control (`pd_goldenBoundaryClass`, `charTwo_boundary_sibling`).**  The
characteristic-2 sibling of `CharTwoSibling` (the period-doubling series, a quadratic
irrational over `𝔽₂(X)`) already lies in the class with `R = 4`.  So the weakened target is
false once `2 = 0`.  Restricting to orbits away from the boundaries does not escape the
characteristic-2 barrier: a proof of `BoundaryMahler R` must still consume a carry.
-/

namespace NormalNumbers.BorelClass.BoundaryMahlerScreen

open NormalNumbers NormalNumbers.SqrtTwoRoutes NormalNumbers.BorelClass.CharTwoSibling

/-- Boundary avoidance for a `0/1` sequence given by its set of ones: zero runs are shorter than
`R`, and no `R` ones occur at a common distance two. -/
def RunBounded (one : ℕ → Prop) (R : ℕ) : Prop :=
  (∀ n, ∃ j < R, one (n + j)) ∧ (∀ n, ∃ i < R, ¬ one (n + 2 * i))

/-- No two adjacent ones. -/
def ElevenFree (one : ℕ → Prop) : Prop := ∀ n, ¬ (one n ∧ one (n + 1))

/-- The golden-mean boundary-avoiding class. -/
def GoldenBoundaryClass (one : ℕ → Prop) (R : ℕ) : Prop :=
  ElevenFree one ∧ RunBounded one R

/-- The ones of the binary expansion of the fractional part of `x`. -/
def realOnes (x : ℝ) (n : ℕ) : Prop := digitOf 2 (Int.fract x) n = 1

theorem occursAt_iff (x : ℝ) (n : ℕ) :
    OccursAt 2 x [1, 1] n ↔ realOnes x n ∧ realOnes x (n + 1) := by
  unfold realOnes
  constructor
  · intro h
    exact ⟨by simpa using h 0 (by simp), by simpa using h 1 (by simp)⟩
  · rintro ⟨h0, h1⟩ j hj
    have hj' : j < 2 := by simpa using hj
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · simpa using h0
    · simpa using h1

/-- **Open node (weakened Mahler analogue).**  No irrational quadratic root in `(0,1)` has a
binary expansion in the golden-mean boundary-avoiding class with parameter `R`.

Status: open; no mechanism known.  Weaker than `AllQuadHit` (`boundaryMahler_of_allQuadHit`).
Conjectural (it follows from Borel's conjecture).  Its characteristic-2 analogue is false
(`charTwo_boundary_sibling`), so a carry-blind argument cannot prove it. -/
def BoundaryMahler (R : ℕ) : Prop :=
  ∀ a b c : ℤ, a ≠ 0 → ∀ x : ℝ, Irrational x → 0 < x → x < 1 →
    a * x ^ 2 + b * x + c = 0 → ¬ GoldenBoundaryClass (realOnes x) R

/-- `AllQuadHit` implies every boundary-avoiding Mahler analogue. -/
theorem boundaryMahler_of_allQuadHit (h : QuadTail.AllQuadHit) (R : ℕ) : BoundaryMahler R := by
  intro a b c ha x hx h0 h1 hroot hcls
  obtain ⟨n, hn⟩ := h a b c ha x hx h0 h1 hroot
  exact hcls.1 n ((occursAt_iff x n).mp hn)

/-- The class is monotone in `R`. -/
theorem goldenBoundaryClass_mono {one : ℕ → Prop} {R R' : ℕ} (hR : R ≤ R')
    (h : GoldenBoundaryClass one R) : GoldenBoundaryClass one R' := by
  refine ⟨h.1, fun n => ?_, fun n => ?_⟩
  · obtain ⟨j, hj, hj'⟩ := h.2.1 n
    exact ⟨j, by omega, hj'⟩
  · obtain ⟨i, hi, hi'⟩ := h.2.2 n
    exact ⟨i, by omega, hi'⟩

/-- `BoundaryMahler` is antitone in `R`: a larger `R` is a larger class, hence a stronger
statement. -/
theorem boundaryMahler_anti {R R' : ℕ} (hR : R ≤ R') (h : BoundaryMahler R') :
    BoundaryMahler R := fun a b c ha x hx h0 h1 hroot hcls =>
  h a b c ha x hx h0 h1 hroot (goldenBoundaryClass_mono hR hcls)

/-! ### The characteristic-2 sibling lies in the class -/

theorem pd_two_mod_four {m : ℕ} (hm : m % 4 = 2) : pd m = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 2 * (2 * k + 1) := ⟨m / 4, by omega⟩
  rw [pd_two_mul _ (by omega), pd_of_odd ⟨k, rfl⟩, zero_add]

theorem pd_four_mod_eight {m : ℕ} (hm : m % 8 = 4) : pd m = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 2 * (2 * (2 * k + 1)) := ⟨m / 8, by omega⟩
  rw [pd_two_mul _ (by omega), pd_two_mod_four (by omega)]
  decide

/-- **The sibling is boundary-avoiding** with `R = 4`: every four consecutive coefficients
contain a one (the index `≡ 2 mod 4`), and among `n, n+2, n+4, n+6` some coefficient is zero
(an odd index, or the index `≡ 4 mod 8`). -/
theorem pd_runBounded : RunBounded (fun n => pd n = 1) 4 := by
  refine ⟨fun n => ?_, fun n => ?_⟩
  · refine ⟨(6 - n % 4) % 4, by omega, pd_two_mod_four (by omega)⟩
  · rcases Nat.even_or_odd n with hn | hn
    · have hn2 : n % 2 = 0 := Nat.even_iff.mp hn
      refine ⟨((12 - n % 8) % 8) / 2, by omega, ?_⟩
      show ¬ pd (n + 2 * (((12 - n % 8) % 8) / 2)) = 1
      rw [pd_four_mod_eight (by omega)]
      decide
    · refine ⟨0, by omega, ?_⟩
      show ¬ pd (n + 2 * 0) = 1
      rw [Nat.mul_zero, Nat.add_zero, pd_of_odd hn]
      decide

theorem pd_elevenFree : ElevenFree (fun n => pd n = 1) := by
  rintro n ⟨h0, h1⟩
  rcases pd_no_adjacent n with h | h
  · rw [h0] at h; exact absurd h (by decide)
  · rw [h1] at h; exact absurd h (by decide)

theorem pd_goldenBoundaryClass : GoldenBoundaryClass (fun n => pd n = 1) 4 :=
  ⟨pd_elevenFree, pd_runBounded⟩

/-- **Known-false sibling for `BoundaryMahler`.**  Over `𝔽₂`, the period-doubling series is a
root of a quadratic over `𝔽₂(X)`, is not a rational function, and its coefficient sequence lies
in the golden-mean boundary-avoiding class with `R = 4`.  The characteristic-2 analogue of
`BoundaryMahler 4` is therefore false. -/
@[blueprint (title := "The char-2 sibling refutes carry-blind proofs of the boundary-avoiding Mahler analogue")]
theorem charTwo_boundary_sibling :
    (1 + PowerSeries.X) ^ 2 * (pdSeries ^ 2 + pdSeries) =
        (PowerSeries.X : PowerSeries (ZMod 2)) ^ 2 ∧
      (¬ ∃ P Q : Polynomial (ZMod 2), Q ≠ 0 ∧
        (Q : PowerSeries (ZMod 2)) * pdSeries = (P : PowerSeries (ZMod 2))) ∧
      GoldenBoundaryClass (fun n => PowerSeries.coeff n pdSeries = 1) 4 := by
  refine ⟨pd_equation, pd_irrational, ?_⟩
  simpa [pdSeries] using pd_goldenBoundaryClass

/-! ### Screen candidate rejected at design: higher-rank toral rigidity

Berend's theorem (commuting toral endomorphisms, here `×2` and `×ε` on `K_ℝ/O_K` for a real
quadratic field `K` with unit `ε`) constrains *infinite* closed invariant sets.  A point of `K`
has rational coordinates in an integral basis, so it is a torsion point of the torus and its
`×2`-orbit is finite (`fract_orbit_finite`).  The binary digits of `x` live in the `×2`-orbit of
`x` in `ℝ/ℤ`, which no continuous equivariant projection of the torus recovers; the rigidity
theorem is silent on the quadratic points. -/

/-- The `×2`-orbit of a rational pair in `(ℚ/ℤ)²` is finite. -/
theorem fract_orbit_finite (u v : ℚ) :
    {p : ℚ × ℚ | ∃ k : ℕ, p = (Int.fract (2 ^ k * u), Int.fract (2 ^ k * v))}.Finite := by
  set N : ℕ := u.den * v.den with hN
  have hN0 : 0 < N := Nat.mul_pos u.den_pos v.den_pos
  let S : Finset (ℚ × ℚ) := (Finset.range N ×ˢ Finset.range N).image
    fun ij => ((ij.1 : ℚ) / N, (ij.2 : ℚ) / N)
  refine S.finite_toSet.subset ?_
  rintro p ⟨k, rfl⟩
  have key : ∀ w : ℚ, (N : ℚ) * w ∈ Set.range (Int.cast : ℤ → ℚ) →
      ∃ i < N, Int.fract (2 ^ k * w) = (i : ℚ) / N := by
    rintro w ⟨m, hm⟩
    have hNq : (0 : ℚ) < N := by exact_mod_cast hN0
    set z : ℤ := 2 ^ k * m with hz
    have hw : 2 ^ k * w = (z : ℚ) / N := by
      rw [hz]; push_cast; rw [hm]; field_simp
    refine ⟨(z % N).toNat, ?_, ?_⟩
    · have := Int.emod_lt_of_pos z (by exact_mod_cast hN0 : (0 : ℤ) < N)
      have h0 := Int.emod_nonneg z (by exact_mod_cast hN0.ne' : (N : ℤ) ≠ 0)
      omega
    · rw [hw]
      have h0 := Int.emod_nonneg z (by exact_mod_cast hN0.ne' : (N : ℤ) ≠ 0)
      have hcast : (((z % N).toNat : ℕ) : ℚ) = ((z % (N : ℤ) : ℤ) : ℚ) := by
        rw [show ((z % N).toNat : ℚ) = (((z % N).toNat : ℤ) : ℚ) by norm_cast,
          Int.toNat_of_nonneg h0]
      rw [hcast, Int.fract_div_intCast_eq_div_intCast_mod]
  obtain ⟨i, hi, hi'⟩ := key u ⟨u.num * v.den, by
    rw [hN]; push_cast
    rw [show (u.den : ℚ) * v.den * u = (u.den * u) * v.den by ring, Rat.den_mul_eq_num]⟩
  obtain ⟨j, hj, hj'⟩ := key v ⟨v.num * u.den, by
    rw [hN]; push_cast
    rw [show (u.den : ℚ) * v.den * v = (v.den * v) * u.den by ring, Rat.den_mul_eq_num]⟩
  simp only [S, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product,
    Finset.mem_range]
  exact ⟨(i, j), ⟨hi, hj⟩, by rw [hi', hj']⟩

end NormalNumbers.BorelClass.BoundaryMahlerScreen
