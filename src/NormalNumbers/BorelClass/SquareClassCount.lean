/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Architect
import NormalNumbers.BorelClass.Amplify
import NormalNumbers.SqrtTwoRoutes.RatAffine
import NormalNumbers.WallRational

/-!
# A square-class counting bridge to all real quadratics

For a property preserved by nonzero rational affine maps, an exceptional `√D` produces
exceptions `√(D m²)` for every positive integer `m`.  Thus an `o(√X)` bound on the number
of nonsquare exceptional radicands implies the property for every quadratic irrational.
Normality and disjunctivity both satisfy the required invariance.

This counts failure of the whole property, not avoidance of the single word `11` in a
finite prefix.  It does not reopen the parked sparse-moment route or prove its missing
cancellation estimate.
-/

namespace NormalNumbers.BorelClass.SquareClassCount

open NormalNumbers SqrtTwoRoutes Filter
open scoped Topology

/-- Stability under every nonconstant rational affine map. -/
def AffineStable (P : ℝ → Prop) : Prop :=
  ∀ (q r : ℚ), q ≠ 0 → ∀ x : ℝ, P x → P ((q : ℝ) * x + r)

/-- The property holds at every real irrational root of an integer quadratic. -/
def AllQuadratic (P : ℝ → Prop) : Prop :=
  ∀ (a b c : ℤ), a ≠ 0 → ∀ x : ℝ, Irrational x →
    (a : ℝ) * x ^ 2 + b * x + c = 0 → P x

/-- Only nonsquare radicands are counted; rational square roots are excluded. -/
noncomputable def badRadicands (P : ℝ → Prop) (X : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range X).filter fun D => ¬ IsSquare D ∧ ¬ P (Real.sqrt D)

theorem affine_iff {P : ℝ → Prop} (hP : AffineStable P)
    (q r : ℚ) (hq : q ≠ 0) (x : ℝ) :
    P ((q : ℝ) * x + r) ↔ P x := by
  constructor
  · intro hx
    have h := hP q⁻¹ (-r / q) (inv_ne_zero hq) _ hx
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
    convert h using 1 <;> push_cast <;> field_simp <;> ring
  · exact hP q r hq x

/-- The discriminant of an irrational quadratic root is a positive nonsquare integer.
The root is a nonconstant rational affine image of its square root. -/
theorem quadratic_as_sqrt (a b c : ℤ) (ha : a ≠ 0) (x : ℝ) (hx : Irrational x)
    (hroot : (a : ℝ) * x ^ 2 + b * x + c = 0) :
    ∃ (D : ℕ) (q r : ℚ), ¬ IsSquare D ∧ q ≠ 0 ∧
      x = (q : ℝ) * Real.sqrt D + r := by
  let d : ℤ := b ^ 2 - 4 * a * c
  have haR : (a : ℝ) ≠ 0 := by exact_mod_cast ha
  have hs : (2 * (a : ℝ) * x + b) ^ 2 = (d : ℝ) := by
    dsimp [d]
    push_cast
    linear_combination (4 * (a : ℝ)) * hroot
  have hd : 0 ≤ d := by exact_mod_cast (hs ▸ sq_nonneg (2 * (a : ℝ) * x + b))
  let D := d.toNat
  have hD : (D : ℝ) = (d : ℝ) := by
    change ((d.toNat : ℤ) : ℝ) = _
    rw [Int.toNat_of_nonneg hd]
  have hirr : Irrational (2 * (a : ℝ) * x + b) := by
    have h := (hx.intCast_mul (m := 2 * a) (by omega)).add_intCast b
    simpa using h
  have hsqirr : Irrational (Real.sqrt D) := by
    rw [hD, ← hs, Real.sqrt_sq_eq_abs]
    rcases le_total 0 (2 * (a : ℝ) * x + b) with hp | hn
    · rwa [abs_of_nonneg hp]
    · rw [abs_of_nonpos hn]
      exact hirr.neg
  have hns : ¬ IsSquare D := irrational_sqrt_natCast_iff.mp hsqirr
  have hdisc : Real.sqrt ((b : ℝ) ^ 2 - 4 * a * c) = Real.sqrt D := by
    rw [hD]; congr 1; dsimp [d]; push_cast; rfl
  have haQ : (a : ℚ) ≠ 0 := by exact_mod_cast ha
  rcases QuadTail.root_cases a b c ha x hroot with hp | hm
  · refine ⟨D, 1 / (2 * a), -b / (2 * a), hns, by positivity, ?_⟩
    rw [hp, QuadTail.rootP, hdisc]
    push_cast
    field_simp
    ring
  · refine ⟨D, -1 / (2 * a), -b / (2 * a), hns, by positivity, ?_⟩
    rw [hm, QuadTail.rootM, hdisc]
    push_cast
    field_simp
    ring

/-- The class property reduces exactly to nonsquare integral square roots. -/
theorem allQuadratic_iff_sqrt {P : ℝ → Prop} (hP : AffineStable P) :
    AllQuadratic P ↔ ∀ D : ℕ, ¬ IsSquare D → P (Real.sqrt D) := by
  constructor
  · intro h D hD
    apply h 1 0 (-(D : ℤ)) (by norm_num) _ (irrational_sqrt_natCast_iff.mpr hD)
    simpa using Real.sq_sqrt (show (0 : ℝ) ≤ D by positivity)
  · intro h a b c ha x hx hroot
    obtain ⟨D, q, r, hD, hq, he⟩ := quadratic_as_sqrt a b c ha x hx hroot
    rw [he]
    exact hP q r hq _ (h D hD)

theorem sqrt_mul_sq (D m : ℕ) :
    Real.sqrt (D * m ^ 2 : ℕ) = (m : ℝ) * Real.sqrt D := by
  push_cast
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), mul_comm]

/-- A bad radicand stays bad along its entire positive square class. -/
theorem bad_square_multiple {P : ℝ → Prop} (hP : AffineStable P)
    {D : ℕ} (hD : ¬ IsSquare D) (hbad : ¬ P (Real.sqrt D)) {m : ℕ} (hm : 0 < m) :
    ¬ IsSquare (D * m ^ 2) ∧ ¬ P (Real.sqrt (D * m ^ 2 : ℕ)) := by
  have hirr := (irrational_sqrt_natCast_iff.mpr hD).natCast_mul (m := m) (by omega)
  constructor
  · apply irrational_sqrt_natCast_iff.mp
    rwa [sqrt_mul_sq]
  · rw [sqrt_mul_sq]
    simpa using (not_congr (affine_iff hP (m : ℚ) 0 (by positivity) (Real.sqrt D))).mpr hbad

/-- Every positive square multiple below the cutoff is a distinct bad radicand. -/
theorem square_class_lower_of_lt {P : ℝ → Prop} (hP : AffineStable P)
    {D : ℕ} (hD : ¬ IsSquare D) (hbad : ¬ P (Real.sqrt D)) (M X : ℕ)
    (hX : D * M ^ 2 < X) : M ≤ (badRadicands P X).card := by
  classical
  have hD0 : 0 < D := by
    by_contra hn
    have : D = 0 := by omega
    exact hD (this ▸ IsSquare.zero)
  have hmap : ∀ m ∈ Finset.range M,
      D * (m + 1) ^ 2 ∈ badRadicands P X := by
    intro m hm
    rw [Finset.mem_range] at hm
    rw [badRadicands, Finset.mem_filter, Finset.mem_range]
    exact ⟨lt_of_le_of_lt (Nat.mul_le_mul_left D (by nlinarith)) hX,
      bad_square_multiple hP hD hbad (by omega)⟩
  have hinj : ∀ m ∈ Finset.range M, ∀ n ∈ Finset.range M,
      D * (m + 1) ^ 2 = D * (n + 1) ^ 2 → m = n := by
    intro m _ n _ he
    have hs := Nat.eq_of_mul_eq_mul_left hD0 he
    nlinarith
  simpa using Finset.card_le_card_of_injOn (fun m => D * (m + 1) ^ 2) hmap hinj

/-- Exact square-class amplification: `M` bad radicands below `D(M+1)²`. -/
theorem square_class_lower {P : ℝ → Prop} (hP : AffineStable P)
    {D : ℕ} (hD : ¬ IsSquare D) (hbad : ¬ P (Real.sqrt D)) (M : ℕ) :
    M ≤ (badRadicands P (D * (M + 1) ^ 2)).card := by
  have hD0 : 0 < D := Nat.pos_of_ne_zero (fun h => hD (h ▸ IsSquare.zero))
  exact square_class_lower_of_lt hP hD hbad M _
    (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (by omega) (by norm_num)) hD0)

/-- A pointwise lower bound at every positive cutoff, not just a subsequence. -/
@[blueprint (title := "One bad square root forces a square-root-sized square class")]
theorem square_class_lower_at {P : ℝ → Prop} (hP : AffineStable P)
    {D : ℕ} (hD : ¬ IsSquare D) (hbad : ¬ P (Real.sqrt D)) {X : ℕ} (hX : 0 < X) :
    Nat.sqrt ((X - 1) / D) ≤ (badRadicands P X).card := by
  apply square_class_lower_of_lt hP hD hbad
  have hs := Nat.mul_le_mul_left D (Nat.sqrt_le' ((X - 1) / D))
  have hd := Nat.div_mul_le_self (X - 1) D
  exact lt_of_le_of_lt (hs.trans (by simpa [Nat.mul_comm] using hd)) (Nat.sub_lt hX (by omega))

/-- A count strictly below the square-class amplification, somewhere on every scale
family, is equivalent to the property for all quadratic irrationals. -/
theorem allQuadratic_iff_sparse {P : ℝ → Prop} (hP : AffineStable P) :
    AllQuadratic P ↔ ∀ D : ℕ, 0 < D → ∃ M : ℕ, 0 < M ∧
      (badRadicands P (D * (M + 1) ^ 2)).card < M := by
  classical
  rw [allQuadratic_iff_sqrt hP]
  constructor
  · intro h D _
    refine ⟨1, by omega, ?_⟩
    have he : badRadicands P (D * (1 + 1) ^ 2) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro d hd
      obtain ⟨_, hns, hbad⟩ := Finset.mem_filter.mp hd
      exact hbad (h d hns)
    rw [he]; simp
  · intro h D hD
    by_contra hbad
    have hD0 : 0 < D := by
      by_contra hn
      have : D = 0 := by omega
      exact hD (this ▸ IsSquare.zero)
    obtain ⟨M, _, hM⟩ := h D hD0
    exact (not_lt_of_ge (square_class_lower hP hD hbad M)) hM

/-- The actual exceptional-radicand count is `o(√X)`.  This is an open input for
normality or disjunctivity (no proof mechanism supplied here), not an estimate for
finite forbidden prefixes.  Believed as a consequence of Borel's conjecture. -/
def SqrtSparse (P : ℝ → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    ((badRadicands P X).card : ℝ) ≤ ε * Real.sqrt X

/-- Sub-square-root exceptional counts suffice, and the universal class theorem
makes that count identically zero. -/
@[blueprint (title := "Quadratic class properties are equivalent to sub-square-root exception counts")]
theorem allQuadratic_iff_sqrtSparse {P : ℝ → Prop} (hP : AffineStable P) :
    AllQuadratic P ↔ SqrtSparse P := by
  classical
  constructor
  · intro h ε hε
    refine ⟨0, fun X _ => ?_⟩
    have he : badRadicands P X = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro D hD
      obtain ⟨_, hns, hbad⟩ := Finset.mem_filter.mp hD
      exact hbad ((allQuadratic_iff_sqrt hP).mp h D hns)
    rw [he]; simp only [Finset.card_empty, Nat.cast_zero]
    positivity
  · intro h
    rw [allQuadratic_iff_sparse hP]
    intro D hD
    have hDR : (0 : ℝ) < D := by exact_mod_cast hD
    have hs : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.2 hDR
    obtain ⟨X₀, hX₀⟩ := h (1 / (4 * Real.sqrt D)) (by positivity)
    let M := X₀ + 1
    have hM : 0 < M := by dsimp [M]; omega
    have hX : X₀ ≤ D * (M + 1) ^ 2 := by
      have h1 : (M + 1) ^ 2 ≤ D * (M + 1) ^ 2 := Nat.le_mul_of_pos_left _ hD
      dsimp [M] at *
      nlinarith
    have hb := hX₀ (D * (M + 1) ^ 2) hX
    rw [sqrt_mul_sq] at hb
    have he : 1 / (4 * Real.sqrt (D : ℝ)) * ((M + 1 : ℕ) * Real.sqrt D) =
        ((M : ℝ) + 1) / 4 := by
      push_cast
      field_simp
    rw [he] at hb
    refine ⟨M, hM, ?_⟩
    have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have : ((badRadicands P (D * (M + 1) ^ 2)).card : ℝ) < M := by linarith
    exact_mod_cast this

/-- Any power bound with exponent strictly less than `1/2` supplies the count input. -/
theorem sqrtSparse_of_powerBound {P : ℝ → Prop} {θ C : ℝ} (hθ : θ < 1 / 2)
    (X₀ : ℕ) (hbound : ∀ X : ℕ, X₀ ≤ X →
      ((badRadicands P X).card : ℝ) ≤ C * (X : ℝ) ^ θ) : SqrtSparse P := by
  have ht : Tendsto (fun X : ℕ => (X : ℝ) ^ (-(1 / 2 - θ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith : 0 < 1 / 2 - θ)).comp
      tendsto_natCast_atTop_atTop
  have hCt : Tendsto (fun X : ℕ => C * (X : ℝ) ^ (-(1 / 2 - θ))) atTop (𝓝 0) := by
    simpa using ht.const_mul C
  intro ε hε
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp (hCt.eventually_lt_const hε)
  refine ⟨max X₀ (max X₁ 1), fun X hX => ?_⟩
  have h0 : X₀ ≤ X := (le_max_left _ _).trans hX
  have h1 : X₁ ≤ X := (le_max_left X₁ 1).trans ((le_max_right _ _).trans hX)
  have h2 : 1 ≤ X := (le_max_right X₁ 1).trans ((le_max_right _ _).trans hX)
  have hXR : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have he : C * (X : ℝ) ^ θ =
      (C * (X : ℝ) ^ (-(1 / 2 - θ))) * Real.sqrt X := by
    rw [Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add hXR]
    congr 2
    ring
  calc
    ((badRadicands P X).card : ℝ) ≤ C * (X : ℝ) ^ θ := hbound X h0
    _ = _ := he
    _ ≤ ε * Real.sqrt X := mul_le_mul_of_nonneg_right (hX₁ X h1).le (Real.sqrt_nonneg _)

theorem normal_affineStable (b : ℕ) (hb : 2 ≤ b) : AffineStable (IsNormal b) :=
  fun q r hq x hx => isNormal_rat_mul_add b hb x q r hq hx

theorem disjunctive_affineStable (b : ℕ) (hb : 2 ≤ b) :
    AffineStable (IsDisjunctive b) :=
  fun q r hq x hx => (RatAffine.rat_mul_add_iff b hb q r hq x).mpr hx

/-- A counting criterion for the degree-two part of Borel's conjecture. -/
theorem quadratic_normal_iff_sqrtSparse (b : ℕ) (hb : 2 ≤ b) :
    AllQuadratic (IsNormal b) ↔ SqrtSparse (IsNormal b) :=
  allQuadratic_iff_sqrtSparse (normal_affineStable b hb)

/-- The same square-class threshold applies to disjunctivity. -/
theorem quadratic_disjunctive_iff_sqrtSparse (b : ℕ) (hb : 2 ≤ b) :
    AllQuadratic (IsDisjunctive b) ↔ SqrtSparse (IsDisjunctive b) :=
  allQuadratic_iff_sqrtSparse (disjunctive_affineStable b hb)

/-- A genuine family-count-to-class edge for the campaign's `11` target. -/
@[blueprint (title := "Sparse nondisjunctive square roots imply 11 in every quadratic irrational")]
theorem allQuadHit_of_disjunctive_sqrtSparse (h : SqrtSparse (IsDisjunctive 2)) :
    QuadTail.AllQuadHit := by
  intro a b c ha x hx _ _ hroot
  have hd := (quadratic_disjunctive_iff_sqrtSparse 2 le_rfl).mpr h a b c ha x hx hroot
  exact (isDisjunctive_iff_forall_occursAt 2 le_rfl x).mp hd [1, 1] (by simp)

/-- Normality counting also feeds the existing all-quadratic target. -/
theorem allQuadHit_of_normal_sqrtSparse (h : SqrtSparse (IsNormal 2)) :
    QuadTail.AllQuadHit := by
  intro a b c ha x hx _ _ hroot
  have hn := (quadratic_normal_iff_sqrtSparse 2 le_rfl).mpr h a b c ha x hx hroot
  exact (isDisjunctive_iff_forall_occursAt 2 le_rfl x).mp (hn.isDisjunctive le_rfl)
    [1, 1] (by simp)

/-- Power-saving form of the family-to-class bridge for base-`b` normality. -/
@[blueprint (title := "An exceptional-radicand exponent below one half implies quadratic normality")]
theorem quadratic_normal_of_powerBound (b : ℕ) (hb : 2 ≤ b) {θ C : ℝ}
    (hθ : θ < 1 / 2) (X₀ : ℕ) (hbound : ∀ X : ℕ, X₀ ≤ X →
      ((badRadicands (IsNormal b) X).card : ℝ) ≤ C * (X : ℝ) ^ θ) :
    AllQuadratic (IsNormal b) :=
  (quadratic_normal_iff_sqrtSparse b hb).mpr (sqrtSparse_of_powerBound hθ X₀ hbound)

/-! ## Controls for the abstraction and its scope -/

/-- The empty exceptional set passes the sparsity condition. -/
theorem sqrtSparse_true : SqrtSparse (fun _ => True) := by
  classical
  intro ε hε
  refine ⟨0, fun X _ => ?_⟩
  simp only [badRadicands, not_true_eq_false, and_false, Finset.filter_false,
    Finset.card_empty, Nat.cast_zero]
  positivity

/-- A deliberately always-false property fails the same test. -/
theorem not_sqrtSparse_false : ¬ SqrtSparse (fun _ => False) := by
  intro h
  have hstable : AffineStable (fun _ => False) := fun _ _ _ _ hx => hx.elim
  have hall := (allQuadratic_iff_sqrtSparse hstable).mpr h
  exact (allQuadratic_iff_sqrt hstable).mp hall 2 Nat.prime_two.not_isSquare

/-- Fixed-word avoidance is not rational-affine invariant: translate `0` to `3/4`.
Thus the existing `11`-free prefix counts cannot be substituted in this bridge. -/
theorem not_affineStable_eleven_free :
    ¬ AffineStable (fun x => ∀ n, ¬ OccursAt 2 x [1, 1] n) := by
  intro h
  have hzero : ∀ n, ¬ OccursAt 2 (0 : ℝ) [1, 1] n := by
    intro n hn
    have hd := hn 0 (by simp)
    norm_num [digitOf] at hd
  have hthree := h 1 (3 / 4) (by norm_num) 0 hzero 0
  norm_num only [Rat.cast_one, one_mul, zero_add, Rat.cast_div, Rat.cast_ofNat] at hthree
  apply hthree
  intro j hj
  have hj' : j = 0 ∨ j = 1 := by simp at hj; omega
  rcases hj' with rfl | rfl <;> norm_num [digitOf, Int.fract]

end NormalNumbers.BorelClass.SquareClassCount
