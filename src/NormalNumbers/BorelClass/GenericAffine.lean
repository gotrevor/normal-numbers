/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.AffineHeight
import Mathlib.RingTheory.Polynomial.ScaleRoots
import Mathlib.RingTheory.Localization.Integral
import Mathlib.Algebra.Polynomial.OfFn

/-!
# Rational-affine amplification in every algebraic degree

The same primitive triples work in every degree. Clearing a degree-`d`
equation costs `O_d(H M^d)` in coefficient height, while retaining cubic
multiplicity. No upper estimate for exceptional algebraic numbers is assumed
to hold here.
-/

namespace NormalNumbers.BorelClass.GenericAffine

open Polynomial Finset SquareClassCount AffineHeight PrimitiveTriples

set_option maxHeartbeats 800000

noncomputable def transform (f : ℤ[X]) (p q s : ℤ) : ℤ[X] :=
  (f.scaleRoots q).comp (C s * X - C p)

theorem linear_power_coeff_bound (p s : ℤ) (n j : ℕ) :
    |((C s * X - C p) ^ n).coeff j| ≤ (|s| + |p|) ^ n := by
  induction n generalizing j with
  | zero => simp only [pow_zero, coeff_one]; split_ifs <;> norm_num
  | succ n ih =>
    rw [pow_succ, mul_sub, ← mul_assoc, coeff_sub, coeff_mul_C]
    cases j with
    | zero =>
      simp only [coeff_mul_X_zero, zero_sub, abs_neg, abs_mul]
      calc
        _ ≤ (|s| + |p|) ^ n * |p| := mul_le_mul_of_nonneg_right (ih 0) (abs_nonneg _)
        _ ≤ (|s| + |p|) ^ (n + 1) := by rw [pow_succ]; gcongr; exact le_add_of_nonneg_left (abs_nonneg _)
    | succ j =>
      rw [coeff_mul_X, coeff_mul_C]
      calc
        _ ≤ |((C s * X - C p) ^ n).coeff j * s| +
            |((C s * X - C p) ^ n).coeff (j + 1) * p| := abs_sub _ _
        _ ≤ (|s| + |p|) ^ n * |s| + (|s| + |p|) ^ n * |p| := by
          simp only [abs_mul]; gcongr <;> apply ih
        _ = (|s| + |p|) ^ (n + 1) := by ring

theorem transform_eq_sum (f : ℤ[X]) (p q s : ℤ) :
    transform f p q s = ∑ i ∈ range (f.natDegree + 1),
      C (f.coeff i * q ^ (f.natDegree - i)) * (C s * X - C p) ^ i := by
  unfold transform
  conv_lhs => rw [(f.scaleRoots q).as_sum_range_C_mul_X_pow]
  simp only [natDegree_scaleRoots, Polynomial.sum_comp, mul_comp, C_comp, pow_comp, X_comp,
    coeff_scaleRoots]

theorem transform_degree (f : ℤ[X]) (p q s : ℤ) (hs : s ≠ 0) :
    (transform f p q s).natDegree = f.natDegree := by
  rw [transform, natDegree_comp, natDegree_scaleRoots]
  have hl : (C s * X - C p : ℤ[X]).natDegree = 1 := by
    simpa only [sub_eq_add_neg, ← C_neg] using natDegree_linear (b := -p) hs
  rw [hl, mul_one]

theorem transform_ne_zero {f : ℤ[X]} (hf : f ≠ 0) (p q s : ℤ) (hs : s ≠ 0) :
    transform f p q s ≠ 0 := by
  intro hz
  rcases comp_eq_zero_iff.mp hz with h | ⟨_, h⟩
  · exact scaleRoots_ne_zero hf q h
  · have hh := congrArg (fun g : ℤ[X] => g.coeff 1) h
    simp at hh
    exact hs hh

theorem transform_root {f : ℤ[X]} {x : ℝ} (hx : aeval x f = 0)
    (p q s : ℤ) (hs : s ≠ 0) :
    aeval (((p : ℝ) + q * x) / s) (transform f p q s) = 0 := by
  have hsR : (s : ℝ) ≠ 0 := by exact_mod_cast hs
  rw [transform, aeval_comp]
  have he : aeval (((p : ℝ) + q * x) / s) (C s * X - C p) = (q : ℝ) * x := by
    simp only [map_sub, map_mul, aeval_C, aeval_X, algebraMap_int_eq, Int.coe_castRingHom]
    field_simp
    ring
  rw [he]
  exact scaleRoots_aeval_eq_zero hx

/-- The degree dependence is explicit; the constant is deliberately coarse. -/
theorem transform_height {f : ℤ[X]} {H M : ℕ}
    (hf : ∀ i, |f.coeff i| ≤ (H : ℤ)) (hM : 0 < M)
    {p q s : ℤ} (hp : |p| ≤ M) (hq : |q| ≤ M) (hs : |s| ≤ 3 * M) (j : ℕ) :
    |(transform f p q s).coeff j| ≤
      ((f.natDegree + 1) * H * (4 * M) ^ f.natDegree : ℕ) := by
  let L : ℤ := 4 * (M : ℤ)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hqL : |q| ≤ L := by dsimp [L]; omega
  have hspL : |s| + |p| ≤ L := by dsimp [L]; omega
  have hterm (i : ℕ) (hi : i ∈ range (f.natDegree + 1)) :
      |f.coeff i * q ^ (f.natDegree - i) *
        ((C s * X - C p : ℤ[X]) ^ i).coeff j| ≤ (H : ℤ) * L ^ f.natDegree := by
    have hi' : i ≤ f.natDegree := Nat.le_of_lt_succ (mem_range.mp hi)
    have ha := linear_power_coeff_bound p s i j
    have hb : |((C s * X - C p : ℤ[X]) ^ i).coeff j| ≤ L ^ i :=
      ha.trans (pow_le_pow_left₀ (by positivity) hspL i)
    rw [abs_mul, abs_mul, abs_pow]
    calc
      _ ≤ (H : ℤ) * L ^ (f.natDegree - i) * L ^ i := by
        apply mul_le_mul
        · exact mul_le_mul (hf i) (pow_le_pow_left₀ (abs_nonneg _) hqL _) (by positivity) (by positivity)
        · exact hb
        · positivity
        · positivity
      _ = (H : ℤ) * L ^ f.natDegree := by
        rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hi']
  rw [transform_eq_sum, finsetSum_coeff]
  simp only [coeff_C_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum hterm).trans
  simp only [sum_const, card_range, nsmul_eq_mul]
  dsimp [L]
  push_cast
  simp only [mul_assoc, le_refl]

/-- Distinct irrational roots in `(0,1)`, counted once, with an integral
equation of degree at most `d` and coefficient height at most `H`. -/
def badPoints (P : ℝ → Prop) (d H : ℕ) : Set ℝ :=
  {x | Irrational x ∧ 0 < x ∧ x < 1 ∧ ¬ P x ∧
    ∃ f : ℤ[X], f ≠ 0 ∧ f.natDegree ≤ d ∧
      (∀ i, |f.coeff i| ≤ (H : ℤ)) ∧ aeval x f = 0}

theorem badPoints_finite (P : ℝ → Prop) (d H : ℕ) : (badPoints P d H).Finite := by
  let S : Set ℤ[X] := {f | f.natDegree ≤ d ∧ ∀ i, |f.coeff i| ≤ (H : ℤ)}
  have hS : S.Finite := by
    let π : ℤ[X] → Fin (d + 1) → ℤ := fun f i => f.coeff i
    have hbox := Set.Finite.pi (fun _ : Fin (d + 1) => Set.finite_Icc (-(H : ℤ)) H)
    refine (hbox.subset ?_).of_finite_image (f := π) ?_
    · rintro _ ⟨f, hf, rfl⟩ i _
      exact abs_le.mp (hf.2 i)
    · intro f hf g hg he
      apply (ext_iff_natDegree_le hf.1 hg.1).mpr
      intro i hi
      exact congrFun he ⟨i, by omega⟩
  apply (hS.biUnion (fun f _ => f.rootSet_finite ℝ)).subset
  intro x hx
  obtain ⟨_, _, _, _, f, hf, hd, hH, he⟩ := hx
  exact Set.mem_iUnion.mpr ⟨f, Set.mem_iUnion.mpr ⟨⟨hd, hH⟩, mem_rootSet.mpr ⟨hf, he⟩⟩⟩

def height (d H M : ℕ) : ℕ := (d + 1) * H * (4 * M) ^ d

theorem point_mem_badPoints {P : ℝ → Prop} (hP : AffineStable P)
    {d H M : ℕ} {x : ℝ} (hx : x ∈ badPoints P d H) {t : Triple}
    (ht : t ∈ box M) : point x t ∈ badPoints P d (height d H M) := by
  obtain ⟨hxi, hx0, hx1, hbad, f, hf, hd, hH, he⟩ := hx
  have hI := point_mem_Ioo hx0 hx1 ht
  have hbounds := mem_box.mp ht
  have hM : 0 < M := by omega
  have hspos : 0 < denom t := by dsimp [denom]; omega
  have hs0 : (denom t : ℤ) ≠ 0 := by exact_mod_cast hspos.ne'
  refine ⟨point_irrational hxi ht, hI.1, hI.2, point_bad hP hbad ht,
    transform f t.1 t.2.1 (denom t), transform_ne_zero hf _ _ _ hs0,
    (transform_degree f _ _ _ hs0).le.trans hd, ?_, transform_root he _ _ _ hs0⟩
  intro j
  apply (transform_height hH hM (p := t.1) (q := t.2.1) (s := denom t)
    (by simpa using (show (t.1 : ℤ) ≤ M by exact_mod_cast hbounds.1.2))
    (by simpa using (show (t.2.1 : ℤ) ≤ M by exact_mod_cast hbounds.2.1.2))
    (by simp only [Int.abs_natCast, denom]; push_cast; omega) j).trans
  dsimp [height]
  norm_cast
  gcongr <;> omega

/-- One bad algebraic root yields at least half a cubic family at degree-`d`
height cost. The degree is arbitrary, rather than fixed at two. -/
@[blueprint (title := "Cubic affine amplification for every algebraic degree")]
theorem cubic_amplification {P : ℝ → Prop} (hP : AffineStable P)
    {d H : ℕ} {x : ℝ} (hx : x ∈ badPoints P d H) (M : ℕ) :
    M ^ 3 ≤ 2 * (badPoints P d (height d H M)).ncard := by
  have hcard : (primitive M).card ≤ (badPoints P d (height d H M)).ncard := by
    rw [← Set.ncard_coe_finset]
    apply Set.ncard_le_ncard_of_injOn (point x) (ht := badPoints_finite _ _ _)
    · intro t ht
      exact point_mem_badPoints hP hx (Finset.mem_filter.mp ht).1
    · exact point_injective x hx.1 M
  exact (primitive_lower M).trans (Nat.mul_le_mul_left 2 hcard)

def AllAlgebraic (P : ℝ → Prop) : Prop :=
  ∀ x : ℝ, IsAlgebraic ℚ x → Irrational x → P x

theorem exists_badPoints_of_failure {P : ℝ → Prop} (hP : AffineStable P)
    (hbad : ¬ AllAlgebraic P) : ∃ d H : ℕ, 0 < d ∧ 0 < H ∧ (badPoints P d H).Nonempty := by
  obtain ⟨x, hxalg, hxi, hxP⟩ : ∃ x : ℝ, IsAlgebraic ℚ x ∧ Irrational x ∧ ¬ P x := by
    unfold AllAlgebraic at hbad
    push_neg at hbad
    exact hbad
  let y := Int.fract x
  have hyi : Irrational y := hxi.sub_intCast ⌊x⌋
  have hyalg : IsAlgebraic ℚ y := hxalg.sub (isAlgebraic_intCast ⌊x⌋)
  obtain ⟨f, hf, he⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).mpr hyalg
  have hd : 0 < f.natDegree := by
    by_contra hd
    have hC := eq_C_of_natDegree_eq_zero (show f.natDegree = 0 by omega)
    rw [hC, aeval_C, algebraMap_int_eq, Int.coe_castRingHom] at he
    have hc : f.coeff 0 = 0 := by
      change (f.coeff 0 : ℝ) = 0 at he
      exact_mod_cast he
    exact hf (by simpa [hc] using hC)
  let H := max 1 (f.support.sup (fun i => (f.coeff i).natAbs))
  have hH : ∀ i, |f.coeff i| ≤ (H : ℤ) := by
    intro i
    by_cases hi : i ∈ f.support
    · have hi' := (Finset.le_sup (f := fun i => (f.coeff i).natAbs) hi).trans
        (le_max_right 1 _)
      rw [← Int.natCast_natAbs]
      exact_mod_cast hi'
    · simp only [mem_support_iff, not_not] at hi
      simp [hi, H]
  refine ⟨f.natDegree, H, hd, by dsimp [H]; omega, y, hyi,
    Int.fract_pos.mpr (hxi.ne_int _), Int.fract_lt_one _, ?_, f, hf, le_rfl, hH, he⟩
  intro hyP
  have hz := hP 1 (⌊x⌋ : ℚ) (by norm_num) y hyP
  apply hxP
  simpa only [Rat.cast_one, one_mul, Rat.cast_intCast, y, Int.fract, sub_add_cancel] using hz

/-- A finite count criterion with all degrees visible. This is a reduction,
not an asserted analytic estimate. -/
def DegreeScarcity (P : ℝ → Prop) : Prop :=
  ∀ d H : ℕ, 0 < d → 0 < H → ∃ M : ℕ,
    2 * (badPoints P d (height d H M)).ncard < M ^ 3

@[blueprint (title := "Degree-uniform height scarcity is equivalent to the algebraic class statement")]
theorem allAlgebraic_iff_degreeScarcity {P : ℝ → Prop} (hP : AffineStable P) :
    AllAlgebraic P ↔ DegreeScarcity P := by
  constructor
  · intro h d H hd hH
    refine ⟨1, ?_⟩
    have hempty : badPoints P d (height d H 1) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hxi, _, _, hxP, f, hf, _, _, he⟩ := hx
      exact hxP (h x ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).mp ⟨f, hf, he⟩) hxi)
    simp [hempty]
  · intro h
    by_contra hn
    obtain ⟨d, H, hd, hH, x, hx⟩ := exists_badPoints_of_failure hP hn
    obtain ⟨M, hM⟩ := h d H hd hH
    exact (not_lt_of_ge (cubic_amplification hP hx M)) hM

/-- Unlike a purely quadratic endpoint, this statement reaches the actual
Borel conjecture for every real algebraic irrational. -/
@[blueprint (title := "All-degree coefficient scarcity reaches the Borel conjecture")]
theorem borel_iff_degreeScarcity (b : ℕ) (hb : 2 ≤ b) :
    Amplify.BorelConjecture b ↔ DegreeScarcity (IsNormal b) :=
  allAlgebraic_iff_degreeScarcity (normal_affineStable b hb)

open Filter Topology

/-- The exponent budget at the actual amplifier height. Constants may depend
on the degree and initial height, but the exponent of `M` is `d * θ`. -/
theorem eventually_power_budget {d H : ℕ} {θ C : ℝ}
    (hθ : (d : ℝ) * θ < 3) :
    ∀ᶠ M : ℕ in atTop, 2 * C * (height d H M : ℝ) ^ θ < (M : ℝ) ^ 3 := by
  let K : ℝ := (d + 1 : ℕ) * H * 4 ^ d
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have ht : Tendsto (fun M : ℕ => (M : ℝ) ^ (-(3 - (d : ℝ) * θ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith : 0 < 3 - (d : ℝ) * θ)).comp
      tendsto_natCast_atTop_atTop
  have ht' := ht.const_mul (2 * C * K ^ θ)
  simp only [mul_zero] at ht'
  have hsmall : ∀ᶠ M : ℕ in atTop,
      (2 * C * K ^ θ) * (M : ℝ) ^ (-(3 - (d : ℝ) * θ)) < 1 :=
    by simpa using ht'.eventually_lt_const (by norm_num : (0 : ℝ) < 1)
  filter_upwards [hsmall, eventually_ge_atTop 1] with M hsmall hM
  have hMR : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have he : (height d H M : ℝ) = K * (M : ℝ) ^ d := by
    simp [height, K, mul_pow]; ring
  have hscale : 2 * C * (height d H M : ℝ) ^ θ =
      ((2 * C * K ^ θ) * (M : ℝ) ^ (-(3 - (d : ℝ) * θ))) * (M : ℝ) ^ 3 := by
    rw [he, Real.mul_rpow hK (by positivity), ← Real.rpow_natCast_mul hMR.le]
    rw [mul_assoc (2 * C * K ^ θ), ← Real.rpow_natCast (M : ℝ) 3,
      ← Real.rpow_add hMR]
    norm_num only [Nat.cast_ofNat]
    rw [show -(3 - (d : ℝ) * θ) + (3 : ℝ) = (d : ℝ) * θ by ring]
    ring
  rw [hscale]
  simpa using mul_lt_mul_of_pos_right hsmall (pow_pos hMR 3)

/-- A sufficient analytic input. No
mechanism proving these exceptional counts is currently supplied. The
exponents and constants may depend on degree. -/
def DegreePowerScarcity (P : ℝ → Prop) : Prop :=
  ∀ d : ℕ, 0 < d → ∃ θ C : ℝ, (d : ℝ) * θ < 3 ∧
    ∀ T : ℕ, ((badPoints P d T).ncard : ℝ) ≤ C * (T : ℝ) ^ θ

theorem degreeScarcity_of_powerScarcity {P : ℝ → Prop}
    (h : DegreePowerScarcity P) : DegreeScarcity P := by
  intro d H hd hH
  obtain ⟨θ, C, hθ, hbound⟩ := h d hd
  obtain ⟨M, hM⟩ := (eventually_power_budget (H := H) (C := C) hθ).exists
  refine ⟨M, ?_⟩
  have hl : (2 : ℝ) * (badPoints P d (height d H M)).ncard < (M : ℝ) ^ 3 :=
    (mul_le_mul_of_nonneg_left (hbound (height d H M)) (by norm_num)).trans_lt
      (by simpa only [mul_assoc] using hM)
  exact_mod_cast hl

@[blueprint (title := "Degree-dependent power scarcity implies Borel normality")]
theorem borel_of_powerScarcity (b : ℕ) (hb : 2 ≤ b)
    (h : DegreePowerScarcity (IsNormal b)) : Amplify.BorelConjecture b :=
  (borel_iff_degreeScarcity b hb).mpr (degreeScarcity_of_powerScarcity h)

/-- A fixed positive height exponent cannot satisfy the amplifier budget in
every degree. This is a limit of this sufficient criterion, not a refutation
of normality or of other amplification families. -/
theorem no_uniform_positive_exponent {θ : ℝ} (hθ : 0 < θ) :
    ¬ ∀ d : ℕ, 0 < d → (d : ℝ) * θ < 3 := by
  intro h
  obtain ⟨d, hd⟩ := exists_nat_gt (3 / θ)
  have hpos : 0 < d := by
    have : (0 : ℝ) < d := lt_trans (div_pos (by norm_num) hθ) hd
    exact_mod_cast this
  have := (div_lt_iff₀ hθ).mp hd
  linarith [h d hpos]

/-- Positive control: a property true everywhere has no exceptions. -/
theorem degreeScarcity_true : DegreeScarcity (fun _ => True) :=
  (allAlgebraic_iff_degreeScarcity (fun _ _ _ _ _ => trivial)).mp
    (fun _ _ _ => trivial)

/-- Negative control: irrationality cannot disappear from the all-degree
family or be lost in the finite-cardinality convention. -/
theorem not_degreeScarcity_false : ¬ DegreeScarcity (fun _ => False) := by
  intro h
  have hall := (allAlgebraic_iff_degreeScarcity (P := fun _ => False)
    (fun _ _ _ _ h => h)).mpr h
  have ha : IsAlgebraic ℚ (Real.sqrt 2) := by
    refine ⟨X ^ 2 - C 2, ?_, ?_⟩
    · intro hz
      have := congrArg (fun f : ℚ[X] => f.coeff 2) hz
      norm_num at this
    · simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  exact hall (Real.sqrt 2) ha irrational_sqrt_two

end NormalNumbers.BorelClass.GenericAffine
