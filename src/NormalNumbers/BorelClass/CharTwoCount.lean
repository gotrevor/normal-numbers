/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.CharTwoSibling
import Architect

/-!
# The ruler in the characteristic-2 sibling: exceptions are abundant

Lane E, lap 2; see `CharTwoSibling.lean` (the compass) and
`ExceptionCount.lean` (the ruler's two marks over `ℝ`).

Over `ℝ` the target is an exception count `O(H^(1/3))` (`ExceptionCount.ExceptionExponent 1 3`).
`CharTwoSibling` shows one exception over `𝔽₂`.  This file counts them.

**Frobenius puts every square in the exceptional set.**  Over `𝔽₂`, `f² = f(X²)`
(`sq_eq_expand`), so the square of *any* power series has no two adjacent ones
(`sq_no_adjacent`).  Squaring is injective (`sq_injective`), keeps irrationality
(`sq_irrational`), and turns a root of `a T² + b T + c` into a root of `a² T² + b² T + c²`
(`sq_quadratic`).  Hence:

* `sq_exception`: `f ↦ f²` maps the quadratic irrationals of degree-height `≤ D` injectively
  into the sibling exceptions of degree-height `≤ 2D`.  With `H = 2^D` and about `H³` quadratic
  irrationals, the sibling exception count at height `H` is at least about `H^(3/2)`.
* `sibling_exceptions_card`: an explicit family, `(u + v · pd)²` with `deg u < d`, `v` monic of
  degree `d`: `4^d` exceptions of degree-height `≤ 4d + 4`.  That is `√H / 4` at `H = 2^(4d+4)`.
* `sibling_not_exponent_third`: so the sibling's ruler does not read `1/3`.

**Role.**  A known-false sibling for the count, not only for the single statement.  Any argument
bounding `Amplify.exceptions` that also runs when `2 = 0` (field structure, the shift,
equidistribution of roots at any scale) cannot give an exponent below `1/2` (proved here) and,
granting the count of all quadratics, not below `3/2`.  `ExceptionCount.exceptionExponent_27_10`
is such an argument, and `ExceptionCount.EquidistributionMark` would be.  The carry has to
remove essentially all of the sibling's exceptions, not a sparse remainder.

**Weight.**  The count `H³` of all quadratic irrationals over `𝔽₂` is not formalized, so the
exponent `3/2` is stated as the injection `sq_exception`, and only `1/2` as a cardinality.  Over
`ℝ` nothing is proved here.
-/

namespace NormalNumbers.BorelClass.CharTwoCount

open PowerSeries
open NormalNumbers.BorelClass.CharTwoSibling

theorem charTwo : CharP (PowerSeries (ZMod 2)) 2 :=
  charP_of_injective_algebraMap PowerSeries.C_injective 2

/-! ## Squares -/

/-- Frobenius: `f² = f(X²)` over `𝔽₂`. -/
theorem sq_eq_expand (f : PowerSeries (ZMod 2)) :
    f ^ 2 = PowerSeries.expand 2 (by decide) f := by
  change f ^ 2 = MvPowerSeries.expand 2 _ f
  symm
  calc
    MvPowerSeries.expand 2 _ f =
        MvPowerSeries.map (frobenius (ZMod 2) 2)
          (MvPowerSeries.expand 2 (by decide) f) := by
      ext n
      simp
    _ = f ^ 2 := MvPowerSeries.map_frobenius_expand 2 (by decide)

/-- **Every square has no two adjacent ones.** -/
theorem sq_no_adjacent (f : PowerSeries (ZMod 2)) (n : ℕ) :
    coeff n (f ^ 2) = 0 ∨ coeff (n + 1) (f ^ 2) = 0 := by
  rw [sq_eq_expand, PowerSeries.coeff_expand, PowerSeries.coeff_expand]
  rcases Nat.even_or_odd n with hn | hn
  · right
    exact if_neg (by rw [← even_iff_two_dvd, Nat.not_even_iff_odd]; exact hn.add_one)
  · left
    exact if_neg (by rwa [← even_iff_two_dvd, Nat.not_even_iff_odd])

theorem sq_injective : Function.Injective (fun f : PowerSeries (ZMod 2) => f ^ 2) := by
  haveI := charTwo
  intro f g h
  have h' : f ^ 2 = g ^ 2 := h
  have h0 : (f - g) ^ 2 = 0 := by
    rw [CharTwo.sub_eq_add, CharTwo.add_sq, h', CharTwo.add_self_eq_zero]
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp h0)

/-- A root of `a T² + b T + c` squares to a root of `a² T² + b² T + c²`. -/
theorem sq_quadratic {a b c : Polynomial (ZMod 2)} {f : PowerSeries (ZMod 2)}
    (h : (a : PowerSeries (ZMod 2)) * f ^ 2 + b * f + c = 0) :
    ((a ^ 2 : Polynomial (ZMod 2)) : PowerSeries (ZMod 2)) * (f ^ 2) ^ 2
      + ((b ^ 2 : Polynomial (ZMod 2)) : PowerSeries (ZMod 2)) * f ^ 2
      + ((c ^ 2 : Polynomial (ZMod 2)) : PowerSeries (ZMod 2)) = 0 := by
  haveI := charTwo
  have h2 : ((a : PowerSeries (ZMod 2)) * f ^ 2 + b * f + c) ^ 2 = 0 := by
    rw [h, zero_pow two_ne_zero]
  rw [CharTwo.add_sq, CharTwo.add_sq, mul_pow, mul_pow] at h2
  rw [Polynomial.coe_pow, Polynomial.coe_pow, Polynomial.coe_pow]
  exact h2

/-! ## Rationality -/

/-- A rational function: `Q f = P` with `Q ≠ 0` (the form of `CharTwoSibling.pd_irrational`). -/
def IsRat (f : PowerSeries (ZMod 2)) : Prop :=
  ∃ P Q : Polynomial (ZMod 2), Q ≠ 0 ∧
    (Q : PowerSeries (ZMod 2)) * f = (P : PowerSeries (ZMod 2))

/-- A series whose square is a polynomial is a polynomial. -/
theorem coe_contract_of_sq {g : PowerSeries (ZMod 2)} {R : Polynomial (ZMod 2)}
    (h : g ^ 2 = (R : PowerSeries (ZMod 2))) :
    g = ((Polynomial.contract 2 R : Polynomial (ZMod 2)) : PowerSeries (ZMod 2)) := by
  ext m
  have h1 := congrArg (coeff (m * 2)) h
  rw [sq_eq_expand, PowerSeries.coeff_expand, if_pos (Dvd.intro_left m rfl),
    Nat.mul_div_cancel m (by norm_num), Polynomial.coeff_coe] at h1
  rw [Polynomial.coeff_coe, Polynomial.coeff_contract (by norm_num)]
  exact h1

theorem sq_irrational {f : PowerSeries (ZMod 2)} (hf : ¬ IsRat f) : ¬ IsRat (f ^ 2) := by
  rintro ⟨P, Q, hQ, hPQ⟩
  apply hf
  have hsq : ((Q : PowerSeries (ZMod 2)) * f) ^ 2
      = ((Q * P : Polynomial (ZMod 2)) : PowerSeries (ZMod 2)) := by
    rw [mul_pow, Polynomial.coe_mul, ← hPQ]; ring
  exact ⟨Polynomial.contract 2 (Q * P), Q, hQ, coe_contract_of_sq hsq⟩

/-! ## The sibling ruler -/

/-- An irrational root of a quadratic with polynomial coefficients of degree `≤ D`: the
sibling of "quadratic irrational of height `≤ 2^D`". -/
def IsQuadIrr (D : ℕ) (f : PowerSeries (ZMod 2)) : Prop :=
  ¬ IsRat f ∧ ∃ a b c : Polynomial (ZMod 2), a ≠ 0 ∧ a.natDegree ≤ D ∧ b.natDegree ≤ D ∧
    c.natDegree ≤ D ∧ (a : PowerSeries (ZMod 2)) * f ^ 2 + b * f + c = 0

/-- The sibling of `Amplify.IsException`: a quadratic irrational with no two adjacent ones. -/
def IsSibException (D : ℕ) (g : PowerSeries (ZMod 2)) : Prop :=
  IsQuadIrr D g ∧ ∀ n, coeff n g = 0 ∨ coeff (n + 1) g = 0

/-- **Squaring maps quadratic irrationals to exceptions**, doubling the degree-height. -/
@[blueprint (title := "Over F_2 the square of every quadratic irrational is an exception")]
theorem sq_exception {D : ℕ} {f : PowerSeries (ZMod 2)} (hf : IsQuadIrr D f) :
    IsSibException (2 * D) (f ^ 2) := by
  obtain ⟨hirr, a, b, c, ha0, ha, hb, hc, h⟩ := hf
  exact ⟨⟨sq_irrational hirr, a ^ 2, b ^ 2, c ^ 2, pow_ne_zero 2 ha0,
    Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left 2 ha),
    Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left 2 hb),
    Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left 2 hc), sq_quadratic h⟩,
    sq_no_adjacent f⟩

/-! ## An explicit family: `u + v · pd` -/

theorem affine_not_isRat (u v : Polynomial (ZMod 2)) (hv : v ≠ 0) :
    ¬ IsRat ((u : PowerSeries (ZMod 2)) + v * pdSeries) := by
  haveI := charTwo
  have h2 : (2 : PowerSeries (ZMod 2)) = 0 := CharTwo.two_eq_zero
  rintro ⟨P, Q, hQ, hPQ⟩
  apply pd_irrational
  refine ⟨P + Q * u, Q * v, mul_ne_zero hQ hv, ?_⟩
  rw [Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_mul, ← hPQ]
  linear_combination (-((Q : PowerSeries (ZMod 2)) * u)) * h2

theorem affine_quadratic (u v : Polynomial (ZMod 2)) :
    (((1 + Polynomial.X) ^ 2 : Polynomial (ZMod 2)) : PowerSeries (ZMod 2))
        * ((u : PowerSeries (ZMod 2)) + v * pdSeries) ^ 2
      + (((1 + Polynomial.X) ^ 2 * v : Polynomial (ZMod 2)) : PowerSeries (ZMod 2))
        * ((u : PowerSeries (ZMod 2)) + v * pdSeries)
      + (((1 + Polynomial.X) ^ 2 * (u ^ 2 + u * v) + Polynomial.X ^ 2 * v ^ 2 :
          Polynomial (ZMod 2)) : PowerSeries (ZMod 2)) = 0 := by
  haveI := charTwo
  have h2 : (2 : PowerSeries (ZMod 2)) = 0 := CharTwo.two_eq_zero
  have hpd := pd_equation
  simp only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_one,
    Polynomial.coe_X]
  linear_combination (v : PowerSeries (ZMod 2)) ^ 2 * hpd
    + ((1 + X) ^ 2 * (u : PowerSeries (ZMod 2)) ^ 2 + (1 + X) ^ 2 * u * v
      + (1 + X) ^ 2 * u * v * pdSeries + X ^ 2 * (v : PowerSeries (ZMod 2)) ^ 2) * h2

theorem natDegree_one_add_X_sq :
    ((1 + Polynomial.X) ^ 2 : Polynomial (ZMod 2)).natDegree ≤ 2 := by
  have h1 : (1 + Polynomial.X : Polynomial (ZMod 2)).natDegree ≤ 1 := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · rw [Polynomial.natDegree_one]; exact Nat.zero_le 1
    · exact Polynomial.natDegree_X_le
  exact Polynomial.natDegree_pow_le.trans (by omega)

theorem affine_isQuadIrr {d : ℕ} {u v : Polynomial (ZMod 2)} (hu : u.natDegree ≤ d)
    (hv : v.natDegree ≤ d) (hv0 : v ≠ 0) :
    IsQuadIrr (2 * d + 2) ((u : PowerSeries (ZMod 2)) + v * pdSeries) := by
  have hA := natDegree_one_add_X_sq
  refine ⟨affine_not_isRat u v hv0, (1 + Polynomial.X) ^ 2, (1 + Polynomial.X) ^ 2 * v,
    (1 + Polynomial.X) ^ 2 * (u ^ 2 + u * v) + Polynomial.X ^ 2 * v ^ 2, ?_, ?_, ?_, ?_,
    affine_quadratic u v⟩
  · intro h
    have h0 := congrArg (Polynomial.eval 0) h
    simp at h0
  · omega
  · exact Polynomial.natDegree_mul_le.trans (by omega)
  · have hu2 : (u ^ 2).natDegree ≤ 2 * d :=
      Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left 2 hu)
    have hv2 : (v ^ 2).natDegree ≤ 2 * d :=
      Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left 2 hv)
    have huv : (u * v).natDegree ≤ 2 * d := Polynomial.natDegree_mul_le.trans (by omega)
    have h1 : (u ^ 2 + u * v).natDegree ≤ 2 * d :=
      (Polynomial.natDegree_add_le _ _).trans (max_le hu2 huv)
    have hx : (Polynomial.X ^ 2 : Polynomial (ZMod 2)).natDegree ≤ 2 :=
      Polynomial.natDegree_X_pow_le 2
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact Polynomial.natDegree_mul_le.trans (by omega)
    · exact Polynomial.natDegree_mul_le.trans (by omega)

theorem affine_injective {u v u' v' : Polynomial (ZMod 2)}
    (h : (u : PowerSeries (ZMod 2)) + v * pdSeries = u' + v' * pdSeries) :
    u = u' ∧ v = v' := by
  haveI := charTwo
  have h2 : (2 : PowerSeries (ZMod 2)) = 0 := CharTwo.two_eq_zero
  have hv : v = v' := by
    by_contra hne
    apply pd_irrational
    refine ⟨u + u', v + v', ?_, ?_⟩
    · intro h0
      apply hne
      have h1 : (v : PowerSeries (ZMod 2)) + v' = 0 := by
        rw [← Polynomial.coe_add, h0, Polynomial.coe_zero]
      exact Polynomial.coe_inj.mp (CharTwo.add_eq_zero.mp h1)
    · rw [Polynomial.coe_add, Polynomial.coe_add]
      linear_combination h + ((v' : PowerSeries (ZMod 2)) * pdSeries - u) * h2
  subst hv
  exact ⟨Polynomial.coe_inj.mp (add_right_cancel h), rfl⟩

/-! ## Counting -/

/-- The polynomial of degree `< d` with coefficient vector `w`. -/
noncomputable def polyOf {d : ℕ} (w : Fin d → ZMod 2) : Polynomial (ZMod 2) :=
  ((Polynomial.degreeLTEquiv (ZMod 2) d).symm w : Polynomial (ZMod 2))

theorem polyOf_injective {d : ℕ} : Function.Injective (polyOf (d := d)) :=
  Subtype.val_injective.comp (Polynomial.degreeLTEquiv (ZMod 2) d).symm.injective

theorem degree_polyOf_lt {d : ℕ} (w : Fin d → ZMod 2) : (polyOf w).degree < d :=
  Polynomial.mem_degreeLT.mp ((Polynomial.degreeLTEquiv (ZMod 2) d).symm w).2

theorem coeff_polyOf_of_le {d : ℕ} (w : Fin d → ZMod 2) {j : ℕ} (hj : d ≤ j) :
    (polyOf w).coeff j = 0 :=
  Polynomial.coeff_eq_zero_of_degree_lt
    (lt_of_lt_of_le (degree_polyOf_lt w) (by exact_mod_cast hj))

theorem natDegree_polyOf_le {d : ℕ} (w : Fin d → ZMod 2) : (polyOf w).natDegree ≤ d := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro j hj
  exact coeff_polyOf_of_le w hj.le

/-- The monic polynomial `X^d + polyOf w`. -/
noncomputable def monicOf {d : ℕ} (w : Fin d → ZMod 2) : Polynomial (ZMod 2) :=
  Polynomial.X ^ d + polyOf w

theorem monicOf_ne_zero {d : ℕ} (w : Fin d → ZMod 2) : monicOf w ≠ 0 := by
  intro h
  have h1 : (monicOf w).coeff d = 1 := by
    rw [monicOf, Polynomial.coeff_add, Polynomial.coeff_X_pow, if_pos rfl,
      coeff_polyOf_of_le w le_rfl, add_zero]
  rw [h, Polynomial.coeff_zero] at h1
  exact zero_ne_one h1

theorem natDegree_monicOf_le {d : ℕ} (w : Fin d → ZMod 2) : (monicOf w).natDegree ≤ d :=
  (Polynomial.natDegree_add_le _ _).trans
    (max_le (Polynomial.natDegree_X_pow_le d) (natDegree_polyOf_le w))

theorem monicOf_injective {d : ℕ} : Function.Injective (monicOf (d := d)) := fun _ _ h =>
  polyOf_injective (add_left_cancel h)

/-- **The sibling count.**  `4^d` exceptions of degree-height `≤ 4d + 4`: the squares
`(u + v · pd)²`, `deg u < d`, `v` monic of degree `d`. -/
@[blueprint (title := "Over F_2 there are 4^d adjacent-ones-free quadratic irrationals of degree-height 4d+4")]
theorem sibling_exceptions_card (d : ℕ) :
    ∃ S : Finset (PowerSeries (ZMod 2)), S.card = 4 ^ d ∧
      ∀ g ∈ S, IsSibException (4 * d + 4) g := by
  classical
  let Φ : (Fin d → ZMod 2) × (Fin d → ZMod 2) → PowerSeries (ZMod 2) := fun w =>
    ((polyOf w.1 : PowerSeries (ZMod 2)) + (monicOf w.2 : PowerSeries (ZMod 2)) * pdSeries) ^ 2
  have hinj : Function.Injective Φ := by
    intro w w' h
    have h1 : (polyOf w.1 : PowerSeries (ZMod 2)) + (monicOf w.2 : PowerSeries (ZMod 2)) * pdSeries
        = (polyOf w'.1 : PowerSeries (ZMod 2)) + (monicOf w'.2 : PowerSeries (ZMod 2)) * pdSeries :=
      sq_injective h
    obtain ⟨hu, hv⟩ := affine_injective h1
    exact Prod.ext (polyOf_injective hu) (monicOf_injective hv)
  have hfun : Fintype.card (Fin d → ZMod 2) = 2 ^ d := by simp
  have e : (2 : ℕ) ^ d * 2 ^ d = 4 ^ d := (mul_pow 2 2 d).symm.trans (by norm_num)
  refine ⟨Finset.univ.image Φ, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod, hfun, e]
  · intro g hg
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hg
    have h := sq_exception (affine_isQuadIrr (natDegree_polyOf_le w.1)
      (natDegree_monicOf_le w.2) (monicOf_ne_zero w.2))
    rw [show 2 * (2 * d + 2) = 4 * d + 4 by ring] at h
    exact h

/-- **The sibling's ruler does not read `1/3`.**  No constant bounds the cube of the number of
sibling exceptions of degree-height `≤ D` by `C · 2^D`: the sibling of
`ExceptionCount.ExceptionExponent 1 3` is false. -/
@[blueprint (title := "Over F_2 the exception count is not O(H^(1/3))")]
theorem sibling_not_exponent_third :
    ¬ ∃ C : ℕ, ∀ (D : ℕ) (S : Finset (PowerSeries (ZMod 2))),
      (∀ g ∈ S, IsSibException D g) → S.card ^ 3 ≤ C * 2 ^ D := by
  rintro ⟨C, hC⟩
  obtain ⟨S, hcard, hS⟩ := sibling_exceptions_card (C + 2)
  have h := hC _ S hS
  rw [hcard] at h
  have e4 : (4 : ℕ) ^ (C + 2) = (2 ^ (C + 2)) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have e2 : 2 ^ (4 * (C + 2) + 4) = 16 * (4 ^ (C + 2)) ^ 2 := by
    rw [e4, pow_add 2 (4 * (C + 2)) 4, pow_mul' 2 4 (C + 2)]; ring
  rw [e2] at h
  have hQ : 0 < (4 ^ (C + 2)) ^ 2 := by positivity
  have h3 : 4 ^ (C + 2) ≤ 16 * C := by
    apply Nat.le_of_mul_le_mul_right _ hQ
    calc 4 ^ (C + 2) * (4 ^ (C + 2)) ^ 2 = (4 ^ (C + 2)) ^ 3 := by ring
      _ ≤ C * (16 * (4 ^ (C + 2)) ^ 2) := h
      _ = 16 * C * (4 ^ (C + 2)) ^ 2 := by ring
  have h4 : C < 4 ^ C :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by norm_num) C)
  have h5 : 4 ^ (C + 2) = 16 * 4 ^ C := by ring
  omega

end NormalNumbers.BorelClass.CharTwoCount
