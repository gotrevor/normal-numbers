/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.ContactSix
import NormalNumbers.SqrtTwoRoutes.FiveStageSpliceWalk

/-!
# No degree-one family passes exponent `5` on the actual walk

Read `ContactSix.lean` and `FiveStageSpliceWalk.lean`.

* `sparse`, `coeff_sparse`: the four-term polynomial with the crossing numerators at positive
  exponents `i < j < k < l` and dyadic shapes `2^a, .., 2^d` over a common `s`.
* `classified`: its low coefficients are either `y₁ = 0` or a `ContactSix.Placed` vector.
* **`no_six`**: a degree-one family with contact `≥ 6` at `sparse` is zero or has a rational root,
  with `Placed` discharged for every positive strictly ordered exponent vector.
* **`walk_eval`**: when the cumulative dwells `4d, 4d + 13c, ..` equal `u` times `i, j, k, l`, the
  legal walk's value is `14/15 + sparse(..) (2^(−u))` with shapes `53, 28, 25, 0` over `122865 ·
  2^71`.

**Weight.**  The degree-one contact theorem on the actual legal walk, with no fitted data.  Fixed
entry states and connecting words; a statement over every legal choice of connecting walks is a
separate question.
-/

namespace NormalNumbers.SqrtTwoRoutes.FiveStageSpliceContact
open Polynomial ContactSix

noncomputable def sparse (i j k l a b c d : ℕ) (s : ℚ) : ℚ[X] :=
  monomial i ((-6150371:ℚ)*2^a/s) + monomial j ((-535:ℚ)*2^b/s) +
  monomial k ((-1165:ℚ)*2^c/s) + monomial l ((-101805:ℚ)*2^d/s)

theorem coeff_sparse (i j k l a b c d t : ℕ) (s : ℚ) :
    (sparse i j k l a b c d s).coeff t=
    (if i=t then (-6150371:ℚ)*2^a/s else 0) +
    (if j=t then (-535:ℚ)*2^b/s else 0) +
    (if k=t then (-1165:ℚ)*2^c/s else 0) +
    (if l=t then (-101805:ℚ)*2^d/s else 0) := by
  simp only [sparse,coeff_add,coeff_monomial_apply]

set_option maxHeartbeats 1600000 in
theorem classified (i j k l a b c d : ℕ) (s : ℚ) (hs : s ≠ 0)
    (hi : 0 < i) (hij : i < j) (hjk : j < k) (hkl : k < l) :
    let y := sparse i j k l a b c d s
    y.coeff 1=0 ∨ Placed (y.coeff 1) (y.coeff 2) (y.coeff 3) (y.coeff 4) (y.coeff 5) := by
  dsimp only
  by_cases h : i=1
  swap
  · left; simp (disch := omega) only [coeff_sparse,if_neg,add_zero]
  right
  refine ⟨s,a,b,c,d,hs,?_,?_⟩
  · simp (disch := omega) only [coeff_sparse,if_pos,if_neg,add_zero,Int.cast_neg,Int.cast_ofNat]
  by_cases hj2 : j = 2
  · by_cases hk3 : k = 3
    · by_cases hl4 : l = 4
      · (iterate 10 right); left
        simp (disch := omega) only
          [coeff_sparse,if_pos,if_neg,zero_add,add_zero,Int.cast_neg,Int.cast_ofNat,and_self]
      · by_cases hl5 : l = 5
        · (iterate 11 right); left
          simp (disch := omega) only
            [coeff_sparse,if_pos,if_neg,zero_add,add_zero,Int.cast_neg,Int.cast_ofNat,and_self]
        · (iterate 4 right); left
          simp (disch := omega) only
            [coeff_sparse,if_pos,if_neg,zero_add,add_zero,Int.cast_neg,Int.cast_ofNat,and_self]
    · by_cases hk4 : k = 4
      · by_cases hl5 : l = 5
        · (iterate 12 right); left
          simp (disch := omega) only
            [coeff_sparse,if_pos,if_neg,zero_add,add_zero,Int.cast_neg,Int.cast_ofNat,and_self]
        · (iterate 5 right); left
          simp (disch := omega) only
            [coeff_sparse,if_pos,if_neg,zero_add,add_zero,Int.cast_neg,Int.cast_ofNat,and_self]
      · by_cases hk5 : k = 5
        · (iterate 6 right); left
          simp (disch := omega) only
            [coeff_sparse,if_pos,if_neg,zero_add,add_zero,Int.cast_neg,Int.cast_ofNat,and_self]
        · right; left
          simp (disch := omega) only
            [coeff_sparse,if_pos,if_neg,zero_add,add_zero,Int.cast_neg,Int.cast_ofNat,and_self]
  · by_cases hj3 : j = 3
    · by_cases hk4 : k = 4
      · by_cases hl5 : l = 5
        · (iterate 13 right); left
          simp (disch := omega) only
            [coeff_sparse,if_pos,if_neg,zero_add,add_zero,Int.cast_neg,Int.cast_ofNat,and_self]
        · (iterate 7 right); left
          simp (disch := omega) only
            [coeff_sparse,if_pos,if_neg,zero_add,add_zero,Int.cast_neg,Int.cast_ofNat,and_self]
      · by_cases hk5 : k = 5
        · (iterate 8 right); left
          simp (disch := omega) only
            [coeff_sparse,if_pos,if_neg,zero_add,add_zero,Int.cast_neg,Int.cast_ofNat,and_self]
        · (iterate 2 right); left
          simp (disch := omega) only
            [coeff_sparse,if_pos,if_neg,zero_add,add_zero,Int.cast_neg,Int.cast_ofNat,and_self]
    · by_cases hj4 : j = 4
      · by_cases hk5 : k = 5
        · (iterate 9 right); left
          simp (disch := omega) only
            [coeff_sparse,if_pos,if_neg,zero_add,add_zero,Int.cast_neg,Int.cast_ofNat,and_self]
        · (iterate 3 right); left
          simp (disch := omega) only
            [coeff_sparse,if_pos,if_neg,zero_add,add_zero,Int.cast_neg,Int.cast_ofNat,and_self]
      · by_cases hj5 : j = 5
        · iterate 14 right
          simp (disch := omega) only
            [coeff_sparse,if_pos,if_neg,zero_add,add_zero,Int.cast_neg,Int.cast_ofNat,and_self]
        · left
          simp (disch := omega) only [coeff_sparse,if_neg,add_zero,and_self]

theorem no_six {i j k l a b c d : ℕ} {s A A' B B' C C' : ℚ} (hs : s ≠ 0)
    (hi : 0 < i) (hij : i < j) (hjk : j < k) (hkl : k < l)
    (contact : ∀ t < 6, (fam A A' B B' C C' (sparse i j k l a b c d s)).coeff t=0) :
    (A=0 ∧ A'=0 ∧ B=0 ∧ B'=0 ∧ C=0 ∧ C'=0) ∨ ∃ r : ℚ[X], quad A A' B B' C C' r=0 := by
  apply five_stage_contact _ contact (classified _ _ _ _ _ _ _ _ _ hs hi hij hjk hkl)
  simp (disch := omega) only [coeff_sparse,if_neg,add_zero]

open FiveStageExactSplice FiveStageSpliceWalk

/-- Read the actual legal walk as a polynomial in any common dyadic scale.
The four positive exponents record cumulative dwell times measured in units of u bits. -/
theorem walk_eval (a b c d u i j k l : ℕ)
    (h1 : 4*d=u*i) (h2 : 4*d+13*c=u*j)
    (h3 : 4*d+13*c+2*b=u*k) (h4 : 4*d+13*c+2*b+13*a=u*l) :
    read 0 (walk a b c d)=14/15+
      (sparse i j k l 53 28 25 0 (122865*2^71)).eval (((1:ℚ)/2)^u) := by
  let v : ℚ := 1/2
  have sc (L n : ℕ) : scale L n=v^(L*n) := by simp only [scale,v,pow_mul,div_pow,one_pow]
  have e1 : scale 4 d=(v^u)^i := by rw [sc,h1,pow_mul]
  have e2 : scale 4 d*scale 13 c=(v^u)^j := by rw [sc,sc,←pow_add,h2,pow_mul]
  have e3 : scale 4 d*scale 13 c*scale 2 b=(v^u)^k := by
    simp only [sc,←pow_add,h3,pow_mul v u k]
  have e4 : scale 4 d*scale 13 c*scale 2 b*scale 13 a=(v^u)^l := by
    simp only [sc,←pow_add,h4,pow_mul v u l]
  rw [walk_value,path_eq]
  simp only [sparse,eval_add,eval_monomial]
  change _=14/15+(_*(v^u)^i+_*(v^u)^j+_*(v^u)^k+_*(v^u)^l)
  rw [←e1,←e2,←e3,←e4]
  ring

end NormalNumbers.SqrtTwoRoutes.FiveStageSpliceContact
