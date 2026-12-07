/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.JointHeightNorm

/-!
# Exponent `5` when the middle scale dominates

Read `JointHeightNorm.lean` and `FourStageUpper.lean`.

* `centered` (private): the centered representative of a congruence has least absolute value.
* **`upper`**: `E ≤ H⁵` when `T ≥ 1024 H U` and `S ∣ T` (automatic for the admissible dyadic
  scales): the nonzero residue `2(192U + 1)A` of the first cut lies in the centered interval, so the
  final norm gains `T U²` outright.

**Weight.**  Regime result (separated scales, `T ≫ HU`); the global coefficient stays in `[5, 7]`.
-/

namespace NormalNumbers.SqrtTwoRoutes.FourStageDominantMiddle
open JointHeightNorm

/-- The centered representative of a congruence has the least absolute value. -/
private theorem centered {J r S : ℤ} (div : S∣J-r) (small : 2*|r|≤S) : |r|≤|J| := by
  by_cases eq : J=r
  · rw [eq]
  have d : S∣|J-r| := by
    by_cases h : 0≤J-r
    · rwa [abs_of_nonneg h]
    · rwa [abs_of_neg (by omega : J-r<0),dvd_neg]
  have z := Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr eq)) d
  have tr := abs_sub J r
  omega

/-- A sufficiently large middle scale puts the nonzero residue 2(192U+1)A
in the centered interval modulo S. Its full size survives in the final norm. -/
theorem upper {a b c H E S T U : ℤ} (hp : 1≤H) (ep : 0<E) (sp : 1≤S)
    (up : 1≤U) (st : S∣T) (sh : S≤H) (ha : |a|≤H) (sep : 1024*H*U≤T)
    (an : value a b c 1 S≠0) (first : |value a b c 1 S| * T≤H*S)
    (last : E*|value a b c (192*U*(4*T+1)+1) (768*S*T*U)| ≤ H*(S*T*U)^2) :
    E≤H^5 := by
  let A := value a b c 1 S
  let V := 192*U
  let W := V+1
  let J := W*(4*T*A+(2*a+b*S))-4*T*A
  let F := value a b c (192*U*(4*T+1)+1) (768*S*T*U)
  have w1 : 1≤W := by dsimp [W,V]; omega
  have ub : U≤W := by dsimp [W,V]; omega
  have wu : W≤193*U := by dsimp [W,V]; omega
  have h0 : 0≤H := by omega
  have u0 : 0≤U := by omega
  have th : 1024*H≤T := by nlinarith only [sep,mul_le_mul_of_nonneg_left up h0]
  have tp : 0<T := by omega
  have al : 1≤|A| := Int.one_le_abs an
  change |A| * T≤H*S at first
  change E*|F|≤H*(S*T*U)^2 at last
  have d : S∣J-2*W*A := by
    obtain ⟨m,hm⟩ := st
    refine ⟨4*m*(W-1)*A-W*(b+2*c*S),?_⟩
    dsimp [J,A,value]; rw [hm]; ring
  have cap : 1024*U*|A|≤S := by
    apply (mul_le_mul_iff_left₀ (by omega : 0<H)).mp
    nlinarith only [first,mul_le_mul_of_nonneg_right sep (abs_nonneg A)]
  have rwabs : |2*W*A|=2*W*|A| := by rw [abs_mul,abs_of_nonneg (show 0≤2*W by omega)]
  have small : 2*|2*W*A|≤S := by
    rw [rwabs]
    nlinarith only [cap,mul_le_mul_of_nonneg_right wu (abs_nonneg A),mul_nonneg u0 (abs_nonneg A)]
  have jbound := centered d small
  rw [rwabs] at jbound
  have usable : U≤|J| := by
    nlinarith only [jbound,ub,mul_le_mul_of_nonneg_left al (by omega : 0≤W),u0]
  have fEq : F=a*W^2+4*T*V*J := by dsimp [F,J,W,V,A,value]; ring
  have tr := abs_sub F (a*W^2)
  rw [show F-a*W^2=4*T*V*J by rw [fEq]; ring,abs_mul (4*T*V),
    abs_of_nonneg (show 0≤4*T*V by dsimp [V]; positivity),abs_mul a,
    abs_of_nonneg (sq_nonneg W)] at tr
  dsimp [V] at tr
  have loss := mul_le_mul ha (pow_le_pow_left₀ (by omega : 0≤W) wu 2) (sq_nonneg W) h0
  have gain : T*U^2≤|F| := by
    nlinarith only [tr,loss,mul_le_mul_of_nonneg_left usable (show 0≤T*U by positivity),
      mul_le_mul_of_nonneg_right th (sq_nonneg U),mul_nonneg h0 (sq_nonneg U)]
  have cut : E≤H*S^2*T := by
    apply (mul_le_mul_iff_left₀ (show 0<T*U^2 by positivity)).mp
    nlinarith only [last,mul_le_mul_of_nonneg_left gain ep.le]
  have t2 : T≤H^2 := by
    nlinarith only [first,mul_le_mul_of_nonneg_right al tp.le,mul_le_mul_of_nonneg_left sh h0]
  calc
    E ≤ H*S^2*T := cut
    _ ≤ H*H^2*H^2 := by gcongr
    _ = _ := by ring

end NormalNumbers.SqrtTwoRoutes.FourStageDominantMiddle
