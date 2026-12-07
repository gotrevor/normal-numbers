/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.JointHeightNorm

/-!
# Exponent `7` when the last gap is small or the second gap dominates

Read `JointHeightNorm.lean` and `FourStageUpper.lean`.

* `offset_dvd`: peeling the offset from the first approximant exposes a modulus.
* `separated`: if the second gap is large relative to `H U`, the leading square alone separates.
* **`upper`**: exponent `7` when `U² ≤ H` or `64 H U ≤ T`, for a nonzero final value.

**Weight.**  Regime result within the corner closed by
`FourStageAsymmetric.upper`; the global `7` is `FourStageSeven.uniform_seven`.
-/

namespace NormalNumbers.SqrtTwoRoutes.FourStageSmallLast
open JointHeightNorm

/-- Peeling off the offset from the *first* approximant exposes a modulus
proportional to T U in the final value. -/
theorem offset_dvd (a b c S T U : ℤ) :
    768*T*U ∣ value a b c (192*U*(4*T+1)+1) (768*S*T*U) - a*(192*U+1)^2 := by
  refine ⟨(768*T*U)*value a b c 1 S + (192*U+1)*(2*a+b*S), ?_⟩
  unfold value
  ring

/-- If the second gap is large relative to H U, the leading square alone
already forces a final value at least U² in absolute value. -/
theorem separated {a b c H S T U : ℤ} (hp : 1≤H) (up : 1≤U) (ha : |a|≤H)
    (sep : 64*H*U≤T) (nz : value a b c (192*U*(4*T+1)+1) (768*S*T*U) ≠ 0) :
    U^2 ≤ |value a b c (192*U*(4*T+1)+1) (768*S*T*U)| := by
  let F := value a b c (192*U*(4*T+1)+1) (768*S*T*U)
  change F≠0 at nz
  change U^2≤|F|
  let W := 192*U+1
  have w0 : 0≤W := by dsimp [W]; omega
  have w1 : U≤W := by dsimp [W]; omega
  have w2 : W≤193*U := by dsimp [W]; omega
  have sq := pow_le_pow_left₀ w0 w2 2
  have hU : 0≤H*U^2 := by positivity
  have hU' := mul_le_mul_of_nonneg_right hp (sq_nonneg U)
  by_cases eq : F=a*W^2
  · have an : a≠0 := by intro z; simp [eq,z] at nz
    rw [eq,abs_mul,abs_of_nonneg (sq_nonneg W)]
    exact (pow_le_pow_left₀ (by omega : 0≤U) w1 2).trans (by
      nlinarith only [mul_le_mul_of_nonneg_right (Int.one_le_abs an) (sq_nonneg W)])
  · have d := offset_dvd a b c S T U
    change 768*T*U ∣ F-a*W^2 at d
    have da : 768*T*U ∣ |F-a*W^2| := by
      by_cases h : 0≤F-a*W^2
      · rwa [abs_of_nonneg h]
      · rwa [abs_of_neg (by omega : F-a*W^2<0),dvd_neg]
    have big := Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr eq)) da
    have tr := abs_sub F (a*W^2)
    rw [abs_mul,abs_of_nonneg (sq_nonneg W)] at tr
    nlinarith only [big,tr,mul_le_mul ha sq (sq_nonneg W) (by omega),
      mul_le_mul_of_nonneg_right sep (show 0≤U by omega),hU,hU']

/-- Exponent seven if U²≤H, or if the second gap dominates H U. -/
theorem upper {a b c H E S T U : ℤ} (hp : 1≤H) (ep : 0<E) (sp : 1≤S)
    (tp : 1≤T) (up : 1≤U) (ha : |a|≤H) (sh : S≤H) (th : T≤H*S)
    (region : U^2≤H ∨ 64*H*U≤T)
    (nz : value a b c (192*U*(4*T+1)+1) (768*S*T*U) ≠ 0)
    (last : E*|value a b c (192*U*(4*T+1)+1) (768*S*T*U)| ≤ H*(S*T*U)^2) :
    E≤4096*H^7 := by
  have h0 : 0≤H := by omega
  have t0 : 0≤T := by omega
  have s0 : 0≤S := by omega
  by_cases sep : 64*H*U≤T
  · have gain := separated hp up ha sep nz
    have bd : E≤H*S^2*T^2 := by
      apply (mul_le_mul_iff_left₀ (sq_pos_of_pos (by omega : 0<U))).mp
      nlinarith only [last,mul_le_mul_of_nonneg_left gain ep.le]
    have t2 : T≤H^2 := th.trans (by nlinarith only [mul_le_mul_of_nonneg_left sh h0])
    calc
      E ≤ H*S^2*T^2 := bd
      _ ≤ H*H^2*(H^2)^2 := by gcongr
      _ ≤ 4096*H^7 := by nlinarith only [show 0≤H^7 by positivity]
  · have us := region.resolve_right sep
    have tu : T≤64*H*U := by omega
    have bd : E ≤ H*(S*T*U)^2 := by
      nlinarith only [last,mul_le_mul_of_nonneg_left (Int.one_le_abs nz) ep.le]
    calc
      E ≤ H*(S*T*U)^2 := bd
      _ ≤ H*(H*(64*H*U)*U)^2 := by gcongr
      _ = 4096*H^5*(U^2)^2 := by ring
      _ ≤ 4096*H^5*H^2 := by gcongr
      _ = 4096*H^7 := by ring

end NormalNumbers.SqrtTwoRoutes.FourStageSmallLast
