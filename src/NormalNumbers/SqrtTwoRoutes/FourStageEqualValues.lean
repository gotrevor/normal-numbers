/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FourStageOddCollision
import NormalNumbers.SqrtTwoRoutes.FourStageSmallLast
import NormalNumbers.SqrtTwoRoutes.FourStageOddModulus

/-!
# Exponent `7` in the equal-value case

Read `FourStageOddCollision.lean`, `FourStageSmallLast.lean` and `FourStageOddModulus.lean`.

* **`upper`**: a uniform exponent `7` when the final and first values agree (`F = A`), directly.

**Weight.**  An independent corollary, not on the dependency chain of `uniform_seven`.
-/

namespace NormalNumbers.SqrtTwoRoutes.FourStageEqualValues
open JointHeightNorm

/-- In the equal-value case there is a uniform exponent seven, including
tiny final gaps. The two bounds use different congruences. -/
theorem upper {a b c H E S T U : ℤ} (t u : ℕ) (td : T=2^t) (ud : U=2^u)
    (hp : 1≤H) (ep : 0<E) (sp : 1≤S) (ha : |a|≤H) (sh : S≤H) (th : T≤H*S)
    (an : value a b c 1 S≠0)
    (equal : value a b c (192*U*(4*T+1)+1) (768*S*T*U)=value a b c 1 S)
    (first : |value a b c 1 S| * T≤H*S)
    (last : E*|value a b c (192*U*(4*T+1)+1) (768*S*T*U)| ≤ H*(S*T*U)^2) :
    E≤(1+3^32)^3*H^7 := by
  let A := value a b c 1 S
  have tp : 1≤T := by rw [td]; exact one_le_pow₀ (by decide)
  have up : 1≤U := by rw [ud]; exact one_le_pow₀ (by decide)
  have h0 : 0≤H := by omega
  have s0 : 0≤S := by omega
  have tu : T≤H^2 := th.trans (by nlinarith only [mul_le_mul_of_nonneg_left sh h0])
  by_cases tiny : U^2≤H
  · have z := FourStageSmallLast.upper hp ep sp tp up ha sh th (Or.inl tiny)
        (equal.trans_ne an) last
    apply z.trans
    gcongr
    norm_num
  have hh : H≤U^2 := by omega
  have h4 : T≤U^4 := by
    have z := pow_le_pow_left₀ h0 hh 2
    nlinarith only [tu,z]
  have tt : t≤4*u := by
    apply (pow_le_pow_iff_right₀ (by decide : (1:ℤ)<2)).mp
    rw [Nat.mul_comm 4 u,pow_mul,←td,←ud]
    exact h4
  have cong := FourStageOddModulus.final_mod a b c S T U
  rw [equal] at cong
  change A ≡ A*(16*T^2) [ZMOD 192*U+1] at cong
  have powEq : (2:ℤ)^(4+2*t)=16*T^2 := by rw [td,pow_add,Nat.mul_comm 2 t,pow_mul]; ring
  have fix : A*2^(4+2*t) ≡ A [ZMOD 192*(2:ℤ)^u+1] := by rw [←ud,powEq]; exact cong.symm
  have gain := FourStageOddCollision.rigidity u (4+2*t) (by omega) (by omega) an fix
  rw [←ud] at gain
  rw [equal] at last
  change E*|A| ≤ H*(S*T*U)^2 at last
  change |A| * T≤H*S at first
  have sq := pow_le_pow_left₀ (mul_nonneg (abs_nonneg A) (by omega : 0≤T)) first 2
  have z : E≤(1+3^32)^3*H^3*S^4 := by
    apply (mul_le_mul_iff_left₀ (abs_pos.mpr an)).mp
    calc
      E*|A| ≤ H*(S*T*U)^2 := last
      _ = (H*S^2*T^2)*U^2 := by ring
      _ ≤ (H*S^2*T^2)*((1+3^32)^3*|A|^3) := mul_le_mul_of_nonneg_left gain (by positivity)
      _ = ((1+3^32)^3*H*S^2*|A|)*(|A| *T)^2 := by ring
      _ ≤ ((1+3^32)^3*H*S^2*|A|)*(H*S)^2 := mul_le_mul_of_nonneg_left sq (by positivity)
      _ = _ := by ring
  calc
    E ≤ _ := z
    _ ≤ (1+3^32)^3*H^3*H^4 := by gcongr
    _ = _ := by ring

end NormalNumbers.SqrtTwoRoutes.FourStageEqualValues
