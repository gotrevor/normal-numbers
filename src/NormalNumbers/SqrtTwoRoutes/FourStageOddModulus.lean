/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FourStageResonance

/-!
# The odd modulus `192U + 1`

Read `FourStageResonance.lean`.

* `final_mod`: at the odd modulus `192U + 1` the final pair is `(−4T, −4TS)`, so `F ≡ 16T² A`.
* `rigidity`: if `F = A` and `16T²` sits between consecutive powers of `U`, the complementary dyadic
  cofactors multiply to `U`.
* `close_scales`: the critical scale range gives `U ≤ 2^198 |A|²`.

**Weight.**  An ingredient of coefficient `8` (`FourStageEight`).
-/

namespace NormalNumbers.SqrtTwoRoutes.FourStageOddModulus
open JointHeightNorm

/-- Modulo the odd number 192U+1, the final numerator and denominator
are the initial pair (1,S) multiplied by -4T. -/
theorem final_mod (a b c S T U : ℤ) :
    value a b c (192*U*(4*T+1)+1) (768*S*T*U) ≡
      value a b c 1 S * (16*T^2) [ZMOD 192*U+1] := by
  have p : 192*U*(4*T+1)+1 ≡ -(4*T) [ZMOD 192*U+1] := by
    apply Int.modEq_iff_dvd.mpr
    exact ⟨-(4*T+1),by ring⟩
  have q : 768*S*T*U ≡ -(4*T)*S [ZMOD 192*U+1] := by
    apply Int.modEq_iff_dvd.mpr
    exact ⟨-(4*T)*S,by ring⟩
  have h := (((p.pow 2).mul_left a).add ((p.mul_left b).mul q)).add ((q.pow 2).mul_left c)
  convert h using 1 <;> unfold value <;> ring

private theorem size_of_mod {m x y : ℤ} (h : x ≡ y [ZMOD m]) (ne : x≠y) :
    m ≤ |x-y| := by
  have d := Int.modEq_iff_dvd.mp h.symm
  have dv : m ∣ |x-y| := by
    rcases le_total 0 (x-y) with pos|neg
    · rwa [abs_of_nonneg pos]
    · rw [abs_of_nonpos neg]; exact dvd_neg.mpr d
  exact Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr ne)) dv

/-- Two neighboring powers bracket 16T². Each produces a small but
nonzero residue; their dyadic cofactors multiply to U. -/
theorem rigidity {A U W D D' : ℤ} (k : ℕ) (up : 1≤U) (ap : A≠0)
    (d1 : 1≤D) (d2 : 1≤D') (odd : ¬(3:ℤ)∣D) (kp : 0<k)
    (lo : W=U^k*D) (hi : W*D'=U^(k+1)) (both : D*D'=U)
    (res : A*W ≡ A [ZMOD 192*U+1]) :
    U ≤ (1+192^(k+1))^2 * |A|^2 := by
  let m := 192*U+1
  let B : ℤ := -192
  have base : B*U ≡ 1 [ZMOD m] := by
    apply Int.modEq_iff_dvd.mpr; exact ⟨1,by dsimp [m,B]; ring⟩
  have pw (n : ℕ) : B^n*U^n ≡ 1 [ZMOD m] := by simpa [mul_pow] using base.pow n
  have lhs : A*D ≡ A*B^k [ZMOD m] := by
    calc
      A*D ≡ (A*D)*(B^k*U^k) [ZMOD m] := by simpa only [mul_one] using (pw k).symm.mul_left (A*D)
      _ = (A*W)*B^k := by rw [lo]; ring
      _ ≡ A*B^k [ZMOD m] := res.mul_right _
  have rhs : A ≡ A*(D'*B^(k+1)) [ZMOD m] := by
    calc
      A ≡ A*(B^(k+1)*U^(k+1)) [ZMOD m] := by simpa only [mul_one] using (pw (k+1)).symm.mul_left A
      _ = (A*W)*(D'*B^(k+1)) := by rw [←hi]; ring
      _ ≡ A*(D'*B^(k+1)) [ZMOD m] := res.mul_right _
  have divB : (3:ℤ)∣B := ⟨-64,rfl⟩
  have pn (n : ℕ) (hn : 0<n) : (3:ℤ)∣B^n :=
    divB.trans (dvd_pow_self B (by omega))
  have dl : A*D ≠ A*B^k := by
    intro h
    exact odd ((mul_left_cancel₀ ap h) ▸ pn k kp)
  have dr : A ≠ A*(D'*B^(k+1)) := by
    intro h
    have one : 1=D'*B^(k+1) :=
      mul_left_cancel₀ ap (by simpa only [mul_one] using h : A*1=A*(D'*B^(k+1)))
    have bad : (3:ℤ)∣1 := one ▸ dvd_mul_of_dvd_right (pn (k+1) (by omega)) D'
    norm_num at bad
  let C := 1+(192:ℤ)^(k+1)
  have pc : |B^k| ≤ 192^(k+1) := by
    rw [abs_pow]; change (192:ℤ)^k ≤ _
    exact pow_le_pow_right₀ (by decide) (by omega)
  have pc' : |B^(k+1)| = 192^(k+1) := by rw [abs_pow]; rfl
  have x1 : U ≤ |A| * (C*D) := by
    have b := size_of_mod lhs dl
    rw [show A*D-A*B^k=A*(D-B^k) by ring,abs_mul] at b
    have ss := abs_sub D (B^k)
    rw [abs_of_nonneg (by omega : 0≤D)] at ss
    have z : |D-B^k| ≤ C*D := by
      dsimp [C]
      nlinarith only [ss,pc,mul_le_mul_of_nonneg_right d1 (show 0≤(192:ℤ)^(k+1) by positivity)]
    dsimp [m] at b
    linarith only [up,b,mul_le_mul_of_nonneg_left z (abs_nonneg A)]
  have x2 : U ≤ |A| * (C*D') := by
    have b := size_of_mod rhs dr
    rw [show A-A*(D'*B^(k+1))=A*(1-D'*B^(k+1)) by ring,abs_mul] at b
    have ss := abs_sub (1:ℤ) (D'*B^(k+1))
    rw [abs_one,abs_mul,abs_of_nonneg (by omega : 0≤D'),pc'] at ss
    have z : |1-D'*B^(k+1)| ≤ C*D' := by dsimp [C]; nlinarith only [ss,d2]
    dsimp [m] at b
    linarith only [up,b,mul_le_mul_of_nonneg_left z (abs_nonneg A)]
  have bd := mul_le_mul x1 x2 (by omega : 0≤U) (by dsimp [C]; positivity)
  apply (mul_le_mul_iff_left₀ (by omega : 0<U)).mp
  change U*U ≤ C^2*(|A|)^2*U
  calc
    U*U ≤ _ := bd
    _ = C^2*(|A|)^2*U := by rw [←both]; ring

/-- Bounded-ratio version for the actual exponents. The cofactors D and D'
come from the Euclidean division of 4+2t by u. -/
theorem close_scales {A T U : ℤ} (t u : ℕ) (td : T=2^t) (ud : U=2^u)
    (up : 0<u) (low : u≤4+2*t) (high : t≤4*u) (an : A≠0)
    (res : A*(16*T^2) ≡ A [ZMOD 192*U+1]) : U≤2^198*(|A|)^2 := by
  let n := 4+2*t
  let k := n/u
  let r := n%u
  have rem : r<u := Nat.mod_lt _ up
  have split : r+u*k=n := Nat.mod_add_div n u
  have kp : 0<k := Nat.div_pos low up
  have lim : k≤12 := by
    apply Nat.le_of_lt_succ
    exact (Nat.div_lt_iff_lt_mul up).mpr (by dsimp [n]; omega)
  have iw : 16*T^2 = (2:ℤ)^n := by rw [td,←pow_mul]; dsimp [n]; rw [pow_add]; ring_nf
  have lup : 1≤U := by rw [ud]; exact one_le_pow₀ (by decide)
  have d1 : (1:ℤ)≤2^r := one_le_pow₀ (by decide)
  have d2 : (1:ℤ)≤2^(u-r) := one_le_pow₀ (by decide)
  have div : ¬(3:ℤ)∣2^r := by
    intro bad
    have nn : (3:ℕ)∣2^r := by exact_mod_cast bad
    exact (by decide : ¬(3:ℕ)∣2) (Nat.prime_three.dvd_of_dvd_pow nn)
  have g1 : 16*T^2=U^k*2^r := by rw [iw,ud,←pow_mul,←pow_add]; congr 1; omega
  have g2 : (16*T^2)*2^(u-r)=U^(k+1) := by
    rw [iw,ud,←pow_mul,←pow_add]; congr 1; rw [Nat.mul_add]; omega
  have g3 : (2:ℤ)^r*2^(u-r)=U := by rw [ud,←pow_add]; congr 1; omega
  have bd := rigidity k lup an d1 d2 div kp g1 g2 g3 res
  have cr : (192:ℤ)^(k+1) ≤ 192^13 := pow_le_pow_right₀ (by decide) (by omega)
  have small : 1+(192:ℤ)^(k+1) ≤ 1+192^13 := by linarith only [cr]
  have sq := pow_le_pow_left₀ (by positivity : 0≤1+(192:ℤ)^(k+1)) small 2
  have huge : (1+(192:ℤ)^13)^2 ≤ 2^198 := by norm_num
  exact bd.trans (mul_le_mul_of_nonneg_right (sq.trans huge) (sq_nonneg _))

end NormalNumbers.SqrtTwoRoutes.FourStageOddModulus
