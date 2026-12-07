/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib

/-!
# Bounded carries at a three-term dyadic point

* `residual`: the integer numerator of the quadratic form at `(hQ² + dQ + e)/Q³`.
* **`bounded`**: when the residual is at most `Q²`, two integer carries `B₁ = hb + cQ`, `A₁ = h³a +
  (hB₁ − cd)Q` and the constant coefficient are bounded.

**Weight.**  The carry extraction behind `FourStageComparable`.
-/

namespace NormalNumbers.SqrtTwoRoutes.FourStageComparableCarries

/-- Integer numerator of the form at (hQ²+dQ+e)/Q³. -/
def residual (h d e Q a b c : ℤ) :=
  let p := h*Q^2+d*Q+e
  a*p^2+b*p*Q^3+c*Q^6

/-- When the residual is at most Q², two integer carries and the constant
coefficient range over a finite set independent of Q. -/
theorem bounded {h d e K : ℤ} (hh : 1≤h) (dd : 1≤d) (ee : 1≤e) (kk : 1≤K) :
    ∃ M : ℤ, 1≤M ∧ ∀ (Q a b c : ℤ), 1≤Q → |a|≤K*Q → |b|≤K*Q →
      |residual h d e Q a b c|≤Q^2 →
      let B := h*b+c*Q
      let A := h^3*a+(h*B-c*d)*Q
      |A|≤M ∧ |B|≤M ∧ |c|≤M := by
  let D := h+d+e
  let M₁ := 1+K*(d+e)+K*D^2
  let M₂ := M₁+h*K
  let M₃ := h+h*K*((d+e)*(D+h))+d*M₁+e*M₂+e*M₁
  have dp : 0≤D := by dsimp [D]; omega
  have k0 : 0≤K := by omega
  have h0 : 0≤h := by omega
  have d0 : 0≤d := by omega
  have e0 : 0≤e := by omega
  have m1 : 1≤M₁ := by
    dsimp [M₁]; nlinarith only [mul_nonneg k0 (add_nonneg d0 e0),mul_nonneg k0 (sq_nonneg D)]
  have m2 : 1≤M₂ := by dsimp [M₂]; nlinarith only [m1,mul_nonneg h0 k0]
  have m3 : 0≤M₃ := by dsimp [M₃]; positivity
  refine ⟨M₁+M₂+M₃,by omega,?_⟩
  intro Q a b c qp ah bh small B A
  let p := h*Q^2+d*Q+e
  let w := d*Q+e
  let F := residual h d e Q a b c
  have q0 : 0≤Q := by omega
  have pp : 0≤p := by dsimp [p]; positivity
  have wp : 0≤w := by dsimp [w]; positivity
  have wq : w≤(d+e)*Q := by dsimp [w]; nlinarith only [mul_le_mul_of_nonneg_left qp e0]
  have q2 : Q≤Q^2 := by nlinarith only [mul_le_mul_of_nonneg_left qp q0]
  have pcap : p≤D*Q^2 := by
    dsimp [p,D]
    nlinarith only [mul_le_mul_of_nonneg_left q2 d0,mul_le_mul_of_nonneg_left (qp.trans q2) e0]
  have base : B*Q^5=F-b*w*Q^3-a*p^2 := by dsimp [B,F,p,w,residual]; ring
  have tr := abs_sub (F-b*w*Q^3) (a*p^2)
  have tr' := abs_sub F (b*w*Q^3)
  rw [←base,abs_mul,abs_of_nonneg (by positivity : 0≤Q^5),abs_mul a,
    abs_of_nonneg (sq_nonneg p)] at tr
  rw [abs_mul,abs_mul,abs_of_nonneg wp,abs_of_nonneg (by positivity : 0≤Q^3)] at tr'
  change |F|≤Q^2 at small
  have boundB : |B|≤M₁ := by
    apply (mul_le_mul_iff_left₀ (by positivity : 0<Q^5)).mp
    dsimp [M₁]
    have wterm := mul_le_mul_of_nonneg_right (mul_le_mul bh wq wp (by positivity))
      (show 0≤Q^3 by positivity)
    have aterm := mul_le_mul ah (pow_le_pow_left₀ pp pcap 2) (sq_nonneg p) (by positivity)
    nlinarith only [tr,tr',small,wterm,aterm,pow_le_pow_right₀ qp (by decide : 2≤5)]
  have eqc : c*Q=B-h*b := by dsimp [B]; ring
  have ctr := abs_sub B (h*b)
  rw [←eqc,abs_mul,abs_of_nonneg q0,abs_mul,abs_of_nonneg h0] at ctr
  have boundC : |c|≤M₂ := by
    apply (mul_le_mul_iff_left₀ (by omega : 0<Q)).mp
    dsimp [M₂]; nlinarith only [ctr,boundB,mul_le_mul_of_nonneg_left bh h0,
      mul_le_mul_of_nonneg_left qp (show 0≤M₁ by omega)]
  let z := d*B-c*e
  have diff : p^2-h^2*Q^4=w*(p+h*Q^2) := by dsimp [p,w]; ring
  have dcap : |p^2-h^2*Q^4|≤((d+e)*(D+h))*Q^3 := by
    rw [diff,abs_mul,abs_of_nonneg wp,abs_of_nonneg (by positivity : 0≤p+h*Q^2)]
    have other : p+h*Q^2≤(D+h)*Q^2 := by nlinarith only [pcap]
    nlinarith only [mul_le_mul wq other (by positivity : 0≤p+h*Q^2) (by positivity)]
  have zcap : |z|≤d*M₁+e*M₂ := by
    have zt := abs_sub (d*B) (c*e)
    rw [abs_mul,abs_mul,abs_of_nonneg d0,abs_of_nonneg e0] at zt
    change |d*B-c*e|≤_
    nlinarith only [zt,mul_le_mul_of_nonneg_left boundB d0,mul_le_mul_of_nonneg_left boundC e0]
  have expr : A*Q^4=(h*F-h*a*(p^2-h^2*Q^4))-(z*Q+e*B)*Q^3 := by
    dsimp [A,B,p,F,z,residual]; ring
  have tr1 := abs_sub (h*F) (h*a*(p^2-h^2*Q^4))
  have tr2 := abs_sub (h*F-h*a*(p^2-h^2*Q^4)) ((z*Q+e*B)*Q^3)
  rw [←expr,abs_mul,abs_of_nonneg (by positivity : 0≤Q^4),abs_mul _ (Q^3),
    abs_of_nonneg (by positivity : 0≤Q^3)] at tr2
  rw [abs_mul h F,abs_mul (h*a),abs_mul h a,abs_of_nonneg h0] at tr1
  have rt := abs_add_le (z*Q) (e*B)
  rw [abs_mul,abs_mul,abs_of_nonneg q0,abs_of_nonneg e0] at rt
  have capZ : |z*Q+e*B|≤(d*M₁+e*M₂+e*M₁)*Q := by
    nlinarith only [rt,mul_le_mul_of_nonneg_right zcap q0,mul_le_mul_of_nonneg_left boundB e0,
      mul_le_mul_of_nonneg_left qp (show 0≤e*M₁ by positivity)]
  have boundA : |A|≤M₃ := by
    apply (mul_le_mul_iff_left₀ (by positivity : 0<Q^4)).mp
    dsimp [M₃]
    have aterm := mul_le_mul (mul_le_mul_of_nonneg_left ah h0) dcap (abs_nonneg _) (by positivity)
    have ft := mul_le_mul_of_nonneg_left (small.trans (pow_le_pow_right₀ qp (by decide : 2≤4))) h0
    nlinarith only [tr1,tr2,aterm,ft,mul_le_mul_of_nonneg_right capZ (show 0≤Q^3 by positivity)]
  exact ⟨by omega,by omega,by omega⟩

end NormalNumbers.SqrtTwoRoutes.FourStageComparableCarries
