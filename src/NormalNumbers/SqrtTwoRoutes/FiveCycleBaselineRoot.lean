/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib

/-!
# The quadratic irrational of the baseline family

* `D`, `z`, `x`: `z q` is the small root of `233 z² − 214 q z + 214`, and `x q = (8298 − 107 z
  q)/49146`.
* **`parameters`**: the quadratic, `3 x q` irrational (`(107q)² − 49862` is not a square), and `0 <
  z q`, `q z q ≤ 2`, for `q ≥ 100000`.
* **`residual_bounds`**, `residual`: `v = z − 1/q − (233/214)/q³` satisfies `2 ≤ v q⁵ ≤ 16`.

**Weight.**  Places `x q` within `O(q^−5)` below `anchor q` with explicit constants on both sides.
-/

namespace NormalNumbers.SqrtTwoRoutes.FiveCycleBaselineRoot

def D (q : ℕ) := (107*q)^2-49862
noncomputable def z (q : ℕ) : ℝ := (107*q-Real.sqrt (D q))/233
noncomputable def x (q : ℕ) : ℝ := (8298-107*z q)/49146

theorem parameters {q : ℕ} (qp : 100000≤q) :
    (233*(z q)^2-214*(q:ℝ)*z q+214=0) ∧ Irrational (3*x q) ∧
    (0<z q ∧ (q:ℝ)*z q≤2) := by
  let p := 107*q
  have ph : 100000≤p := by dsimp [p]; omega
  have p2 : p^2≥49862 := by nlinarith only [Nat.mul_self_le_mul_self ph]
  have de : D q+49862=p^2 := Nat.sub_add_cancel p2
  have dr : (D q:ℝ)+49862=(p:ℝ)^2 := by exact_mod_cast de
  have eq : (D q:ℝ)=(p:ℝ)^2-49862 := by linarith only [dr]
  have pr : (100000:ℝ)≤p := by exact_mod_cast ph
  have dn : (0:ℝ)≤(D q:ℕ) := Nat.cast_nonneg _
  have sq := Real.sq_sqrt dn
  have rad := Real.sqrt_nonneg (D q:ℝ)
  have less : Real.sqrt (D q:ℝ)<p := by
    by_contra! bad
    have h := mul_self_le_mul_self (by linarith only [pr] : (0:ℝ)≤p) bad
    nlinarith only [h,sq,eq]
  have ns : ¬IsSquare (D q) := by
    rintro ⟨a,h⟩
    have small : a<p := by
      by_contra! bad
      nlinarith only [Nat.mul_self_le_mul_self bad,h,de]
    have bound := Nat.mul_self_le_mul_self (show a+1≤p by omega)
    by_cases large : a≥25000
    · nlinarith only [bound,de,h,large]
    · have ab : a≤25000 := by omega
      nlinarith only [Nat.mul_self_le_mul_self ab,Nat.mul_self_le_mul_self ph,h,de]
  have id : z q=((p:ℝ)-Real.sqrt (D q:ℝ))/233 := by unfold z; dsimp only [p]; push_cast; rfl
  have qreal : (p:ℝ)=107*(q:ℝ) := by simp [p]
  have quad : 233*(z q)^2-214*(q:ℝ)*z q+214=0 := by
    rw [id]; rw [qreal] at eq ⊢; nlinarith only [sq,eq]
  have zn : 0<z q := by rw [id]; linarith
  have out : z q*((p:ℝ)+Real.sqrt (D q:ℝ))=214 := by rw [id]; nlinarith only [sq,eq]
  refine ⟨quad,?_,zn,?_⟩
  · rintro ⟨r,hr⟩
    apply irrational_sqrt_natCast_iff.mpr ns
    refine ⟨(p:ℚ)-233*(8298-16382*r)/107,?_⟩
    dsimp [x] at hr
    rw [id] at hr
    push_cast; linarith
  · rw [qreal] at out
    nlinarith only [out,mul_nonneg zn.le rad]

theorem residual_bounds {q : ℕ} (qp : 100000≤q) :
    let v := z q-1/q-(233/214)/(q:ℝ)^3
    2≤v*(q:ℝ)^5 ∧ v*(q:ℝ)^5≤16 := by
  intro v
  obtain ⟨quad,_,zp,cap⟩ := parameters qp
  have pos : (0:ℝ)<q := by exact_mod_cast (by omega : 0<q)
  have unit : 1≤(q:ℝ)*z q := by nlinarith only [quad,sq_nonneg (z q)]
  have id : v*(q:ℝ)^5=(233/214)^2*((q:ℝ)*z q)^2*((q:ℝ)*z q+1) := by
    have uz : (q:ℝ)*z q-1=(233/214)*(z q)^2 := by linarith only [quad]
    calc
      _ = ((q:ℝ)*z q-1)*(q:ℝ)^4-(233/214)*(q:ℝ)^2 := by
        dsimp [v]; field_simp [ne_of_gt pos]
      _ = (233/214)*(q:ℝ)^2*(((q:ℝ)*z q)^2-1) := by rw [uz]; ring
      _ = (233/214)*(q:ℝ)^2*((q:ℝ)*z q-1)*((q:ℝ)*z q+1) := by ring
      _ = _ := by rw [uz]; ring
  constructor
  · rw [id]
    have u2 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) unit 2
    have h := mul_le_mul u2 (show (2:ℝ)≤(q:ℝ)*z q+1 by linarith only [unit]) (by norm_num)
      (sq_nonneg _)
    nlinarith only [h]

  · rw [id]
    have z2 := pow_le_pow_left₀ (by linarith only [unit] : 0≤(q:ℝ)*z q) cap 2
    nlinarith only [mul_le_mul z2 (show (q:ℝ)*z q+1≤3 by linarith only [cap])
      (by linarith only [unit]) (by norm_num)]

theorem residual {q : ℕ} (qp : 100000≤q) :
    let v := z q-1/q-(233/214)/(q:ℝ)^3
    0≤v ∧ v*(q:ℝ)^5≤16 := by
  intro v
  obtain ⟨lo,hi⟩ := residual_bounds qp
  change 2≤v*(q:ℝ)^5 at lo
  have pos : (0:ℝ)<q := by exact_mod_cast (by omega : 0<q)
  exact ⟨nonneg_of_mul_nonneg_left (by linarith only [lo] : 0≤v*(q:ℝ)^5) (by positivity),hi⟩

end NormalNumbers.SqrtTwoRoutes.FiveCycleBaselineRoot
